#!/usr/bin/env python3
"""Generate the division-grouped Mathematical Compendium (`telemetry/theorem_catalog.md`).

Idempotently parses all gated `VERIFIED` and `CERTIFIED` Lean 4 modules by joining:
  - `telemetry/verifications.jsonl` (gate status, kernel declaration counts, audited
    axiom sets, SHA-256 freeze hashes, and gating worker provenance)
  - `orchestrator/swarm/registry.json` & `telemetry/agents.json` (division/card/owner metadata)
  - `.lean` source files (module `/-! ... -/` docstrings, declaration `/-- ... -/`
    docstrings, namespaces, visibility modifiers, and clean type headers)

Outputs:
  - `telemetry/theorem_catalog.md` (atomically updated only when content changes;
    deterministic & byte-for-byte idempotent for identical inputs).

Usage:
  python3 orchestrator/theorem_catalog.py            # write telemetry/theorem_catalog.md
  python3 orchestrator/theorem_catalog.py --check    # verify catalog is up-to-date & valid
  python3 orchestrator/theorem_catalog.py --stdout   # write compendium markdown to stdout
  python3 orchestrator/theorem_catalog.py --out PATH # write to custom output path
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import sys
import tempfile
from collections import defaultdict
from typing import Any

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")
VERIF_LOG = os.path.join(TELEMETRY_DIR, "verifications.jsonl")
REGISTRY_JSON = os.path.join(ROOT, "orchestrator", "swarm", "registry.json")
AGENTS_JSON = os.path.join(TELEMETRY_DIR, "agents.json")
CLAIMS_JSON = os.path.join(TELEMETRY_DIR, "claims.json")
PATHS_JSON = os.path.join(TELEMETRY_DIR, "frontier_paths.json")
DEFAULT_OUT = os.path.join(TELEMETRY_DIR, "theorem_catalog.md")

WAVE5_PATHS = {"P017", "P018", "P019", "P020", "P021", "P022", "P023", "P024"}

ESTABLISHED_LIT_STEMS = {
    "Basic", "Lucas", "Primitive", "Pythagorean", "AffineInvariance",
    "Determinant", "LineDependence", "Smoke",
    "Mod24", "Mod5", "PrimeMod4", "BrahmaguptaFibonacci", "GaussianUnits",
    "CongruentCurve", "TwoTorsion", "DuplicationFormula", "OneAndTwoNotCongruent",
    "NoBimagic3x3", "LoShuUniqueness", "FourByFourEulerMagicSquares",
    "FermatDiffFourth", "EulerCubicThreeAP",
    "EulerSemiMagic", "BremnerSevenSquares", "SallowsSevenLines",
    "BoyerMagicOfSquares5x5", "ParkerSquare", "RepeatedEightLines",
    "TwoByTwoImpossibility", "TunnellCriterionExamples", "RabernEntryDivisibility",
}

CERTIFIED_COMP_STEMS = {
    "Center65Impossibility", "Center325Impossibility", "Center1105Impossibility",
    "SmallTwoPrimeExclusions", "SmallP2QPureExclusions",
    "UniversalPureLowerBound1000", "UniversalPureLowerBound2500", "UniversalPureLowerBound5000",
    "PureBoundedImpossibility5000", "PureBoundedImpossibility10000",
}

NOVEL_SYNTHESIS_STEMS = {
    "PrimePowerImpossibility", "SingleSplitPrimeImpossibility", "SemiprimeCenterImpossibility",
    "StepProductDivisor", "TwoPrimeAreaIdentities", "TwoPrimeValuationRigidity",
    "TwoPrimeGeneralStructure", "TwoPrimeFullObstructionAnalysis", "TwoPrimeModEightObstructions",
    "PowerOfTwoExponentTwoPrimeObstruction",
    "P2QFourSubsetSyzygy", "P2QValuationObstruction", "P2QAntipodalGCDRigidity",
    "PrimePowerTimesPrimeObstruction", "ThreePrimeAreaStructure", "ThreePrimeMagicStratification",
    "GeneralRepresentationCounts", "ArbitrarySupportStrataObstruction",
    "MasterStepDivisor", "ExtendedMasterDivisor61", "CenterDependentMasterDivisor",
    "RamifiedStepValuationJump", "LocalSolvabilityAndHasse", "Mod59MinimalPrimeWitness",
    "AlgebraicEnvelopeLowerBound", "PureAlgebraicBound8000", "AlgebraicOcticEnvelopeBound",
    "GlobalDescentInvariants", "BarningPellTreeAndDescent", "ReducedPellAndDuplicationHeight",
    "EdgeMissingEightOfNineObstructions",
    "FourthPowerSubpatternBounds", "SixthAndTwelfthPowersImpossible",
    "SimultaneousDualIsogenyLift", "SharedAbscissaCrossSyzygy", "InfiniteOrderTwoAdic",
    "TriplicationAndSixTorsion", "LinkedGenusFiveSystem", "LinkedGenusFiveQuotients",
    "PairwiseQuarticQuotients", "MasterPencilEllipticCurve", "BiellipticTripleQuotients",
    "HourglassInfiniteFamily", "CentralCrossInfiniteFamily", "HourglassSemiprimeImpossibility",
    "MissingCenterEightSquares", "MissingCenterCongruentBridge", "MissingCenterSplitAndDescent",
    "MissingCenterGaussianObstructions", "NonSquareCenterNearMissGeometry",
    "EightOfNineCompleteSynthesis", "SpectralFrobeniusSynthesis", "EigenvalueDeterminantRigidity",
    "SevenOfNineUniquenessScope", "CornerMissingTwoPrimeCurve",
}

STD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
NATIVE_AXIOMS = {"Lean.ofReduceBool", "Lean.ofReduceNat"}

DIVISION_INFO: dict[int, tuple[str, str]] = {
    1: ("Core & Equivalences", "lead-1"),
    2: ("Modular & p-adic Obstructions", "lead-2"),
    3: ("Gaussian Integers & omega(c) Bounds", "lead-3"),
    4: ("Congruent Numbers & Elliptic Curves", "lead-4"),
    5: ("Algebraic Geometry & Near-Misses", "lead-5"),
    6: ("Infinite Descent & Subfamilies", "lead-6"),
    7: ("Computational Sieves & Lean Certificates", "lead-7"),
    8: ("Literature & Benchmark Formalization", "lead-8"),
    9: ("Synthesis, Cross-Pollination & Review", "lead-9"),
    10: ("Verification, Integration & Telemetry", "lead-10"),
}

FOLDER_TO_DIV: dict[str, int] = {
    "Core": 1,
    "Modular": 2,
    "Gaussian": 3,
    "Elliptic": 4,
    "Geometry": 5,
    "Descent": 6,
    "Certificates": 7,
    "Literature": 8,
    "Synthesis": 9,
}

# Lean 4 Unicode-aware identifier grammar
IDENT_START = r"(?:[^\W\d]|_)"
IDENT_CONT = r"(?:[\w'₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹₊₋₌₍₎ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪ′″‴!?])"
IDENT_PART = rf"(?:«[^»\n]+»|{IDENT_START}{IDENT_CONT}*)"
DOTTED_IDENT = rf"{IDENT_PART}(?:\.{IDENT_PART})*"

CHAR_LIT_RE = re.compile(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
IMPORT_RE = re.compile(rf"^\s*import\s+({DOTTED_IDENT})", re.MULTILINE)
SORRY_RE = re.compile(r"\b(sorry|admit)\b")

MODIFIER_TOKEN = (
    r"(?:@\[[^\]]*\]|"
    r"(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)\b)"
)
PREFIX_ONLY_LINE_RE = re.compile(
    rf"^\s*(?:{MODIFIER_TOKEN}\s*)+$"
    r"|^\s*set_option\s+[^\n]+\bin\s*$"
    r"|^\s*open(?:\s+scoped)?\s+[^\n]+\bin\s*$"
)
DECL_LINE_RE = re.compile(
    rf"^(?P<indent>\s*)(?P<mods>(?:{MODIFIER_TOKEN}\s*)*)"
    rf"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|instance)\b"
    rf"(?:\s+(?P<name>{DOTTED_IDENT}))?"
)
OTHER_CMD_LINE_RE = re.compile(
    rf"^(?:\s*(?:{MODIFIER_TOKEN}\s*)*)"
    r"(?:axiom|opaque|example|universe|variable|"
    r"deriving\s+instance|#check|#eval|#print|#reduce|#synth)\b"
)
NS_RE = re.compile(rf"^\s*namespace\s+({DOTTED_IDENT})\s*$")
SEC_RE = re.compile(rf"^\s*section(?:\s+({DOTTED_IDENT}))?\s*$")
END_RE = re.compile(rf"^\s*end(?:\s+({DOTTED_IDENT}))?\s*$")

LEAN_FIELD_SKIP = {
    "deriving", "where", "extends", "private", "protected", "theorem", "def",
}


def _is_ident_prev_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹»"


def lex_lean_source(source: str) -> tuple[str, str, list[dict[str, Any]]]:
    """Lex Lean 4 source into comment-stripped code, literal-masked code, and comment spans.

    Preserves exact character offsets and newline positions across `source`,
    `comment_stripped`, and `code_masked`.
    """
    cs_out: list[str] = []
    cm_out: list[str] = []
    comments: list[dict[str, Any]] = []

    i = 0
    n = len(source)
    line = 1
    depth = 0
    in_str = False
    in_guillemet = False

    c_start = 0
    c_start_line = 1
    c_kind = "block"

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                cs_out.append("  ")
                cm_out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                cs_out.append("  ")
                cm_out.append("  ")
                i += 2
                if depth == 0:
                    prefix_len = 3 if c_kind in ("mod_doc", "decl_doc") else 2
                    inner = source[c_start + prefix_len : i - 2]
                    comments.append({
                        "start": c_start,
                        "end": i,
                        "start_line": c_start_line,
                        "end_line": line,
                        "kind": c_kind,
                        "text": inner,
                    })
            elif ch == "\n":
                cs_out.append("\n")
                cm_out.append("\n")
                line += 1
                i += 1
            else:
                cs_out.append(" ")
                cm_out.append(" ")
                i += 1
            continue

        if in_str:
            if ch == "\\" and i + 1 < n:
                cs_out.append(ch)
                cs_out.append(nxt)
                cm_out.append(" ")
                if nxt == "\n":
                    cm_out.append("\n")
                    line += 1
                else:
                    cm_out.append(" ")
                i += 2
            elif ch == '"':
                in_str = False
                cs_out.append('"')
                cm_out.append(" ")
                i += 1
            elif ch == "\n":
                cs_out.append("\n")
                cm_out.append("\n")
                line += 1
                i += 1
            else:
                cs_out.append(ch)
                cm_out.append(" ")
                i += 1
            continue

        if in_guillemet:
            if ch == "»":
                in_guillemet = False
            elif ch == "\n":
                in_guillemet = False
                line += 1
            cs_out.append(ch)
            cm_out.append(ch)
            i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                cs_out.append(" ")
                cm_out.append(" ")
                i += 1
        elif ch == "/" and nxt == "-":
            c_start = i
            c_start_line = line
            third = source[i + 2] if i + 2 < n else ""
            fourth = source[i + 3] if i + 3 < n else ""
            if third == "!" and fourth != "-":
                c_kind = "mod_doc"
            elif third == "-" and fourth not in ("-", "/"):
                c_kind = "decl_doc"
            else:
                c_kind = "block"
            depth = 1
            cs_out.append("  ")
            cm_out.append("  ")
            i += 2
        elif ch == '"':
            in_str = True
            cs_out.append('"')
            cm_out.append(" ")
            i += 1
        elif ch == "«":
            in_guillemet = True
            cs_out.append(ch)
            cm_out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not _is_ident_prev_char(source[i - 1])):
            m = CHAR_LIT_RE.match(source[i:])
            if m:
                lit = m.group(0)
                cs_out.append(lit)
                cm_out.append(" " * len(lit))
                i += len(lit)
            else:
                cs_out.append(ch)
                cm_out.append(ch)
                i += 1
        else:
            if ch == "\n":
                line += 1
            cs_out.append(ch)
            cm_out.append(ch)
            i += 1

    return "".join(cs_out), "".join(cm_out), comments


def module_to_rel(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


def olean_path(mod: str) -> str:
    return os.path.join(ROOT, ".lake", "build", "lib", *mod.split(".")) + ".olean"


def load_json_optional(path: str) -> dict[str, Any] | None:
    if not os.path.isfile(path):
        return None
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        return data if isinstance(data, dict) else None
    except (OSError, json.JSONDecodeError):
        return None


def read_verifications() -> tuple[dict[str, dict[str, Any]], dict[str, str]]:
    """Return (latest_record_by_module, latest_non_generic_owner_by_module)."""
    latest: dict[str, dict[str, Any]] = {}
    worker_owners: dict[str, str] = {}
    if not os.path.isfile(VERIF_LOG):
        return latest, worker_owners

    with open(VERIF_LOG, "r", encoding="utf-8") as fh:
        fcntl.flock(fh, fcntl.LOCK_SH)
        try:
            for raw in fh:
                line = raw.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if not isinstance(rec, dict):
                    continue
                mod = rec.get("module")
                if not isinstance(mod, str) or not mod:
                    continue
                latest[mod] = rec
                if rec.get("status") in ("VERIFIED", "CERTIFIED"):
                    ow = str(rec.get("owner") or "").strip()
                    if ow and ow != "verify_all":
                        worker_owners[mod] = ow
        finally:
            fcntl.flock(fh, fcntl.LOCK_UN)
    return latest, worker_owners


def load_owner_metadata() -> tuple[
    dict[str, dict[str, Any]],
    dict[str, dict[str, Any]],
    dict[str, dict[str, Any]],
    dict[str, dict[str, Any]],
]:
    reg_by_file: dict[str, dict[str, Any]] = {}
    reg = load_json_optional(REGISTRY_JSON)
    if reg and isinstance(reg.get("workers"), list):
        for w in reg["workers"]:
            if not isinstance(w, dict):
                continue
            wname = str(w.get("worker") or "")
            if wname.startswith("lead-"):
                continue
            fp = str(w.get("file") or "").replace("\\", "/")
            if fp:
                reg_by_file[fp] = w

    agent_by_file: dict[str, dict[str, Any]] = {}
    ag = load_json_optional(AGENTS_JSON)
    if ag and isinstance(ag.get("agents"), list):
        for a in ag["agents"]:
            if not isinstance(a, dict):
                continue
            wname = str(a.get("worker") or a.get("team") or "")
            if wname.startswith("lead-"):
                continue
            files = a.get("files") or []
            if isinstance(files, list):
                for fp in files:
                    norm = str(fp).replace("\\", "/")
                    if norm:
                        agent_by_file[norm] = a

    claims_by_file: dict[str, dict[str, Any]] = {}
    cl = load_json_optional(CLAIMS_JSON)
    if cl and isinstance(cl.get("claims"), dict):
        for fp, crec in cl["claims"].items():
            if isinstance(crec, dict):
                claims_by_file[str(fp).replace("\\", "/")] = crec

    paths_by_id: dict[str, dict[str, Any]] = {}
    pd = load_json_optional(PATHS_JSON)
    if pd and isinstance(pd.get("paths"), list):
        for p in pd["paths"]:
            if isinstance(p, dict) and p.get("id"):
                paths_by_id[str(p["id"])] = p

    return reg_by_file, agent_by_file, claims_by_file, paths_by_id


def classify_epistemic_tier(mod: str, status: str) -> str:
    """Classify gated module into the 4-tier P023 epistemic taxonomy."""
    if status == "CERTIFIED" or mod == "MagicSquared.CertifiedAll":
        return "FORMALLY_CERTIFIED_COMPUTATION"
    stem = mod.split(".")[-1]
    if stem in CERTIFIED_COMP_STEMS:
        return "FORMALLY_CERTIFIED_COMPUTATION"
    if stem in ESTABLISHED_LIT_STEMS:
        return "ESTABLISHED_LITERATURE"
    if mod.startswith("MagicSquared.Synthesis.") or stem in NOVEL_SYNTHESIS_STEMS:
        return "NOVEL_STRUCTURAL_SYNTHESIS"
    return "NOVEL_LEAN_FORMALIZATION"


def infer_division(mod: str, rel_path: str, reg_entry: dict[str, Any] | None) -> int:
    if reg_entry and isinstance(reg_entry.get("division"), int):
        div = int(reg_entry["division"])
        if 1 <= div <= 10:
            return div
    norm = rel_path.replace("\\", "/")
    if norm in ("MagicSquared.lean", "MagicSquared/CertifiedAll.lean"):
        return 10
    parts = norm.split("/")
    if len(parts) >= 3 and parts[0] == "MagicSquared":
        return FOLDER_TO_DIV.get(parts[1], 10)
    return 10


def _is_only_decl_prefixes(masked_between: str) -> bool:
    for ln in masked_between.splitlines():
        if not ln.strip():
            continue
        if not PREFIX_ONLY_LINE_RE.match(ln):
            return False
    return True


def clean_inline_markdown(text: str) -> str:
    """Collapse whitespace and normalize markdown inline prose safely."""
    collapsed = re.sub(r"\s+", " ", text).strip()
    return collapsed


def _truncate_balanced(text: str, max_len: int) -> str:
    """Truncate inline Markdown at word boundary while keeping backtick code spans clean."""
    s = clean_inline_markdown(text)
    if len(s) <= max_len:
        return s
    cut = s.rfind(" ", 0, max_len)
    if cut < max_len // 2:
        cut = max_len
    prefix = s[:cut].rstrip(" ,;:-")
    if prefix.count("`") % 2 == 1:
        # Close the open inline code span before appending ellipsis
        prefix = prefix + "`"
    return prefix + "…"


def truncate_md_cell(text: str, max_len: int = 135) -> str:
    """Truncate text for a Markdown table cell without breaking code spans or pipes."""
    s = _truncate_balanced(text, max_len=max_len)
    # Escape pipes so GFM columns never split
    return s.replace("|", "\\|")


def md_code_inline(code: str) -> str:
    """Wrap `code` in single or double backticks safely."""
    c = re.sub(r"\s+", " ", code).strip()
    if "`" not in c:
        return f"`{c}`"
    return f"`` {c} ``"


def parse_module_docstring(raw_doc: str) -> tuple[str, str]:
    """Extract (title, prose_overview) from a Lean `/-! ... -/` or top block comment."""
    lines = [ln.rstrip() for ln in raw_doc.strip().splitlines()]
    if not lines:
        return "", ""

    title = ""
    body_start = 0
    for idx, ln in enumerate(lines):
        s = ln.strip()
        if not s:
            continue
        m = re.match(r"^#+\s+(.+?)\s*$", s)
        if m:
            title = m.group(1).strip()
            body_start = idx + 1
        break

    paragraphs: list[str] = []
    cur_buf: list[str] = []
    bullet_items: list[str] = []
    in_bullet = False

    for ln in lines[body_start:]:
        s = ln.strip()
        if not s:
            if cur_buf:
                paragraphs.append(" ".join(cur_buf))
                cur_buf.clear()
            in_bullet = False
            continue
        if s.startswith("#"):
            if cur_buf:
                paragraphs.append(" ".join(cur_buf))
                cur_buf.clear()
            in_bullet = False
            if paragraphs or bullet_items:
                break
            continue
        bm = re.match(r"^(?:[-*]|\d+\.)\s+(.+)$", s)
        if bm:
            if cur_buf:
                paragraphs.append(" ".join(cur_buf))
                cur_buf.clear()
            in_bullet = len(bullet_items) < 4
            if in_bullet:
                bullet_items.append(bm.group(1).strip())
            continue
        if in_bullet and bullet_items:
            bullet_items[-1] = bullet_items[-1] + " " + s
            continue
        if not in_bullet and bullet_items and len(bullet_items) >= 4:
            # Skip overflow continuation lines of 5th+ bullet item
            continue
        cur_buf.append(s)

    if cur_buf:
        paragraphs.append(" ".join(cur_buf))

    overview = ""
    if paragraphs:
        overview = paragraphs[0]
        if overview.endswith(":") and bullet_items:
            numbered = "; ".join(f"({idx}) {b}" for idx, b in enumerate(bullet_items[:3], start=1))
            overview = f"{overview} {numbered}"
        elif len(overview) < 90 and len(paragraphs) > 1:
            overview = overview + " " + paragraphs[1]
    elif bullet_items:
        overview = "; ".join(bullet_items[:3])

    overview = _truncate_balanced(overview, max_len=520)
    return clean_inline_markdown(title), overview


def parse_decl_docstring(raw_doc: str) -> str:
    """Extract a concise 1-line mathematical description from `/-- ... -/`."""
    lines = []
    for ln in raw_doc.strip().splitlines():
        s = ln.strip()
        if not s:
            if lines:
                break
            continue
        lines.append(s)
    return _truncate_balanced(" ".join(lines), max_len=240)


def extract_clean_signature(header_cs: str, header_cm: str, kind_offset_in_decl: int) -> str:
    """Slice declaration header from keyword (`theorem`/`def`/`structure`) up to `:=`/`where`/arms."""
    sub_cs = header_cs[kind_offset_in_decl:]
    sub_cm = header_cm[kind_offset_in_decl:]

    depth_paren = 0
    depth_brace = 0
    depth_brack = 0
    saw_top_colon = False
    pending_let_assigns = 0
    cut = len(sub_cm)

    i = 0
    n = len(sub_cm)
    while i < n:
        ch = sub_cm[i]
        nxt = sub_cm[i + 1] if i + 1 < n else ""
        if ch in "(⦃":
            depth_paren += 1
        elif ch in ")⦄":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif depth_paren == 0 and depth_brace == 0 and depth_brack == 0:
            if ch == "l" and sub_cm.startswith("let", i):
                prev_ok = i == 0 or not _is_ident_prev_char(sub_cm[i - 1])
                end_pos = i + 3
                next_ok = end_pos >= n or not _is_ident_prev_char(sub_cm[end_pos])
                if prev_ok and next_ok:
                    pending_let_assigns += 1
                    i += 3
                    continue
            if ch == ":" and nxt == "=":
                if pending_let_assigns > 0:
                    pending_let_assigns -= 1
                    i += 2
                    continue
                cut = i
                break
            if ch == ":" and nxt != "=":
                saw_top_colon = True
            if ch == "w" and sub_cm.startswith("where", i):
                prev_ok = i == 0 or not _is_ident_prev_char(sub_cm[i - 1])
                end_pos = i + 5
                next_ok = end_pos >= n or not _is_ident_prev_char(sub_cm[end_pos])
                if prev_ok and next_ok:
                    cut = i
                    break
            if saw_top_colon and pending_let_assigns == 0 and ch == "\n":
                m_arm = re.match(r"^\n\s*\|\s", sub_cm[i:])
                if m_arm:
                    cut = i
                    break
        i += 1

    sig_lines = [ln.strip() for ln in sub_cs[:cut].splitlines() if ln.strip()]
    sig = re.sub(r"\s+", " ", " ".join(sig_lines)).strip()
    if len(sig) > 420:
        cut_sp = sig.rfind(" ", 0, 415)
        sig = sig[: cut_sp if cut_sp > 200 else 415].rstrip() + " …"
    return sig


def extract_structure_fields(body_cs: str, body_cm: str) -> list[str]:
    """Extract `(field : Type)` entries from a `structure ... where` declaration."""
    m = re.search(r"\bwhere\b", body_cm)
    if not m:
        return []
    fields: list[str] = []
    after_cs = body_cs[m.end() :]
    after_cm = body_cm[m.end() :]
    for ln_cs, ln_cm in zip(after_cs.splitlines(), after_cm.splitlines()):
        s_cm = ln_cm.strip()
        if not s_cm or s_cm.startswith("deriving"):
            continue
        fm = re.match(rf"^({IDENT_PART})\s*:\s*(.+)$", ln_cs.strip())
        if fm and fm.group(1) not in LEAN_FIELD_SKIP:
            fields.append(f"{fm.group(1)} : {re.sub(r'\\s+', ' ', fm.group(2)).strip()}")
    return fields


def parse_lean_module(mod: str, filepath: str) -> dict[str, Any]:
    """Parse one gated `.lean` module into docstrings, imports, namespaces, and declarations."""
    with open(filepath, "r", encoding="utf-8") as fh:
        raw_src = fh.read()

    sha256 = hashlib.sha256(raw_src.encode("utf-8")).hexdigest()
    comment_stripped, code_masked, comments = lex_lean_source(raw_src)

    cs_lines = comment_stripped.split("\n")
    cm_lines = code_masked.split("\n")
    line_offsets: list[int] = []
    pos = 0
    for ln in cm_lines:
        line_offsets.append(pos)
        pos += len(ln) + 1

    loc = sum(1 for ln in cs_lines if ln.strip())
    has_sorry = bool(SORRY_RE.search(code_masked))
    imports = IMPORT_RE.findall(code_masked)

    scope_stack: list[tuple[str, str]] = [("root", "")]
    events: list[dict[str, Any]] = []

    pending_prefix_start_line: int | None = None
    pending_mods_parts: list[str] = []

    def current_ns() -> str:
        return ".".join(nm for kind, nm in scope_stack if kind == "namespace" and nm)

    def reset_pending() -> None:
        nonlocal pending_prefix_start_line
        pending_prefix_start_line = None
        pending_mods_parts.clear()

    for idx, line in enumerate(cm_lines):
        stripped = line.strip()
        if not stripped:
            continue

        if (
            PREFIX_ONLY_LINE_RE.match(line)
            and not DECL_LINE_RE.match(line)
            and not OTHER_CMD_LINE_RE.match(line)
        ):
            if pending_prefix_start_line is None:
                pending_prefix_start_line = idx
            if not stripped.startswith("set_option") and not stripped.startswith("open"):
                pending_mods_parts.append(stripped)
            continue

        m_ns = NS_RE.match(line)
        if m_ns:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            for part in m_ns.group(1).split("."):
                scope_stack.append(("namespace", part))
            reset_pending()
            continue

        m_sec = SEC_RE.match(line)
        if m_sec:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            scope_stack.append(("section", m_sec.group(1) or ""))
            reset_pending()
            continue

        m_end = END_RE.match(line)
        if m_end:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            target = m_end.group(1)
            if not target:
                if len(scope_stack) > 1:
                    scope_stack.pop()
            else:
                for part in reversed(target.split(".")):
                    if len(scope_stack) > 1 and scope_stack[-1][1] == part:
                        scope_stack.pop()
                    else:
                        for k in range(len(scope_stack) - 1, 0, -1):
                            if scope_stack[k][1] == part:
                                del scope_stack[k:]
                                break
            reset_pending()
            continue

        m_decl = DECL_LINE_RE.match(line)
        if m_decl:
            kind = m_decl.group("kind")
            raw_name = m_decl.group("name") or ""
            if kind != "instance" and not raw_name:
                reset_pending()
                continue
            start_line_idx = pending_prefix_start_line if pending_prefix_start_line is not None else idx
            combined_mods = " ".join(pending_mods_parts + [m_decl.group("mods") or ""])
            ns = current_ns()
            if not raw_name:
                raw_name = f"[anonymous_instance_L{idx + 1}]"
                full_name = f"{ns}.{raw_name}" if ns else raw_name
            elif raw_name.startswith("_root_."):
                full_name = raw_name[len("_root_.") :]
            else:
                full_name = f"{ns}.{raw_name}" if ns else raw_name

            is_private = bool(re.search(r"\bprivate\b", combined_mods))
            is_protected = bool(re.search(r"\bprotected\b", combined_mods))
            is_noncomputable = bool(re.search(r"\bnoncomputable\b", combined_mods))

            events.append({
                "type": "decl",
                "offset": line_offsets[start_line_idx],
                "decl_line_offset": line_offsets[idx],
                "kind_col": m_decl.start("kind"),
                "line": idx + 1,
                "kind": kind,
                "raw_name": raw_name,
                "full_name": full_name,
                "namespace": ns,
                "private": is_private,
                "protected": is_protected,
                "noncomputable": is_noncomputable,
            })
            reset_pending()
            continue

        if OTHER_CMD_LINE_RE.match(line):
            start_line_idx = pending_prefix_start_line if pending_prefix_start_line is not None else idx
            events.append({"type": "boundary", "offset": line_offsets[start_line_idx], "line": start_line_idx + 1})
            reset_pending()
            continue

        if pending_prefix_start_line is not None:
            reset_pending()

    # Determine module docstring (`/-! ... -/` before first declaration, or top block comment)
    first_decl_offset = next((ev["offset"] for ev in events if ev["type"] == "decl"), len(raw_src))
    mod_doc_title = ""
    mod_doc_overview = ""
    mod_docs_before = [c for c in comments if c["kind"] == "mod_doc" and c["start"] < first_decl_offset]
    if mod_docs_before:
        # Prefer the first `/-! ... -/` that carries a `#` heading or prose
        chosen = mod_docs_before[0]
        for c in mod_docs_before:
            t, ov = parse_module_docstring(c["text"])
            if t or ov:
                mod_doc_title, mod_doc_overview = t, ov
                chosen = c
                break
        if not mod_doc_title and not mod_doc_overview:
            mod_doc_title, mod_doc_overview = parse_module_docstring(chosen["text"])
    else:
        top_blocks = [c for c in comments if c["kind"] == "block" and c["start"] < min(first_decl_offset, 400)]
        if top_blocks:
            mod_doc_title, mod_doc_overview = parse_module_docstring(top_blocks[0]["text"])

    # Attach `/-- ... -/` docstrings and slice signatures for each declaration
    decl_docs = [c for c in comments if c["kind"] == "decl_doc"]
    decls: list[dict[str, Any]] = []
    total_len = len(code_masked)

    for ev_idx, ev in enumerate(events):
        if ev["type"] != "decl":
            continue
        prev_end = events[ev_idx - 1]["decl_line_offset"] + 1 if ev_idx > 0 and events[ev_idx - 1]["type"] == "decl" else (
            events[ev_idx - 1]["offset"] if ev_idx > 0 else 0
        )
        end_offset = events[ev_idx + 1]["offset"] if ev_idx + 1 < len(events) else total_len
        decl_line_off = ev["decl_line_offset"]

        attached_doc = ""
        cands = [c for c in decl_docs if prev_end <= c["start"] and c["end"] <= decl_line_off]
        if cands:
            last_doc = cands[-1]
            between = code_masked[last_doc["end"] : decl_line_off]
            if _is_only_decl_prefixes(between):
                attached_doc = parse_decl_docstring(last_doc["text"])

        body_cs = comment_stripped[decl_line_off:end_offset]
        body_cm = code_masked[decl_line_off:end_offset]
        sig = extract_clean_signature(body_cs, body_cm, ev["kind_col"])
        struct_fields = extract_structure_fields(body_cs, body_cm) if ev["kind"] == "structure" else []

        decls.append({
            "line": ev["line"],
            "kind": ev["kind"],
            "raw_name": ev["raw_name"],
            "full_name": ev["full_name"],
            "namespace": ev["namespace"],
            "private": ev["private"],
            "protected": ev["protected"],
            "noncomputable": ev["noncomputable"],
            "docstring": attached_doc,
            "signature": sig,
            "struct_fields": struct_fields,
        })

    return {
        "module": mod,
        "sha256": sha256,
        "loc": loc,
        "has_sorry": has_sorry,
        "imports": imports,
        "doc_title": mod_doc_title,
        "doc_overview": mod_doc_overview,
        "decls": decls,
    }


def classify_axioms(status: str, axioms: list[str]) -> tuple[str, str, bool]:
    """Return (compact_table_badge, detailed_axiom_text, is_clean)."""
    ax_set = set(axioms)
    non_std = sorted(ax_set - STD_AXIOMS)
    non_cert = sorted(ax_set - STD_AXIOMS - NATIVE_AXIOMS)

    if status == "VERIFIED" and not non_std:
        if not ax_set:
            return "`VERIFIED` (pure)", "Pure kernel (`∅`, zero extra axioms)", True
        return (
            "`VERIFIED` (std)",
            "Standard kernel (`Classical.choice`, `Quot.sound`, `propext`)",
            True,
        )
    if status == "CERTIFIED" and not non_cert:
        nat_used = sorted(ax_set & NATIVE_AXIOMS) or ["Lean.ofReduceBool"]
        nat_fmt = ", ".join(f"`{a}`" for a in nat_used)
        return (
            f"`CERTIFIED` (+{nat_fmt})",
            f"Standard kernel + {nat_fmt} (`native_decide`)",
            True,
        )
    flagged = ", ".join(f"`{a}`" for a in (non_cert or non_std or sorted(ax_set)))
    return f"`{status}` (⚠ {flagged})", f"Non-standard axioms: {flagged}", False


def format_module_anchor(mod: str) -> str:
    r"""GitHub-Flavored Markdown heading anchor for `### \`MagicSquared.X.Y\``."""
    return mod.lower().replace(".", "")


def collect_compendium_data() -> dict[str, Any]:
    latest_verif, worker_owners = read_verifications()
    reg_by_file, agent_by_file, claims_by_file, paths_by_id = load_owner_metadata()

    modules: list[dict[str, Any]] = []
    latest_time = ""

    for mod in sorted(latest_verif.keys()):
        if mod.startswith("MagicSquared.Staging."):
            continue
        rec = latest_verif[mod]
        status = str(rec.get("status") or "")
        if status not in ("VERIFIED", "CERTIFIED"):
            continue

        rel = str(rec.get("file") or module_to_rel(mod)).replace("\\", "/")
        abs_path = os.path.join(ROOT, rel)
        if not os.path.isfile(abs_path):
            continue

        rec_time = str(rec.get("time") or "")
        if rec_time > latest_time:
            latest_time = rec_time

        parsed = parse_lean_module(mod, abs_path)
        reg = reg_by_file.get(rel)
        ag = agent_by_file.get(rel)
        claim = claims_by_file.get(rel)
        div = infer_division(mod, rel, reg)

        path_id = ""
        if claim and claim.get("path_id") and str(claim.get("path_id")) not in ("-", "AD_HOC", "HANDOFF"):
            path_id = str(claim["path_id"])
        is_wave5 = path_id in WAVE5_PATHS
        epistemic_tier = classify_epistemic_tier(mod, status)

        # Resolve canonical author/owner while preserving gate provenance
        owner = (
            worker_owners.get(mod)
            or (str(claim["agent"]) if claim and claim.get("agent") else "")
            or (str(reg["worker"]) if reg and reg.get("worker") else "")
            or ("integrate" if mod in ("MagicSquared", "MagicSquared.CertifiedAll") else "")
            or (str(ag.get("worker") or ag.get("team") or "") if ag else "")
            or "baseline"
        )
        card = str(reg["card"]) if reg and reg.get("card") else (
            path_id if path_id else (
                "ROOT" if mod in ("MagicSquared", "MagicSquared.CertifiedAll") else (
                    "BASE" if owner == "baseline" else ""
                )
            )
        )

        olean_ok = os.path.isfile(olean_path(mod))
        exp_sha = str(rec.get("sha256") or "")
        sha_ok = (not exp_sha) or (exp_sha == parsed["sha256"])
        intact = olean_ok and sha_ok and not parsed["has_sorry"]

        axioms = sorted(str(a) for a in (rec.get("axioms") or []))
        ax_badge, ax_detail, ax_clean = classify_axioms(status, axioms)

        decls = parsed["decls"]
        pub_decls = [d for d in decls if not d["private"]]
        priv_decls = [d for d in decls if d["private"]]

        pub_theorems = [d for d in pub_decls if d["kind"] in ("theorem", "lemma")]
        pub_defs = [d for d in pub_decls if d["kind"] in ("def", "abbrev")]
        pub_structures = [d for d in pub_decls if d["kind"] in ("structure", "class", "inductive")]
        pub_instances = [d for d in pub_decls if d["kind"] == "instance"]

        # Synthesize crisp fallback summary when a tiny module (e.g. Core.Smoke) has no `/-!` block
        reg_summary = str(reg.get("summary") or "") if reg else ""
        doc_title = parsed["doc_title"]
        doc_overview = parsed["doc_overview"]
        if not doc_overview:
            if pub_decls and pub_decls[0]["docstring"]:
                doc_overview = pub_decls[0]["docstring"]
            elif reg_summary:
                doc_overview = reg_summary
            elif pub_theorems:
                names = ", ".join(f"`{d['raw_name']}`" for d in pub_theorems[:3])
                doc_overview = f"Kernel-verified module establishing {names}."
            else:
                doc_overview = "Gated Lean 4 module."

        table_summary = doc_title if (doc_title and len(doc_title) >= 24) else doc_overview
        if doc_title and doc_overview and len(doc_title) < 55:
            table_summary = f"{doc_title} — {doc_overview}"

        proj_imports = sorted({
            imp for imp in parsed["imports"] if imp.startswith("MagicSquared") and imp != mod
        })
        ext_imports = sorted({
            imp for imp in parsed["imports"] if not imp.startswith("MagicSquared")
        })

        # Dominant module namespace (`MagicSquared.*` only; keep type namespaces like `Square3x3.*` explicit)
        ns_counts: dict[str, int] = defaultdict(int)
        for d in pub_decls:
            if d["namespace"].startswith("MagicSquared."):
                ns_counts[d["namespace"]] += 1
        primary_ns = ""
        if ns_counts and pub_decls:
            best_ns, best_cnt = max(ns_counts.items(), key=lambda kv: kv[1])
            if best_cnt * 2 >= len(pub_decls):
                primary_ns = best_ns

        modules.append({
            "module": mod,
            "file": rel,
            "division": div,
            "owner": owner,
            "card": card,
            "path_id": path_id,
            "is_wave5": is_wave5,
            "epistemic_tier": epistemic_tier,
            "gate_owner": str(rec.get("owner") or ""),
            "gated_at": rec_time,
            "status": status,
            "axioms": axioms,
            "axiom_badge": ax_badge,
            "axiom_detail": ax_detail,
            "axiom_clean": ax_clean,
            "olean_ok": olean_ok,
            "sha_ok": sha_ok,
            "intact": intact,
            "sha256": parsed["sha256"],
            "loc": parsed["loc"],
            "kernel_decls": int(rec.get("decls") or 0),
            "doc_title": doc_title,
            "doc_overview": doc_overview,
            "table_summary": table_summary,
            "primary_ns": primary_ns,
            "proj_imports": proj_imports,
            "ext_imports": ext_imports,
            "pub_theorems": pub_theorems,
            "pub_defs": pub_defs,
            "pub_structures": pub_structures,
            "pub_instances": pub_instances,
            "priv_count": len(priv_decls),
            "pub_theorem_count": len(pub_theorems),
            "pub_def_count": len(pub_defs),
            "pub_structure_count": len(pub_structures),
            "pub_instance_count": len(pub_instances),
        })

    # Deterministic digest over gated state + dynamic path tagging
    digest_hasher = hashlib.sha256()
    for m in modules:
        digest_hasher.update(
            f"{m['module']}|{m['status']}|{m['sha256']}|{m['owner']}|{m['path_id']}|{','.join(m['axioms'])}\n".encode("utf-8")
        )
    state_digest = digest_hasher.hexdigest()[:16]

    return {
        "latest_time": latest_time or "N/A",
        "state_digest": state_digest,
        "modules": modules,
        "paths_by_id": paths_by_id,
    }


def render_compendium_markdown(data: dict[str, Any]) -> str:
    modules: list[dict[str, Any]] = data["modules"]
    by_div: dict[int, list[dict[str, Any]]] = defaultdict(list)
    for m in modules:
        by_div[m["division"]].append(m)

    total_mods = len(modules)
    total_ver = sum(1 for m in modules if m["status"] == "VERIFIED")
    total_cert = sum(1 for m in modules if m["status"] == "CERTIFIED")
    total_intact = sum(1 for m in modules if m["intact"] and m["axiom_clean"])
    total_thm = sum(m["pub_theorem_count"] for m in modules)
    total_def = sum(m["pub_def_count"] for m in modules)
    total_struct = sum(m["pub_structure_count"] for m in modules)
    total_inst = sum(m["pub_instance_count"] for m in modules)
    total_priv = sum(m["priv_count"] for m in modules)
    total_kernel = sum(m["kernel_decls"] for m in modules)
    total_loc = sum(m["loc"] for m in modules)

    tier_counts: dict[str, int] = defaultdict(int)
    for m in modules:
        tier_counts[m["epistemic_tier"]] += 1

    wave5_mods = [m for m in modules if m["is_wave5"]]
    frontier_mods = [m for m in modules if m["path_id"] and not m["is_wave5"]]

    lines: list[str] = []
    lines.append("# MagicSquared — Mathematical Compendium & Gated Theorem Catalog")
    lines.append("")
    lines.append(
        "> Auto-generated idempotently by `orchestrator/theorem_catalog.py` from "
        "`telemetry/verifications.jsonl`, `orchestrator/swarm/registry.json`, `telemetry/claims.json`, and gated `.lean` sources."
    )
    lines.append(">")
    lines.append(
        "> **Companion Verification & Attribution Artifacts (`P023` Audit Suite)**: "
        "[`telemetry/formal_verification_dossier.md`](formal_verification_dossier.md) "
        "*(verbatim Lean source declarations, SHA-256, `.olean`, & kernel `collectAxioms` outputs)* · "
        "[`telemetry/attribution_matrix.md`](attribution_matrix.md) "
        "*(4-tier scholarly & epistemic attribution matrix)* · "
        "[`telemetry/fast_audit.json`](fast_audit.json) *(whole-library transitive kernel axiom check)*."
    )
    lines.append("")
    lines.append("## Executive Snapshot & Axiom Trust Model")
    lines.append("")
    lines.append(f"- **Latest Gate Timestamp**: `{data['latest_time']}` · **Catalog Digest**: `{data['state_digest']}`")
    lines.append(
        f"- **Gated Modules**: **{total_mods}** total "
        f"(**{total_ver}** `VERIFIED` + **{total_cert}** `CERTIFIED`; "
        f"**{total_intact}/{total_mods}** SHA-256 frozen, `.olean` built, & clean-axiom verified)"
    )
    lines.append(
        f"- **Public Declaration Counts**: **{total_thm:,}** `theorem` · "
        f"**{total_def:,}** `def` · **{total_struct:,}** `structure` "
        f"*(plus {total_inst} `instance`, {total_priv:,} `private` helpers, "
        f"{total_kernel:,} kernel-audited constants across {total_loc:,} non-comment Lean LOC)*"
    )
    lines.append(
        f"- **4-Tier Epistemic Breakdown** *(see [`telemetry/attribution_matrix.md`](attribution_matrix.md))*: "
        f"`ESTABLISHED_LITERATURE`: **{tier_counts['ESTABLISHED_LITERATURE']}** · "
        f"`NOVEL_LEAN_FORMALIZATION`: **{tier_counts['NOVEL_LEAN_FORMALIZATION']}** · "
        f"`FORMALLY_CERTIFIED_COMPUTATION`: **{tier_counts['FORMALLY_CERTIFIED_COMPUTATION']}** · "
        f"`NOVEL_STRUCTURAL_SYNTHESIS`: **{tier_counts['NOVEL_STRUCTURAL_SYNTHESIS']}**"
    )
    lines.append(
        f"- **Dynamic Frontier Coverage**: **{len(wave5_mods)}** gated Wave-5 Infinite-Family/Audit modules (`P017`–`P024`) · "
        f"**{len(frontier_mods)}** gated Wave-4+ Dynamic Frontier modules (`P001`–`P016`)"
    )
    lines.append("- **Axiom Status Tiers**:")
    lines.append(
        "  - `VERIFIED` *(std)* — Pure Lean 4.16 kernel proofs using only standard axioms "
        "`{Classical.choice, Quot.sound, propext}` (zero `sorry`/`admit`, zero `native_decide`)."
    )
    lines.append(
        "  - `CERTIFIED` *(+`Lean.ofReduceBool`)* — Finite computational certificates discharged by "
        "`native_decide` and coupled to pure `VERIFIED` soundness theorems (`CheckerSoundness`)."
    )
    lines.append("")

    # Section 1: Division Rollup Table
    lines.append("## Division Overview (Divisions 1–10)")
    lines.append("")
    lines.append(
        "| Div | Research Division | Lead | `VERIFIED` | `CERTIFIED` | Modules | "
        "Pub `theorem` | Pub `def` | Pub `structure` | Private | Kernel Decls | LOC |"
    )
    lines.append("|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")

    for div_num in range(1, 11):
        div_name, lead = DIVISION_INFO[div_num]
        dmods = by_div.get(div_num, [])
        d_ver = sum(1 for m in dmods if m["status"] == "VERIFIED")
        d_cert = sum(1 for m in dmods if m["status"] == "CERTIFIED")
        d_thm = sum(m["pub_theorem_count"] for m in dmods)
        d_def = sum(m["pub_def_count"] for m in dmods)
        d_str = sum(m["pub_structure_count"] for m in dmods)
        d_priv = sum(m["priv_count"] for m in dmods)
        d_kern = sum(m["kernel_decls"] for m in dmods)
        d_loc = sum(m["loc"] for m in dmods)
        anchor = f"#division-{div_num}-{re.sub(r'[^a-z0-9]+', '-', div_name.lower()).strip('-')}"
        lines.append(
            f"| {div_num} | [{div_name}]({anchor}) | `@{lead}` | {d_ver} | {d_cert} | "
            f"**{len(dmods)}** | **{d_thm}** | {d_def} | {d_str} | {d_priv} | {d_kern} | {d_loc:,} |"
        )

    lines.append(
        f"| **Σ** | **All 10 Divisions** | — | **{total_ver}** | **{total_cert}** | "
        f"**{total_mods}** | **{total_thm:,}** | **{total_def:,}** | **{total_struct:,}** | "
        f"**{total_priv:,}** | **{total_kernel:,}** | **{total_loc:,}** |"
    )
    lines.append("")

    # Wave-5 & Wave-4+ Dynamic Frontier Highlight Table
    highlighted = sorted(
        [m for m in modules if m["path_id"]],
        key=lambda x: (0 if x["is_wave5"] else 1, x["path_id"], x["module"]),
    )
    if highlighted:
        lines.append("## Wave-5 Infinite-Family Pivot (`P017`–`P024`) & Dynamic Frontier Highlights (`P001`–`P016`)")
        lines.append("")
        lines.append(
            "| Wave / Path | Module | Div | Owner | Axiom Status | Epistemic Tier | Pub `theorem` | Summary |"
        )
        lines.append("|---|---|---:|---|---|---|---:|---|")
        for m in highlighted:
            wave_tag = f"**Wave-5 `{m['path_id']}`**" if m["is_wave5"] else f"Frontier `{m['path_id']}`"
            mod_anchor = f"#{format_module_anchor(m['module'])}"
            summary_cell = truncate_md_cell(m["table_summary"], max_len=105)
            lines.append(
                f"| {wave_tag} | [`{m['module']}`]({mod_anchor}) | {m['division']} | `{m['owner']}` | "
                f"{m['axiom_badge']} | `{m['epistemic_tier']}` | {m['pub_theorem_count']} | {summary_cell} |"
            )
        lines.append("")

    # Sections per Division 1..10
    for div_num in range(1, 11):
        div_name, lead = DIVISION_INFO[div_num]
        dmods = sorted(by_div.get(div_num, []), key=lambda x: x["module"])
        d_ver = sum(1 for m in dmods if m["status"] == "VERIFIED")
        d_cert = sum(1 for m in dmods if m["status"] == "CERTIFIED")
        d_thm = sum(m["pub_theorem_count"] for m in dmods)
        d_def = sum(m["pub_def_count"] for m in dmods)
        d_str = sum(m["pub_structure_count"] for m in dmods)

        lines.append(f"## Division {div_num}: {div_name}")
        lines.append("")
        lines.append(
            f"**Division {div_num} Rollup (`@{lead}`)**: **{len(dmods)}** gated modules "
            f"(`{d_ver}` `VERIFIED`, `{d_cert}` `CERTIFIED`) · "
            f"**{d_thm}** public `theorem` · **{d_def}** public `def` · **{d_str}** public `structure`."
        )
        lines.append("")

        if not dmods:
            lines.append("*No gated modules in this division yet.*")
            lines.append("")
            continue

        # Per-division Module Index Table
        lines.append(
            "| Module | Owner | Axiom Status | Pub `theorem` | Pub `def` | Pub `structure` | Summary |"
        )
        lines.append("|---|---|---|---:|---:|---:|---|")
        for m in dmods:
            mod_anchor = f"#{format_module_anchor(m['module'])}"
            tag_suffix = ""
            if m["is_wave5"]:
                tag_suffix = f" **[Wave-5 {m['path_id']}]**"
            elif m["card"] and m["card"] not in ("BASE", "ROOT"):
                tag_suffix = f" ({m['card']})"
            owner_cell = f"`{m['owner']}`{tag_suffix}"
            summary_cell = truncate_md_cell(m["table_summary"], max_len=125)
            lines.append(
                f"| [`{m['module']}`]({mod_anchor}) | {owner_cell} | {m['axiom_badge']} | "
                f"{m['pub_theorem_count']} | {m['pub_def_count']} | {m['pub_structure_count']} | "
                f"{summary_cell} |"
            )
        lines.append("")

        # Detailed per-module Mathematical Compendium Cards
        for m in dmods:
            lines.append(f"### `{m['module']}`")
            lines.append("")
            owner_meta = f"`{m['owner']}`"
            if m["is_wave5"]:
                owner_meta += f" (**Wave-5 `{m['path_id']}`**)"
            elif m["card"]:
                owner_meta += f" (card `{m['card']}`)"
            integrity_tag = "SHA-256 frozen & `.olean` present" if m["intact"] else "⚠ check freeze/olean"
            lines.append(
                f"- **File**: `{m['file']}` · **Owner**: {owner_meta} · "
                f"**Gate & Axioms**: `{m['status']}` — {m['axiom_detail']} · "
                f"**Tier**: `{m['epistemic_tier']}` · **Integrity**: {integrity_tag}"
            )
            extra_notes = []
            if m["pub_instance_count"]:
                extra_notes.append(f"{m['pub_instance_count']} public `instance`")
            extra_notes.append(f"{m['priv_count']} `private`")
            extra_notes.append(f"{m['kernel_decls']} kernel decls")
            extra_notes.append(f"{m['loc']} LOC")
            ns_part = f" · **Namespace**: `{m['primary_ns']}`" if m["primary_ns"] else ""
            lines.append(
                f"- **Public Counts**: **{m['pub_theorem_count']}** `theorem` · "
                f"**{m['pub_def_count']}** `def` · **{m['pub_structure_count']}** `structure` "
                f"*({', '.join(extra_notes)})*{ns_part}"
            )

            if m["proj_imports"]:
                if len(m["proj_imports"]) <= 12:
                    imp_fmt = ", ".join(
                        f"`{imp.removeprefix('MagicSquared.')}`" if imp != "MagicSquared" else "`MagicSquared`"
                        for imp in m["proj_imports"]
                    )
                    lines.append(f"- **Project Imports ({len(m['proj_imports'])})**: {imp_fmt}")
                else:
                    head_fmt = ", ".join(
                        f"`{imp.removeprefix('MagicSquared.')}`" if imp != "MagicSquared" else "`MagicSquared`"
                        for imp in m["proj_imports"][:8]
                    )
                    lines.append(
                        f"- **Project Imports ({len(m['proj_imports'])})**: {head_fmt}, "
                        f"… *(+{len(m['proj_imports']) - 8} more gated modules)*"
                    )
            lines.append("")

            if m["doc_title"]:
                lines.append(f"**{m['doc_title']}.** {m['doc_overview']}")
            else:
                lines.append(f"{m['doc_overview']}")
            lines.append("")

            ordered_pub = m["pub_structures"] + m["pub_defs"] + m["pub_theorems"]
            if ordered_pub:
                lines.append("<details>")
                lines.append(
                    f"<summary><strong>Public Declarations ({len(ordered_pub)}: "
                    f"{m['pub_structure_count']} structure, {m['pub_def_count']} def, "
                    f"{m['pub_theorem_count']} theorem)</strong></summary>"
                )
                lines.append("")
                p_ns = m["primary_ns"]
                for d in ordered_pub:
                    disp_name = (
                        d["full_name"][len(p_ns) + 1 :]
                        if p_ns and d["full_name"].startswith(p_ns + ".")
                        else d["full_name"]
                    )
                    doc_suffix = f" — {d['docstring']}" if d["docstring"] else ""
                    lines.append(f"- `{d['kind']}` **`{disp_name}`** *(L{d['line']})*{doc_suffix}")
                    lines.append(f"  - Signature: {md_code_inline(d['signature'])}")
                    if d["struct_fields"]:
                        fld_str = "; ".join(f"`{f}`" for f in d["struct_fields"])
                        lines.append(f"  - Fields ({len(d['struct_fields'])}): {fld_str}")
                lines.append("")
                lines.append("</details>")
                lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def validate_compendium(data: dict[str, Any], markdown: str) -> list[str]:
    r"""Self-verify mathematical compendium completeness, counts, and GFM table integrity."""
    errors: list[str] = []
    mods = data["modules"]
    if not mods:
        errors.append("No gated VERIFIED/CERTIFIED modules found.")
        return errors

    # 1. Every gated module appears both in its division table and as a `### \`<mod>\`` card
    for m in mods:
        heading = f"### `{m['module']}`"
        if heading not in markdown:
            errors.append(f"Missing compendium heading for {m['module']}")
        link = f"[`{m['module']}`](#{format_module_anchor(m['module'])})"
        if link not in markdown:
            errors.append(f"Missing division index row for {m['module']}")
        if not m["owner"]:
            errors.append(f"Empty owner for {m['module']}")

    # 2. Verify every Markdown table row has matching unescaped pipe count with its header
    in_details = False
    expected_cols: int | None = None
    for lineno, ln in enumerate(markdown.splitlines(), start=1):
        if ln.strip() == "<details>":
            in_details = True
            expected_cols = None
            continue
        if ln.strip() == "</details>":
            in_details = False
            expected_cols = None
            continue
        if in_details:
            continue
        if ln.startswith("|") and ln.endswith("|"):
            # Count unescaped `|` separators
            unescaped_pipes = len(re.findall(r"(?<!\\)\|", ln))
            if expected_cols is None:
                expected_cols = unescaped_pipes
            elif unescaped_pipes != expected_cols:
                errors.append(
                    f"Broken Markdown table row at line {lineno}: expected {expected_cols} pipes, got {unescaped_pipes}"
                )
        else:
            expected_cols = None

    return errors


def atomic_write_if_changed(path: str, content: str) -> bool:
    """Write `content` atomically to `path` only if bytes differ; return True if written."""
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    if os.path.isfile(path):
        try:
            with open(path, "r", encoding="utf-8") as fh:
                existing = fh.read()
            if existing == content:
                return False
        except OSError:
            pass

    parent = os.path.dirname(os.path.abspath(path))
    fd, tmp_path = tempfile.mkstemp(prefix=".theorem_catalog_", suffix=".tmp", dir=parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as tmp_fh:
            tmp_fh.write(content)
        os.chmod(tmp_path, 0o664)
        os.replace(tmp_path, path)
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate division-grouped Mathematical Compendium")
    ap.add_argument("--out", default=DEFAULT_OUT, help="Output markdown path (default: telemetry/theorem_catalog.md)")
    ap.add_argument("--stdout", action="store_true", help="Write generated markdown to stdout instead of disk")
    ap.add_argument("--check", action="store_true", help="Verify catalog integrity and idempotent up-to-date match")
    args = ap.parse_args()

    data = collect_compendium_data()
    markdown = render_compendium_markdown(data)
    errors = validate_compendium(data, markdown)
    if errors:
        for err in errors:
            print(f"[ERROR] {err}", file=sys.stderr)
        return 1

    mods = data["modules"]
    n_ver = sum(1 for m in mods if m["status"] == "VERIFIED")
    n_cert = sum(1 for m in mods if m["status"] == "CERTIFIED")
    n_thm = sum(m["pub_theorem_count"] for m in mods)
    n_def = sum(m["pub_def_count"] for m in mods)
    n_str = sum(m["pub_structure_count"] for m in mods)

    if args.stdout:
        sys.stdout.write(markdown)
        return 0

    out_path = os.path.abspath(args.out)
    if args.check:
        if not os.path.isfile(out_path):
            print(f"[STALE] {os.path.relpath(out_path, ROOT)} does not exist yet.", file=sys.stderr)
            return 1
        with open(out_path, "r", encoding="utf-8") as fh:
            on_disk = fh.read()
        if on_disk != markdown:
            print(
                f"[STALE] {os.path.relpath(out_path, ROOT)} differs from current gated state "
                f"(digest={data['state_digest']}); run `python3 orchestrator/theorem_catalog.py`.",
                file=sys.stderr,
            )
            return 1
        print(
            f"[OK] {os.path.relpath(out_path, ROOT)} is up-to-date and valid "
            f"({len(mods)} modules: {n_ver} VERIFIED + {n_cert} CERTIFIED; "
            f"{n_thm} pub theorem, {n_def} pub def, {n_str} pub structure; digest={data['state_digest']})."
        )
        return 0

    changed = atomic_write_if_changed(out_path, markdown)
    action = "wrote" if changed else "unchanged (idempotent)"
    print(
        f"[{action}] {os.path.relpath(out_path, ROOT)}: "
        f"{len(mods)} gated modules ({n_ver} VERIFIED, {n_cert} CERTIFIED), "
        f"{n_thm} public theorems, {n_def} public defs, {n_str} public structures, "
        f"{len(markdown):,} bytes (digest={data['state_digest']})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

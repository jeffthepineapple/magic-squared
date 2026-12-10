#!/usr/bin/env python3
"""Extract exact module-level and declaration-level Lean 4 dependency graphs.

Scans all `MagicSquared/**/*.lean`, safely strips line and nested block comments
(while respecting string, character, and guillemet literals), extracts every
`theorem`, `lemma`, `def`, `structure`, and `abbrev` declaration, joins with:
  - `telemetry/verifications.jsonl` (gate status: VERIFIED -> PROVED,
    CERTIFIED -> CERTIFIED, ungated without sorry -> IN_PROGRESS,
    files with sorry -> OPEN)
  - `orchestrator/swarm/registry.json` (plus fallback to `make_tasks.py` and
    `telemetry/agents.json` for baseline Wave 1/2 modules)
builds exact module-level and declaration-level dependency edges respecting
Lean 4 import closure, declaration order, namespaces, `open`, `export`, and
projection dot-notation, and atomically writes `telemetry/graph.json`.

Usage:
  nice -n 10 python3 orchestrator/extract_graph.py
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import re
import sys
from collections import defaultdict, deque
from datetime import datetime
from typing import Any

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "MagicSquared")
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")
VERIF_LOG = os.path.join(TELEMETRY_DIR, "verifications.jsonl")
REGISTRY_JSON = os.path.join(ROOT, "orchestrator", "swarm", "registry.json")
AGENTS_JSON = os.path.join(TELEMETRY_DIR, "agents.json")
DEFAULT_OUT = os.path.join(TELEMETRY_DIR, "graph.json")

# Lean 4 Unicode-aware identifier grammar
IDENT_START = r"(?:[^\W\d]|_)"
IDENT_CONT = r"(?:[\w'₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹₊₋₌₍₎ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪ′″‴!?])"
IDENT_PART = rf"(?:«[^»\n]+»|{IDENT_START}{IDENT_CONT}*)"
DOTTED_IDENT = rf"{IDENT_PART}(?:\.{IDENT_PART})*"

CHAR_LIT_RE = re.compile(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
IMPORT_RE = re.compile(rf"^\s*import\s+({DOTTED_IDENT})", re.MULTILINE)
SORRY_RE = re.compile(r"\b(sorry|admit)\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")

MODIFIER_TOKEN = r"(?:@\[[^\]]*\]|(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)\b)"
PREFIX_ONLY_LINE_RE = re.compile(
    rf"^\s*(?:{MODIFIER_TOKEN}\s*)+$"
    r"|^\s*set_option\s+[^\n]+\bin\s*$"
    r"|^\s*open(?:\s+scoped)?\s+[^\n]+\bin\s*$"
)
DECL_LINE_RE = re.compile(
    rf"^(?P<indent>\s*)(?P<mods>(?:{MODIFIER_TOKEN}\s*)*)"
    rf"(?P<kind>theorem|lemma|def|structure|abbrev)\b\s*(?P<name>{DOTTED_IDENT})"
)
OTHER_CMD_LINE_RE = re.compile(
    rf"^(?:\s*(?:{MODIFIER_TOKEN}\s*)*)"
    r"(?:instance|inductive|class|axiom|opaque|example|universe|variable|"
    r"deriving\s+instance|#check|#eval|#print|#reduce|#synth)\b"
)
NS_RE = re.compile(rf"^\s*namespace\s+({DOTTED_IDENT})\s*$")
SEC_RE = re.compile(rf"^\s*section(?:\s+({DOTTED_IDENT}))?\s*$")
END_RE = re.compile(rf"^\s*end(?:\s+({DOTTED_IDENT}))?\s*$")
EXPORT_RE = re.compile(rf"^\s*export\s+({DOTTED_IDENT})\s*\(([^)]*)\)")
OPEN_LINE_RE = re.compile(r"^\s*open(?:\s+scoped)?\s+(.+?)(?:\s+in\s*)?$")
OPEN_IN_SUFFIX_RE = re.compile(r"\s+in\s*$")

TOKEN_CHAIN_RE = re.compile(rf"(?P<dot>\.)?(?P<chain>{DOTTED_IDENT})")

LEAN_KEYWORDS = {
    "import", "namespace", "section", "end", "open", "export", "variable", "universe",
    "theorem", "lemma", "def", "structure", "abbrev", "inductive", "instance", "class",
    "axiom", "opaque", "example", "where", "by", "have", "let", "fun", "match", "with",
    "if", "then", "else", "do", "return", "for", "in", "unless", "try", "catch", "finally",
    "mutual", "private", "protected", "noncomputable", "partial", "unsafe", "scoped",
    "local", "nonrec", "deriving", "set_option", "attribute", "calc", "suffices", "show",
    "from", "nomatch", "nofun", "rfl", "decide", "native_decide", "omega", "ring", "ring_nf",
    "linarith", "nlinarith", "norm_num", "positivity", "simp", "simp_all", "dsimp", "rw",
    "rwa", "erw", "exact", "apply", "refine", "intro", "intros", "rintro", "obtain", "rcases",
    "cases", "induction", "constructor", "left", "right", "ext", "congr", "subst", "by_contra",
    "by_cases", "push_neg", "generalize", "unfold", "change", "trivial", " contradiction",
    "True", "False", "Prop", "Type", "Sort", "Nat", "Int", "Bool", "List", "Fin", "Finset",
    "Prod", "Or", "And", "Iff", "Eq", "Ne", "ZMod", "GaussianInt", "Fact", "Decidable",
    "DecidableEq", "Repr", "sorry", "admit",
}

DIVISION_BY_FOLDER = {
    "Core": ("Core", 1),
    "Modular": ("Modular", 2),
    "Gaussian": ("Gaussian", 3),
    "Elliptic": ("Elliptic", 4),
    "Geometry": ("Geometry", 5),
    "Descent": ("Descent", 6),
    "Certificates": ("Certificates", 7),
    "Literature": ("Literature", 8),
    "Synthesis": ("Synthesis", 9),
    "Staging": ("Staging", 10),
    "Audit": ("Verification", 10),
    "CertifiedAll": ("Verification", 10),
}

DIVISION_NAME_BY_NUM = {
    1: "Core",
    2: "Modular",
    3: "Gaussian",
    4: "Elliptic",
    5: "Geometry",
    6: "Descent",
    7: "Certificates",
    8: "Literature",
    9: "Synthesis",
    10: "Verification",
}


def _is_ident_prev_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹»"


def strip_lean_comments(source: str) -> tuple[str, str]:
    """Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments safely.

    Preserves exact string length and newline positions (`\\n`) in both outputs:
      - `comment_stripped`: comments replaced by spaces; strings/chars kept intact.
      - `code_masked`: comments AND string/character literal contents replaced by spaces,
        preventing false token/sorry/declaration matches inside string literals.
    """
    cs_out: list[str] = []
    cm_out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    in_guillemet = False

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
            elif ch == "\n":
                cs_out.append("\n")
                cm_out.append("\n")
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
                cm_out.append("\n" if nxt == "\n" else " ")
                i += 2
            elif ch == '"':
                in_str = False
                cs_out.append('"')
                cm_out.append(" ")
                i += 1
            elif ch == "\n":
                cs_out.append("\n")
                cm_out.append("\n")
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
            cs_out.append(ch)
            cm_out.append(ch)
            i += 1

    return "".join(cs_out), "".join(cm_out)


def parse_open_clause(rest: str) -> list[tuple[str, list[str] | None]]:
    """Parse Lean `open` body into [(namespace, selected_names_or_None), ...]."""
    rest = OPEN_IN_SUFFIX_RE.sub("", rest).strip()
    if not rest:
        return []
    # Handle `open Ns (a b c)`
    sel_match = re.match(rf"^({DOTTED_IDENT})\s*\(([^)]*)\)\s*$", rest)
    if sel_match:
        ns = sel_match.group(1)
        names = [tok for tok in sel_match.group(2).split() if tok]
        return [(ns, names)]
    # Handle `open Ns hiding ...` or `open Ns renaming ...` -> treat as opening Ns
    kw_split = re.split(r"\b(?:hiding|renaming)\b", rest, maxsplit=1)[0].strip()
    out: list[tuple[str, list[str] | None]] = []
    for tok in kw_split.split():
        if re.fullmatch(DOTTED_IDENT, tok):
            out.append((tok, None))
    return out


def extract_header_and_binders(header_cs: str, header_cm: str) -> tuple[str, set[str]]:
    """Extract clean signature up to top-level `:=` / `where`, plus bound parameter names."""
    depth_paren = 0
    depth_brace = 0
    depth_brack = 0
    cut = len(header_cm)
    top_colon: int | None = None

    i = 0
    n = len(header_cm)
    while i < n:
        ch = header_cm[i]
        nxt = header_cm[i + 1] if i + 1 < n else ""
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
            if ch == ":" and nxt == "=":
                cut = i
                break
            if ch == ":" and nxt != "=" and top_colon is None:
                top_colon = i
            if ch == "w" and header_cm.startswith("where", i):
                prev_ok = i == 0 or not header_cm[i - 1].isalnum()
                end_pos = i + 5
                next_ok = end_pos >= n or not header_cm[end_pos].isalnum()
                if prev_ok and next_ok:
                    cut = i
                    break
        i += 1

    raw_sig_lines = [ln.rstrip() for ln in header_cs[:cut].splitlines() if ln.strip()]
    if len(raw_sig_lines) > 16:
        raw_sig_lines = raw_sig_lines[:16] + ["  ..."]
    signature = "\n".join(raw_sig_lines).strip()
    if len(signature) > 500:
        signature = signature[:497].rstrip() + "..."

    # Extract explicit/implicit parameter names from binder groups before top-level `:`
    binder_zone = header_cm[: top_colon if top_colon is not None else cut]
    bound_vars: set[str] = set()
    for grp_match in re.finditer(r"[\(\{]([^()\{\}\[\]]*?:[^()\{\}\[\]]*)[\)\}]", binder_zone):
        lhs = grp_match.group(1).split(":", 1)[0]
        for ident in re.findall(IDENT_PART, lhs):
            if ident != "_" and ident not in LEAN_KEYWORDS:
                bound_vars.add(ident)

    return signature, bound_vars


def extract_structure_fields(body_cm: str) -> list[str]:
    """Extract field names declared inside a `structure ... where` block."""
    m = re.search(r"\bwhere\b", body_cm)
    if not m:
        return []
    fields: list[str] = []
    after = body_cm[m.end() :]
    for ln in after.splitlines():
        s = ln.strip()
        if not s or s.startswith("deriving"):
            continue
        fm = re.match(rf"^({IDENT_PART})\s*:", s)
        if fm and fm.group(1) not in LEAN_KEYWORDS:
            fields.append(fm.group(1))
    return fields


def parse_module_file(filepath: str) -> dict[str, Any]:
    """Parse one Lean 4 source file into imports, exports, declarations, and structure fields."""
    rel_path = os.path.relpath(filepath, ROOT).replace(os.sep, "/")
    mod_name = rel_path[: -len(".lean")].replace("/", ".")
    with open(filepath, "r", encoding="utf-8") as fh:
        raw_src = fh.read()

    sha256 = hashlib.sha256(raw_src.encode("utf-8")).hexdigest()
    comment_stripped, code_masked = strip_lean_comments(raw_src)

    cs_lines = comment_stripped.split("\n")
    cm_lines = code_masked.split("\n")
    line_offsets: list[int] = []
    pos = 0
    for ln in cm_lines:
        line_offsets.append(pos)
        pos += len(ln) + 1

    loc = sum(1 for ln in cs_lines if ln.strip())
    file_has_sorry = bool(SORRY_RE.search(code_masked))
    file_uses_native = bool(NATIVE_DECIDE_RE.search(code_masked))
    imports = IMPORT_RE.findall(code_masked)

    # Scope stack: list of dict(kind="root"|"namespace"|"section", name=str, opens=list)
    scope_stack: list[dict[str, Any]] = [{"kind": "root", "name": "", "opens": []}]
    exports: list[dict[str, Any]] = []
    events: list[dict[str, Any]] = []

    pending_prefix_start_line: int | None = None
    pending_mods_parts: list[str] = []
    pending_opens_in: list[tuple[str, list[str] | None]] = []

    def current_ns() -> str:
        return ".".join(f["name"] for f in scope_stack if f["kind"] == "namespace" and f["name"])

    def active_opens(extra: list[tuple[str, list[str] | None]]) -> list[tuple[str, list[str] | None]]:
        res: list[tuple[str, list[str] | None]] = []
        for frame in scope_stack:
            res.extend(frame["opens"])
        res.extend(extra)
        return res

    def reset_pending() -> None:
        nonlocal pending_prefix_start_line
        pending_prefix_start_line = None
        pending_mods_parts.clear()
        pending_opens_in.clear()

    for idx, line in enumerate(cm_lines):
        stripped = line.strip()
        if not stripped:
            continue

        # Check standalone prefix lines (`@[simp]`, `private`, `open X in`, `set_option ... in`)
        if PREFIX_ONLY_LINE_RE.match(line) and not DECL_LINE_RE.match(line) and not OTHER_CMD_LINE_RE.match(line):
            if pending_prefix_start_line is None:
                pending_prefix_start_line = idx
            om = OPEN_LINE_RE.match(line)
            if om and OPEN_IN_SUFFIX_RE.search(line):
                pending_opens_in.extend(parse_open_clause(om.group(1)))
            elif not stripped.startswith("set_option"):
                pending_mods_parts.append(stripped)
            continue

        # `namespace Foo.Bar`
        m_ns = NS_RE.match(line)
        if m_ns:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            for part in m_ns.group(1).split("."):
                scope_stack.append({"kind": "namespace", "name": part, "opens": []})
            reset_pending()
            continue

        # `section [Foo]`
        m_sec = SEC_RE.match(line)
        if m_sec:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            scope_stack.append({"kind": "section", "name": m_sec.group(1) or "", "opens": []})
            reset_pending()
            continue

        # `end [Foo.Bar]`
        m_end = END_RE.match(line)
        if m_end:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            target = m_end.group(1)
            if not target:
                if len(scope_stack) > 1:
                    scope_stack.pop()
            else:
                for part in reversed(target.split(".")):
                    if len(scope_stack) > 1 and scope_stack[-1]["name"] == part:
                        scope_stack.pop()
                    else:
                        # Pop down to matching frame if present
                        for k in range(len(scope_stack) - 1, 0, -1):
                            if scope_stack[k]["name"] == part:
                                del scope_stack[k:]
                                break
            reset_pending()
            continue

        # `export Ns (a b c)`
        m_exp = EXPORT_RE.match(line)
        if m_exp:
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            src_ns = m_exp.group(1)
            names = [t for t in m_exp.group(2).split() if t]
            exports.append({"into_ns": current_ns(), "from_ns": src_ns, "names": names})
            reset_pending()
            continue

        # Top-level `open ...` (without trailing `in`)
        m_open = OPEN_LINE_RE.match(line)
        if m_open and not OPEN_IN_SUFFIX_RE.search(line) and (len(line) - len(line.lstrip()) <= 2):
            events.append({"type": "boundary", "offset": line_offsets[idx], "line": idx + 1})
            scope_stack[-1]["opens"].extend(parse_open_clause(m_open.group(1)))
            reset_pending()
            continue

        # Declaration (`theorem`, `lemma`, `def`, `structure`, `abbrev`)
        m_decl = DECL_LINE_RE.match(line)
        if m_decl:
            start_line_idx = pending_prefix_start_line if pending_prefix_start_line is not None else idx
            combined_mods = " ".join(pending_mods_parts + [m_decl.group("mods")])
            kind = m_decl.group("kind")
            raw_name = m_decl.group("name")
            ns = current_ns()
            if raw_name.startswith("_root_."):
                full_name = raw_name[len("_root_.") :]
                short_name = full_name.split(".")[-1]
            else:
                full_name = f"{ns}.{raw_name}" if ns else raw_name
                short_name = raw_name.split(".")[-1]

            is_private = bool(re.search(r"\bprivate\b", combined_mods))
            is_protected = bool(re.search(r"\bprotected\b", combined_mods))
            is_noncomputable = bool(re.search(r"\bnoncomputable\b", combined_mods))

            events.append({
                "type": "decl",
                "offset": line_offsets[start_line_idx],
                "decl_line_offset": line_offsets[idx],
                "name_end_offset": line_offsets[idx] + m_decl.end("name"),
                "line": idx + 1,
                "start_line": start_line_idx + 1,
                "kind": kind,
                "raw_name": raw_name,
                "short_name": short_name,
                "full_name": full_name,
                "namespace": ns,
                "private": is_private,
                "protected": is_protected,
                "noncomputable": is_noncomputable,
                "opens": active_opens(pending_opens_in),
            })
            reset_pending()
            continue

        # Other top-level commands (`instance`, `inductive`, `example`, `#check`, etc.)
        if OTHER_CMD_LINE_RE.match(line):
            start_line_idx = pending_prefix_start_line if pending_prefix_start_line is not None else idx
            events.append({"type": "boundary", "offset": line_offsets[start_line_idx], "line": start_line_idx + 1})
            reset_pending()
            continue

        # Normal proof/expression line resets unattached standalone prefixes
        if pending_prefix_start_line is not None:
            reset_pending()

    # Slice declaration spans between consecutive events
    raw_decls: list[dict[str, Any]] = []
    total_len = len(code_masked)
    for ev_idx, ev in enumerate(events):
        if ev["type"] != "decl":
            continue
        end_offset = events[ev_idx + 1]["offset"] if ev_idx + 1 < len(events) else total_len
        body_cs = comment_stripped[ev["decl_line_offset"] : end_offset]
        body_cm = code_masked[ev["decl_line_offset"] : end_offset]
        after_name_cm = code_masked[ev["name_end_offset"] : end_offset]

        # Compute exact last non-empty line number of declaration
        rel_lines = body_cs.splitlines()
        non_empty_indices = [i for i, ln in enumerate(rel_lines) if ln.strip()]
        end_line = ev["line"] + (non_empty_indices[-1] if non_empty_indices else 0)

        signature, bound_vars = extract_header_and_binders(body_cs, body_cm)
        decl_has_sorry = bool(SORRY_RE.search(body_cm))
        decl_uses_native = bool(NATIVE_DECIDE_RE.search(body_cm))
        struct_fields = extract_structure_fields(body_cm) if ev["kind"] == "structure" else []

        raw_decls.append({
            "idx_in_module": len(raw_decls),
            "module": mod_name,
            "file": rel_path,
            "line": ev["line"],
            "end_line": end_line,
            "kind": ev["kind"],
            "name": ev["raw_name"],
            "short_name": ev["short_name"],
            "full_name": ev["full_name"],
            "namespace": ev["namespace"],
            "private": ev["private"],
            "protected": ev["protected"],
            "noncomputable": ev["noncomputable"],
            "has_sorry": decl_has_sorry,
            "uses_native_decide": decl_uses_native,
            "signature": signature,
            "bound_vars": bound_vars,
            "opens": ev["opens"],
            "after_name_cm": after_name_cm,
            "struct_fields": struct_fields,
        })

    return {
        "module": mod_name,
        "file": rel_path,
        "sha256": sha256,
        "loc": loc,
        "has_sorry": file_has_sorry,
        "uses_native_decide": file_uses_native,
        "imports": imports,
        "exports": exports,
        "raw_decls": raw_decls,
    }


def load_latest_verifications() -> dict[str, dict[str, Any]]:
    """Read `telemetry/verifications.jsonl`; latest record per module wins."""
    latest: dict[str, dict[str, Any]] = {}
    if not os.path.exists(VERIF_LOG):
        return latest
    with open(VERIF_LOG, "r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            mod = rec.get("module")
            if mod:
                latest[mod] = rec
    return latest


def load_registry_and_agents() -> tuple[str, int, dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    """Load `orchestrator/swarm/registry.json` (with fallback to `make_tasks.ROSTER`) and `agents.json`."""
    reg_source = "none"
    workers: list[dict[str, Any]] = []
    if os.path.exists(REGISTRY_JSON):
        with open(REGISTRY_JSON, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        workers = data.get("workers", [])
        reg_source = "orchestrator/swarm/registry.json"
    else:
        make_tasks_dir = os.path.join(ROOT, "orchestrator", "swarm")
        if os.path.exists(os.path.join(make_tasks_dir, "make_tasks.py")):
            sys.path.insert(0, make_tasks_dir)
            try:
                import make_tasks  # type: ignore
                workers = [
                    {
                        "worker": w,
                        "division": div,
                        "card": card,
                        "file": fp,
                        "summary": desc,
                        "thread": th,
                    }
                    for w, div, card, fp, desc, th in getattr(make_tasks, "ROSTER", [])
                ]
                reg_source = "orchestrator/swarm/make_tasks.py"
            except Exception:
                pass

    by_file_registry: dict[str, dict[str, Any]] = {}
    for entry in workers:
        fp = entry.get("file", "")
        if fp:
            by_file_registry[fp] = entry

    by_file_agents: dict[str, dict[str, Any]] = {}
    if os.path.exists(AGENTS_JSON):
        try:
            with open(AGENTS_JSON, "r", encoding="utf-8") as fh:
                adata = json.load(fh)
            for agent in adata.get("agents", []):
                for fp in agent.get("files", []):
                    by_file_agents[fp] = agent
        except Exception:
            pass

    return reg_source, len(workers), by_file_registry, by_file_agents


def infer_division(rel_path: str, reg_entry: dict[str, Any] | None) -> tuple[str, int]:
    """Infer canonical (division_name, division_num 1..10) for a Lean module."""
    parts = rel_path.split("/")
    folder_key = parts[1].replace(".lean", "") if len(parts) >= 2 else "Core"
    default_name, default_num = DIVISION_BY_FOLDER.get(folder_key, (folder_key, 10))
    if reg_entry and isinstance(reg_entry.get("division"), int):
        div_num = int(reg_entry["division"])
        div_name = default_name if folder_key in DIVISION_BY_FOLDER and folder_key not in ("Audit", "CertifiedAll") else DIVISION_NAME_BY_NUM.get(div_num, default_name)
        return div_name, div_num
    return default_name, default_num


def olean_exists_for_module(mod: str) -> bool:
    olean_path = os.path.join(ROOT, ".lake", "build", "lib", *mod.split(".")) + ".olean"
    return os.path.exists(olean_path)


def check_dag_acyclic(node_ids: list[str], edges: list[dict[str, Any]]) -> bool:
    """Kahn topological check returning True iff the directed graph has zero cycles."""
    indeg: dict[str, int] = {nid: 0 for nid in node_ids}
    adj: dict[str, list[str]] = defaultdict(list)
    node_set = set(node_ids)
    for e in edges:
        u, v = e["source"], e["target"]
        if u in node_set and v in node_set:
            if u == v:
                return False
            adj[u].append(v)
            indeg[v] += 1
    q = deque(nid for nid, d in indeg.items() if d == 0)
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return visited == len(node_ids)


def assign_unique_decl_ids(parsed_modules: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Assign globally unique canonical declaration IDs across all modules."""
    public_counts: dict[str, int] = defaultdict(int)
    for pm in parsed_modules:
        for d in pm["raw_decls"]:
            if not d["private"]:
                public_counts[d["full_name"]] += 1

    seen_ids: set[str] = set()
    all_decls: list[dict[str, Any]] = []
    for pm in parsed_modules:
        mod = pm["module"]
        for d in pm["raw_decls"]:
            fn = d["full_name"]
            if d["private"]:
                if fn.startswith(mod + "."):
                    cand = fn
                else:
                    cand = f"{mod}._private.{fn}"
            elif public_counts[fn] > 1:
                cand = f"{mod}::{fn}"
            else:
                cand = fn

            if cand in seen_ids:
                cand = f"{cand}@L{d['line']}"
            seen_ids.add(cand)
            d["id"] = cand
            all_decls.append(d)
    return all_decls


def build_graphs(parsed_modules: list[dict[str, Any]],
                 verif_map: dict[str, dict[str, Any]],
                 reg_by_file: dict[str, dict[str, Any]],
                 agent_by_file: dict[str, dict[str, Any]],
                 reg_source: str,
                 reg_total_workers: int) -> dict[str, Any]:
    """Join parsed modules with verification + registry telemetry and build exact DAGs."""
    mod_by_name: dict[str, dict[str, Any]] = {pm["module"]: pm for pm in parsed_modules}
    all_mod_names = sorted(mod_by_name.keys())

    # 1. Exact module-level dependency edges (`source` imported by `target`)
    module_edges: list[dict[str, Any]] = []
    direct_proj_imports: dict[str, list[str]] = {}
    imported_by_map: dict[str, list[str]] = defaultdict(list)

    for mod in all_mod_names:
        pm = mod_by_name[mod]
        proj_imps: list[str] = []
        seen_imp: set[str] = set()
        for imp in pm["imports"]:
            if imp.startswith("MagicSquared") and imp != mod and imp not in seen_imp:
                seen_imp.add(imp)
                proj_imps.append(imp)
                if imp in mod_by_name:
                    module_edges.append({
                        "source": imp,
                        "target": mod,
                        "kind": "import",
                    })
                    imported_by_map[imp].append(mod)
        direct_proj_imports[mod] = sorted(proj_imps)

    # Transitive project import closure per module
    transitive_imports: dict[str, set[str]] = {}
    for mod in all_mod_names:
        visited: set[str] = set()
        dq = deque(imp for imp in direct_proj_imports[mod] if imp in mod_by_name)
        while dq:
            cur = dq.popleft()
            if cur in visited:
                continue
            visited.add(cur)
            for nxt in direct_proj_imports.get(cur, []):
                if nxt in mod_by_name and nxt not in visited:
                    dq.append(nxt)
        transitive_imports[mod] = visited

    # Assign unique IDs to all declarations
    all_raw_decls = assign_unique_decl_ids(parsed_modules)

    # Compute module statuses & enrich metadata
    modules_out: list[dict[str, Any]] = []
    mod_decl_status: dict[str, str] = {}
    mod_meta_by_name: dict[str, dict[str, Any]] = {}

    for mod in all_mod_names:
        pm = mod_by_name[mod]
        rel = pm["file"]
        vrec = verif_map.get(mod)
        reg = reg_by_file.get(rel)
        ag = agent_by_file.get(rel)
        div_name, div_num = infer_division(rel, reg)

        raw_gate = vrec.get("status") if vrec else None
        sha_matches = bool(vrec and (not vrec.get("sha256") or vrec.get("sha256") == pm["sha256"]))
        olean_ok = olean_exists_for_module(mod)

        # Strict verification status join rule:
        # - VERIFIED module (matching gated sha256, no sorry) -> status="PROVED"
        # - CERTIFIED module (matching gated sha256, no sorry) -> status="CERTIFIED"
        # - Ungated file WITH sorry/admit -> status="OPEN"
        # - Ungated file WITHOUT sorry/admit -> status="IN_PROGRESS"
        if raw_gate == "VERIFIED" and sha_matches and not pm["has_sorry"]:
            gate_status = "VERIFIED"
            decl_status = "PROVED"
        elif raw_gate == "CERTIFIED" and sha_matches and not pm["has_sorry"]:
            gate_status = "CERTIFIED"
            decl_status = "CERTIFIED"
        else:
            gate_status = "REJECTED" if raw_gate == "REJECTED" else ("STALE_EDIT" if raw_gate in ("VERIFIED", "CERTIFIED") and not sha_matches else "UNGATED")
            decl_status = "OPEN" if pm["has_sorry"] else "IN_PROGRESS"

        mod_decl_status[mod] = decl_status
        importable = gate_status in ("VERIFIED", "CERTIFIED") and olean_ok

        worker = (reg.get("worker") if reg else None) or (vrec.get("owner") if vrec and vrec.get("owner") not in ("", "verify_all") else None) or (ag.get("team") if ag else None)
        owner = (vrec.get("owner") if vrec and vrec.get("owner") else None) or worker or "unassigned"
        card = reg.get("card") if reg else None
        lead = f"lead-{div_num}"
        thread = (reg.get("thread") if reg else None) or (ag.get("thread") if ag else None)
        role_summary = (reg.get("summary") if reg else None) or (ag.get("role") if ag else None) or ""

        ext_imps = sorted(imp for imp in set(pm["imports"]) if not imp.startswith("MagicSquared"))
        decls_in_mod = pm["raw_decls"]
        pub_count = sum(1 for d in decls_in_mod if not d["private"])
        proved_or_cert_count = len(decls_in_mod) if decl_status in ("PROVED", "CERTIFIED") else 0

        m_entry: dict[str, Any] = {
            "module": mod,
            "file": rel,
            "division": div_name,
            "division_num": div_num,
            "status": decl_status,
            "gate_status": gate_status,
            "importable": importable,
            "olean_exists": olean_ok,
            "has_sorry": pm["has_sorry"],
            "uses_native_decide": pm["uses_native_decide"],
            "loc": pm["loc"],
            "decl_count": len(decls_in_mod),
            "public_decl_count": pub_count,
            "verified_decl_count": proved_or_cert_count,
            "owner": owner,
            "worker": worker,
            "card": card,
            "lead": lead,
            "thread": thread,
            "summary": role_summary,
            "verified_at": vrec.get("time") if vrec else None,
            "build_seconds": vrec.get("build_seconds") if vrec else None,
            "axioms": vrec.get("axioms", []) if vrec and gate_status in ("VERIFIED", "CERTIFIED") else [],
            "sha256": pm["sha256"],
            "imports": pm["imports"],
            "project_imports": direct_proj_imports[mod],
            "external_imports": ext_imps,
            "imported_by": sorted(imported_by_map[mod]),
        }
        if gate_status == "REJECTED" and vrec and vrec.get("reason"):
            m_entry["rejection_reason"] = vrec["reason"][:500]

        modules_out.append(m_entry)
        mod_meta_by_name[mod] = m_entry

    # 2. Index public declarations & exports per module for exact Lean 4 scope resolution
    public_decls_by_mod: dict[str, list[dict[str, Any]]] = {
        mod: [d for d in mod_by_name[mod]["raw_decls"] if not d["private"]]
        for mod in all_mod_names
    }
    type_names: set[str] = {
        d["full_name"] for d in all_raw_decls if d["kind"] in ("structure", "abbrev", "def")
    }

    # Precompute visible public symbol tables per module (from transitive project imports)
    visible_imported_by_mod: dict[str, dict[str, Any]] = {}
    for mod in all_mod_names:
        by_full: dict[str, dict[str, Any]] = {}
        methods_by_short: dict[str, list[dict[str, Any]]] = defaultdict(list)
        fields_by_name: dict[str, list[dict[str, Any]]] = defaultdict(list)
        export_aliases: dict[str, str] = {}

        for imp_mod in sorted(transitive_imports[mod]):
            for d in public_decls_by_mod[imp_mod]:
                by_full[d["full_name"]] = d
                # Track type-namespace methods for generalized field / dot-notation (`S.rot90`, `R.toSquare`)
                if "." in d["full_name"]:
                    parent_ns, meth = d["full_name"].rsplit(".", 1)
                    if parent_ns in type_names:
                        methods_by_short[meth].append(d)
                for fld in d["struct_fields"]:
                    fields_by_name[fld].append(d)

        # Resolve `export Ns (a b c)` across imported modules + current module
        for src_mod in list(sorted(transitive_imports[mod])) + [mod]:
            for exp in mod_by_name[src_mod]["exports"]:
                into_ns = exp["into_ns"]
                from_ns = exp["from_ns"]
                for nm in exp["names"]:
                    alias_full = f"{into_ns}.{nm}" if into_ns else nm
                    target_full = f"{from_ns}.{nm}"
                    export_aliases[alias_full] = target_full

        visible_imported_by_mod[mod] = {
            "by_full": by_full,
            "methods_by_short": methods_by_short,
            "fields_by_name": fields_by_name,
            "export_aliases": export_aliases,
        }

    # 3. Resolve exact declaration-level dependencies for every declaration in every module
    declaration_edges: list[dict[str, Any]] = []
    used_by_map: dict[str, list[str]] = defaultdict(list)

    for mod in all_mod_names:
        pm = mod_by_name[mod]
        imp_ctx = visible_imported_by_mod[mod]
        export_aliases = imp_ctx["export_aliases"]

        # Incrementally grow local symbol tables as we walk declarations in source order
        local_by_full: dict[str, dict[str, Any]] = {}
        local_methods_by_short: dict[str, list[dict[str, Any]]] = defaultdict(list)
        local_fields_by_name: dict[str, list[dict[str, Any]]] = defaultdict(list)

        for d in pm["raw_decls"]:
            ns = d["namespace"]
            ns_parts = ns.split(".") if ns else []
            # Namespace prefixes from innermost to outermost (ending with "" = root)
            ns_prefixes = [".".join(ns_parts[:k]) for k in range(len(ns_parts), -1, -1)]
            bound_vars = d["bound_vars"]
            opens = d["opens"]

            def lookup_full(cand_full: str) -> dict[str, Any] | None:
                if cand_full in local_by_full:
                    return local_by_full[cand_full]
                if cand_full in imp_ctx["by_full"]:
                    return imp_ctx["by_full"][cand_full]
                if cand_full in export_aliases:
                    aliased = export_aliases[cand_full]
                    if aliased in local_by_full:
                        return local_by_full[aliased]
                    if aliased in imp_ctx["by_full"]:
                        return imp_ctx["by_full"][aliased]
                return None

            def resolve_qualified_or_bare(chain: str, is_bare: bool) -> dict[str, Any] | None:
                if chain.startswith("_root_."):
                    return lookup_full(chain[len("_root_.") :])
                # 1. Current namespace chain (innermost -> root)
                for pfx in ns_prefixes:
                    cand = f"{pfx}.{chain}" if pfx else chain
                    hit = lookup_full(cand)
                    if hit is not None:
                        if is_bare and hit["protected"] and pfx != hit["namespace"]:
                            continue
                        return hit
                # 2. Active `open`ed namespaces (most recent first)
                for open_ns, sel_names in reversed(opens):
                    if sel_names is not None:
                        first_seg = chain.split(".", 1)[0]
                        if first_seg not in sel_names:
                            continue
                    # `open_ns` can be absolute or relative to an enclosing namespace prefix
                    for pfx in ns_prefixes:
                        full_open_ns = f"{pfx}.{open_ns}" if pfx else open_ns
                        cand = f"{full_open_ns}.{chain}"
                        hit = lookup_full(cand)
                        if hit is not None and not (is_bare and hit["protected"] and sel_names is None):
                            return hit
                return None

            def resolve_dot_projection(proj_name: str, body_text: str) -> dict[str, Any] | None:
                cands = list(local_methods_by_short.get(proj_name, [])) + list(
                    imp_ctx["methods_by_short"].get(proj_name, [])
                )
                if len(cands) == 1:
                    return cands[0]
                if len(cands) > 1:
                    for c in cands:
                        t_ns = c["full_name"].rsplit(".", 1)[0]
                        t_short = t_ns.split(".")[-1]
                        if t_short in body_text:
                            return c
                    return cands[0]
                # Structure field projection (`S.a11` -> `Square3x3`, `R.r11` -> `RootSquare3x3`)
                fcands = list(local_fields_by_name.get(proj_name, [])) + list(
                    imp_ctx["fields_by_name"].get(proj_name, [])
                )
                if len(fcands) == 1:
                    return fcands[0]
                return None

            deps_ids: set[str] = set()
            body_text = d["after_name_cm"]

            for m_tok in TOKEN_CHAIN_RE.finditer(body_text):
                has_leading_dot = bool(m_tok.group("dot"))
                chain_str = m_tok.group("chain")
                parts = chain_str.split(".")

                if has_leading_dot:
                    # Expression dot-notation like `(lucasSquare C u v).toList`
                    for seg in parts:
                        hit_proj = resolve_dot_projection(seg, body_text)
                        if hit_proj is not None and hit_proj["id"] != d["id"]:
                            deps_ids.add(hit_proj["id"])
                    continue

                if len(parts) == 1:
                    ident = parts[0]
                    if ident in LEAN_KEYWORDS or ident in bound_vars:
                        continue
                    hit = resolve_qualified_or_bare(ident, is_bare=True)
                    if hit is not None and hit["id"] != d["id"]:
                        deps_ids.add(hit["id"])
                    continue

                # Dotted chain `p_0.p_1...p_{k-1}` without leading dot
                matched_prefix_len = 0
                if parts[0] not in bound_vars and parts[0] not in LEAN_KEYWORDS:
                    for k_len in range(len(parts), 0, -1):
                        sub_chain = ".".join(parts[:k_len])
                        hit = resolve_qualified_or_bare(sub_chain, is_bare=(k_len == 1))
                        if hit is not None and hit["id"] != d["id"]:
                            deps_ids.add(hit["id"])
                            matched_prefix_len = k_len
                            break

                # Any remaining `.p_j` segments (or `p_1..` when `p_0` is a local variable like `S.rot90`)
                start_proj_idx = matched_prefix_len if matched_prefix_len > 0 else 1
                for seg in parts[start_proj_idx:]:
                    hit_proj = resolve_dot_projection(seg, body_text)
                    if hit_proj is not None and hit_proj["id"] != d["id"]:
                        deps_ids.add(hit_proj["id"])

            sorted_deps = sorted(deps_ids)
            d["deps"] = sorted_deps
            for dep_id in sorted_deps:
                used_by_map[dep_id].append(d["id"])
                declaration_edges.append({
                    "source": dep_id,
                    "target": d["id"],
                })

            # Register `d` into `local_by_full` AFTER resolving `d`, guaranteeing strict forward DAG order
            local_by_full[d["full_name"]] = d
            if "." in d["full_name"]:
                parent_ns, meth = d["full_name"].rsplit(".", 1)
                if parent_ns in type_names:
                    local_methods_by_short[meth].append(d)
            for fld in d["struct_fields"]:
                local_fields_by_name[fld].append(d)

    # Map decl ID -> module for edge cross-module annotation
    decl_mod_by_id = {d["id"]: d["module"] for d in all_raw_decls}
    for edge in declaration_edges:
        edge["cross_module"] = decl_mod_by_id[edge["source"]] != decl_mod_by_id[edge["target"]]

    # Assemble clean declaration objects
    declarations_out: list[dict[str, Any]] = []
    status_counts: dict[str, int] = {"PROVED": 0, "CERTIFIED": 0, "IN_PROGRESS": 0, "OPEN": 0}
    kind_counts: dict[str, int] = {"theorem": 0, "lemma": 0, "def": 0, "structure": 0, "abbrev": 0}
    by_division: dict[str, dict[str, Any]] = {}

    for d in all_raw_decls:
        mod = d["module"]
        m_meta = mod_meta_by_name[mod]
        # Per-declaration status rule:
        # - VERIFIED module -> PROVED
        # - CERTIFIED module -> CERTIFIED
        # - Ungated file without sorry -> IN_PROGRESS
        # - File with sorry -> OPEN
        st = mod_decl_status[mod]
        status_counts[st] = status_counts.get(st, 0) + 1
        kind_counts[d["kind"]] = kind_counts.get(d["kind"], 0) + 1

        div_key = f"D{m_meta['division_num']}:{m_meta['division']}"
        if div_key not in by_division:
            by_division[div_key] = {
                "division_num": m_meta["division_num"],
                "division": m_meta["division"],
                "modules": 0,
                "verified_modules": 0,
                "certified_modules": 0,
                "declarations": 0,
                "PROVED": 0,
                "CERTIFIED": 0,
                "IN_PROGRESS": 0,
                "OPEN": 0,
            }
        by_division[div_key]["declarations"] += 1
        by_division[div_key][st] += 1

        declarations_out.append({
            "id": d["id"],
            "name": d["name"],
            "full_name": d["full_name"],
            "namespace": d["namespace"],
            "kind": d["kind"],
            "private": d["private"],
            "module": mod,
            "file": d["file"],
            "line": d["line"],
            "end_line": d["end_line"],
            "division": m_meta["division"],
            "division_num": m_meta["division_num"],
            "status": st,
            "gate_status": m_meta["gate_status"],
            "has_sorry": d["has_sorry"],
            "uses_native_decide": d["uses_native_decide"],
            "owner": m_meta["owner"],
            "worker": m_meta["worker"],
            "card": m_meta["card"],
            "signature": d["signature"],
            "deps": d["deps"],
            "deps_count": len(d["deps"]),
            "used_by_count": len(used_by_map.get(d["id"], [])),
        })

    for m_meta in modules_out:
        div_key = f"D{m_meta['division_num']}:{m_meta['division']}"
        if div_key not in by_division:
            by_division[div_key] = {
                "division_num": m_meta["division_num"],
                "division": m_meta["division"],
                "modules": 0,
                "verified_modules": 0,
                "certified_modules": 0,
                "declarations": 0,
                "PROVED": 0,
                "CERTIFIED": 0,
                "IN_PROGRESS": 0,
                "OPEN": 0,
            }
        by_division[div_key]["modules"] += 1
        if m_meta["gate_status"] == "VERIFIED":
            by_division[div_key]["verified_modules"] += 1
        elif m_meta["gate_status"] == "CERTIFIED":
            by_division[div_key]["certified_modules"] += 1

    mod_acyclic = check_dag_acyclic(all_mod_names, module_edges)
    decl_acyclic = check_dag_acyclic([d["id"] for d in declarations_out], declaration_edges)

    summary = {
        "total_modules": len(modules_out),
        "verified_modules": sum(1 for m in modules_out if m["gate_status"] == "VERIFIED"),
        "certified_modules": sum(1 for m in modules_out if m["gate_status"] == "CERTIFIED"),
        "rejected_modules": sum(1 for m in modules_out if m["gate_status"] == "REJECTED"),
        "ungated_modules": sum(1 for m in modules_out if m["gate_status"] not in ("VERIFIED", "CERTIFIED")),
        "in_progress_modules": sum(1 for m in modules_out if m["status"] == "IN_PROGRESS"),
        "open_modules": sum(1 for m in modules_out if m["status"] == "OPEN"),
        "importable_modules": sum(1 for m in modules_out if m["importable"]),
        "total_loc": sum(m["loc"] for m in modules_out),
        "total_declarations": len(declarations_out),
        "public_declarations": sum(1 for d in declarations_out if not d["private"]),
        "private_declarations": sum(1 for d in declarations_out if d["private"]),
        "by_status": status_counts,
        "by_kind": kind_counts,
        "by_division": dict(sorted(by_division.items(), key=lambda kv: kv[1]["division_num"])),
        "module_edges_count": len(module_edges),
        "declaration_edges_count": len(declaration_edges),
        "cross_module_declaration_edges_count": sum(1 for e in declaration_edges if e["cross_module"]),
        "intra_module_declaration_edges_count": sum(1 for e in declaration_edges if not e["cross_module"]),
        "module_dag_acyclic": mod_acyclic,
        "declaration_dag_acyclic": decl_acyclic,
    }

    return {
        "generated_at": datetime.now().isoformat(timespec="seconds"),
        "schema_version": "1.0",
        "edge_direction": "source_is_dependency_of_target",
        "registry": {
            "source": reg_source,
            "total_workers": reg_total_workers,
        },
        "summary": summary,
        "modules": modules_out,
        "module_edges": module_edges,
        "declarations": declarations_out,
        "declaration_edges": declaration_edges,
    }


def scan_all_lean_files() -> list[str]:
    pattern = os.path.join(LEAN_DIR, "**", "*.lean")
    files = [
        fp for fp in glob.glob(pattern, recursive=True)
        if not os.path.basename(fp).startswith(".")
    ]
    return sorted(files)


def atomic_write_json(path: str, payload: dict[str, Any], indent: int | None = None) -> int:
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    tmp_path = f"{path}.tmp.{os.getpid()}"
    if indent is None:
        text = json.dumps(payload, separators=(",", ":"), ensure_ascii=False) + "\n"
    else:
        text = json.dumps(payload, indent=indent, ensure_ascii=False) + "\n"
    with open(tmp_path, "w", encoding="utf-8") as fh:
        fh.write(text)
    os.replace(tmp_path, path)
    return len(text.encode("utf-8"))


def main() -> int:
    ap = argparse.ArgumentParser(description="Extract verified Lean 4 module & declaration dependency DAG")
    ap.add_argument("--out", default=DEFAULT_OUT, help="Output JSON path (default: telemetry/graph.json)")
    ap.add_argument("--pretty", action="store_true", help="Format JSON with 2-space indentation")
    args = ap.parse_args()

    lean_files = scan_all_lean_files()
    parsed_modules = [parse_module_file(fp) for fp in lean_files]
    verif_map = load_latest_verifications()
    reg_source, reg_total, reg_by_file, agent_by_file = load_registry_and_agents()

    graph = build_graphs(
        parsed_modules=parsed_modules,
        verif_map=verif_map,
        reg_by_file=reg_by_file,
        agent_by_file=agent_by_file,
        reg_source=reg_source,
        reg_total_workers=reg_total,
    )

    nbytes = atomic_write_json(args.out, graph, indent=2 if args.pretty else None)
    s = graph["summary"]
    print(
        f"Wrote {os.path.relpath(args.out, ROOT)} ({nbytes:,} bytes): "
        f"{s['total_modules']} modules ({s['verified_modules']} VERIFIED, "
        f"{s['certified_modules']} CERTIFIED, {s['in_progress_modules']} IN_PROGRESS, "
        f"{s['open_modules']} OPEN), "
        f"{s['total_declarations']} decls ({s['by_status']['PROVED']} PROVED, "
        f"{s['by_status']['CERTIFIED']} CERTIFIED, "
        f"{s['by_status']['IN_PROGRESS']} IN_PROGRESS, "
        f"{s['by_status']['OPEN']} OPEN), "
        f"{s['module_edges_count']} module edges, "
        f"{s['declaration_edges_count']} decl edges "
        f"(acyclic: mod={s['module_dag_acyclic']}, decl={s['declaration_dag_acyclic']})"
    )
    return 0 if (s["module_dag_acyclic"] and s["declaration_dag_acyclic"]) else 1


if __name__ == "__main__":
    sys.exit(main())

# Mathlib v4.16.0 Number Theory API Reference (Kernel-Verified)

All imports, identifiers, implicit/explicit binders, and typeclass arguments in this reference have been kernel-verified against **Lean v4.16.0 + Mathlib v4.16.0** in `.lake/packages/mathlib`.

---

## 0. Granular Import Map & Memory Footprints (`-M1800` Guard)

**NEVER** write `import Mathlib` or `import Mathlib.Tactic` (rejected / OOMs). Import only what you need:

| Topic | Granular `import` | Peak RSS Note |
|---|---|---|
| Core tactics | `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Zify`, `Mathlib.Tactic.IntervalCases`, `Mathlib.Tactic.FinCases` | Light (< 900 MB) |
| `ZMod n` & CRT | `Mathlib.Data.ZMod.Basic`, `Mathlib.Data.ZMod.Coprime` | Light (~1050 MB) |
| `Nat.sqrt` & non-squares | `Mathlib.Data.Nat.Sqrt` | Very light (< 700 MB) |
| `ℚ` numerators / denominators | `Mathlib.Data.Rat.Defs`, `Mathlib.Algebra.Order.Ring.Rat` | Light (< 1000 MB) |
| Gaussian integers `ℤ[i]` & `ℤ[√d]` | `Mathlib.NumberTheory.Zsqrtd.Basic`, `Mathlib.NumberTheory.Zsqrtd.GaussianInt` | Moderate (~1350 MB) |
| Inert primes in `ℤ[i]` (`p % 4 = 3`) | `Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity` | Moderate (~1550 MB) |
| Fermat two-squares theorem | `Mathlib.NumberTheory.SumTwoSquares` | Moderate (~1600 MB) |
| Pythagorean triple classification | `Mathlib.NumberTheory.PythagoreanTriples` | Moderate (~1250 MB) |
| FLT for $n = 4$ (`not_fermat_42`) | `Mathlib.NumberTheory.FLT.Four` (also re-exports `FLT.Basic` & `PythagoreanTriples`) | Moderate (~1350 MB) |
| `p`-adic valuations (`ℕ`, `ℤ`, `ℚ`) | `Mathlib.NumberTheory.Padics.PadicVal.Defs`, `Mathlib.NumberTheory.Padics.PadicVal.Basic` | Moderate (~1300 MB) |
| Prime factorizations & `IsPrimePow` | `Mathlib.Data.Nat.Factorization.Defs`, `Mathlib.Data.Nat.Factorization.Basic`, `Mathlib.Data.Nat.Factorization.PrimePow`, `Mathlib.Data.Nat.Factorization.Induction` | Moderate (~1300 MB) |
| Squarefree naturals | `Mathlib.Data.Nat.Squarefree` | Moderate (~1350 MB) |
| UFDs, PIDs & coprime powers | `Mathlib.RingTheory.UniqueFactorizationDomain.Basic`, `Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors`, `Mathlib.RingTheory.PrincipalIdealDomain`, `Mathlib.RingTheory.Int.Basic`, `Mathlib.RingTheory.Coprime.Lemmas` | Light–Moderate (~1200 MB) |
| Legendre symbol & `-1` mod `p` | `Mathlib.NumberTheory.LegendreSymbol.Basic`, `Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas` | Moderate (~1450 MB) |
| Full Quadratic Reciprocity & `±2` mod `p` | `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` | **HEAVY (~2080 MB!)** — exceeds default `check_lean.py` `-M1800` cap! Pass `--mem-mb 2800` to `check_lean.py` (`build_module.py` already allows 3000 MB), OR import project modules `MagicSquared.Modular.PrimeThreeModEight` / `PrimeFiveModEight` for `p % 8 ∈ {3, 5}`. |

---

## 1. Gaussian Integers & `ℤ[√d]`
**Imports**:
- `import Mathlib.NumberTheory.Zsqrtd.Basic`
- `import Mathlib.NumberTheory.Zsqrtd.GaussianInt`
- `import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity` (only if you need `prime_iff_mod_four_eq_three_of_nat_prime`)

### Types, Coordinates, Star & Instances
```lean
structure Zsqrtd (d : ℤ) where
  re : ℤ
  im : ℤ
-- Notation (when `Zsqrtd` is imported): `ℤ√d` for `Zsqrtd d`

abbrev GaussianInt : Type := Zsqrtd (-1)
-- Note: `ℤ[i]` is `local notation` inside Mathlib's file, NOT exported!
-- Use `GaussianInt` or `local notation "ℤ[i]" => GaussianInt`.

-- Automatic instances on `GaussianInt`:
-- CommRing GaussianInt, IsDomain GaussianInt, StarRing GaussianInt, CharZero GaussianInt,
-- EuclideanDomain GaussianInt, IsPrincipalIdealRing GaussianInt,
-- IsBezout GaussianInt, UniqueFactorizationMonoid GaussianInt
```

**Coordinate & Divisibility Lemmas (`Zsqrtd.*`)**:
```lean
Zsqrtd.ext     : ∀ {d : ℤ} {x y : ℤ√d}, x.re = y.re → x.im = y.im → x = y
Zsqrtd.ext_iff : ∀ {d : ℤ} {x y : ℤ√d}, x = y ↔ x.re = y.re ∧ x.im = y.im
-- Constructor equality: `⟨a, b⟩ = ⟨c, d⟩` simplifies via `Zsqrtd.mk.injEq`

-- @[simp] coordinate rules (watch `d = -1` in `mul_re`!):
Zsqrtd.zero_re    : (0 : ℤ√d).re = 0
Zsqrtd.zero_im    : (0 : ℤ√d).im = 0
Zsqrtd.one_re     : (1 : ℤ√d).re = 1
Zsqrtd.one_im     : (1 : ℤ√d).im = 0
Zsqrtd.add_re     : (z + w).re = z.re + w.re
Zsqrtd.add_im     : (z + w).im = z.im + w.im
Zsqrtd.sub_re     : (z - w).re = z.re - w.re
Zsqrtd.sub_im     : (z - w).im = z.im - w.im
Zsqrtd.neg_re     : (-z).re = -z.re
Zsqrtd.neg_im     : (-z).im = -z.im
Zsqrtd.mul_re     : (z * w).re = z.re * w.re + d * z.im * w.im   -- for GaussianInt: z.re * w.re + (-1) * z.im * w.im
Zsqrtd.mul_im     : (z * w).im = z.re * w.im + z.im * w.re
Zsqrtd.star_mk    : star (⟨x, y⟩ : ℤ√d) = ⟨x, -y⟩
Zsqrtd.star_re    : (star z).re = z.re
Zsqrtd.star_im    : (star z).im = -z.im
Zsqrtd.natCast_re : (n : ℤ√d).re = n
Zsqrtd.natCast_im : (n : ℤ√d).im = 0
Zsqrtd.intCast_re : (n : ℤ√d).re = n
Zsqrtd.intCast_im : (n : ℤ√d).im = 0
Zsqrtd.smul_val   : (n : ℤ√d) * ⟨x, y⟩ = ⟨n * x, n * y⟩

Zsqrtd.intCast_dvd         : ∀ {d : ℤ} (z : ℤ) (a : ℤ√d), (z : ℤ√d) ∣ a ↔ z ∣ a.re ∧ z ∣ a.im
Zsqrtd.intCast_dvd_intCast : ∀ {d : ℤ} (a b : ℤ), (a : ℤ√d) ∣ (b : ℤ√d) ↔ a ∣ b
Zsqrtd.isCoprime_of_dvd_isCoprime :
    ∀ {d : ℤ} {a b : ℤ√d}, IsCoprime a.re a.im → b ∣ a → IsCoprime b.re b.im
Zsqrtd.exists_coprime_of_gcd_pos :
    ∀ {d : ℤ} {a : ℤ√d}, 0 < Int.gcd a.re a.im →
      ∃ b : ℤ√d, a = ((Int.gcd a.re a.im : ℤ) : ℤ√d) * b ∧ IsCoprime b.re b.im
```

### Norm & Units (`Zsqrtd.norm_*` & `GaussianInt.*`)
> **Gotcha**: `Zsqrtd.norm n` is defined as `n.re * n.re - d * n.im * n.im` (with `mul`, not `^ 2`). For `GaussianInt` (`d = -1`), `z.norm = z.re * z.re - (-1) * z.im * z.im`, which equals `z.re ^ 2 + z.im ^ 2` by `rw [Zsqrtd.norm_def]; ring`. For powers, `Zsqrtd.norm_pow` does NOT exist by name — use `map_pow Zsqrtd.normMonoidHom z m`!

```lean
Zsqrtd.norm                  : {d : ℤ} → ℤ√d → ℤ
Zsqrtd.norm_def              : ∀ {d : ℤ} (n : ℤ√d), n.norm = n.re * n.re - d * n.im * n.im
Zsqrtd.norm_zero             : ∀ {d : ℤ}, Zsqrtd.norm (0 : ℤ√d) = 0
Zsqrtd.norm_one              : ∀ {d : ℤ}, Zsqrtd.norm (1 : ℤ√d) = 1
Zsqrtd.norm_intCast          : ∀ {d : ℤ} (n : ℤ), (n : ℤ√d).norm = n * n
Zsqrtd.norm_natCast          : ∀ {d : ℤ} (n : ℕ), (n : ℤ√d).norm = (n : ℤ) * (n : ℤ)
Zsqrtd.norm_mul              : ∀ {d : ℤ} (n m : ℤ√d), (n * m).norm = n.norm * m.norm
Zsqrtd.norm_neg              : ∀ {d : ℤ} (x : ℤ√d), (-x).norm = x.norm
Zsqrtd.norm_conj             : ∀ {d : ℤ} (x : ℤ√d), (star x).norm = x.norm
Zsqrtd.normMonoidHom         : {d : ℤ} → ℤ√d →* ℤ   -- `map_pow Zsqrtd.normMonoidHom z k : (z ^ k).norm = z.norm ^ k`
Zsqrtd.norm_eq_mul_conj      : ∀ {d : ℤ} (n : ℤ√d), (n.norm : ℤ√d) = n * star n
Zsqrtd.norm_nonneg           : ∀ {d : ℤ}, d ≤ 0 → ∀ (n : ℤ√d), 0 ≤ n.norm
Zsqrtd.norm_eq_one_iff       : ∀ {d : ℤ} {x : ℤ√d}, x.norm.natAbs = 1 ↔ IsUnit x
Zsqrtd.norm_eq_one_iff'      : ∀ {d : ℤ}, d ≤ 0 → ∀ (z : ℤ√d), z.norm = 1 ↔ IsUnit z
Zsqrtd.isUnit_iff_norm_isUnit: ∀ {d : ℤ} (z : ℤ√d), IsUnit z ↔ IsUnit z.norm
Zsqrtd.norm_eq_zero_iff      : ∀ {d : ℤ}, d < 0 → ∀ (z : ℤ√d), z.norm = 0 ↔ z = 0
Zsqrtd.norm_eq_of_associated : ∀ {d : ℤ}, d ≤ 0 → ∀ {x y : ℤ√d}, Associated x y → x.norm = y.norm

-- Specialized `GaussianInt` lemmas (`Mathlib.NumberTheory.Zsqrtd.GaussianInt`):
GaussianInt.norm_nonneg          : ∀ (x : GaussianInt), 0 ≤ x.norm
GaussianInt.norm_eq_zero         : ∀ {x : GaussianInt}, x.norm = 0 ↔ x = 0
GaussianInt.norm_pos             : ∀ {x : GaussianInt}, 0 < x.norm ↔ x ≠ 0
GaussianInt.abs_natCast_norm     : ∀ (x : GaussianInt), (x.norm.natAbs : ℤ) = x.norm
GaussianInt.natCast_natAbs_norm  : ∀ {α : Type*} [Ring α] (x : GaussianInt), (x.norm.natAbs : α) = x.norm
GaussianInt.natAbs_norm_eq       : ∀ (x : GaussianInt),
    x.norm.natAbs = x.re.natAbs * x.re.natAbs + x.im.natAbs * x.im.natAbs
GaussianInt.norm_mod_lt          : ∀ (x : GaussianInt) {y : GaussianInt}, y ≠ 0 → (x % y).norm < y.norm
GaussianInt.norm_le_norm_mul_left: ∀ (x : GaussianInt) {y : GaussianInt},
    y ≠ 0 → x.norm.natAbs ≤ (x * y).norm.natAbs
GaussianInt.toComplex            : GaussianInt →+* ℂ
GaussianInt.toComplex_inj        : ∀ {x y : GaussianInt}, (x : ℂ) = (y : ℂ) ↔ x = y
```

### Gaussian Primes (`GaussianInt.*`)
> **Gotcha**: These take `p : ℕ` **explicitly** AND `[Fact p.Prime]` as a typeclass instance (`haveI : Fact p.Prime := ⟨hp⟩`).

```lean
-- In `Mathlib.NumberTheory.Zsqrtd.GaussianInt`:
GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible :
    ∀ (p : ℕ) [Fact p.Prime], ¬Irreducible (p : GaussianInt) → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p

-- In `Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity`:
GaussianInt.mod_four_eq_three_of_nat_prime_of_prime :
    ∀ (p : ℕ) [Fact p.Prime], Prime (p : GaussianInt) → p % 4 = 3
GaussianInt.prime_of_nat_prime_of_mod_four_eq_three :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → Prime (p : GaussianInt)
GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime :
    ∀ (p : ℕ) [Fact p.Prime], Prime (p : GaussianInt) ↔ p % 4 = 3
```

---

## 2. Sums of Two Squares
**Import**: `import Mathlib.NumberTheory.SumTwoSquares`

```lean
-- Requires `haveI : Fact p.Prime := ⟨hp⟩`; `p` is implicit!
Nat.Prime.sq_add_sq : ∀ {p : ℕ} [Fact p.Prime], p % 4 ≠ 3 → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p

-- Brahmagupta–Fibonacci closure:
sq_add_sq_mul     : ∀ {R : Type*} [CommRing R] {a b x y u v : R},
    a = x ^ 2 + y ^ 2 → b = u ^ 2 + v ^ 2 → ∃ r s : R, a * b = r ^ 2 + s ^ 2
Nat.sq_add_sq_mul : ∀ {a b x y u v : ℕ},
    a = x ^ 2 + y ^ 2 → b = u ^ 2 + v ^ 2 → ∃ r s : ℕ, a * b = r ^ 2 + s ^ 2

-- Exact prime-valuation characterization of sums of two squares:
Nat.eq_sq_add_sq_iff : ∀ {n : ℕ},
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ ∀ {q : ℕ}, q.Prime → q % 4 = 3 → Even (padicValNat q n)

Nat.eq_sq_add_sq_iff_eq_sq_mul : ∀ {n : ℕ},
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ ∃ a b : ℕ, n = a ^ 2 * b ∧ IsSquare (-1 : ZMod b)

Nat.eq_sq_add_sq_of_isSquare_mod_neg_one : ∀ {n : ℕ},
    IsSquare (-1 : ZMod n) → ∃ x y : ℕ, n = x ^ 2 + y ^ 2

-- `-1` as a square modulo `n`:
ZMod.isSquare_neg_one_of_dvd : ∀ {m n : ℕ}, m ∣ n → IsSquare (-1 : ZMod n) → IsSquare (-1 : ZMod m)
ZMod.isSquare_neg_one_mul    : ∀ {m n : ℕ},
    m.Coprime n → IsSquare (-1 : ZMod m) → IsSquare (-1 : ZMod n) → IsSquare (-1 : ZMod (m * n))
ZMod.isSquare_neg_one_iff    : ∀ {n : ℕ},
    Squarefree n → (IsSquare (-1 : ZMod n) ↔ ∀ {q : ℕ}, q.Prime → q ∣ n → q % 4 ≠ 3)
ZMod.isSquare_neg_one_iff'   : ∀ {n : ℕ},
    Squarefree n → (IsSquare (-1 : ZMod n) ↔ ∀ {q : ℕ}, q ∣ n → q % 4 ≠ 3)
ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime : ∀ {n x y : ℤ},
    n = x ^ 2 + y ^ 2 → IsCoprime x y → IsSquare (-1 : ZMod n.natAbs)
ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime   : ∀ {n x y : ℕ},
    n = x ^ 2 + y ^ 2 → x.Coprime y → IsSquare (-1 : ZMod n)
Nat.Prime.mod_four_ne_three_of_dvd_isSquare_neg_one : ∀ {p n : ℕ},
    p.Prime → p ∣ n → IsSquare (-1 : ZMod n) → p % 4 ≠ 3
```

---

## 3. Pythagorean Triples
**Import**: `import Mathlib.NumberTheory.PythagoreanTriples`

> **Gotcha**: `PythagoreanTriple x y z` is `x * x + y * y = z * z` over `ℤ` (uses `x * x`, NOT `x ^ 2` definitionally — bridge from `x ^ 2 + y ^ 2 = z ^ 2` with `unfold PythagoreanTriple; linear_combination h`). Also note coprimality hypotheses in this file are phrased as `Int.gcd x y = 1` (`x.gcd y = 1`).

```lean
def PythagoreanTriple (x y z : ℤ) : Prop := x * x + y * y = z * z

pythagoreanTriple_comm    : ∀ {x y z : ℤ}, PythagoreanTriple x y z ↔ PythagoreanTriple y x z
PythagoreanTriple.zero    : PythagoreanTriple 0 0 0
PythagoreanTriple.eq      : ∀ {x y z : ℤ}, PythagoreanTriple x y z → x * x + y * y = z * z
PythagoreanTriple.symm    : ∀ {x y z : ℤ}, PythagoreanTriple x y z → PythagoreanTriple y x z
PythagoreanTriple.mul     : ∀ {x y z : ℤ}, PythagoreanTriple x y z → ∀ (k : ℤ), PythagoreanTriple (k * x) (k * y) (k * z)
PythagoreanTriple.mul_iff : ∀ {x y z : ℤ} (k : ℤ), k ≠ 0 →
    (PythagoreanTriple (k * x) (k * y) (k * z) ↔ PythagoreanTriple x y z)

-- Parity & GCD properties:
PythagoreanTriple.even_odd_of_coprime : ∀ {x y z : ℤ},
    PythagoreanTriple x y z → Int.gcd x y = 1 → (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0)
PythagoreanTriple.gcd_dvd            : ∀ {x y z : ℤ}, PythagoreanTriple x y z → (Int.gcd x y : ℤ) ∣ z
PythagoreanTriple.normalize          : ∀ {x y z : ℤ}, PythagoreanTriple x y z →
    PythagoreanTriple (x / Int.gcd x y) (y / Int.gcd x y) (z / Int.gcd x y)
PythagoreanTriple.coprime_of_coprime : ∀ {x y z : ℤ}, PythagoreanTriple x y z → Int.gcd x y = 1 → Int.gcd y z = 1
PythagoreanTriple.ne_zero_of_coprime : ∀ {x y z : ℤ}, PythagoreanTriple x y z → Int.gcd x y = 1 → z ≠ 0

-- Classification theorems:
PythagoreanTriple.coprime_classification : ∀ {x y z : ℤ},
    PythagoreanTriple x y z ∧ Int.gcd x y = 1 ↔
      ∃ m n : ℤ,
        ((x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n) ∨ (x = 2 * m * n ∧ y = m ^ 2 - n ^ 2)) ∧
        (z = m ^ 2 + n ^ 2 ∨ z = -(m ^ 2 + n ^ 2)) ∧
        Int.gcd m n = 1 ∧
        ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0))

-- Sharpest primitive form (when `x % 2 = 1` and `0 < z` are known):
PythagoreanTriple.coprime_classification' : ∀ {x y z : ℤ},
    PythagoreanTriple x y z → Int.gcd x y = 1 → x % 2 = 1 → 0 < z →
      ∃ m n : ℤ,
        x = m ^ 2 - n ^ 2 ∧
        y = 2 * m * n ∧
        z = m ^ 2 + n ^ 2 ∧
        Int.gcd m n = 1 ∧
        ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) ∧
        0 ≤ m

-- General (not necessarily primitive) classification:
PythagoreanTriple.classification : ∀ {x y z : ℤ},
    PythagoreanTriple x y z ↔
      ∃ k m n : ℤ,
        ((x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n)) ∨
         (x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2))) ∧
        (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2))

PythagoreanTriple.IsClassified          : {x y z : ℤ} → PythagoreanTriple x y z → Prop
PythagoreanTriple.IsPrimitiveClassified : {x y z : ℤ} → PythagoreanTriple x y z → Prop
PythagoreanTriple.classified            : ∀ {x y z : ℤ} (h : PythagoreanTriple x y z), h.IsClassified
PythagoreanTriple.isPrimitiveClassified_of_coprime :
    ∀ {x y z : ℤ} (h : PythagoreanTriple x y z), Int.gcd x y = 1 → h.IsPrimitiveClassified

-- Bonus circle parametrization & mod 4 helper:
sq_ne_two_fin_zmod_four : ∀ (z : ZMod 4), z * z ≠ 2
Int.sq_ne_two_mod_four  : ∀ (z : ℤ), z * z % 4 ≠ 2
circleEquivGen          : ∀ {K : Type*} [Field K], (∀ x : K, 1 + x ^ 2 ≠ 0) →
    K ≃ { p : K × K // p.1 ^ 2 + p.2 ^ 2 = 1 ∧ p.2 ≠ -1 }
```

---

## 4. Fermat's Last Theorem ($n = 4$) & Infinite Descent
**Imports**:
- `import Mathlib.NumberTheory.FLT.Four` (automatically imports `FLT.Basic`, `PythagoreanTriples`, `RingTheory.Coprime.Lemmas`)

```lean
def Fermat42 (a b c : ℤ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a ^ 4 + b ^ 4 = c ^ 2

-- Headline impossibility theorem (`a^4 + b^4 ≠ c^2` for nonzero integers):
not_fermat_42 : ∀ {a b c : ℤ}, a ≠ 0 → b ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 2

-- FLT for exponent 4 (`∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 4`):
fermatLastTheoremFour : FermatLastTheoremFor 4

-- `Fermat42` internal descent API:
Fermat42.comm                   : ∀ {a b c : ℤ}, Fermat42 a b c ↔ Fermat42 b a c
Fermat42.mul                    : ∀ {a b c k : ℤ}, k ≠ 0 → (Fermat42 a b c ↔ Fermat42 (k * a) (k * b) (k ^ 2 * c))
Fermat42.ne_zero                : ∀ {a b c : ℤ}, Fermat42 a b c → c ≠ 0
Fermat42.Minimal                : ℤ → ℤ → ℤ → Prop
Fermat42.exists_minimal         : ∀ {a b c : ℤ}, Fermat42 a b c → ∃ a0 b0 c0, Fermat42.Minimal a0 b0 c0
Fermat42.coprime_of_minimal     : ∀ {a b c : ℤ}, Fermat42.Minimal a b c → IsCoprime a b
Fermat42.minimal_comm           : ∀ {a b c : ℤ}, Fermat42.Minimal a b c → Fermat42.Minimal b a c
Fermat42.neg_of_minimal         : ∀ {a b c : ℤ}, Fermat42.Minimal a b c → Fermat42.Minimal a b (-c)
Fermat42.exists_odd_minimal     : ∀ {a b c : ℤ}, Fermat42 a b c → ∃ a0 b0 c0, Fermat42.Minimal a0 b0 c0 ∧ a0 % 2 = 1
Fermat42.exists_pos_odd_minimal : ∀ {a b c : ℤ}, Fermat42 a b c → ∃ a0 b0 c0, Fermat42.Minimal a0 b0 c0 ∧ a0 % 2 = 1 ∧ 0 < c0
Fermat42.not_minimal            : ∀ {a b c : ℤ}, Fermat42.Minimal a b c → a % 2 = 1 → 0 < c → False

-- Coprime sum-of-squares helpers in `FLT.Four`:
Int.isCoprime_of_sq_sum  : ∀ {r s : ℤ}, IsCoprime s r → IsCoprime (r ^ 2 + s ^ 2) r
Int.isCoprime_of_sq_sum' : ∀ {r s : ℤ}, IsCoprime r s → IsCoprime (r ^ 2 + s ^ 2) (r * s)

-- General FLT predicates (`Mathlib.NumberTheory.FLT.Basic`):
def FermatLastTheoremWith (α : Type*) [Semiring α] (n : ℕ) : Prop :=
  ∀ a b c : α, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n
def FermatLastTheoremFor (n : ℕ) : Prop := FermatLastTheoremWith ℕ n

fermatLastTheoremFor_iff_int : ∀ {n : ℕ}, FermatLastTheoremFor n ↔ FermatLastTheoremWith ℤ n
fermatLastTheoremFor_iff_rat : ∀ {n : ℕ}, FermatLastTheoremFor n ↔ FermatLastTheoremWith ℚ n
FermatLastTheoremWith.mono   : ∀ {α : Type*} [Semiring α] [NoZeroDivisors α] {m n : ℕ},
    m ∣ n → FermatLastTheoremWith α m → FermatLastTheoremWith α n
FermatLastTheoremFor.mono    : ∀ {m n : ℕ}, m ∣ n → FermatLastTheoremFor m → FermatLastTheoremFor n
```
> **Note on $a^4 - b^4 \neq c^2$**: Mathlib `FLT/Four.lean` proves $a^4 + b^4 \neq c^2$ (`not_fermat_42`), NOT $a^4 - b^4 \neq c^2$ directly. To prove $a^4 - b^4 \neq c^2$ (`c^2 + (b^2)^2 = (a^2)^2`), either perform Fermat descent with `PythagoreanTriple.coprime_classification'` + `Int.sq_of_gcd_eq_one` (following `Fermat42.not_minimal`), or note in the even-`b` branch $b^2 = 2mn$, $a^2 = m^2 + n^2$ gives $m = u^2, n = 2v^2$ or $m = 2u^2, n = v^2$ and in the odd-`b` branch $a^2 = m^2 + n^2$, $c = 2mn$, $b^2 = m^2 - n^2$ gives $m^2 + n^2 = a^2$ and $m^2 - n^2 = b^2 \implies m^4 - n^4 = (ab)^2$ (smaller $|a|$).

---

## 5. UFDs, PIDs, Coprimality & "Coprime Product = Power"
**Imports**:
- `import Mathlib.RingTheory.PrincipalIdealDomain`
- `import Mathlib.RingTheory.Int.Basic`
- `import Mathlib.RingTheory.Coprime.Lemmas`
- `import Mathlib.RingTheory.UniqueFactorizationDomain.Basic`
- `import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors`
- `import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative`
- `import Mathlib.Data.Nat.Prime.Int`

### Star Power-Descent Lemmas (Works in `ℤ`, `GaussianInt`, or ANY PID / Bézout Domain!)
```lean
-- In `Mathlib.RingTheory.PrincipalIdealDomain` (applies automatically to `ℤ` and `GaussianInt`!):
exists_associated_pow_of_mul_eq_pow' :
    ∀ {R : Type*} [CommRing R] [IsBezout R] [IsDomain R] {a b c : R},
      IsCoprime a b → ∀ {k : ℕ}, a * b = c ^ k → ∃ d : R, Associated (d ^ k) a

exists_associated_pow_of_associated_pow_mul :
    ∀ {R : Type*} [CommRing R] [IsBezout R] [IsDomain R] {a b c : R},
      IsCoprime a b → ∀ {k : ℕ}, Associated (c ^ k) (a * b) → ∃ d : R, Associated (d ^ k) a

-- In `Mathlib.Algebra.GCDMonoid.Basic` (for `GCDMonoid` such as `ℕ` or `ℤ`):
exists_associated_pow_of_mul_eq_pow :
    ∀ {α : Type*} [CancelCommMonoidWithZero α] [GCDMonoid α] {a b c : α},
      IsUnit (gcd a b) → ∀ {k : ℕ}, a * b = c ^ k → ∃ d : α, Associated (d ^ k) a

-- Specialized to `ℤ` (`Mathlib.RingTheory.Int.Basic`):
Int.sq_of_gcd_eq_one : ∀ {a b c : ℤ}, a.gcd b = 1 → a * b = c ^ 2 → ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2
Int.sq_of_isCoprime  : ∀ {a b c : ℤ}, IsCoprime a b → a * b = c ^ 2 → ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2
Int.eq_pow_of_mul_eq_pow_odd : ∀ {a b c : ℤ},
    IsCoprime a b → ∀ {k : ℕ}, Odd k → a * b = c ^ k → (∃ d, a = d ^ k) ∧ (∃ e, b = e ^ k)
```

### Coprimality Bridges (`IsCoprime`, `IsRelPrime`, `Int.gcd`, `Nat.Coprime`)
```lean
-- `Mathlib.RingTheory.PrincipalIdealDomain`:
isRelPrime_iff_isCoprime        : IsRelPrime x y ↔ IsCoprime x y   -- in any CommRing with principal 2-gen ideals (e.g. PID / GaussianInt / ℤ)
IsRelPrime.isCoprime            : IsRelPrime x y → IsCoprime x y
Irreducible.coprime_iff_not_dvd : ∀ {p n : R}, Irreducible p → (IsCoprime p n ↔ ¬p ∣ n)
Prime.coprime_iff_not_dvd       : ∀ {p n : R}, Prime p → (IsCoprime p n ↔ ¬p ∣ n)
isCoprime_of_prime_dvd          : ∀ {x y : R}, ¬(x = 0 ∧ y = 0) → (∀ z : R, Prime z → z ∣ x → ¬z ∣ y) → IsCoprime x y

-- `Mathlib.RingTheory.Coprime.Lemmas` & `Mathlib.RingTheory.Int.Basic`:
Int.isCoprime_iff_gcd_eq_one  : ∀ {m n : ℤ}, IsCoprime m n ↔ m.gcd n = 1
Int.isCoprime_iff_nat_coprime : ∀ {a b : ℤ}, IsCoprime a b ↔ a.natAbs.Coprime b.natAbs
Nat.isCoprime_iff_coprime     : ∀ {m n : ℕ}, IsCoprime (m : ℤ) (n : ℤ) ↔ m.Coprime n
IsCoprime.pow_left            : IsCoprime x y → IsCoprime (x ^ m) y
IsCoprime.pow_right           : IsCoprime x y → IsCoprime x (y ^ n)
IsCoprime.pow                 : IsCoprime x y → IsCoprime (x ^ m) (y ^ n)
IsCoprime.pow_iff             : 0 < m → 0 < n → (IsCoprime (x ^ m) (y ^ n) ↔ IsCoprime x y)
Finset.prod_dvd_of_coprime    : (t : Set I).Pairwise (IsCoprime on s) → (∀ i ∈ t, s i ∣ z) → (∏ x ∈ t, s x) ∣ z

-- Primes in `ℕ` vs `ℤ` (`Mathlib.Data.Nat.Prime.Int` & `Mathlib.RingTheory.Int.Basic`):
Nat.prime_iff_prime_int       : ∀ {p : ℕ}, Nat.Prime p ↔ Prime (p : ℤ)
Int.prime_iff_natAbs_prime    : ∀ {k : ℤ}, Prime k ↔ Nat.Prime k.natAbs
Int.Prime.dvd_mul             : ∀ {m n : ℤ} {p : ℕ}, Nat.Prime p → (p : ℤ) ∣ m * n → p ∣ m.natAbs ∨ p ∣ n.natAbs
Int.Prime.dvd_mul'            : ∀ {m n : ℤ} {p : ℕ}, Nat.Prime p → (p : ℤ) ∣ m * n → (p : ℤ) ∣ m ∨ (p : ℤ) ∣ n
Int.Prime.dvd_pow             : ∀ {n : ℤ} {k p : ℕ}, Nat.Prime p → (p : ℤ) ∣ n ^ k → p ∣ n.natAbs
Int.Prime.dvd_pow'            : ∀ {n : ℤ} {k p : ℕ}, Nat.Prime p → (p : ℤ) ∣ n ^ k → (p : ℤ) ∣ n
```

### `UniqueFactorizationMonoid` API
```lean
class UniqueFactorizationMonoid (α : Type*) [CancelCommMonoidWithZero α] : Prop

UniqueFactorizationMonoid.irreducible_iff_prime : Irreducible a ↔ Prime a  -- also root `_root_.irreducible_iff_prime` in DecompositionMonoid/PID
UniqueFactorizationMonoid.exists_prime_factors  : ∀ (a : α), a ≠ 0 → ∃ f : Multiset α, (∀ b ∈ f, Prime b) ∧ Associated f.prod a
UniqueFactorizationMonoid.induction_on_prime    : ∀ {P : α → Prop} (a : α),
    P 0 → (∀ x, IsUnit x → P x) → (∀ a p, a ≠ 0 → Prime p → P a → P (p * a)) → P a
UniqueFactorizationMonoid.factors               : α → Multiset α
UniqueFactorizationMonoid.factors_prod          : a ≠ 0 → Associated (factors a).prod a
UniqueFactorizationMonoid.factors_unique        :
    (∀ x ∈ f, Irreducible x) → (∀ x ∈ g, Irreducible x) → Associated f.prod g.prod → Multiset.Rel Associated f g
UniqueFactorizationMonoid.factors_mul           : x ≠ 0 → y ≠ 0 → Multiset.Rel Associated (factors (x * y)) (factors x + factors y)
UniqueFactorizationMonoid.factors_pow           : ∀ (n : ℕ), Multiset.Rel Associated (factors (x ^ n)) (n • factors x)
UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors :
    a ≠ 0 → (IsRelPrime a b ↔ ∀ ⦃d⦄, d ∣ a → d ∣ b → ¬Prime d)
UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors :
    a ≠ 0 → (∀ ⦃d⦄, d ∣ a → d ∣ c → ¬Prime d) → a ∣ b * c → a ∣ b
UniqueFactorizationMonoid.exists_reduced_factors :
    ∀ a ≠ 0, ∀ b, ∃ a' b' c', IsRelPrime a' b' ∧ c' * a' = a ∧ c' * b' = b
UniqueFactorizationMonoid.induction_on_coprime   :
    P 0 → (∀ {x}, IsUnit x → P x) → (∀ {p} (i : ℕ), Prime p → P (p ^ i)) →
    (∀ {x y}, IsRelPrime x y → P x → P y → P (x * y)) → P a

-- When `[NormalizationMonoid α]` is present (automatic on `ℕ` and `ℤ`; constructible via `UniqueFactorizationMonoid.normalizationMonoid`):
UniqueFactorizationMonoid.normalizedFactors     : α → Multiset α
UniqueFactorizationMonoid.prod_normalizedFactors: a ≠ 0 → Associated (normalizedFactors a).prod a
UniqueFactorizationMonoid.normalizedFactors_mul : x ≠ 0 → y ≠ 0 → normalizedFactors (x * y) = normalizedFactors x + normalizedFactors y
UniqueFactorizationMonoid.normalizedFactors_pow : ∀ (n : ℕ), normalizedFactors (x ^ n) = n • normalizedFactors x
```

---

## 6. $p$-adic Valuations, Factorizations & Squarefree Numbers
**Imports**:
- `import Mathlib.NumberTheory.Padics.PadicVal.Defs`
- `import Mathlib.NumberTheory.Padics.PadicVal.Basic`
- `import Mathlib.Data.Nat.Factorization.Defs`
- `import Mathlib.Data.Nat.Factorization.Basic`
- `import Mathlib.Data.Nat.Factorization.PrimePow`
- `import Mathlib.Data.Nat.Factorization.Induction`
- `import Mathlib.Data.Nat.Squarefree`

> **CRITICAL `[Fact p.Prime]` Gotcha**: Almost all `padicValNat` / `padicValInt` / `padicValRat` rewrite lemmas take `[Fact p.Prime]` as a typeclass argument! If you have `hp : p.Prime` (or `hp : Nat.Prime p`), write:
> ```lean
> haveI : Fact p.Prime := ⟨hp⟩
> ```
> before calling `padicValNat.mul`, `padicValInt.mul`, `padicValInt_dvd_iff`, etc. Also check gated `MagicSquared.Modular.Ultrametric` (`MagicSquared.Ultrametric.vp p n`), which wraps `padicValInt p n` with `hp : p.Prime` directly!

### `padicValNat` & `padicValInt` & `padicValRat`
```lean
def padicValNat (p : ℕ) (n : ℕ) : ℕ      -- 0 if n = 0 or p = 1
def padicValInt (p : ℕ) (z : ℤ) : ℕ := padicValNat p z.natAbs
def padicValRat (p : ℕ) (q : ℚ) : ℤ := padicValInt p q.num - padicValNat p q.den

-- `padicValNat`:
padicValNat.zero               : padicValNat p 0 = 0
padicValNat.one                : padicValNat p 1 = 0
padicValNat.self               : 1 < p → padicValNat p p = 1
padicValNat_self               : [Fact p.Prime] → padicValNat p p = 1
padicValNat.eq_zero_iff        : padicValNat p n = 0 ↔ p = 1 ∨ n = 0 ∨ ¬p ∣ n
padicValNat.eq_zero_of_not_dvd : ¬p ∣ n → padicValNat p n = 0
one_le_padicValNat_of_dvd      : [Fact p.Prime] → 0 < n → p ∣ n → 1 ≤ padicValNat p n
dvd_iff_padicValNat_ne_zero    : [Fact p.Prime] → n ≠ 0 → (p ∣ n ↔ padicValNat p n ≠ 0)
dvd_of_one_le_padicValNat      : 1 ≤ padicValNat p n → p ∣ n
pow_padicValNat_dvd            : p ^ padicValNat p n ∣ n
padicValNat_dvd_iff_le         : [Fact p.Prime] → a ≠ 0 → (p ^ n ∣ a ↔ n ≤ padicValNat p a)
padicValNat_dvd_iff            : ∀ (n : ℕ) [Fact p.Prime] (a : ℕ), p ^ n ∣ a ↔ a = 0 ∨ n ≤ padicValNat p a
pow_succ_padicValNat_not_dvd   : [Fact p.Prime] → n ≠ 0 → ¬p ^ (padicValNat p n + 1) ∣ n
padicValNat.mul                : [Fact p.Prime] → a ≠ 0 → b ≠ 0 → padicValNat p (a * b) = padicValNat p a + padicValNat p b
padicValNat.pow                : [Fact p.Prime] → ∀ (n : ℕ), a ≠ 0 → padicValNat p (a ^ n) = n * padicValNat p a
padicValNat.prime_pow          : [Fact p.Prime] → ∀ (n : ℕ), padicValNat p (p ^ n) = n
padicValNat.div_of_dvd         : [Fact p.Prime] → b ∣ a → padicValNat p (a / b) = padicValNat p a - padicValNat p b
padicValNat.div                : [Fact p.Prime] → p ∣ b → padicValNat p (b / p) = padicValNat p b - 1
padicValNat.div_pow            : [Fact p.Prime] → p ^ a ∣ b → padicValNat p (b / p ^ a) = padicValNat p b - a
padicValNat.div'               : [Fact p.Prime] → p.Coprime m → m ∣ b → padicValNat p (b / m) = padicValNat p b
padicValNat_primes             : [Fact p.Prime] → [Fact q.Prime] → p ≠ q → padicValNat p q = 0

-- `padicValInt` (for `-z` or `z ^ k`, unfold `padicValInt` and use `Int.natAbs_neg` / `Int.natAbs_pow` + `padicValNat.pow`):
padicValInt.zero               : padicValInt p 0 = 0
padicValInt.one                : padicValInt p 1 = 0
padicValInt.of_nat             : padicValInt p (n : ℤ) = padicValNat p n
padicValInt.self               : 1 < p → padicValInt p (p : ℤ) = 1
padicValInt_self               : [Fact p.Prime] → padicValInt p (p : ℤ) = 1
padicValInt.eq_zero_of_not_dvd : ¬(p : ℤ) ∣ z → padicValInt p z = 0
padicValInt_dvd_iff            : [Fact p.Prime] → ∀ (n : ℕ) (a : ℤ), (p : ℤ) ^ n ∣ a ↔ a = 0 ∨ n ≤ padicValInt p a
padicValInt_dvd                : [Fact p.Prime] → ∀ (a : ℤ), (p : ℤ) ^ padicValInt p a ∣ a
padicValInt.mul                : [Fact p.Prime] → a ≠ 0 → b ≠ 0 → padicValInt p (a * b) = padicValInt p a + padicValInt p b
padicValInt_mul_eq_succ        : [Fact p.Prime] → ∀ (a : ℤ), a ≠ 0 → padicValInt p (a * p) = padicValInt p a + 1

-- `padicValRat` (ultrametric triangle inequality lives here, using `⊓` = `min`!):
padicValRat.of_int              : padicValRat p (z : ℚ) = (padicValInt p z : ℤ)
padicValRat.of_nat              : padicValRat p (n : ℚ) = (padicValNat p n : ℤ)
padicValRat.neg                 : ∀ (q : ℚ), padicValRat p (-q) = padicValRat p q
padicValRat.mul                 : [Fact p.Prime] → q ≠ 0 → r ≠ 0 → padicValRat p (q * r) = padicValRat p q + padicValRat p r
padicValRat.pow                 : [Fact p.Prime] → q ≠ 0 → padicValRat p (q ^ k) = k * padicValRat p q
padicValRat.inv                 : [Fact p.Prime] → ∀ (q : ℚ), padicValRat p q⁻¹ = -padicValRat p q
padicValRat.div                 : [Fact p.Prime] → q ≠ 0 → r ≠ 0 → padicValRat p (q / r) = padicValRat p q - padicValRat p r
padicValRat.min_le_padicValRat_add : [Fact p.Prime] → q + r ≠ 0 → min (padicValRat p q) (padicValRat p r) ≤ padicValRat p (q + r)
padicValRat.le_padicValRat_add_of_le : [Fact p.Prime] → q + r ≠ 0 → padicValRat p q ≤ padicValRat p r → padicValRat p q ≤ padicValRat p (q + r)
padicValRat.add_eq_min          : [Fact p.Prime] → q + r ≠ 0 → q ≠ 0 → r ≠ 0 →
    padicValRat p q ≠ padicValRat p r → padicValRat p (q + r) = min (padicValRat p q) (padicValRat p r)
padicValRat.add_eq_of_lt        : [Fact p.Prime] → q + r ≠ 0 → q ≠ 0 → r ≠ 0 →
    padicValRat p q < padicValRat p r → padicValRat p (q + r) = padicValRat p q
```

### Prime Factorizations, $\omega(n)$ (`primeFactors.card`), Prime Powers & Squarefree
```lean
-- `Nat.factorization` & `Nat.primeFactors`:
Nat.factorization          : ℕ → ℕ →₀ ℕ
Nat.support_factorization  : ∀ (n : ℕ), n.factorization.support = n.primeFactors
Nat.factorization_def      : ∀ (n : ℕ) {p : ℕ}, p.Prime → n.factorization p = padicValNat p n
Nat.factorization_mul      : a ≠ 0 → b ≠ 0 → (a * b).factorization = a.factorization + b.factorization
Nat.factorization_pow      : ∀ (n k : ℕ), (n ^ k).factorization = k • n.factorization
Nat.Prime.factorization    : p.Prime → p.factorization = Finsupp.single p 1
Nat.Prime.factorization_pow: p.Prime → (p ^ k).factorization = Finsupp.single p k
Nat.factorization_le_iff_dvd : d ≠ 0 → n ≠ 0 → (d.factorization ≤ n.factorization ↔ d ∣ n)
Nat.ordProj_dvd            : ∀ (n p : ℕ), p ^ n.factorization p ∣ n   -- notation `ordProj[p] n` and `ordCompl[p] n`

-- `IsPrimePow` (`Mathlib.Data.Nat.Factorization.PrimePow` — directly characterizes `ω(c) = 1`!):
isPrimePow_nat_iff                   : ∀ (n : ℕ), IsPrimePow n ↔ ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ p ^ k = n
isPrimePow_iff_card_primeFactors_eq_one : ∀ {n : ℕ}, IsPrimePow n ↔ n.primeFactors.card = 1
isPrimePow_iff_unique_prime_dvd      : ∀ {n : ℕ}, IsPrimePow n ↔ ∃! p : ℕ, Nat.Prime p ∧ p ∣ n
Nat.Coprime.isPrimePow_dvd_mul       : a.Coprime b → IsPrimePow n → (n ∣ a * b ↔ n ∣ a ∨ n ∣ b)

-- Prime-power induction principles (`Mathlib.Data.Nat.Factorization.Induction`):
Nat.recOnPrimePow          : P 0 → P 1 → (∀ a p n, p.Prime → ¬p ∣ a → 0 < n → P a → P (p ^ n * a)) → ∀ a, P a
Nat.recOnPosPrimePosCoprime: (∀ p n, p.Prime → 0 < n → P (p ^ n)) → P 0 → P 1 →
    (∀ a b, 1 < a → 1 < b → a.Coprime b → P a → P b → P (a * b)) → ∀ a, P a
induction_on_primes        : P 0 → P 1 → (∀ p a, p.Prime → P a → P (p * a)) → ∀ n, P n

-- Squarefree decomposition (`Mathlib.Data.Nat.Squarefree`):
Nat.sq_mul_squarefree_of_pos    : 0 < n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b ^ 2 * a = n ∧ Squarefree a
Nat.sq_mul_squarefree           : ∀ (n : ℕ), ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a
Nat.squarefree_mul_iff          : Squarefree (m * n) ↔ m.Coprime n ∧ Squarefree m ∧ Squarefree n
Nat.prod_primeFactors_of_squarefree : Squarefree n → ∏ p ∈ n.primeFactors, p = n
```

---

## 7. `ZMod n`, Quadratic Residues, `Nat.sqrt` & `ℚ` Helpers
**Imports**:
- `import Mathlib.Data.ZMod.Basic`
- `import Mathlib.Data.ZMod.Coprime`
- `import Mathlib.NumberTheory.LegendreSymbol.Basic`
- `import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas`
- `import Mathlib.Data.Nat.Sqrt`

### `ZMod n` Casts, Divisibility & CRT
```lean
-- Divisibility <-> Zero in `ZMod n` (the workhorses of Division 2!):
ZMod.intCast_zmod_eq_zero_iff_dvd : ∀ (a : ℤ) (b : ℕ), (a : ZMod b) = 0 ↔ (b : ℤ) ∣ a
ZMod.natCast_zmod_eq_zero_iff_dvd : ∀ (a b : ℕ), (a : ZMod b) = 0 ↔ b ∣ a
ZMod.intCast_eq_intCast_iff       : ∀ (a b : ℤ) (c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [ZMOD c]
ZMod.intCast_eq_intCast_iff'      : ∀ (a b : ℤ) (c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a % (c : ℤ) = b % (c : ℤ)
ZMod.intCast_eq_intCast_iff_dvd_sub : ∀ (a b : ℤ) (c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ (c : ℤ) ∣ b - a
ZMod.natCast_eq_natCast_iff       : ∀ (a b c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [MOD c]
ZMod.natCast_eq_natCast_iff'      : ∀ (a b c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a % c = b % c

-- `val` (representative in `0 .. n-1` when `0 < n`, requires `[NeZero n]` for `val_lt`):
ZMod.val              : {n : ℕ} → ZMod n → ℕ
ZMod.val_lt           : ∀ {n : ℕ} [NeZero n] (a : ZMod n), a.val < n
ZMod.val_natCast      : ∀ {n : ℕ} (a : ℕ), (a : ZMod n).val = a % n
ZMod.val_intCast      : ∀ {n : ℕ} (a : ℤ) [NeZero n], ((a : ZMod n).val : ℤ) = a % (n : ℤ)
ZMod.natCast_zmod_val : ∀ {n : ℕ} [NeZero n] (a : ZMod n), (a.val : ZMod n) = a
ZMod.val_eq_zero      : ∀ {n : ℕ} (a : ZMod n), a.val = 0 ↔ a = 0

-- Ring homs, CRT, units, and field structure:
ZMod.castHom          : ∀ {n m : ℕ}, m ∣ n → (R : Type*) → [Ring R] → [CharP R m] → ZMod n →+* R
ZMod.chineseRemainder : ∀ {m n : ℕ}, m.Coprime n → ZMod (m * n) ≃+* ZMod m × ZMod n
ZMod.isUnit_iff_coprime : ∀ (m n : ℕ), IsUnit (m : ZMod n) ↔ m.Coprime n
ZMod.unitOfCoprime    : ∀ {n : ℕ} (x : ℕ), x.Coprime n → (ZMod n)ˣ
ZMod.instField        : ∀ (p : ℕ) [Fact p.Prime], Field (ZMod p)   -- gives `a * a⁻¹ = 1` & `IsDomain (ZMod p)`
ZMod.eq_zero_iff_gcd_ne_one : ∀ {a : ℤ} {p : ℕ} [Fact p.Prime], (a : ZMod p) = 0 ↔ a.gcd p ≠ 1
ZMod.ne_zero_of_gcd_eq_one  : ∀ {a : ℤ} {p : ℕ}, p.Prime → a.gcd p = 1 → (a : ZMod p) ≠ 0
```
> **Fast `decide` Pattern for `ZMod N` (`N ≥ 17`)**: Avoid `∀ C u v : ZMod N, ... := by decide` ($N^3$ kernel reductions). Instead prove `C = 0` ($N^2$ cases) and `C = 1` ($N^2$ cases) by `decide`, then scale `C ≠ 0` with `IsSquare C` to `1` via `∃ s : ZMod p, s ^ 2 * C = 1` (a 1-variable `decide` check!).

### Legendre Symbol & Quadratic Residues (`[Fact p.Prime]`)
```lean
-- In `Mathlib.NumberTheory.LegendreSymbol.Basic` (low memory):
ZMod.euler_criterion                : ∀ (p : ℕ) [Fact p.Prime] {a : ZMod p}, a ≠ 0 → (IsSquare a ↔ a ^ (p / 2) = 1)
ZMod.exists_sq_eq_neg_one_iff       : ∀ {p : ℕ} [Fact p.Prime], IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3
ZMod.mod_four_ne_three_of_sq_eq_neg_one : ∀ {p : ℕ} [Fact p.Prime] {y : ZMod p}, y ^ 2 = -1 → p % 4 ≠ 3
ZMod.mod_four_ne_three_of_sq_eq_neg_sq  : ∀ {p : ℕ} [Fact p.Prime] {x y : ZMod p}, x ≠ 0 → x ^ 2 = -y ^ 2 → p % 4 ≠ 3
ZMod.mod_four_ne_three_of_sq_eq_neg_sq' : ∀ {p : ℕ} [Fact p.Prime] {x y : ZMod p}, y ≠ 0 → x ^ 2 = -y ^ 2 → p % 4 ≠ 3

legendreSym                         : (p : ℕ) → [Fact p.Prime] → ℤ → ℤ
legendreSym.eq_one_iff              : ∀ (p : ℕ) [Fact p.Prime] {a : ℤ}, (a : ZMod p) ≠ 0 → (legendreSym p a = 1 ↔ IsSquare (a : ZMod p))
legendreSym.eq_neg_one_iff          : ∀ (p : ℕ) [Fact p.Prime] {a : ℤ}, legendreSym p a = -1 ↔ ¬IsSquare (a : ZMod p)
legendreSym.mul                     : ∀ (p : ℕ) [Fact p.Prime] (a b : ℤ), legendreSym p (a * b) = legendreSym p a * legendreSym p b
legendreSym.at_neg_one              : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → legendreSym p (-1) = ZMod.χ₄ p
legendreSym.prime_dvd_of_eq_neg_one : ∀ {p : ℕ} [Fact p.Prime] {a : ℤ},
    legendreSym p a = -1 → ∀ {x y : ℤ}, (p : ℤ) ∣ x ^ 2 - a * y ^ 2 → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y

-- In `Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas` (low memory):
ZMod.gauss_lemma      : ∀ {p : ℕ} [Fact p.Prime] {a : ℤ}, p ≠ 2 → (a : ZMod p) ≠ 0 →
    legendreSym p a = (-1) ^ #{x ∈ Finset.Ico 1 (p / 2).succ | p / 2 < ((a : ZMod p) * x.cast).val}
ZMod.eisenstein_lemma : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {a : ℕ}, a % 2 = 1 → (a : ZMod p) ≠ 0 →
    legendreSym p a = (-1) ^ ∑ x ∈ Finset.Ico 1 (p / 2).succ, x * a / p

-- In `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` (NOTE: ~2080 MB RSS; use `--mem-mb 2800` on `check_lean.py`):
ZMod.exists_sq_eq_two_iff     : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7)
ZMod.exists_sq_eq_neg_two_iff : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → (IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3)
legendreSym.at_two            : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → legendreSym p 2 = ZMod.χ₈ p
legendreSym.at_neg_two        : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → legendreSym p (-2) = ZMod.χ₈' p
legendreSym.quadratic_reciprocity : ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime],
    p ≠ 2 → q ≠ 2 → p ≠ q → legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))
ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one   : ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime],
    p % 4 = 1 → q ≠ 2 → (IsSquare (q : ZMod p) ↔ IsSquare (p : ZMod q))
ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three : ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime],
    p % 4 = 3 → q % 4 = 3 → p ≠ q → (IsSquare (q : ZMod p) ↔ ¬IsSquare (p : ZMod q))
```

### `Nat.sqrt`, Non-Squares & `ℚ` Reduced-Fraction Helpers
```lean
-- `Mathlib.Data.Nat.Sqrt` (ideal for certificate checkers & proving concrete integers are non-squares):
Nat.sqrt_le          : ∀ (n : ℕ), n.sqrt * n.sqrt ≤ n
Nat.sqrt_le'         : ∀ (n : ℕ), n.sqrt ^ 2 ≤ n
Nat.lt_succ_sqrt     : ∀ (n : ℕ), n < (n.sqrt + 1) * (n.sqrt + 1)
Nat.lt_succ_sqrt'    : ∀ (n : ℕ), n < (n.sqrt + 1) ^ 2
Nat.le_sqrt          : ∀ {m n : ℕ}, m ≤ n.sqrt ↔ m * m ≤ n
Nat.le_sqrt'         : ∀ {m n : ℕ}, m ≤ n.sqrt ↔ m ^ 2 ≤ n
Nat.sqrt_lt          : ∀ {m n : ℕ}, m.sqrt < n ↔ m < n * n
Nat.sqrt_lt'         : ∀ {m n : ℕ}, m.sqrt < n ↔ m < n ^ 2
Nat.sqrt_eq          : ∀ (n : ℕ), (n * n).sqrt = n
Nat.sqrt_eq'         : ∀ (n : ℕ), (n ^ 2).sqrt = n
Nat.exists_mul_self' : ∀ (x : ℕ), (∃ n, n ^ 2 = x) ↔ x.sqrt ^ 2 = x
Nat.not_exists_sq'   : ∀ {m n : ℕ}, m ^ 2 < n → n < (m + 1) ^ 2 → ¬∃ t, t ^ 2 = n

-- `ℚ` numerator/denominator (`q.num : ℤ`, `q.den : ℕ` — for elliptic curve rational points):
Rat.num_div_den : ∀ (r : ℚ), (r.num : ℚ) / (r.den : ℚ) = r
Rat.reduced     : ∀ (q : ℚ), q.num.natAbs.Coprime q.den
Rat.den_nz      : ∀ (q : ℚ), q.den ≠ 0
Rat.pos         : ∀ (q : ℚ), 0 < q.den
Rat.num_ne_zero : ∀ {q : ℚ}, q.num ≠ 0 ↔ q ≠ 0
```

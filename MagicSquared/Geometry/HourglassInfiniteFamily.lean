import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Infinite 7-of-9 Magic Square Family & Symmetric Hourglass Geometry

This module studies `3×3` magic squares in which **7 of the 9 entries** are distinct positive
perfect squares (`IsPosSquare`), addressing both the **symmetric hourglass** locus and an explicit
**infinite injective 7-of-9 magic family**:

1. **Symmetric Hourglass Geometry (`IsSymmetricHourglassSquares`)**:
   - The 7 symmetric hourglass positions (Row 0 `a00, a01, a02`, Center `a11`, and Row 2
     `a20, a21, a22`, omitting only the two opposite middle-row edges `a10, a12`) force Column 1
     balance `a01 + a21 = 2 * a11` whenever Row 0, Row 2, Main Diagonal, and Anti-Diagonal share
     the same sum `M` (`hourglass_antipodal_col1_of_four_lines`), and uniquely determine `a10, a12`
     when `M = 3 * a11` (`isMagicSum_iff_hourglass_completion`).
   - In Lucas coordinates `lucasSquare C u v`, `IsSymmetricHourglassSquares` is equivalent to three
     coupled 3-APs of positive squares centered at `C` with steps `u`, `v`, and `u + v`
     (`lucas_symmetricHourglass_iff_three_coupled_aps`).
   - **Border-Line Dichotomy (`seven_squares_border_dichotomy`)**: in any `3×3` grid with at most
     two non-square positions, at least one outer border line (`Row 0`, `Row 2`, `Col 0`, `Col 2`)
     consists entirely of positive squares unless the two omitted cells are opposite corners.

2. **Explicit Infinite Scaled 7-of-9 Magic Family (`hourglassSquare`)**:
   - **Scaling status (explicitly stated)**: `hourglassSquare (n : ℕ) : Square3x3` is a **scaled**
     infinite family obtained by scaling Bremner's **primitive** 7-of-9 base magic square
     `hourglassBase = hourglassSquare 0` (`C₀ = 425² = 180625`, `u₀ = 138600`, `v₀ = 41496`,
     `gcd(C₀, u₀, v₀) = 1`) by `((n : ℤ) + 1)²`, giving center root `425 * (n + 1)`.
   - It is **primitive at `n = 0`** (`hourglassBase_params_coprime`) and **scaled by `(n + 1)² > 1`
     for all `n ≥ 1`** (`hourglassSquare_dvd_entries`).
   - For **every `n : ℕ`** (in particular `n ≥ 2`): `IsMagicSum`, `AllDistinct`, all 9 entries
     positive, **7 entries satisfy `IsPosSquare`**, and **the remaining 2 entries (`a01, a20`)
     satisfy `¬ IsSquareInt`** via `29`-adic and `23`-adic QNR descent; `hourglassSquare` is
     strictly increasing on centers and **globally injective** (`hourglassSquare_injective`).
-/

namespace MagicSquared.Geometry.HourglassInfiniteFamily

/-! ## 1. Symmetric Hourglass Geometry & Border-Line Dichotomy -/

/-- The 7 symmetric hourglass cells (Row 0, Center `a11`, and Row 2, omitting only the two
opposite middle-row edge cells `a10` and `a12`) are all positive perfect squares. -/
def IsSymmetricHourglassSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
  IsPosSquare S.a11 ∧
  IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧ IsPosSquare S.a22

/-- If Row 0, Row 2, Main Diagonal, and Anti-Diagonal sum to `M`, then `(a01, a21)` averages to
`a11` and Column 1 automatically sums to `3 * S.a11`. -/
theorem hourglass_antipodal_col1_of_four_lines (S : Square3x3) (M : ℤ)
    (hr0 : S.a00 + S.a01 + S.a02 = M) (hr2 : S.a20 + S.a21 + S.a22 = M)
    (hd0 : S.a00 + S.a11 + S.a22 = M) (hd1 : S.a02 + S.a11 + S.a20 = M) :
    S.a01 + S.a21 = 2 * S.a11 ∧ S.a01 + S.a11 + S.a21 = 3 * S.a11 :=
  ⟨by linarith, by linarith⟩

/-- Completing an hourglass to an 8-line magic square: once Row 0, Row 2, Main Diagonal, and
Anti-Diagonal equal `3 * S.a11`, `IsMagicSum S (3 * S.a11)` holds iff `a10, a12` complete Cols 0, 2. -/
theorem isMagicSum_iff_hourglass_completion (S : Square3x3)
    (hr0 : S.a00 + S.a01 + S.a02 = 3 * S.a11) (hr2 : S.a20 + S.a21 + S.a22 = 3 * S.a11)
    (hd0 : S.a00 + S.a11 + S.a22 = 3 * S.a11) (hd1 : S.a02 + S.a11 + S.a20 = 3 * S.a11) :
    IsMagicSum S (3 * S.a11) ↔
      S.a10 = 3 * S.a11 - S.a00 - S.a20 ∧ S.a12 = 3 * S.a11 - S.a02 - S.a22 := by
  constructor
  · rintro ⟨_, _, _, hc0, _, hc2, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha10, ha12⟩
    refine ⟨hr0, ?_, hr2, ?_, ?_, ?_, hd0, hd1⟩ <;> linarith

/-- In Lucas coordinates `lucasSquare C u v`, `IsSymmetricHourglassSquares` holds iff `C`, `C ± u`,
`C ± v`, and `C ± (u + v)` are all positive squares (three coupled 3-APs around `C`). -/
theorem lucas_symmetricHourglass_iff_three_coupled_aps (C u v : ℤ) :
    IsSymmetricHourglassSquares (lucasSquare C u v) ↔
      IsPosSquare C ∧
      (IsPosSquare (C - u) ∧ IsPosSquare (C + u)) ∧
      (IsPosSquare (C - v) ∧ IsPosSquare (C + v)) ∧
      (IsPosSquare (C - (u + v)) ∧ IsPosSquare (C + (u + v))) := by
  unfold IsSymmetricHourglassSquares lucasSquare
  dsimp only
  rw [show C - u - v = C - (u + v) by ring, show C + u + v = C + (u + v) by ring]
  tauto

private theorem border_cover_fin3 (i₁ j₁ i₂ j₂ : Fin 3) :
    ((i₁.1 = 0 ∧ j₁.1 = 0 ∧ i₂.1 = 2 ∧ j₂.1 = 2) ∨
     (i₁.1 = 2 ∧ j₁.1 = 2 ∧ i₂.1 = 0 ∧ j₂.1 = 0) ∨
     (i₁.1 = 0 ∧ j₁.1 = 2 ∧ i₂.1 = 2 ∧ j₂.1 = 0) ∨
     (i₁.1 = 2 ∧ j₁.1 = 0 ∧ i₂.1 = 0 ∧ j₂.1 = 2)) ∨
    (i₁.1 ≠ 0 ∧ i₂.1 ≠ 0) ∨ (i₁.1 ≠ 2 ∧ i₂.1 ≠ 2) ∨
    (j₁.1 ≠ 0 ∧ j₂.1 ≠ 0) ∨ (j₁.1 ≠ 2 ∧ j₂.1 ≠ 2) := by
  have := i₁.2; have := j₁.2; have := i₂.2; have := j₂.2
  omega

private theorem pair_ne_of_fst {a b c d : Fin 3} (h : c.1 ≠ a.1) : (a, b) ≠ (c, d) :=
  fun heq => h (congrArg (fun p => p.1.1) heq).symm

private theorem pair_ne_of_snd {a b c d : Fin 3} (h : d.1 ≠ b.1) : (a, b) ≠ (c, d) :=
  fun heq => h (congrArg (fun p => p.2.1) heq).symm

private theorem pair_eq_of_vals {a b c d : Fin 3} (h1 : a.1 = c.1) (h2 : b.1 = d.1) :
    (a, b) = (c, d) :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- **Border-Line Dichotomy**: if all cells of `S` outside at most two positions `p₁, p₂` are
positive squares, then either one of the four border lines (`Row 0, Row 2, Col 0, Col 2`) consists
entirely of positive squares, or `{p₁, p₂}` is an opposite-corner pair. -/
theorem seven_squares_border_dichotomy (S : Square3x3) (p₁ p₂ : Fin 3 × Fin 3)
    (h7 : ∀ i j : Fin 3, (i, j) ≠ p₁ → (i, j) ≠ p₂ → IsPosSquare (S.entry i j)) :
    (IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02) ∨
    (IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∨
    (IsPosSquare S.a00 ∧ IsPosSquare S.a10 ∧ IsPosSquare S.a20) ∨
    (IsPosSquare S.a02 ∧ IsPosSquare S.a12 ∧ IsPosSquare S.a22) ∨
    ((p₁ = (0, 0) ∧ p₂ = (2, 2)) ∨ (p₁ = (2, 2) ∧ p₂ = (0, 0)) ∨
     (p₁ = (0, 2) ∧ p₂ = (2, 0)) ∨ (p₁ = (2, 0) ∧ p₂ = (0, 2))) := by
  rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
  rcases border_cover_fin3 i₁ j₁ i₂ j₂ with hcorn | hr0 | hr2 | hc0 | hc2
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rcases hcorn with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inl ⟨pair_eq_of_vals a b, pair_eq_of_vals c d⟩
    · exact Or.inr (Or.inl ⟨pair_eq_of_vals a b, pair_eq_of_vals c d⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨pair_eq_of_vals a b, pair_eq_of_vals c d⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨pair_eq_of_vals a b, pair_eq_of_vals c d⟩))
  · exact Or.inl ⟨h7 0 0 (pair_ne_of_fst hr0.1) (pair_ne_of_fst hr0.2),
                  h7 0 1 (pair_ne_of_fst hr0.1) (pair_ne_of_fst hr0.2),
                  h7 0 2 (pair_ne_of_fst hr0.1) (pair_ne_of_fst hr0.2)⟩
  · exact Or.inr (Or.inl ⟨h7 2 0 (pair_ne_of_fst hr2.1) (pair_ne_of_fst hr2.2),
                          h7 2 1 (pair_ne_of_fst hr2.1) (pair_ne_of_fst hr2.2),
                          h7 2 2 (pair_ne_of_fst hr2.1) (pair_ne_of_fst hr2.2)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h7 0 0 (pair_ne_of_snd hc0.1) (pair_ne_of_snd hc0.2),
                                  h7 1 0 (pair_ne_of_snd hc0.1) (pair_ne_of_snd hc0.2),
                                  h7 2 0 (pair_ne_of_snd hc0.1) (pair_ne_of_snd hc0.2)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h7 0 2 (pair_ne_of_snd hc2.1) (pair_ne_of_snd hc2.2),
                                          h7 1 2 (pair_ne_of_snd hc2.1) (pair_ne_of_snd hc2.2),
                                          h7 2 2 (pair_ne_of_snd hc2.1) (pair_ne_of_snd hc2.2)⟩)))

/-! ## 2. Explicit Scaled Infinite 7-of-9 Magic Family `hourglassSquare` -/

/-- Positive integer scale factor `n + 1` indexing the infinite 7-of-9 magic square family. -/
def hourglassScale (n : ℕ) : ℤ := (n : ℤ) + 1

private theorem hourglassScale_sq_pos (n : ℕ) : 0 < (hourglassScale n) ^ 2 := by
  unfold hourglassScale
  have hn : (0 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith

/-- Center square root `425 * (n + 1)` of `hourglassSquare n`. -/
def hourglassRoot (n : ℕ) : ℕ := 425 * (n + 1)

/-- Center entry `(425 * (n + 1))² = 180625 * (n + 1)²` of `hourglassSquare n`. -/
def hourglassCenter (n : ℕ) : ℤ := 180625 * (hourglassScale n) ^ 2

/-- First Lucas step `138600 * (n + 1)²` of `hourglassSquare n`. -/
def hourglassU (n : ℕ) : ℤ := 138600 * (hourglassScale n) ^ 2

/-- Second Lucas step `41496 * (n + 1)²` of `hourglassSquare n`. -/
def hourglassV (n : ℕ) : ℤ := 41496 * (hourglassScale n) ^ 2

/-- Magic sum `3 * 425² * (n + 1)² = 541875 * (n + 1)²` of `hourglassSquare n`. -/
def hourglassMagicSum (n : ℕ) : ℤ := 541875 * (hourglassScale n) ^ 2

/-- **Explicit Scaled Infinite 7-of-9 Magic Family**: `hourglassSquare n` scales Bremner's
primitive 7-of-9 magic square (`n = 0`, center `425² = 180625`, `u = 138600`, `v = 41496`) by
`((n : ℤ) + 1)²`. It is primitive at `n = 0` and scaled by `(n + 1)² > 1` for every `n ≥ 1`. -/
def hourglassSquare (n : ℕ) : Square3x3 :=
  lucasSquare (hourglassCenter n) (hourglassU n) (hourglassV n)

/-- The primitive base witness (`n = 0`) of the `hourglassSquare` family. -/
def hourglassBase : Square3x3 := hourglassSquare 0

/-- Closed-form entries of `hourglassSquare n`, highlighting the 7 square roots and 2 non-squares. -/
theorem hourglassSquare_entries (n : ℕ) :
    (hourglassSquare n).a00 = (205 * hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a01 = 360721 * (hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a02 = (373 * hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a10 = (527 * hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a11 = (425 * hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a12 = (289 * hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a20 = 222121 * (hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a21 = (23 * hourglassScale n) ^ 2 ∧
    (hourglassSquare n).a22 = (565 * hourglassScale n) ^ 2 := by
  unfold hourglassSquare lucasSquare hourglassCenter hourglassU hourglassV
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Center identity connecting `hourglassSquare n` to `hourglassRoot n = 425 * (n + 1)`. -/
theorem hourglassSquare_center_eq_root_sq (n : ℕ) :
    (hourglassSquare n).a11 = (hourglassRoot n : ℤ) ^ 2 := by
  unfold hourglassSquare lucasSquare hourglassCenter hourglassScale hourglassRoot
  push_cast
  ring

/-- Bézout witness certifying global coprimality of the base (`n = 0`) Lucas parameters. -/
theorem hourglassBase_bezout :
    (-9455 : ℤ) * hourglassCenter 0 + 0 * hourglassU 0 + 41156 * hourglassV 0 = 1 := by
  unfold hourglassCenter hourglassU hourglassV hourglassScale
  ring

/-- The base square `hourglassSquare 0` (`hourglassBase`) is **primitive**: only `±1` divides all
three Lucas parameters `(hourglassCenter 0, hourglassU 0, hourglassV 0)`. -/
theorem hourglassBase_params_coprime {d : ℤ}
    (hC : d ∣ hourglassCenter 0) (_hU : d ∣ hourglassU 0) (hV : d ∣ hourglassV 0) :
    d = 1 ∨ d = -1 := by
  have hd1 : d ∣ 1 := by
    rw [← hourglassBase_bezout]
    have h1 : d ∣ (-9455 : ℤ) * hourglassCenter 0 := dvd_mul_of_dvd_right hC _
    have h2 : d ∣ (41156 : ℤ) * hourglassV 0 := dvd_mul_of_dvd_right hV _
    simpa using dvd_add h1 h2
  rcases hd1 with ⟨q, hq⟩
  by_cases hge2 : 2 ≤ d
  · by_cases hq1 : 1 ≤ q
    · linarith [show 2 ≤ d * q by nlinarith]
    · linarith [show d * q ≤ 0 by nlinarith [show q ≤ 0 by omega]]
  · by_cases hle2 : d ≤ -2
    · by_cases hq0 : 0 ≤ q
      · linarith [show d * q ≤ 0 by nlinarith]
      · linarith [show 2 ≤ d * q by nlinarith [show q ≤ -1 by omega]]
    · by_cases h0 : d = 0
      · subst h0; omega
      · omega

/-- Every entry of `hourglassSquare n` is `((n : ℤ) + 1)²` times the corresponding entry of the
primitive base `hourglassBase` (`hourglassSquare 0`); hence the family is scaled for `n ≥ 1`. -/
theorem hourglassSquare_toList_eq_scale_base (n : ℕ) :
    (hourglassSquare n).toList =
      hourglassBase.toList.map (fun x => (hourglassScale n) ^ 2 * x) := by
  unfold hourglassBase hourglassSquare Square3x3.toList lucasSquare
    hourglassCenter hourglassU hourglassV hourglassScale
  simp only [List.map_cons, List.map_nil]
  refine congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
    congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
    congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
    congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
    congrArg₂ List.cons (by ring) rfl

theorem hourglassSquare_dvd_entries (n : ℕ) :
    ∀ x ∈ (hourglassSquare n).toList, (hourglassScale n) ^ 2 ∣ x := by
  intro x hx
  rw [hourglassSquare_toList_eq_scale_base] at hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

/-! ## 3. Magic Sum, Distinctness, and Exact 7-of-9 Square Classification -/

/-- Every `hourglassSquare n` is a full 8-line magic square with sum `541875 * (n + 1)²`. -/
theorem hourglassSquare_isMagicSum (n : ℕ) :
    IsMagicSum (hourglassSquare n) (hourglassMagicSum n) := by
  have hM : hourglassMagicSum n = 3 * hourglassCenter n := by
    unfold hourglassMagicSum hourglassCenter; ring
  rw [hM]
  exact lucasSquare_isMagicSum (hourglassCenter n) (hourglassU n) (hourglassV n)

/-- All 9 entries of `hourglassSquare n` are pairwise distinct for **every `n : ℕ`**. -/
theorem hourglassSquare_allDistinct (n : ℕ) :
    AllDistinct (hourglassSquare n) := by
  unfold hourglassSquare
  rw [distinct_lucas_iff]
  unfold hourglassU hourglassV
  have hs : 0 < (hourglassScale n) ^ 2 := hourglassScale_sq_pos n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit `2 ≤ n` specialization of `hourglassSquare_allDistinct`. -/
theorem hourglassSquare_allDistinct_of_ge_two {n : ℕ} (_hn : 2 ≤ n) :
    AllDistinct (hourglassSquare n) :=
  hourglassSquare_allDistinct n

/-- All 7 designated entries (`a00, a02, a10, a11, a12, a21, a22`) of `hourglassSquare n` are
positive perfect squares (`IsPosSquare`) for every `n : ℕ`. -/
theorem hourglassSquare_seven_posSquares (n : ℕ) :
    IsPosSquare (hourglassSquare n).a00 ∧
    IsPosSquare (hourglassSquare n).a02 ∧
    IsPosSquare (hourglassSquare n).a10 ∧
    IsPosSquare (hourglassSquare n).a11 ∧
    IsPosSquare (hourglassSquare n).a12 ∧
    IsPosSquare (hourglassSquare n).a21 ∧
    IsPosSquare (hourglassSquare n).a22 := by
  rcases hourglassSquare_entries n with ⟨e00, _, e02, e10, e11, e12, _, e21, e22⟩
  have hs : 0 < (hourglassScale n) ^ 2 := hourglassScale_sq_pos n
  refine ⟨⟨by rw [e00]; linarith [show (205 * hourglassScale n) ^ 2 = 42025 * (hourglassScale n) ^ 2 by ring],
            205 * hourglassScale n, e00⟩,
          ⟨by rw [e02]; linarith [show (373 * hourglassScale n) ^ 2 = 139129 * (hourglassScale n) ^ 2 by ring],
            373 * hourglassScale n, e02⟩,
          ⟨by rw [e10]; linarith [show (527 * hourglassScale n) ^ 2 = 277729 * (hourglassScale n) ^ 2 by ring],
            527 * hourglassScale n, e10⟩,
          ⟨by rw [e11]; linarith [show (425 * hourglassScale n) ^ 2 = 180625 * (hourglassScale n) ^ 2 by ring],
            425 * hourglassScale n, e11⟩,
          ⟨by rw [e12]; linarith [show (289 * hourglassScale n) ^ 2 = 83521 * (hourglassScale n) ^ 2 by ring],
            289 * hourglassScale n, e12⟩,
          ⟨by rw [e21]; linarith [show (23 * hourglassScale n) ^ 2 = 529 * (hourglassScale n) ^ 2 by ring],
            23 * hourglassScale n, e21⟩,
          ⟨by rw [e22]; linarith [show (565 * hourglassScale n) ^ 2 = 319225 * (hourglassScale n) ^ 2 by ring],
            565 * hourglassScale n, e22⟩⟩

private theorem entries_pos_of_fields (S : Square3x3)
    (h00 : 0 < S.a00) (h01 : 0 < S.a01) (h02 : 0 < S.a02)
    (h10 : 0 < S.a10) (h11 : 0 < S.a11) (h12 : 0 < S.a12)
    (h20 : 0 < S.a20) (h21 : 0 < S.a21) (h22 : 0 < S.a22) :
    ∀ x ∈ S.toList, 0 < x := by
  unfold Square3x3.toList
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption

/-- Every entry of `hourglassSquare n` is strictly positive for all `n : ℕ`. -/
theorem hourglassSquare_entries_pos (n : ℕ) :
    ∀ x ∈ (hourglassSquare n).toList, 0 < x := by
  rcases hourglassSquare_seven_posSquares n with ⟨h00, h02, h10, h11, h12, h21, h22⟩
  rcases hourglassSquare_entries n with ⟨_, e01, _, _, _, _, e20, _, _⟩
  have hs : 0 < (hourglassScale n) ^ 2 := hourglassScale_sq_pos n
  exact entries_pos_of_fields (hourglassSquare n)
    h00.1 (by rw [e01]; linarith) h02.1 h10.1 h11.1 h12.1 (by rw [e20]; linarith) h21.1 h22.1

private theorem qnr29_zero :
    ∀ a b : Fin 29, (19 * ((a.1 * a.1) % 29)) % 29 = (b.1 * b.1) % 29 → a.1 = 0 ∧ b.1 = 0 := by
  decide

private theorem qnr23_zero :
    ∀ a b : Fin 23, (10 * ((a.1 * a.1) % 23)) % 23 = (b.1 * b.1) % 23 → a.1 = 0 ∧ b.1 = 0 := by
  decide

private theorem not_nat_sq_360721 (k : ℕ) (hk : 0 < k) :
    ∀ r : ℕ, 360721 * (k * k) ≠ r * r := by
  intro r heq
  have hmod : (19 * (((k % 29) * (k % 29)) % 29)) % 29 = ((r % 29) * (r % 29)) % 29 := by
    calc (19 * (((k % 29) * (k % 29)) % 29)) % 29
        = ((360721 % 29) * ((k * k) % 29)) % 29 := by rw [← Nat.mul_mod k k 29]
      _ = (360721 * (k * k)) % 29 := (Nat.mul_mod 360721 (k * k) 29).symm
      _ = (r * r) % 29 := by rw [heq]
      _ = ((r % 29) * (r % 29)) % 29 := Nat.mul_mod r r 29
  have hqr := qnr29_zero ⟨k % 29, Nat.mod_lt k (by decide)⟩ ⟨r % 29, Nat.mod_lt r (by decide)⟩ hmod
  dsimp only at hqr
  rcases hqr with ⟨hk0, hr0⟩
  have hk_eq : k = 29 * (k / 29) := by omega
  have hr_eq : r = 29 * (r / 29) := by omega
  have hk'_pos : 0 < k / 29 := by omega
  have hk'_lt : k / 29 < k := by omega
  have heq' : 360721 * ((k / 29) * (k / 29)) = (r / 29) * (r / 29) := by
    have hmul : 841 * (360721 * ((k / 29) * (k / 29))) = 841 * ((r / 29) * (r / 29)) := by
      calc 841 * (360721 * ((k / 29) * (k / 29)))
          = 360721 * ((29 * (k / 29)) * (29 * (k / 29))) := by ring
        _ = 360721 * (k * k) := by rw [← hk_eq]
        _ = r * r := heq
        _ = (29 * (r / 29)) * (29 * (r / 29)) := by rw [← hr_eq]
        _ = 841 * ((r / 29) * (r / 29)) := by ring
    omega
  exact not_nat_sq_360721 (k / 29) hk'_pos (r / 29) heq'
termination_by k

private theorem not_nat_sq_222121 (k : ℕ) (hk : 0 < k) :
    ∀ r : ℕ, 222121 * (k * k) ≠ r * r := by
  intro r heq
  have hmod : (10 * (((k % 23) * (k % 23)) % 23)) % 23 = ((r % 23) * (r % 23)) % 23 := by
    calc (10 * (((k % 23) * (k % 23)) % 23)) % 23
        = ((222121 % 23) * ((k * k) % 23)) % 23 := by rw [← Nat.mul_mod k k 23]
      _ = (222121 * (k * k)) % 23 := (Nat.mul_mod 222121 (k * k) 23).symm
      _ = (r * r) % 23 := by rw [heq]
      _ = ((r % 23) * (r % 23)) % 23 := Nat.mul_mod r r 23
  have hqr := qnr23_zero ⟨k % 23, Nat.mod_lt k (by decide)⟩ ⟨r % 23, Nat.mod_lt r (by decide)⟩ hmod
  dsimp only at hqr
  rcases hqr with ⟨hk0, hr0⟩
  have hk_eq : k = 23 * (k / 23) := by omega
  have hr_eq : r = 23 * (r / 23) := by omega
  have hk'_pos : 0 < k / 23 := by omega
  have hk'_lt : k / 23 < k := by omega
  have heq' : 222121 * ((k / 23) * (k / 23)) = (r / 23) * (r / 23) := by
    have hmul : 529 * (222121 * ((k / 23) * (k / 23))) = 529 * ((r / 23) * (r / 23)) := by
      calc 529 * (222121 * ((k / 23) * (k / 23)))
          = 222121 * ((23 * (k / 23)) * (23 * (k / 23))) := by ring
        _ = 222121 * (k * k) := by rw [← hk_eq]
        _ = r * r := heq
        _ = (23 * (r / 23)) * (23 * (r / 23)) := by rw [← hr_eq]
        _ = 529 * ((r / 23) * (r / 23)) := by ring
    omega
  exact not_nat_sq_222121 (k / 23) hk'_pos (r / 23) heq'
termination_by k

/-- Entry `a01 = 360721 * (n + 1)²` of `hourglassSquare n` is never a square for any `n : ℕ`. -/
theorem hourglassSquare_a01_not_square (n : ℕ) :
    ¬ IsSquareInt (hourglassSquare n).a01 := by
  rcases hourglassSquare_entries n with ⟨_, e01, _⟩
  rintro ⟨r, hr⟩
  rw [e01] at hr
  have hr2 : (r.natAbs : ℤ) * (r.natAbs : ℤ) = r ^ 2 := by
    rcases le_or_gt 0 r with hpos | hneg
    · rw [Int.natAbs_of_nonneg hpos]; ring
    · rw [show (r.natAbs : ℤ) = -r by omega]; ring
  have hz : ((360721 * ((n + 1) * (n + 1)) : ℕ) : ℤ) = ((r.natAbs * r.natAbs : ℕ) : ℤ) := by
    calc ((360721 * ((n + 1) * (n + 1)) : ℕ) : ℤ)
        = 360721 * (hourglassScale n) ^ 2 := by unfold hourglassScale; push_cast; ring
      _ = r ^ 2 := hr
      _ = (r.natAbs : ℤ) * (r.natAbs : ℤ) := hr2.symm
      _ = ((r.natAbs * r.natAbs : ℕ) : ℤ) := (Nat.cast_mul r.natAbs r.natAbs).symm
  exact not_nat_sq_360721 (n + 1) (by omega) r.natAbs (Int.ofNat.inj hz)

/-- Entry `a20 = 222121 * (n + 1)²` of `hourglassSquare n` is never a square for any `n : ℕ`. -/
theorem hourglassSquare_a20_not_square (n : ℕ) :
    ¬ IsSquareInt (hourglassSquare n).a20 := by
  rcases hourglassSquare_entries n with ⟨_, _, _, _, _, _, e20, _⟩
  rintro ⟨r, hr⟩
  rw [e20] at hr
  have hr2 : (r.natAbs : ℤ) * (r.natAbs : ℤ) = r ^ 2 := by
    rcases le_or_gt 0 r with hpos | hneg
    · rw [Int.natAbs_of_nonneg hpos]; ring
    · rw [show (r.natAbs : ℤ) = -r by omega]; ring
  have hz : ((222121 * ((n + 1) * (n + 1)) : ℕ) : ℤ) = ((r.natAbs * r.natAbs : ℕ) : ℤ) := by
    calc ((222121 * ((n + 1) * (n + 1)) : ℕ) : ℤ)
        = 222121 * (hourglassScale n) ^ 2 := by unfold hourglassScale; push_cast; ring
      _ = r ^ 2 := hr
      _ = (r.natAbs : ℤ) * (r.natAbs : ℤ) := hr2.symm
      _ = ((r.natAbs * r.natAbs : ℕ) : ℤ) := (Nat.cast_mul r.natAbs r.natAbs).symm
  exact not_nat_sq_222121 (n + 1) (by omega) r.natAbs (Int.ofNat.inj hz)

private theorem entry_pos_iff_aux (S : Square3x3)
    (h00 : IsPosSquare S.a00) (h01 : ¬ IsSquareInt S.a01) (h02 : IsPosSquare S.a02)
    (h10 : IsPosSquare S.a10) (h11 : IsPosSquare S.a11) (h12 : IsPosSquare S.a12)
    (h20 : ¬ IsSquareInt S.a20) (h21 : IsPosSquare S.a21) (h22 : IsPosSquare S.a22)
    (i j : Fin 3) :
    IsPosSquare (S.entry i j) ↔ (i, j) ≠ (0, 1) ∧ (i, j) ≠ (2, 0) := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ => exact iff_of_true h00 ⟨pair_ne_of_snd (by dsimp only; omega), pair_ne_of_fst (by dsimp only; omega)⟩
  | 0, _, 1, _ =>
      exact iff_of_false (fun h => h01 h.2)
        (fun h => h.1 (pair_eq_of_vals rfl rfl))
  | 0, _, 2, _ => exact iff_of_true h02 ⟨pair_ne_of_snd (by dsimp only; omega), pair_ne_of_fst (by dsimp only; omega)⟩
  | 1, _, 0, _ => exact iff_of_true h10 ⟨pair_ne_of_fst (by dsimp only; omega), pair_ne_of_fst (by dsimp only; omega)⟩
  | 1, _, 1, _ => exact iff_of_true h11 ⟨pair_ne_of_fst (by dsimp only; omega), pair_ne_of_fst (by dsimp only; omega)⟩
  | 1, _, 2, _ => exact iff_of_true h12 ⟨pair_ne_of_fst (by dsimp only; omega), pair_ne_of_fst (by dsimp only; omega)⟩
  | 2, _, 0, _ =>
      exact iff_of_false (fun h => h20 h.2)
        (fun h => h.2 (pair_eq_of_vals rfl rfl))
  | 2, _, 1, _ => exact iff_of_true h21 ⟨pair_ne_of_fst (by dsimp only; omega), pair_ne_of_snd (by dsimp only; omega)⟩
  | 2, _, 2, _ => exact iff_of_true h22 ⟨pair_ne_of_fst (by dsimp only; omega), pair_ne_of_snd (by dsimp only; omega)⟩

/-- Exact cell-by-cell classification for every `n : ℕ`: `(hourglassSquare n).entry i j` is a
positive square if and only if `(i, j) ∉ {(0, 1), (2, 0)}` (so **exact 7-of-9** holds for all `n`). -/
theorem hourglassSquare_entry_isPosSquare_iff (n : ℕ) (i j : Fin 3) :
    IsPosSquare ((hourglassSquare n).entry i j) ↔ (i, j) ≠ (0, 1) ∧ (i, j) ≠ (2, 0) := by
  rcases hourglassSquare_seven_posSquares n with ⟨h00, h02, h10, h11, h12, h21, h22⟩
  exact entry_pos_iff_aux (hourglassSquare n) h00 (hourglassSquare_a01_not_square n) h02
    h10 h11 h12 (hourglassSquare_a20_not_square n) h21 h22 i j

/-- No member of `hourglassSquare` is a 9-of-9 magic square of squares. -/
theorem hourglassSquare_not_isMagicSquareOfSquares (n : ℕ) :
    ¬ IsMagicSquareOfSquares (hourglassSquare n) := by
  intro h
  have ha01 := (allPositiveSquares_iff_entry (hourglassSquare n)).mp h.2.2 0 1
  exact hourglassSquare_a01_not_square n ha01.2

/-! ## 4. Strict Monotonicity, Injectivity, and Master Summary -/

/-- The center sequence `n ↦ (hourglassSquare n).a11` is strictly increasing. -/
theorem hourglassCenter_strictMono {m n : ℕ} (hmn : m < n) :
    (hourglassSquare m).a11 < (hourglassSquare n).a11 := by
  unfold hourglassSquare lucasSquare hourglassCenter hourglassScale
  dsimp only
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by omega
  have hlt : (m : ℤ) + 1 < (n : ℤ) + 1 := by omega
  nlinarith

/-- Distinct indices yield distinct magic squares: `m ≠ n → hourglassSquare m ≠ hourglassSquare n`. -/
theorem hourglassSquare_ne_of_ne {m n : ℕ} (hmn : m ≠ n) :
    hourglassSquare m ≠ hourglassSquare n := by
  intro heq
  have ha11 : (hourglassSquare m).a11 = (hourglassSquare n).a11 := congrArg Square3x3.a11 heq
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · linarith [hourglassCenter_strictMono hlt]
  · linarith [hourglassCenter_strictMono hgt]

/-- `hourglassSquare : ℕ → Square3x3` is globally injective. -/
theorem hourglassSquare_injective : Function.Injective hourglassSquare := by
  intro m n heq
  by_contra hne
  exact hourglassSquare_ne_of_ne hne heq

/-- **Master Summary Theorem**: `hourglassSquare` is an explicit infinite, globally injective
family of `3×3` magic squares (`IsMagicSum`, `AllDistinct`, all 9 entries positive) in which
**exactly 7 of the 9 entries** are positive perfect squares and the remaining 2 entries are
non-squares for every `n : ℕ`, with primitive base at `n = 0` and `(n + 1)²`-scaled members for
`n ≥ 1`. -/
theorem infinite_hourglass_seven_of_nine_family :
    Function.Injective hourglassSquare ∧
    (∀ n : ℕ, IsMagicSum (hourglassSquare n) (hourglassMagicSum n)) ∧
    (∀ n : ℕ, AllDistinct (hourglassSquare n)) ∧
    (∀ n : ℕ, ∀ x ∈ (hourglassSquare n).toList, 0 < x) ∧
    (∀ n : ℕ,
      IsPosSquare (hourglassSquare n).a00 ∧
      IsPosSquare (hourglassSquare n).a02 ∧
      IsPosSquare (hourglassSquare n).a10 ∧
      IsPosSquare (hourglassSquare n).a11 ∧
      IsPosSquare (hourglassSquare n).a12 ∧
      IsPosSquare (hourglassSquare n).a21 ∧
      IsPosSquare (hourglassSquare n).a22 ∧
      ¬ IsSquareInt (hourglassSquare n).a01 ∧
      ¬ IsSquareInt (hourglassSquare n).a20) ∧
    (∀ d : ℤ, d ∣ hourglassCenter 0 → d ∣ hourglassU 0 → d ∣ hourglassV 0 → d = 1 ∨ d = -1) ∧
    (∀ n : ℕ, ∀ x ∈ (hourglassSquare n).toList, (hourglassScale n) ^ 2 ∣ x) :=
  ⟨hourglassSquare_injective,
   hourglassSquare_isMagicSum,
   hourglassSquare_allDistinct,
   hourglassSquare_entries_pos,
   fun n =>
     let ⟨h00, h02, h10, h11, h12, h21, h22⟩ := hourglassSquare_seven_posSquares n
     ⟨h00, h02, h10, h11, h12, h21, h22,
      hourglassSquare_a01_not_square n, hourglassSquare_a20_not_square n⟩,
   fun _ hC hU hV => hourglassBase_params_coprime hC hU hV,
   hourglassSquare_dvd_entries⟩

end MagicSquared.Geometry.HourglassInfiniteFamily

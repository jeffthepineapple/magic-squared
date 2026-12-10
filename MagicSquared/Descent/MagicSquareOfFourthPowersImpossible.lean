import MagicSquared.Core.Basic
import MagicSquared.Descent.FermatDiffFourth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Impossibility of 3×3 Magic Squares of Fourth and `(4 * k)`-th Powers

While the existence of a `3 × 3` magic square of 9 distinct positive squares remains open,
raising the exponent from `2` to `4` (or any multiple `4 * k` with `1 ≤ k`) makes the problem
unconditionally impossible — in fact, not even a single non-constant 3-term arithmetic progression
of positive fourth powers exists.

## Proof Strategy

1. **Euler's fourth-power 3-AP syzygy** (`three_ap_fourth_powers_syzygy`): whenever
   `x ^ 4 + z ^ 4 = 2 * y ^ 4` in `ℤ`, eliminating `z ^ 4 = 2 * y ^ 4 - x ^ 4` yields the exact
   polynomial identity
   `(y ^ 2) ^ 4 - (x * z) ^ 4 = (y ^ 4 - x ^ 4) ^ 2`
   without any parity casework or division by `2`.
2. **No non-trivial 3-AP of fourth powers** (`no_three_ap_fourth_powers`,
   `no_nontrivial_three_ap_pos_fourth_powers`): if `x, y, z ≠ 0` and `x ^ 4 ≠ y ^ 4`, then
   `y ^ 2 ≠ 0`, `x * z ≠ 0`, and `y ^ 4 - x ^ 4 ≠ 0`, contradicting Fermat's infinite-descent
   theorem `MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42` (`a ^ 4 - b ^ 4 ≠ c ^ 2`).
3. **Magic square impossibility** (`no_magic_square_of_fourth_powers`): in any `S : Square3x3`
   with `IsMagicSum S M`, `M = 3 * S.a11` forces the main diagonal to satisfy
   `S.a00 + S.a22 = 2 * S.a11`, while `AllDistinct S` forces `S.a00 ≠ S.a11`.
4. **Exponent multiples of `4`** (`no_magic_square_of_four_mul_powers`,
   `no_magic_square_of_four_dvd_powers`): every positive `(4 * k)`-th power `r ^ (4 * k)` (`0 < r`)
   equals `(r ^ k) ^ 4` with `0 < r ^ k`, reducing immediately to `no_magic_square_of_fourth_powers`.
-/

namespace MagicSquared.Descent.MagicSquareOfFourthPowersImpossible

/-- An integer is a positive fourth power (`n = r ^ 4` for some `0 < r`). -/
def IsPosFourthPower (n : ℤ) : Prop :=
  ∃ r : ℤ, 0 < r ∧ n = r ^ 4

/-- All 9 entries of `S` are positive fourth powers. -/
def AllPositiveFourthPowers (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosFourthPower x

/-- An integer is a positive `m`-th power (`n = r ^ m` for some `0 < r`). -/
def IsPosPower (m : ℕ) (n : ℤ) : Prop :=
  ∃ r : ℤ, 0 < r ∧ n = r ^ m

/-- All 9 entries of `S` are positive `m`-th powers. -/
def AllPositivePowers (m : ℕ) (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosPower m x

/-- Named predicate for a `3 × 3` magic square of 9 distinct positive fourth powers. -/
def IsMagicSquareOfFourthPowers (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S

theorem isPosFourthPower_iff_isPosPower_four (n : ℤ) :
    IsPosFourthPower n ↔ IsPosPower 4 n :=
  Iff.rfl

theorem allPositiveFourthPowers_iff_allPositivePowers_four (S : Square3x3) :
    AllPositiveFourthPowers S ↔ AllPositivePowers 4 S :=
  Iff.rfl

/-- Every positive fourth power is strictly positive. -/
theorem isPosFourthPower_pos {n : ℤ} (h : IsPosFourthPower n) : 0 < n := by
  rcases h with ⟨r, hr, rfl⟩
  exact pow_pos hr 4

/-- Every positive fourth power is a positive square (`r ^ 4 = (r ^ 2) ^ 2`). -/
theorem isPosFourthPower_imp_isPosSquare {n : ℤ} (h : IsPosFourthPower n) : IsPosSquare n := by
  rcases h with ⟨r, hr, rfl⟩
  exact ⟨pow_pos hr 4, r ^ 2, by ring⟩

/-- Entrywise lifting from positive fourth powers to positive squares. -/
theorem allPositiveFourthPowers_imp_allPositiveSquares {S : Square3x3}
    (h : AllPositiveFourthPowers S) : AllPositiveSquares S :=
  fun x hx => isPosFourthPower_imp_isPosSquare (h x hx)

/-- Every `3 × 3` magic square of distinct positive fourth powers would in particular be a
`3 × 3` magic square of distinct positive squares. -/
theorem isMagicSquareOfFourthPowers_imp_isMagicSquareOfSquares {S : Square3x3}
    (h : IsMagicSquareOfFourthPowers S) : IsMagicSquareOfSquares S :=
  ⟨h.1, h.2.1, allPositiveFourthPowers_imp_allPositiveSquares h.2.2⟩

/-- Every positive `(4 * k)`-th power is a positive fourth power via `r ^ (4 * k) = (r ^ k) ^ 4`. -/
theorem isPosPower_four_mul_imp_isPosFourthPower (k : ℕ) {n : ℤ}
    (h : IsPosPower (4 * k) n) : IsPosFourthPower n := by
  rcases h with ⟨r, hr, rfl⟩
  refine ⟨r ^ k, pow_pos hr k, ?_⟩
  rw [mul_comm, pow_mul]

/-- Entrywise reduction from positive `(4 * k)`-th powers to positive fourth powers. -/
theorem allPositivePowers_four_mul_imp_allPositiveFourthPowers (k : ℕ) {S : Square3x3}
    (h : AllPositivePowers (4 * k) S) : AllPositiveFourthPowers S :=
  fun x hx => isPosPower_four_mul_imp_isPosFourthPower k (h x hx)

/-- Euler's syzygy for 3-term arithmetic progressions of fourth powers:
if `x ^ 4 + z ^ 4 = 2 * y ^ 4`, then `(y ^ 2) ^ 4 - (x * z) ^ 4 = (y ^ 4 - x ^ 4) ^ 2`. -/
theorem three_ap_fourth_powers_syzygy (x y z : ℤ) (h : x ^ 4 + z ^ 4 = 2 * y ^ 4) :
    (y ^ 2) ^ 4 - (x * z) ^ 4 = (y ^ 4 - x ^ 4) ^ 2 := by
  have hz : z ^ 4 = 2 * y ^ 4 - x ^ 4 := by linarith
  calc
    (y ^ 2) ^ 4 - (x * z) ^ 4 = y ^ 8 - x ^ 4 * z ^ 4 := by ring
    _ = y ^ 8 - x ^ 4 * (2 * y ^ 4 - x ^ 4) := by rw [hz]
    _ = (y ^ 4 - x ^ 4) ^ 2 := by ring

/-- No three nonzero integers `x, y, z` with `x ^ 4 ≠ y ^ 4` satisfy `x ^ 4 + z ^ 4 = 2 * y ^ 4`. -/
theorem no_three_ap_fourth_powers (x y z : ℤ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ^ 4 ≠ y ^ 4) :
    x ^ 4 + z ^ 4 ≠ 2 * y ^ 4 := by
  intro hap
  have ha : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hb : x * z ≠ 0 := mul_ne_zero hx hz
  have hc : y ^ 4 - x ^ 4 ≠ 0 := sub_ne_zero.mpr hxy.symm
  exact MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42
    (y ^ 2) (x * z) (y ^ 4 - x ^ 4) ha hb hc
    (three_ap_fourth_powers_syzygy x y z hap)

/-- No non-constant 3-term arithmetic progression of positive fourth powers exists (`a ≠ b`). -/
theorem no_nontrivial_three_ap_pos_fourth_powers {a b c : ℤ}
    (ha : IsPosFourthPower a) (hb : IsPosFourthPower b) (hc : IsPosFourthPower c)
    (hab : a ≠ b) :
    a + c ≠ 2 * b := by
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  rcases hc with ⟨z, hz, rfl⟩
  exact no_three_ap_fourth_powers x y z hx.ne' hy.ne' hz.ne' hab

/-- Variant with endpoint distinctness `a ≠ c`: no three positive fourth powers with `a ≠ c`
can satisfy `a + c = 2 * b`. -/
theorem no_three_ap_pos_fourth_powers_of_endpoints_ne {a b c : ℤ}
    (ha : IsPosFourthPower a) (hb : IsPosFourthPower b) (hc : IsPosFourthPower c)
    (hac : a ≠ c) :
    a + c ≠ 2 * b := by
  intro hap
  have hab : a ≠ b := by
    intro heq
    apply hac
    linarith
  exact no_nontrivial_three_ap_pos_fourth_powers ha hb hc hab hap

private theorem a00_ne_a11_of_allDistinct {S : Square3x3} (h : AllDistinct S) :
    S.a00 ≠ S.a11 := by
  unfold AllDistinct Square3x3.toList at h
  rw [List.nodup_cons] at h
  intro heq
  exact h.1 (by simp [heq])

/-- **Impossibility of a 3×3 Magic Square of Fourth Powers.**
There does not exist a `3 × 3` magic square of 9 pairwise distinct positive fourth powers. -/
theorem no_magic_square_of_fourth_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S := by
  rintro ⟨S, ⟨M, hM⟩, hdist, hall⟩
  have hM_eq : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  have hd0 : S.a00 + S.a11 + S.a22 = M := hM.2.2.2.2.2.2.1
  have hap : S.a00 + S.a22 = 2 * S.a11 := by linarith
  have hne : S.a00 ≠ S.a11 := a00_ne_a11_of_allDistinct hdist
  exact no_nontrivial_three_ap_pos_fourth_powers
    (hall S.a00 (by simp [Square3x3.toList]))
    (hall S.a11 (by simp [Square3x3.toList]))
    (hall S.a22 (by simp [Square3x3.toList]))
    hne hap

/-- Bundled-predicate alias of `no_magic_square_of_fourth_powers`. -/
theorem no_magic_square_of_fourth_powers_pred :
    ¬ ∃ S : Square3x3, IsMagicSquareOfFourthPowers S :=
  no_magic_square_of_fourth_powers

/-- **Impossibility of a 3×3 Magic Square of `(4 * k)`-th Powers.**
For every `k : ℕ` with `1 ≤ k`, there does not exist a `3 × 3` magic square of 9 pairwise
distinct positive `(4 * k)`-th powers. -/
theorem no_magic_square_of_four_mul_powers (k : ℕ) (_hk : 1 ≤ k) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (4 * k) S := by
  rintro ⟨S, hM, hdist, hall⟩
  exact no_magic_square_of_fourth_powers
    ⟨S, hM, hdist, allPositivePowers_four_mul_imp_allPositiveFourthPowers k hall⟩

/-- Divisibility form: for every exponent `m : ℕ` divisible by `4` (`4 ∣ m`), no `3 × 3` magic
square of 9 distinct positive `m`-th powers exists. -/
theorem no_magic_square_of_four_dvd_powers {m : ℕ} (hdvd : 4 ∣ m) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S := by
  rcases hdvd with ⟨k, rfl⟩
  rintro ⟨S, hM, hdist, hall⟩
  exact no_magic_square_of_fourth_powers
    ⟨S, hM, hdist, allPositivePowers_four_mul_imp_allPositiveFourthPowers k hall⟩

end MagicSquared.Descent.MagicSquareOfFourthPowersImpossible

export MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
  (IsPosFourthPower AllPositiveFourthPowers IsPosPower AllPositivePowers
   IsMagicSquareOfFourthPowers
   no_magic_square_of_fourth_powers no_magic_square_of_four_mul_powers)

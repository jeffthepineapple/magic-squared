import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import MagicSquared.Literature.SmallTwoPrimeExclusions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Morgenstern–Bremner 7-of-9 Magic Square Theory, Obstructions, and Parametric Witnesses

1. **Hourglass `7-of-9` Magic Squares (`IsHourglassSevenSquares`, Buell 1999 & Morgenstern)**:
   Row 0, Row 2, and Center (`[a00, a01, a02, a11, a20, a21, a22]`) are positive squares.
   - Any 5-line magic hourglass uniquely extends to an 8-line `IsMagicSum` square (`M = 3 * S.a11`).
   - Equivalence with three ordered Pythagorean pairs on `c` satisfying `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`,
     excluding all six small two-prime centers `c ∈ {65, 85, 145, 185, 205, 221}`.
2. **Opposite-Corner-Missing `7-of-9` Magic Squares (`IsCornerMissingSevenSquares`)**:
   `[a01, a02, a10, a11, a12, a20, a21]` are positive squares; all 9 entries are unconditionally
   positive (`2 * a00 = a12 + a21`, `2 * a22 = a01 + a10`), and `c ∈ {65, 85, 145, 185, 205, 221}`
   are excluded via `checkAreasCornerFree`.
3. **Bremner's 4-Parameter Surface Family (`bremnerParamSquare`) & Primitive Witnesses**:
   - Polynomial 7-square theorem `bremnerParamSquare_seven_squares` over `ℤ`.
   - Three entry-coprime (`IsEntryPrimitive`) all-positive distinct magic square witnesses:
     `bremnerCornerMissingOrbitSquare` (`7-of-9`, missing corner `a00` & edge `a12`, `M = 541875`),
     `morgensternSixHourglassSquare` (`6-of-9` inside hourglass, `c = 845, M = 2142075`), and
     `morgensternSixCornerMissingSquare` (`6-of-9` inside corner-missing, `c = 65, M = 12675`).
   *(Existence of full 7-of-9 positive distinct magic squares in the hourglass and opposite-corner-
   missing configurations remains open in the literature; see Buell 1999 & Boyer's Multimagie.)*
-/

namespace MagicSquared.Literature.MorgensternBremnerParam

open MagicSquared.Literature.SmallTwoPrimeExclusions

/-- Greatest common divisor of the absolute values of all 9 entries of `S`. -/
def gcdEntries9 (S : Square3x3) : ℕ :=
  S.a00.natAbs.gcd (S.a01.natAbs.gcd (S.a02.natAbs.gcd (S.a10.natAbs.gcd
    (S.a11.natAbs.gcd (S.a12.natAbs.gcd (S.a20.natAbs.gcd (S.a21.natAbs.gcd S.a22.natAbs)))))))

/-- Entry-level primitivity for general `3×3` integer magic squares (`gcdEntries9 S = 1`). -/
def IsEntryPrimitive (S : Square3x3) : Prop := gcdEntries9 S = 1

/-- Every common natural divisor of all 9 entries of an `IsEntryPrimitive` square equals `1`. -/
theorem eq_one_of_isEntryPrimitive_of_dvd_all {S : Square3x3} (hprim : IsEntryPrimitive S)
    {d : ℕ} (hd : ∀ x ∈ S.toList, (d : ℤ) ∣ x) : d = 1 := by
  have hdvd : ∀ x : ℤ, (d : ℤ) ∣ x → d ∣ x.natAbs := fun x hx => Int.ofNat_dvd_left.mp hx
  have hg : d ∣ gcdEntries9 S :=
    Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
    (Nat.dvd_gcd (hdvd _ (hd _ (by simp [Square3x3.toList])))
      (hdvd _ (hd _ (by simp [Square3x3.toList]))))))))))
  rw [hprim] at hg
  exact Nat.eq_one_of_dvd_one hg

private theorem isEntryPrimitive_of_bezout_a10_a11 {S : Square3x3} {u v : ℤ}
    (hb : u * S.a10 + v * S.a11 = 1) : IsEntryPrimitive S := by
  unfold IsEntryPrimitive; set g := gcdEntries9 S
  have hg4 : g ∣ S.a10.natAbs.gcd (S.a11.natAbs.gcd
      (S.a12.natAbs.gcd (S.a20.natAbs.gcd (S.a21.natAbs.gcd S.a22.natAbs)))) :=
    (Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have h10 : (g : ℤ) ∣ S.a10 := Int.ofNat_dvd_left.mpr (hg4.trans (Nat.gcd_dvd_left _ _))
  have h11 : (g : ℤ) ∣ S.a11 :=
    Int.ofNat_dvd_left.mpr (hg4.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
  exact Nat.eq_one_of_dvd_one
    (Int.ofNat_dvd_left.mp (hb ▸ dvd_add (dvd_mul_of_dvd_right h10 u) (dvd_mul_of_dvd_right h11 v)))

private theorem isEntryPrimitive_of_bezout_a01_a11 {S : Square3x3} {u v : ℤ}
    (hb : u * S.a01 + v * S.a11 = 1) : IsEntryPrimitive S := by
  unfold IsEntryPrimitive; set g := gcdEntries9 S
  have hg1 : g ∣ S.a01.natAbs.gcd (S.a02.natAbs.gcd (S.a10.natAbs.gcd
      (S.a11.natAbs.gcd (S.a12.natAbs.gcd (S.a20.natAbs.gcd (S.a21.natAbs.gcd S.a22.natAbs)))))) :=
    Nat.gcd_dvd_right _ _
  have h01 : (g : ℤ) ∣ S.a01 := Int.ofNat_dvd_left.mpr (hg1.trans (Nat.gcd_dvd_left _ _))
  have h11 : (g : ℤ) ∣ S.a11 := Int.ofNat_dvd_left.mpr
    (hg1.trans ((Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_right _ _).trans
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))))
  exact Nat.eq_one_of_dvd_one
    (Int.ofNat_dvd_left.mp (hb ▸ dvd_add (dvd_mul_of_dvd_right h01 u) (dvd_mul_of_dvd_right h11 v)))

/-- Hourglass `7-of-9` square predicate: Row 0, Center, and Row 2 satisfy `IsPosSquare`. -/
def IsHourglassSevenSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
  IsPosSquare S.a11 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧ IsPosSquare S.a22

/-- Opposite-corner-missing `7-of-9` square predicate (`[a01, a02, a10, a11, a12, a20, a21]`). -/
def IsCornerMissingSevenSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧ IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧
  IsPosSquare S.a12 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a21

/-- Five-line hourglass sum predicate (Row 0, Row 2, Col 1, and both main diagonals equal `M`). -/
def IsHourglassFiveLines (S : Square3x3) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 = M ∧ S.a20 + S.a21 + S.a22 = M ∧
  S.a01 + S.a11 + S.a21 = M ∧ S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 = M

/-- Buell's Magic Hourglass Extension Theorem: any 5-line magic hourglass forces `M = 3 * S.a11`
and uniquely extends to a full 8-line `IsMagicSum` square preserving all 7 hourglass cells. -/
theorem hourglass_five_lines_extend_to_magic (S : Square3x3) (M : ℤ)
    (h5 : IsHourglassFiveLines S M) :
    M = 3 * S.a11 ∧
    IsMagicSum { S with a10 := M - S.a00 - S.a20, a12 := M - S.a02 - S.a22 } M := by
  rcases h5 with ⟨hr0, hr2, hc1, hd0, hd1⟩
  exact ⟨by linarith, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> linarith⟩

private theorem sq_pos_of_pos {x : ℤ} (hx : 0 < x) : 0 < x ^ 2 := by nlinarith

private theorem sub_pos_of_lt {p q : ℕ} (hpq : p < q) : 0 < (q : ℤ) - p := by omega

private theorem two_mul_pos {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    0 < 2 * (p : ℤ) * q := by
  have hpz : (0 : ℤ) < p := by omega
  have hqz : (p : ℤ) < q := by omega
  nlinarith

private theorem lucas_pair_ne {c2 x y d : ℤ} (hx : x = c2 - d) (hy : y = c2 + d) (hd : d ≠ 0) :
    x ≠ y := by omega

private theorem abs_ne_abs_of_ne {x y : ℤ} (h1 : x ≠ y) (h2 : x ≠ -y) : |x| ≠ |y| := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; omega
  · rw [abs_of_nonneg hx, abs_of_neg hy]; omega
  · rw [abs_of_neg hx, abs_of_nonneg hy]; omega
  · rw [abs_of_neg hx, abs_of_neg hy]; omega

private theorem abs_two_mul (v : ℤ) : |2 * v| = 2 * |v| := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg (by omega), abs_of_nonneg hv]
  · rw [abs_of_neg (by omega), abs_of_neg hv]; ring

private theorem abs_add_triotomy (x y : ℤ) :
    |x + y| = |x| + |y| ∨ |x| = |y| + |x + y| ∨ |y| = |x| + |x + y| := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · left; rw [abs_of_nonneg (by omega), abs_of_nonneg hx, abs_of_nonneg hy]
  · rcases le_or_gt 0 (x + y) with hxy | hxy
    · right; left; rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_nonneg hxy]; ring
    · right; right; rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_neg hxy]; ring
  · rcases le_or_gt 0 (x + y) with hxy | hxy
    · right; right; rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hxy]; ring
    · right; left; rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_neg hxy]; ring
  · left; rw [abs_of_neg (by omega), abs_of_neg hx, abs_of_neg hy]; ring

private theorem nat_prod_ne_of_two_int_ne {x₁ y₁ x₂ y₂ : ℕ}
    (hne : 2 * (x₁ : ℤ) * y₁ ≠ 2 * (x₂ : ℤ) * y₂) : x₁ * y₁ ≠ x₂ * y₂ := by
  intro heq; apply hne
  have hz : ((x₁ * y₁ : ℕ) : ℤ) = ((x₂ * y₂ : ℕ) : ℤ) := congrArg Nat.cast heq
  push_cast at hz; linarith

private theorem nat_prod_sum_of_two_int_sum {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hz : 2 * (a₃ : ℤ) * b₃ = 2 * (a₁ : ℤ) * b₁ + 2 * (a₂ : ℤ) * b₂) :
    a₃ * b₃ = a₁ * b₁ + a₂ * b₂ := by
  apply Nat.cast_injective (R := ℤ); push_cast; linarith

private theorem nat_prod_ap_of_two_int_ap {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hz : 2 * (a₂ : ℤ) * b₂ + 2 * (a₃ : ℤ) * b₃ = 2 * (2 * (a₁ : ℤ) * b₁)) :
    a₂ * b₂ + a₃ * b₃ = 2 * (a₁ * b₁) := by
  apply Nat.cast_injective (R := ℤ); push_cast; linarith

private theorem nat_prod_diff_of_two_int_diff {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hz : 2 * (a₂ : ℤ) * b₂ = 2 * (a₃ : ℤ) * b₃ + 2 * (2 * (a₁ : ℤ) * b₁)) :
    a₂ * b₂ = a₃ * b₃ + 2 * (a₁ * b₁) := by
  apply Nat.cast_injective (R := ℤ); push_cast; linarith

private theorem distinct_lucas_of_two_mul_ne (C : ℤ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hno2a : a ≠ 2 * b) (hno2b : b ≠ 2 * a) :
    AllDistinct (lucasSquare C (2 * (a : ℤ)) (2 * (b : ℤ))) := by
  rw [distinct_lucas_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem lucasSquare_entries_pos {C u v : ℤ}
    (hu : 0 < u) (hv : 0 < v) (h21 : 0 < C - u - v) :
    ∀ x ∈ (lucasSquare C u v).toList, 0 < x := by
  unfold Square3x3.toList lucasSquare
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> linarith

/-- Every hourglass `7-of-9` magic square with `AllDistinct` and center `c²` (`0 < c`) yields
three ordered positive Pythagorean pairs on `c` satisfying `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`. -/
theorem hourglass_gives_three_pythagorean_sum (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (p₁ * q₁ ≠ p₂ * q₂ ∧ p₁ * q₁ ≠ p₃ * q₃ ∧ p₂ * q₂ ≠ p₃ * q₃) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ := by
  rcases hM with ⟨M, hmagic⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hmagic).2
  generalize hu_def : S.a22 - S.a11 = u
  generalize hv_def : S.a20 - S.a11 = v
  rw [hu_def, hv_def] at hS
  have hdl : AllDistinct (lucasSquare S.a11 u v) := hS ▸ hd
  rcases (distinct_lucas_iff S.a11 u v).mp hdl with ⟨hu0, hv0, huv, hunv, _, hun2v, _, hvn2u⟩
  rcases hhg with ⟨hq00, hq01, hq02, _, hq20, hq21, hq22⟩
  have he00 : S.a00 = (c : ℤ) ^ 2 - u := by conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
  have he22 : S.a22 = (c : ℤ) ^ 2 + u := by conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
  have he02 : S.a02 = (c : ℤ) ^ 2 - v := by conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
  have he20 : S.a20 = (c : ℤ) ^ 2 + v := by conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
  have he21 : S.a21 = (c : ℤ) ^ 2 - (u + v) := by
    conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
    ring
  have he01 : S.a01 = (c : ℤ) ^ 2 + (u + v) := by
    conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
    ring
  have huv_ne0 : u + v ≠ 0 := fun h => hunv (by linarith)
  obtain ⟨a₁, b₁, ha1, hb1, hc1, hs1⟩ :=
    pythagorean_of_pair c hc S.a00 S.a22 (by linarith) hq00 hq22 (lucas_pair_ne he00 he22 hu0)
  obtain ⟨a₂, b₂, ha2, hb2, hc2, hs2⟩ :=
    pythagorean_of_pair c hc S.a02 S.a20 (by linarith) hq02 hq20 (lucas_pair_ne he02 he20 hv0)
  obtain ⟨a₃, b₃, ha3, hb3, hc3, hs3⟩ :=
    pythagorean_of_pair c hc S.a21 S.a01 (by linarith) hq21 hq01 (lucas_pair_ne he21 he01 huv_ne0)
  have habs1 : 2 * (a₁ : ℤ) * b₁ = |u| := by
    have : S.a00 - (c : ℤ) ^ 2 = -u := by linarith
    rw [this, abs_neg] at hs1; exact hs1
  have habs2 : 2 * (a₂ : ℤ) * b₂ = |v| := by
    have : S.a02 - (c : ℤ) ^ 2 = -v := by linarith
    rw [this, abs_neg] at hs2; exact hs2
  have habs3 : 2 * (a₃ : ℤ) * b₃ = |u + v| := by
    have : S.a21 - (c : ℤ) ^ 2 = -(u + v) := by linarith
    rw [this, abs_neg] at hs3; exact hs3
  have d12 : |u| ≠ |v| := abs_ne_abs_of_ne huv hunv
  have d13 : |u| ≠ |u + v| :=
    abs_ne_abs_of_ne (fun h => hv0 (by linarith)) (fun h => hvn2u (by linarith))
  have d23 : |v| ≠ |u + v| :=
    abs_ne_abs_of_ne (fun h => hu0 (by linarith)) (fun h => hun2v (by linarith))
  have ne12 : a₁ * b₁ ≠ a₂ * b₂ := nat_prod_ne_of_two_int_ne (by rw [habs1, habs2]; exact d12)
  have ne13 : a₁ * b₁ ≠ a₃ * b₃ := nat_prod_ne_of_two_int_ne (by rw [habs1, habs3]; exact d13)
  have ne23 : a₂ * b₂ ≠ a₃ * b₃ := nat_prod_ne_of_two_int_ne (by rw [habs2, habs3]; exact d23)
  rcases abs_add_triotomy u v with hsum | hsum | hsum
  · exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, ⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩, ⟨ha3, hb3, hc3⟩,
      ⟨ne12, ne13, ne23⟩, nat_prod_sum_of_two_int_sum (by rw [habs3, habs1, habs2, hsum])⟩
  · exact ⟨a₂, b₂, a₃, b₃, a₁, b₁, ⟨ha2, hb2, hc2⟩, ⟨ha3, hb3, hc3⟩, ⟨ha1, hb1, hc1⟩,
      ⟨ne23, ne12.symm, ne13.symm⟩, nat_prod_sum_of_two_int_sum (by rw [habs1, habs2, habs3, hsum])⟩
  · exact ⟨a₁, b₁, a₃, b₃, a₂, b₂, ⟨ha1, hb1, hc1⟩, ⟨ha3, hb3, hc3⟩, ⟨ha2, hb2, hc2⟩,
      ⟨ne13, ne12, ne23.symm⟩, nat_prod_sum_of_two_int_sum (by rw [habs2, habs1, habs3, hsum])⟩

/-- Converse Morgenstern–Buell construction from `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`. -/
theorem hourglass_of_three_pythagorean_sum {c p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hc : 0 < c)
    (ht1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (ht2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (ht3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2)
    (hne : p₁ * q₁ ≠ p₂ * q₂) (hno2a : p₁ * q₁ ≠ 2 * (p₂ * q₂)) (hno2b : p₂ * q₂ ≠ 2 * (p₁ * q₁))
    (hsum : p₃ * q₃ = p₁ * q₁ + p₂ * q₂) :
    let S := lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * q₁) (2 * (p₂ : ℤ) * q₂)
    IsMagicSum S (3 * (c : ℤ) ^ 2) ∧ AllDistinct S ∧
    (∀ x ∈ S.toList, 0 < x) ∧ IsHourglassSevenSquares S := by
  rcases ht1 with ⟨hp1, hpq1, hc1⟩; rcases ht2 with ⟨hp2, hpq2, hc2⟩; rcases ht3 with ⟨hp3, hpq3, hc3⟩
  dsimp only
  set C : ℤ := (c : ℤ) ^ 2; set u : ℤ := 2 * (p₁ : ℤ) * q₁; set v : ℤ := 2 * (p₂ : ℤ) * q₂
  have hc1z : (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 = C := by
    have h := congrArg (Nat.cast (R := ℤ)) hc1; push_cast at h; exact h
  have hc2z : (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 = C := by
    have h := congrArg (Nat.cast (R := ℤ)) hc2; push_cast at h; exact h
  have hc3z : (p₃ : ℤ) ^ 2 + (q₃ : ℤ) ^ 2 = C := by
    have h := congrArg (Nat.cast (R := ℤ)) hc3; push_cast at h; exact h
  have hsumz : u + v = 2 * (p₃ : ℤ) * q₃ := by
    have h := congrArg (Nat.cast (R := ℤ)) hsum; push_cast at h; dsimp [u, v]; linarith
  have hu_pos : 0 < u := two_mul_pos hp1 hpq1
  have hv_pos : 0 < v := two_mul_pos hp2 hpq2
  have h00_sq : C - u = ((q₁ : ℤ) - p₁) ^ 2 := by
    have : ((q₁ : ℤ) - p₁) ^ 2 = (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 - u := by dsimp [u]; ring
    linarith
  have h22_sq : C + u = ((q₁ : ℤ) + p₁) ^ 2 := by
    have : ((q₁ : ℤ) + p₁) ^ 2 = (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 + u := by dsimp [u]; ring
    linarith
  have h02_sq : C - v = ((q₂ : ℤ) - p₂) ^ 2 := by
    have : ((q₂ : ℤ) - p₂) ^ 2 = (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 - v := by dsimp [v]; ring
    linarith
  have h20_sq : C + v = ((q₂ : ℤ) + p₂) ^ 2 := by
    have : ((q₂ : ℤ) + p₂) ^ 2 = (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 + v := by dsimp [v]; ring
    linarith
  have h21_sq : C - u - v = ((q₃ : ℤ) - p₃) ^ 2 := by
    have : ((q₃ : ℤ) - p₃) ^ 2 = (p₃ : ℤ) ^ 2 + (q₃ : ℤ) ^ 2 - 2 * (p₃ : ℤ) * q₃ := by ring
    linarith
  have h01_sq : C + u + v = ((q₃ : ℤ) + p₃) ^ 2 := by
    have : ((q₃ : ℤ) + p₃) ^ 2 = (p₃ : ℤ) ^ 2 + (q₃ : ℤ) ^ 2 + 2 * (p₃ : ℤ) * q₃ := by ring
    linarith
  have h21_pos : 0 < C - u - v := h21_sq ▸ sq_pos_of_pos (sub_pos_of_lt hpq3)
  have hC_pos : 0 < C := sq_pos_of_pos (Int.ofNat_pos.mpr hc)
  have hall_pos := lucasSquare_entries_pos hu_pos hv_pos h21_pos
  have hdist : AllDistinct (lucasSquare C u v) := by
    have hu_eq : u = 2 * ((p₁ * q₁ : ℕ) : ℤ) := by dsimp [u]; push_cast; ring
    have hv_eq : v = 2 * ((p₂ * q₂ : ℕ) : ℤ) := by dsimp [v]; push_cast; ring
    rw [hu_eq, hv_eq]
    exact distinct_lucas_of_two_mul_ne C (Nat.mul_pos hp1 (lt_trans hp1 hpq1))
      (Nat.mul_pos hp2 (lt_trans hp2 hpq2)) hne hno2a hno2b
  refine ⟨lucasSquare_isMagicSum C u v, hdist, hall_pos, ?_⟩
  refine ⟨⟨by dsimp [lucasSquare]; linarith, _, h00_sq⟩,
    ⟨by dsimp [lucasSquare]; linarith, _, h01_sq⟩,
    ⟨by dsimp [lucasSquare]; linarith, _, h02_sq⟩,
    ⟨hC_pos, c, rfl⟩,
    ⟨by dsimp [lucasSquare]; linarith, _, h20_sq⟩,
    ⟨h21_pos, _, h21_sq⟩,
    ⟨by dsimp [lucasSquare]; linarith, _, h22_sq⟩⟩

/-- Unconditional positivity of all 9 entries for any opposite-corner-missing `7-of-9` magic square. -/
theorem cornerMissing_all_entries_pos (S : Square3x3) (M : ℤ) (hM : IsMagicSum S M)
    (hcm : IsCornerMissingSevenSquares S) : ∀ x ∈ S.toList, 0 < x := by
  rcases hM with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  rcases hcm with ⟨⟨h01, _⟩, ⟨h02, _⟩, ⟨h10, _⟩, ⟨h11, _⟩, ⟨h12, _⟩, ⟨h20, _⟩, ⟨h21, _⟩⟩
  unfold Square3x3.toList
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> linarith

/-- Every opposite-corner-missing `7-of-9` magic square with `AllDistinct` and center `c²` (`0 < c`)
yields three ordered Pythagorean pairs satisfying `p₂*q₂ + p₃*q₃ = 2*(p₁*q₁)` or `p₂*q₂ = p₃*q₃ + 2*(p₁*q₁)`. -/
theorem cornerMissing_gives_three_pythagorean_relation (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hcm : IsCornerMissingSevenSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (p₁ * q₁ ≠ p₂ * q₂ ∧ p₁ * q₁ ≠ p₃ * q₃ ∧ p₂ * q₂ ≠ p₃ * q₃) ∧
      (p₂ * q₂ + p₃ * q₃ = 2 * (p₁ * q₁) ∨ p₂ * q₂ = p₃ * q₃ + 2 * (p₁ * q₁)) := by
  rcases hM with ⟨M, hmagic⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hmagic).2
  generalize hu_def : S.a22 - S.a11 = u
  generalize hv_def : S.a20 - S.a11 = v
  rw [hu_def, hv_def] at hS
  have hdl : AllDistinct (lucasSquare S.a11 u v) := hS ▸ hd
  rcases (distinct_lucas_iff S.a11 u v).mp hdl with ⟨hu0, hv0, huv, hunv, hu2v, hun2v, _, _⟩
  rcases hcm with ⟨hq01, hq02, hq10, _, hq12, hq20, hq21⟩
  have he02 : S.a02 = (c : ℤ) ^ 2 - v := by conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
  have he20 : S.a20 = (c : ℤ) ^ 2 + v := by conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
  have he21 : S.a21 = (c : ℤ) ^ 2 - (u + v) := by
    conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
    ring
  have he01 : S.a01 = (c : ℤ) ^ 2 + (u + v) := by
    conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
    ring
  have he12 : S.a12 = (c : ℤ) ^ 2 - (u - v) := by
    conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
    ring
  have he10 : S.a10 = (c : ℤ) ^ 2 + (u - v) := by
    conv_lhs => rw [hS]; dsimp [lucasSquare]; rw [hcen]
    ring
  have huv_ne0 : u + v ≠ 0 := fun h => hunv (by linarith)
  have humv_ne0 : u - v ≠ 0 := fun h => huv (by linarith)
  obtain ⟨a₁, b₁, ha1, hb1, hc1, hs1⟩ :=
    pythagorean_of_pair c hc S.a02 S.a20 (by linarith) hq02 hq20 (lucas_pair_ne he02 he20 hv0)
  obtain ⟨a₂, b₂, ha2, hb2, hc2, hs2⟩ :=
    pythagorean_of_pair c hc S.a21 S.a01 (by linarith) hq21 hq01 (lucas_pair_ne he21 he01 huv_ne0)
  obtain ⟨a₃, b₃, ha3, hb3, hc3, hs3⟩ :=
    pythagorean_of_pair c hc S.a12 S.a10 (by linarith) hq12 hq10 (lucas_pair_ne he12 he10 humv_ne0)
  have habs1 : 2 * (a₁ : ℤ) * b₁ = |v| := by
    have : S.a02 - (c : ℤ) ^ 2 = -v := by linarith
    rw [this, abs_neg] at hs1; exact hs1
  have habs2 : 2 * (a₂ : ℤ) * b₂ = |u + v| := by
    have : S.a21 - (c : ℤ) ^ 2 = -(u + v) := by linarith
    rw [this, abs_neg] at hs2; exact hs2
  have habs3 : 2 * (a₃ : ℤ) * b₃ = |u - v| := by
    have : S.a12 - (c : ℤ) ^ 2 = -(u - v) := by linarith
    rw [this, abs_neg] at hs3; exact hs3
  have d12 : |v| ≠ |u + v| :=
    abs_ne_abs_of_ne (fun h => hu0 (by linarith)) (fun h => hun2v (by linarith))
  have d13 : |v| ≠ |u - v| :=
    abs_ne_abs_of_ne (fun h => hu2v (by linarith)) (fun h => hu0 (by linarith))
  have d23 : |u + v| ≠ |u - v| :=
    abs_ne_abs_of_ne (fun h => hv0 (by linarith)) (fun h => hu0 (by linarith))
  have ne12 : a₁ * b₁ ≠ a₂ * b₂ := nat_prod_ne_of_two_int_ne (by rw [habs1, habs2]; exact d12)
  have ne13 : a₁ * b₁ ≠ a₃ * b₃ := nat_prod_ne_of_two_int_ne (by rw [habs1, habs3]; exact d13)
  have ne23 : a₂ * b₂ ≠ a₃ * b₃ := nat_prod_ne_of_two_int_ne (by rw [habs2, habs3]; exact d23)
  have htri := abs_add_triotomy (u - v) (2 * v)
  have hadd : u - v + 2 * v = u + v := by ring
  rw [hadd, abs_two_mul] at htri
  rcases htri with hrel | hrel | hrel
  · exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, ⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩, ⟨ha3, hb3, hc3⟩,
      ⟨ne12, ne13, ne23⟩, Or.inr (nat_prod_diff_of_two_int_diff (by rw [habs2, habs3, habs1, hrel]))⟩
  · exact ⟨a₁, b₁, a₃, b₃, a₂, b₂, ⟨ha1, hb1, hc1⟩, ⟨ha3, hb3, hc3⟩, ⟨ha2, hb2, hc2⟩,
      ⟨ne13, ne12, ne23.symm⟩,
      Or.inr (nat_prod_diff_of_two_int_diff (by rw [habs3, habs2, habs1, hrel]; ring))⟩
  · exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, ⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩, ⟨ha3, hb3, hc3⟩,
      ⟨ne12, ne13, ne23⟩,
      Or.inl (nat_prod_ap_of_two_int_ap (by rw [habs2, habs3, habs1, hrel]; ring))⟩

/-- Ordered positive Pythagorean decompositions of `65²`. -/
def pairs65 : List (ℕ × ℕ) := [(16, 63), (25, 60), (33, 56), (39, 52)]

private theorem cert_pairs_65 : checkPairsComplete 65 46 pairs65 = true := by decide

/-- Half-step area products `p * q` for `p² + q² = 65²`. -/
theorem pythagorean_area_mem_65 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 65 ^ 2) :
    p * q ∈ ([1008, 1500, 1848, 2028] : List ℕ) :=
  pythagorean_area_mem_of_cert cert_pairs_65 hp hpq hsum

/-- Decidable certificate that an area list is sum-free (`a₁ + a₂ ∉ areas`). -/
def checkAreasSumFree (areas : List ℕ) : Bool :=
  areas.all fun a1 => areas.all fun a2 => decide (a1 + a2 ∉ areas)

/-- Decidable certificate ruling out `a₂ + a₃ = 2 * a₁` and `a₂ = a₃ + 2 * a₁` for `a₂ ≠ a₃`. -/
def checkAreasCornerFree (areas : List ℕ) : Bool :=
  areas.all fun a1 => areas.all fun a2 => areas.all fun a3 =>
    decide (a2 = a3 ∨ (a2 + a3 ≠ 2 * a1 ∧ a2 ≠ a3 + 2 * a1))

private theorem no_hourglass_of_areas {c : ℕ} {areas : List ℕ} (hc : 0 < c)
    (hmem : ∀ {p q : ℕ}, 0 < p → p < q → p ^ 2 + q ^ 2 = c ^ 2 → p * q ∈ areas)
    (hfree : checkAreasSumFree areas = true)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) : S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, -, hs⟩ :=
    hourglass_gives_three_pythagorean_sum S hM hd hhg c hc hcen
  unfold checkAreasSumFree at hfree
  simp only [List.all_eq_true, decide_eq_true_eq] at hfree
  have ha3 := hmem h3p h3q h3c
  rw [hs] at ha3
  exact hfree _ (hmem h1p h1q h1c) _ (hmem h2p h2q h2c) ha3

private theorem no_cornerMissing_of_areas {c : ℕ} {areas : List ℕ} (hc : 0 < c)
    (hmem : ∀ {p q : ℕ}, 0 < p → p < q → p ^ 2 + q ^ 2 = c ^ 2 → p * q ∈ areas)
    (hfree : checkAreasCornerFree areas = true)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hcm : IsCornerMissingSevenSquares S) : S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩,
    ⟨_, _, ne23⟩, hrel⟩ := cornerMissing_gives_three_pythagorean_relation S hM hd hcm c hc hcen
  unfold checkAreasCornerFree at hfree
  simp only [List.all_eq_true, decide_eq_true_eq] at hfree
  rcases hfree _ (hmem h1p h1q h1c) _ (hmem h2p h2q h2c) _ (hmem h3p h3q h3c) with
    heq | ⟨hn1, hn2⟩
  · exact ne23 heq
  · exact hrel.elim hn1 hn2

/-- No hourglass `7-of-9` magic square with `AllDistinct` exists at `c ∈ {65, 85, 145, 185, 205, 221}`. -/
theorem no_hourglass_seven_squares_small_two_prime_centers (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ (65 : ℤ) ^ 2 ∧ S.a11 ≠ (85 : ℤ) ^ 2 ∧ S.a11 ≠ (145 : ℤ) ^ 2 ∧
    S.a11 ≠ (185 : ℤ) ^ 2 ∧ S.a11 ≠ (205 : ℤ) ^ 2 ∧ S.a11 ≠ (221 : ℤ) ^ 2 :=
  ⟨no_hourglass_of_areas (by decide) pythagorean_area_mem_65 (by decide) S hM hd hhg,
   no_hourglass_of_areas (by decide) pythagorean_area_mem_85 (by decide) S hM hd hhg,
   no_hourglass_of_areas (by decide) pythagorean_area_mem_145 (by decide) S hM hd hhg,
   no_hourglass_of_areas (by decide) pythagorean_area_mem_185 (by decide) S hM hd hhg,
   no_hourglass_of_areas (by decide) pythagorean_area_mem_205 (by decide) S hM hd hhg,
   no_hourglass_of_areas (by decide) pythagorean_area_mem_221 (by decide) S hM hd hhg⟩

/-- No opposite-corner-missing `7-of-9` magic square exists at `c ∈ {65, 85, 145, 185, 205, 221}`. -/
theorem no_cornerMissing_seven_squares_small_two_prime_centers (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hcm : IsCornerMissingSevenSquares S) :
    S.a11 ≠ (65 : ℤ) ^ 2 ∧ S.a11 ≠ (85 : ℤ) ^ 2 ∧ S.a11 ≠ (145 : ℤ) ^ 2 ∧
    S.a11 ≠ (185 : ℤ) ^ 2 ∧ S.a11 ≠ (205 : ℤ) ^ 2 ∧ S.a11 ≠ (221 : ℤ) ^ 2 :=
  ⟨no_cornerMissing_of_areas (by decide) pythagorean_area_mem_65 (by decide) S hM hd hcm,
   no_cornerMissing_of_areas (by decide) pythagorean_area_mem_85 (by decide) S hM hd hcm,
   no_cornerMissing_of_areas (by decide) pythagorean_area_mem_145 (by decide) S hM hd hcm,
   no_cornerMissing_of_areas (by decide) pythagorean_area_mem_185 (by decide) S hM hd hcm,
   no_cornerMissing_of_areas (by decide) pythagorean_area_mem_205 (by decide) S hM hd hcm,
   no_cornerMissing_of_areas (by decide) pythagorean_area_mem_221 (by decide) S hM hd hcm⟩

/-- Bremner's 4-parameter algebraic family of `3×3` magic squares on `(a, b, c, d) : ℤ⁴`. -/
def bremnerParamSquare (a b c d : ℤ) : Square3x3 :=
  lucasSquare ((b * c + 2 * a * d) ^ 2)
    ((2 * a * c + b * d) ^ 2 - (b * c + 2 * a * d) ^ 2) (8 * a * b * c * d)

/-- Any `(a, b, c, d, w)` on Bremner's quadric-conic locus yields 7 explicit square entries. -/
theorem bremnerParamSquare_seven_squares (a b c d w : ℤ)
    (hq : (a * b - 2 * c * d) ^ 2 + (2 * a * c + b * d) ^ 2 = 2 * (b * c + 2 * a * d) ^ 2)
    (hw : (a * b - 2 * c * d) ^ 2 - 8 * a * b * c * d = w ^ 2) :
    let S := bremnerParamSquare a b c d
    IsMagicSum S (3 * (b * c + 2 * a * d) ^ 2) ∧
    S.a00 = (a * b - 2 * c * d) ^ 2 ∧ S.a02 = (b * c - 2 * a * d) ^ 2 ∧
    S.a10 = (2 * a * c - b * d) ^ 2 ∧ S.a11 = (b * c + 2 * a * d) ^ 2 ∧
    S.a12 = (a * b + 2 * c * d) ^ 2 ∧ S.a21 = w ^ 2 ∧ S.a22 = (2 * a * c + b * d) ^ 2 := by
  dsimp only
  refine ⟨lucasSquare_isMagicSum _ _ _, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;>
    dsimp [bremnerParamSquare, lucasSquare]
  · linarith
  · ring
  · ring
  · have : (a * b + 2 * c * d) ^ 2 = (a * b - 2 * c * d) ^ 2 + 8 * a * b * c * d := by ring
    linarith
  · linarith
  · ring

private theorem not_isSquareInt_of_between {n k : ℤ} (hk : 0 ≤ k)
    (hlo : k ^ 2 < n) (hhi : n < (k + 1) ^ 2) : ¬ IsSquareInt n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt 0 r with hr | hr
  · rcases le_or_gt r k with hle | hgt
    · nlinarith
    · have : k + 1 ≤ r := by omega
      nlinarith
  · rcases le_or_gt (-r) k with hle | hgt
    · nlinarith
    · have : k + 1 ≤ -r := by omega
      nlinarith

/-- Primitive `7-of-9` magic square (`M = 541875`) missing corner `a00 = 222121` and `a12 = 360721`. -/
def bremnerCornerMissingOrbitSquare : Square3x3 := lucasSquare 180625 (-41496) 138600

theorem bremnerCornerMissingOrbitSquare_spec :
    IsMagicSum bremnerCornerMissingOrbitSquare 541875 ∧
    AllDistinct bremnerCornerMissingOrbitSquare ∧
    IsEntryPrimitive bremnerCornerMissingOrbitSquare ∧
    (∀ x ∈ bremnerCornerMissingOrbitSquare.toList, 0 < x) ∧
    (IsPosSquare bremnerCornerMissingOrbitSquare.a01 ∧
     IsPosSquare bremnerCornerMissingOrbitSquare.a02 ∧
     IsPosSquare bremnerCornerMissingOrbitSquare.a10 ∧
     IsPosSquare bremnerCornerMissingOrbitSquare.a11 ∧
     IsPosSquare bremnerCornerMissingOrbitSquare.a20 ∧
     IsPosSquare bremnerCornerMissingOrbitSquare.a21 ∧
     IsPosSquare bremnerCornerMissingOrbitSquare.a22) ∧
    ¬ IsSquareInt bremnerCornerMissingOrbitSquare.a00 ∧
    ¬ IsSquareInt bremnerCornerMissingOrbitSquare.a12 := by
  refine ⟨by unfold IsMagicSum bremnerCornerMissingOrbitSquare lucasSquare; norm_num, ?_,
    isEntryPrimitive_of_bezout_a10_a11 (u := 22194) (v := -65)
      (by unfold bremnerCornerMissingOrbitSquare lucasSquare; norm_num), ?_, ?_,
    not_isSquareInt_of_between (k := 471) (by norm_num)
      (by unfold bremnerCornerMissingOrbitSquare lucasSquare; norm_num)
      (by unfold bremnerCornerMissingOrbitSquare lucasSquare; norm_num),
    not_isSquareInt_of_between (k := 600) (by norm_num)
      (by unfold bremnerCornerMissingOrbitSquare lucasSquare; norm_num)
      (by unfold bremnerCornerMissingOrbitSquare lucasSquare; norm_num)⟩
  · unfold AllDistinct Square3x3.toList bremnerCornerMissingOrbitSquare lucasSquare
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]; norm_num
  · unfold Square3x3.toList bremnerCornerMissingOrbitSquare lucasSquare
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · refine ⟨⟨?_, 527, ?_⟩, ⟨?_, 205, ?_⟩, ⟨?_, 23, ?_⟩, ⟨?_, 425, ?_⟩,
      ⟨?_, 565, ?_⟩, ⟨?_, 289, ?_⟩, ⟨?_, 373, ?_⟩⟩ <;>
      unfold bremnerCornerMissingOrbitSquare lucasSquare <;> norm_num

/-- Smallest primitive all-positive `6-of-9` magic square inside hourglass (`c = 845, M = 2142075`). -/
def morgensternSixHourglassSquare : Square3x3 := lucasSquare 714025 (-205656) (-507000)

theorem morgensternSixHourglassSquare_spec :
    IsMagicSum morgensternSixHourglassSquare 2142075 ∧
    AllDistinct morgensternSixHourglassSquare ∧
    IsEntryPrimitive morgensternSixHourglassSquare ∧
    (∀ x ∈ morgensternSixHourglassSquare.toList, 0 < x) ∧
    (IsPosSquare morgensternSixHourglassSquare.a00 ∧
     IsPosSquare morgensternSixHourglassSquare.a01 ∧
     IsPosSquare morgensternSixHourglassSquare.a02 ∧
     IsPosSquare morgensternSixHourglassSquare.a11 ∧
     IsPosSquare morgensternSixHourglassSquare.a20 ∧
     IsPosSquare morgensternSixHourglassSquare.a22) ∧
    ¬ IsSquareInt morgensternSixHourglassSquare.a10 ∧
    ¬ IsSquareInt morgensternSixHourglassSquare.a12 ∧
    ¬ IsSquareInt morgensternSixHourglassSquare.a21 := by
  refine ⟨by unfold IsMagicSum morgensternSixHourglassSquare lucasSquare; norm_num, ?_,
    isEntryPrimitive_of_bezout_a01_a11 (u := 405779) (v := -778)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num), ?_, ?_,
    not_isSquareInt_of_between (k := 1007) (by norm_num)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num),
    not_isSquareInt_of_between (k := 642) (by norm_num)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num),
    not_isSquareInt_of_between (k := 1194) (by norm_num)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num)
      (by unfold morgensternSixHourglassSquare lucasSquare; norm_num)⟩
  · unfold AllDistinct Square3x3.toList morgensternSixHourglassSquare lucasSquare
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]; norm_num
  · unfold Square3x3.toList morgensternSixHourglassSquare lucasSquare
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · refine ⟨⟨?_, 959, ?_⟩, ⟨?_, 37, ?_⟩, ⟨?_, 1105, ?_⟩,
      ⟨?_, 845, ?_⟩, ⟨?_, 455, ?_⟩, ⟨?_, 713, ?_⟩⟩ <;>
      unfold morgensternSixHourglassSquare lucasSquare <;> norm_num

/-- Smallest primitive all-positive `6-of-9` magic square inside corner-missing (`c = 65, M = 12675`). -/
def morgensternSixCornerMissingSquare : Square3x3 := lucasSquare 4225 (-840) 2856

theorem morgensternSixCornerMissingSquare_spec :
    IsMagicSum morgensternSixCornerMissingSquare 12675 ∧
    AllDistinct morgensternSixCornerMissingSquare ∧
    IsEntryPrimitive morgensternSixCornerMissingSquare ∧
    (∀ x ∈ morgensternSixCornerMissingSquare.toList, 0 < x) ∧
    (IsPosSquare morgensternSixCornerMissingSquare.a01 ∧
     IsPosSquare morgensternSixCornerMissingSquare.a02 ∧
     IsPosSquare morgensternSixCornerMissingSquare.a10 ∧
     IsPosSquare morgensternSixCornerMissingSquare.a11 ∧
     IsPosSquare morgensternSixCornerMissingSquare.a12 ∧
     IsPosSquare morgensternSixCornerMissingSquare.a21) ∧
    ¬ IsSquareInt morgensternSixCornerMissingSquare.a00 ∧
    ¬ IsSquareInt morgensternSixCornerMissingSquare.a20 ∧
    ¬ IsSquareInt morgensternSixCornerMissingSquare.a22 := by
  refine ⟨by unfold IsMagicSum morgensternSixCornerMissingSquare lucasSquare; norm_num, ?_,
    isEntryPrimitive_of_bezout_a10_a11 (u := 3019) (v := -378)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num), ?_, ?_,
    not_isSquareInt_of_between (k := 71) (by norm_num)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num),
    not_isSquareInt_of_between (k := 84) (by norm_num)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num),
    not_isSquareInt_of_between (k := 58) (by norm_num)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num)
      (by unfold morgensternSixCornerMissingSquare lucasSquare; norm_num)⟩
  · unfold AllDistinct Square3x3.toList morgensternSixCornerMissingSquare lucasSquare
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]; norm_num
  · unfold Square3x3.toList morgensternSixCornerMissingSquare lucasSquare
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · refine ⟨⟨?_, 79, ?_⟩, ⟨?_, 37, ?_⟩, ⟨?_, 23, ?_⟩,
      ⟨?_, 65, ?_⟩, ⟨?_, 89, ?_⟩, ⟨?_, 47, ?_⟩⟩ <;>
      unfold morgensternSixCornerMissingSquare lucasSquare <;> norm_num

end MagicSquared.Literature.MorgensternBremnerParam

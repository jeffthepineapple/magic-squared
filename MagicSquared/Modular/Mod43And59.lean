import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeThreeModEight
import MagicSquared.Modular.PrimeMod4
import Mathlib.Tactic.NormNum

/-!
# Explicit Root & Center Exclusions for Primes `p ≡ 3 (mod 8)` (`3, 11, 19, 43, 59, 67, 83`)

By `PrimeThreeModEight` (`primitive_no_root_divisible_by_prime_three_mod_eight`) and `PrimeMod4`
(`prime_three_mod_four_dvd_all_roots`, `primitive_center_primes_one_mod_four`), for any prime
`p ≡ 3 (mod 8)` both `-1` and `2` are quadratic non-residues modulo `p`:

1. **All-or-nothing root propagation (`dvd_any_root_iff_dvdAll_of_mod_eight_three`)**:
   On any `R : RootSquare3x3` whose squares form a magic square of squares, a prime `p ≡ 3 (mod 8)`
   divides *at least one* of the nine roots if and only if it divides the center root `R.r11`, if
   and only if `DvdAll p R` (it divides all nine roots).
2. **Explicit primitive exclusions for `p ∈ {3, 11, 19, 43, 59, 67, 83}`**:
   On any primitive positive `R : RootSquare3x3` with `IsMagicSquareOfSquares R.toSquare`, none of
   the primes `3, 11, 19, 43, 59, 67, 83` divides `R.r11` or any of the nine roots `R.r00 .. R.r22`
   (nor any entry of `R.toSquare`), so every root is coprime to `43 * 59 = 2537` and to
   `3 * 11 * 19 * 43 * 59 * 67 * 83 = 8845877139`.
3. **General square-scaling dichotomy (`magic_square_43_dichotomy`, `magic_square_59_dichotomy`)**:
   For any (not necessarily primitive) `IsMagicSquareOfSquares S` and any `p ∈ {3, 11, 19, 43, 59, 67, 83}`,
   either `(p ^ 2 : ℤ)` divides all nine entries of `S` or `(p : ℤ)` divides none of them.
-/

namespace MagicSquared.Modular.Mod43And59

open RootSquare3x3

/-- Row-major list of the nine natural-number roots of `R : RootSquare3x3`. -/
def rootsList (R : RootSquare3x3) : List ℕ :=
  [R.r00, R.r01, R.r02, R.r10, R.r11, R.r12, R.r20, R.r21, R.r22]

/-- The seven smallest primes congruent to `3` modulo `8`. -/
def smallPrimesThreeModEight : List ℕ :=
  [3, 11, 19, 43, 59, 67, 83]

theorem prime_three : Nat.Prime 3 ∧ 3 % 8 = 3 ∧ 3 % 4 = 3 := by decide
theorem prime_eleven : Nat.Prime 11 ∧ 11 % 8 = 3 ∧ 11 % 4 = 3 := by decide
theorem prime_nineteen : Nat.Prime 19 ∧ 19 % 8 = 3 ∧ 19 % 4 = 3 := by decide
theorem prime_forty_three : Nat.Prime 43 ∧ 43 % 8 = 3 ∧ 43 % 4 = 3 := by decide
theorem prime_fifty_nine : Nat.Prime 59 ∧ 59 % 8 = 3 ∧ 59 % 4 = 3 := by decide
theorem prime_sixty_seven : Nat.Prime 67 ∧ 67 % 8 = 3 ∧ 67 % 4 = 3 := by decide
theorem prime_eighty_three : Nat.Prime 83 ∧ 83 % 8 = 3 ∧ 83 % 4 = 3 := by decide

/-- Every `p ∈ [3, 11, 19, 43, 59, 67, 83]` is prime and satisfies `p % 8 = 3` and `p % 4 = 3`. -/
theorem prime_and_mod_eight_three_of_mem {p : ℕ} (hp : p ∈ smallPrimesThreeModEight) :
    Nat.Prime p ∧ p % 8 = 3 ∧ p % 4 = 3 := by
  simp only [smallPrimesThreeModEight, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_three
  · exact prime_eleven
  · exact prime_nineteen
  · exact prime_forty_three
  · exact prime_fifty_nine
  · exact prime_sixty_seven
  · exact prime_eighty_three

/-- `2` is a quadratic non-residue modulo `43`. -/
theorem two_not_isSquare_zmod_43 : ¬ IsSquare (2 : ZMod 43) := by
  haveI : Fact (Nat.Prime 43) := ⟨prime_forty_three.1⟩
  exact two_not_isSquare_of_mod_eight_three prime_forty_three.2.1

/-- `2` is a quadratic non-residue modulo `59`. -/
theorem two_not_isSquare_zmod_59 : ¬ IsSquare (2 : ZMod 59) := by
  haveI : Fact (Nat.Prime 59) := ⟨prime_fifty_nine.1⟩
  exact two_not_isSquare_of_mod_eight_three prime_fifty_nine.2.1

/-! ### General Root, Center, and Entry Propagation for `p ≡ 3 (mod 8)` -/

/-- Combining `PrimeThreeModEight` (leg divisibility implies center divisibility) and `PrimeMod4`
(`prime_three_mod_four_dvd_all_roots`): on any magic square of squares `R.toSquare`, a prime
`p ≡ 3 (mod 8)` divides at least one root iff it divides `R.r11` iff it divides all nine roots. -/
theorem dvd_any_root_iff_dvdAll_of_mod_eight_three (R : RootSquare3x3)
    (hmagic : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    (∃ r ∈ rootsList R, p ∣ r) ↔ DvdAll p R := by
  constructor
  · rintro ⟨r, hr, hdvd⟩
    obtain ⟨M, hM⟩ := hmagic.1
    obtain ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩ := hM
    simp only [toSquare] at hr0 hr1 hr2 hc0 hc1 hc2 hd0 hd1
    have e1 : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
    have e2 : (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
    have e3 : (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
    have e4 : (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
    have leg := prime_three_mod_eight_dvd_leg_imp_center hp hp8
    have hdvdZ : (p : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have hcenZ : (p : ℤ) ∣ (R.r11 : ℤ) := by
      simp only [rootsList, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (leg _ _ _ e1 hdvdZ).1
      · exact (leg _ _ _ e3 hdvdZ).1
      · exact (leg _ _ _ e2 hdvdZ).1
      · exact (leg _ _ _ e4 hdvdZ).1
      · exact hdvdZ
      · exact (leg _ _ (R.r10 : ℤ) (by linarith) hdvdZ).1
      · exact (leg _ _ (R.r02 : ℤ) (by linarith) hdvdZ).1
      · exact (leg _ _ (R.r01 : ℤ) (by linarith) hdvdZ).1
      · exact (leg _ _ (R.r00 : ℤ) (by linarith) hdvdZ).1
    have hcen : p ∣ R.r11 := Int.natCast_dvd_natCast.mp hcenZ
    have hp4 : p % 4 = 3 := by omega
    exact prime_three_mod_four_dvd_all_roots hp hp4 R hmagic hcen
  · intro hall
    exact ⟨R.r11, by simp [rootsList], hall.2.2.2.2.1⟩

/-- Center root exclusion for any prime `p ≡ 3 (mod 8)` via `primitive_center_primes_one_mod_four`. -/
theorem primitive_not_dvd_center_of_mod_eight_three (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    ¬ p ∣ R.r11 := by
  intro hc
  have h1 := (primitive_center_primes_one_mod_four R hpos hprim hmagic).1 p hp hc
  omega

/-- Conjunction form of `primitive_no_root_divisible_by_prime_three_mod_eight`: for any prime
`p ≡ 3 (mod 8)`, none of the nine roots of a primitive magic square of squares is divisible by `p`. -/
theorem primitive_not_dvd_each_root_of_mod_eight_three (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    ¬ p ∣ R.r00 ∧ ¬ p ∣ R.r01 ∧ ¬ p ∣ R.r02 ∧
    ¬ p ∣ R.r10 ∧ ¬ p ∣ R.r11 ∧ ¬ p ∣ R.r12 ∧
    ¬ p ∣ R.r20 ∧ ¬ p ∣ R.r21 ∧ ¬ p ∣ R.r22 := by
  have hno := primitive_no_root_divisible_by_prime_three_mod_eight R hpos hprim hmagic hp hp8
  exact ⟨fun h => hno (Or.inl h), fun h => hno (Or.inr (Or.inl h)),
    fun h => hno (Or.inr (Or.inr (Or.inl h))),
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))⟩

/-- List-membership form of root exclusion and coprimality for any prime `p ≡ 3 (mod 8)`. -/
theorem primitive_not_dvd_rootsList_of_mod_eight_three (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    ∀ r ∈ rootsList R, ¬ p ∣ r ∧ Nat.Coprime r p := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic hp hp8
  intro r hr
  have hnd : ¬ p ∣ r := by
    simp only [rootsList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact ⟨hnd, (hp.coprime_iff_not_dvd.mpr hnd).symm⟩

/-- Entry-level exclusion on `R.toSquare`: no prime `p ≡ 3 (mod 8)` divides any of the nine
squared integer entries of a primitive magic square of squares. -/
theorem primitive_not_dvd_entries_of_mod_eight_three (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    ∀ x ∈ R.toSquare.toList, ¬ (p : ℤ) ∣ x := by
  have hroots := primitive_not_dvd_rootsList_of_mod_eight_three R hpos hprim hmagic hp hp8
  have key : ∀ r ∈ rootsList R, ¬ (p : ℤ) ∣ (r : ℤ) ^ 2 := by
    intro r hr hdvd
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hdvd
    exact (hroots r hr).1 (hp.dvd_of_dvd_pow hdvd)
  intro x hx
  simp only [toSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact key _ (by simp [rootsList])

/-! ### Explicit Root & Center Exclusions for `p = 3, 11, 19, 43, 59, 67, 83` -/

/-- `3` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_three_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 3 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_three.1 prime_three.2.1

/-- `3` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_three_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 3 ∣ R.r00 ∧ ¬ 3 ∣ R.r01 ∧ ¬ 3 ∣ R.r02 ∧
    ¬ 3 ∣ R.r10 ∧ ¬ 3 ∣ R.r11 ∧ ¬ 3 ∣ R.r12 ∧
    ¬ 3 ∣ R.r20 ∧ ¬ 3 ∣ R.r21 ∧ ¬ 3 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_three.1 prime_three.2.1

/-- `11` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_eleven_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 11 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_eleven.1 prime_eleven.2.1

/-- `11` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_eleven_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 11 ∣ R.r00 ∧ ¬ 11 ∣ R.r01 ∧ ¬ 11 ∣ R.r02 ∧
    ¬ 11 ∣ R.r10 ∧ ¬ 11 ∣ R.r11 ∧ ¬ 11 ∣ R.r12 ∧
    ¬ 11 ∣ R.r20 ∧ ¬ 11 ∣ R.r21 ∧ ¬ 11 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_eleven.1 prime_eleven.2.1

/-- `19` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_nineteen_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 19 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_nineteen.1 prime_nineteen.2.1

/-- `19` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_nineteen_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 19 ∣ R.r00 ∧ ¬ 19 ∣ R.r01 ∧ ¬ 19 ∣ R.r02 ∧
    ¬ 19 ∣ R.r10 ∧ ¬ 19 ∣ R.r11 ∧ ¬ 19 ∣ R.r12 ∧
    ¬ 19 ∣ R.r20 ∧ ¬ 19 ∣ R.r21 ∧ ¬ 19 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_nineteen.1 prime_nineteen.2.1

/-- `43` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_forty_three_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 43 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_forty_three.1 prime_forty_three.2.1

/-- `43` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_forty_three_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 43 ∣ R.r00 ∧ ¬ 43 ∣ R.r01 ∧ ¬ 43 ∣ R.r02 ∧
    ¬ 43 ∣ R.r10 ∧ ¬ 43 ∣ R.r11 ∧ ¬ 43 ∣ R.r12 ∧
    ¬ 43 ∣ R.r20 ∧ ¬ 43 ∣ R.r21 ∧ ¬ 43 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_forty_three.1 prime_forty_three.2.1

/-- `59` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_fifty_nine_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 59 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_fifty_nine.1 prime_fifty_nine.2.1

/-- `59` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_fifty_nine_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 59 ∣ R.r00 ∧ ¬ 59 ∣ R.r01 ∧ ¬ 59 ∣ R.r02 ∧
    ¬ 59 ∣ R.r10 ∧ ¬ 59 ∣ R.r11 ∧ ¬ 59 ∣ R.r12 ∧
    ¬ 59 ∣ R.r20 ∧ ¬ 59 ∣ R.r21 ∧ ¬ 59 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_fifty_nine.1 prime_fifty_nine.2.1

/-- `67` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_sixty_seven_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 67 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_sixty_seven.1 prime_sixty_seven.2.1

/-- `67` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_sixty_seven_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 67 ∣ R.r00 ∧ ¬ 67 ∣ R.r01 ∧ ¬ 67 ∣ R.r02 ∧
    ¬ 67 ∣ R.r10 ∧ ¬ 67 ∣ R.r11 ∧ ¬ 67 ∣ R.r12 ∧
    ¬ 67 ∣ R.r20 ∧ ¬ 67 ∣ R.r21 ∧ ¬ 67 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_sixty_seven.1 prime_sixty_seven.2.1

/-- `83` does not divide the center root `R.r11` of a primitive magic square of squares. -/
theorem primitive_eighty_three_not_dvd_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 83 ∣ R.r11 :=
  primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic prime_eighty_three.1 prime_eighty_three.2.1

/-- `83` does not divide any of the nine roots of a primitive magic square of squares. -/
theorem primitive_eighty_three_not_dvd_roots (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ 83 ∣ R.r00 ∧ ¬ 83 ∣ R.r01 ∧ ¬ 83 ∣ R.r02 ∧
    ¬ 83 ∣ R.r10 ∧ ¬ 83 ∣ R.r11 ∧ ¬ 83 ∣ R.r12 ∧
    ¬ 83 ∣ R.r20 ∧ ¬ 83 ∣ R.r21 ∧ ¬ 83 ∣ R.r22 :=
  primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic prime_eighty_three.1 prime_eighty_three.2.1

/-- Unified exclusion theorem across all seven primes `p ∈ [3, 11, 19, 43, 59, 67, 83]`: none divides
the center root `R.r11`, none divides any of the nine roots of `R`, and none divides any entry of
`R.toSquare`. -/
theorem primitive_small_primes_three_mod_eight_excluded (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ p ∈ ([3, 11, 19, 43, 59, 67, 83] : List ℕ),
      ¬ p ∣ R.r11 ∧
      (¬ p ∣ R.r00 ∧ ¬ p ∣ R.r01 ∧ ¬ p ∣ R.r02 ∧
       ¬ p ∣ R.r10 ∧ ¬ p ∣ R.r11 ∧ ¬ p ∣ R.r12 ∧
       ¬ p ∣ R.r20 ∧ ¬ p ∣ R.r21 ∧ ¬ p ∣ R.r22) ∧
      (∀ r ∈ rootsList R, ¬ p ∣ r ∧ Nat.Coprime r p) ∧
      (∀ x ∈ R.toSquare.toList, ¬ (p : ℤ) ∣ x) := by
  intro p hp
  obtain ⟨hprime, hp8, _⟩ := prime_and_mod_eight_three_of_mem hp
  exact ⟨primitive_not_dvd_center_of_mod_eight_three R hpos hprim hmagic hprime hp8,
    primitive_not_dvd_each_root_of_mod_eight_three R hpos hprim hmagic hprime hp8,
    primitive_not_dvd_rootsList_of_mod_eight_three R hpos hprim hmagic hprime hp8,
    primitive_not_dvd_entries_of_mod_eight_three R hpos hprim hmagic hprime hp8⟩

/-- Every root of a primitive magic square of squares is coprime to `43 * 59 = 2537`. -/
theorem primitive_roots_coprime_2537 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ r ∈ rootsList R, Nat.Coprime r 2537 := by
  intro r hr
  have hc43 := (primitive_not_dvd_rootsList_of_mod_eight_three R hpos hprim hmagic
    prime_forty_three.1 prime_forty_three.2.1 r hr).2
  have hc59 := (primitive_not_dvd_rootsList_of_mod_eight_three R hpos hprim hmagic
    prime_fifty_nine.1 prime_fifty_nine.2.1 r hr).2
  have hprod : 43 * 59 = 2537 := by norm_num
  exact hprod ▸ hc43.mul_right hc59

/-- Every root of a primitive magic square of squares is coprime to
`3 * 11 * 19 * 43 * 59 * 67 * 83 = 8845877139`. -/
theorem primitive_roots_coprime_seven_primes_prod (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ r ∈ rootsList R, Nat.Coprime r 8845877139 := by
  intro r hr
  have cop := fun {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) =>
    (primitive_not_dvd_rootsList_of_mod_eight_three R hpos hprim hmagic hp hp8 r hr).2
  have hprod : 3 * (11 * (19 * (43 * (59 * (67 * 83))))) = 8845877139 := by norm_num
  exact hprod ▸ (cop prime_three.1 prime_three.2.1).mul_right
    ((cop prime_eleven.1 prime_eleven.2.1).mul_right
    ((cop prime_nineteen.1 prime_nineteen.2.1).mul_right
    ((cop prime_forty_three.1 prime_forty_three.2.1).mul_right
    ((cop prime_fifty_nine.1 prime_fifty_nine.2.1).mul_right
    ((cop prime_sixty_seven.1 prime_sixty_seven.2.1).mul_right
     (cop prime_eighty_three.1 prime_eighty_three.2.1))))))

/-! ### All-or-Nothing Dichotomy for Arbitrary (Non-Primitive) Magic Squares of Squares -/

/-- For any magic square of squares `S` and any prime `p ≡ 3 (mod 8)`, either `(p ^ 2 : ℤ)` divides
every entry of `S` (when `p` divides the primitive scale factor) or `(p : ℤ)` divides none of the
nine entries of `S`. -/
theorem magic_square_dichotomy_of_mod_eight_three (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    (∀ x ∈ S.toList, ((p : ℤ) ^ 2) ∣ x) ∨ (∀ x ∈ S.toList, ¬ (p : ℤ) ∣ x) := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, _, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S hS
  by_cases hpg : p ∣ g
  · left
    obtain ⟨k, rfl⟩ := hpg
    intro x hx
    rw [hscale, Square3x3.scale_toList, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    refine ⟨(k : ℤ) ^ 2 * y, ?_⟩
    push_cast
    ring
  · right
    have hnone := primitive_not_dvd_entries_of_mod_eight_three R hpos hprim hmagic hp hp8
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpgZ : ¬ (p : ℤ) ∣ (g : ℤ) := by
      rwa [Int.natCast_dvd_natCast]
    intro x hx hdvd
    rw [hscale, Square3x3.scale_toList, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases hpZ.dvd_or_dvd hdvd with hg2 | hy_dvd
    · exact hpgZ (hpZ.dvd_of_dvd_pow hg2)
    · exact hnone y hy hy_dvd

/-- Mod-43 all-or-nothing dichotomy on any `IsMagicSquareOfSquares S`. -/
theorem magic_square_43_dichotomy (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ x ∈ S.toList, (1849 : ℤ) ∣ x) ∨ (∀ x ∈ S.toList, ¬ (43 : ℤ) ∣ x) := by
  have hd := magic_square_dichotomy_of_mod_eight_three S hS prime_forty_three.1 prime_forty_three.2.1
  simpa only [show ((43 : ℕ) : ℤ) ^ 2 = 1849 by norm_num, Nat.cast_ofNat] using hd

/-- Mod-59 all-or-nothing dichotomy on any `IsMagicSquareOfSquares S`. -/
theorem magic_square_59_dichotomy (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ x ∈ S.toList, (3481 : ℤ) ∣ x) ∨ (∀ x ∈ S.toList, ¬ (59 : ℤ) ∣ x) := by
  have hd := magic_square_dichotomy_of_mod_eight_three S hS prime_fifty_nine.1 prime_fifty_nine.2.1
  simpa only [show ((59 : ℕ) : ℤ) ^ 2 = 3481 by norm_num, Nat.cast_ofNat] using hd

end MagicSquared.Modular.Mod43And59

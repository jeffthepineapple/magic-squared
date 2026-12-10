import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Coprimality of Center and Step GCD in Primitive Magic Squares of Squares

In any primitive root grid `R : RootSquare3x3` whose squared grid has Lucas parametrization
`R.toSquare = lucasSquare C u v`, the center entry `C` (and equivalently the center root `R.r11`)
is coprime to `gcd(|u|, |v|)`:
- `Nat.gcd C.natAbs (Nat.gcd u.natAbs v.natAbs) = 1` (`primitive_center_steps_coprime`)
- `Nat.gcd R.r11 (Nat.gcd u.natAbs v.natAbs) = 1` (`primitive_center_root_steps_coprime`)

Indeed, any prime `p` dividing `C`, `u`, and `v` divides every integer linear combination forming
the 9 entries of `lucasSquare C u v`, hence divides `r ^ 2` and therefore `r` for all 9 roots `r`
of `R`, contradicting `R.IsPrimitive`.
-/

namespace MagicSquared.Descent.CoprimeStepGCD

open RootSquare3x3

/-- Any common divisor `d` of `C`, `u`, and `v` divides all 9 entries of `lucasSquare C u v`. -/
theorem lucasSquare_dvd_all_entries {d C u v : ℤ} (hC : d ∣ C) (hu : d ∣ u) (hv : d ∣ v) :
    d ∣ (lucasSquare C u v).a00 ∧
    d ∣ (lucasSquare C u v).a01 ∧
    d ∣ (lucasSquare C u v).a02 ∧
    d ∣ (lucasSquare C u v).a10 ∧
    d ∣ (lucasSquare C u v).a11 ∧
    d ∣ (lucasSquare C u v).a12 ∧
    d ∣ (lucasSquare C u v).a20 ∧
    d ∣ (lucasSquare C u v).a21 ∧
    d ∣ (lucasSquare C u v).a22 := by
  dsimp [lucasSquare]
  refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
  · exact dvd_sub hC hu
  · exact dvd_add (dvd_add hC hu) hv
  · exact dvd_sub hC hv
  · exact dvd_sub (dvd_add hC hu) hv
  · exact dvd_add (dvd_sub hC hu) hv
  · exact dvd_add hC hv
  · exact dvd_sub (dvd_sub hC hu) hv
  · exact dvd_add hC hu

/-- List form: any common divisor `d` of `C`, `u`, and `v` divides every `x ∈ (lucasSquare C u v).toList`. -/
theorem lucasSquare_dvd_toList {d C u v : ℤ} (hC : d ∣ C) (hu : d ∣ u) (hv : d ∣ v) :
    ∀ x ∈ (lucasSquare C u v).toList, d ∣ x := by
  obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := lucasSquare_dvd_all_entries hC hu hv
  intro x hx
  simp only [Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem prime_dvd_root_of_dvd_sq_int {p r : ℕ} (hp : Nat.Prime p)
    (h : (p : ℤ) ∣ (r : ℤ) ^ 2) : p ∣ r := by
  have hnat : p ∣ r ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Nat.cast_pow] using h
  exact hp.dvd_of_dvd_pow hnat

/-- If a prime `p` divides `C`, `u`, and `v` in `R.toSquare = lucasSquare C u v`, then `p`
divides all 9 roots of `R`. -/
theorem prime_dvd_all_roots_of_dvd_lucas {p : ℕ} (hp : Nat.Prime p)
    (R : RootSquare3x3) {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v)
    (hC : (p : ℤ) ∣ C) (hu : (p : ℤ) ∣ u) (hv : (p : ℤ) ∣ v) :
    DvdAll p R := by
  obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := lucasSquare_dvd_all_entries hC hu hv
  rw [← hluc] at d00 d01 d02 d10 d11 d12 d20 d21 d22
  simp only [toSquare] at d00 d01 d02 d10 d11 d12 d20 d21 d22
  exact ⟨prime_dvd_root_of_dvd_sq_int hp d00,
    prime_dvd_root_of_dvd_sq_int hp d01,
    prime_dvd_root_of_dvd_sq_int hp d02,
    prime_dvd_root_of_dvd_sq_int hp d10,
    prime_dvd_root_of_dvd_sq_int hp d11,
    prime_dvd_root_of_dvd_sq_int hp d12,
    prime_dvd_root_of_dvd_sq_int hp d20,
    prime_dvd_root_of_dvd_sq_int hp d21,
    prime_dvd_root_of_dvd_sq_int hp d22⟩

/-- In a primitive root grid `R` with `R.toSquare = lucasSquare C u v`, no prime `p` can
simultaneously divide `C`, `u`, and `v`. -/
theorem not_prime_dvd_lucas_of_isPrimitive {p : ℕ} (hp : Nat.Prime p)
    (R : RootSquare3x3) (hprim : R.IsPrimitive)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    ¬ ((p : ℤ) ∣ C ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  rintro ⟨hC, hu, hv⟩
  exact hprim p hp (prime_dvd_all_roots_of_dvd_lucas hp R hluc hC hu hv)

/-- Minimal-hypothesis coprimality of `|C|` and `gcd(|u|, |v|)` from `R.IsPrimitive` alone. -/
theorem coprime_center_steps_of_isPrimitive (R : RootSquare3x3) (hprim : R.IsPrimitive)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    Nat.gcd C.natAbs (Nat.gcd u.natAbs v.natAbs) = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hdvd
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at hdvd
  obtain ⟨hC, hu, hv⟩ := hdvd
  exact not_prime_dvd_lucas_of_isPrimitive hp R hprim hluc
    ⟨Int.natCast_dvd.mpr hC, Int.natCast_dvd.mpr hu, Int.natCast_dvd.mpr hv⟩

/-- **Center-Step Coprimality**: in any primitive magic square of squares `R : RootSquare3x3`
(`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) with
`R.toSquare = lucasSquare C u v`, the center `|C|` and `gcd(|u|, |v|)` are coprime. -/
theorem primitive_center_steps_coprime (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (_hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    Nat.gcd C.natAbs (Nat.gcd u.natAbs v.natAbs) = 1 :=
  coprime_center_steps_of_isPrimitive R hprim hluc

/-- In `R.toSquare = lucasSquare C u v`, the Lucas center parameter equals `(R.r11 : ℤ) ^ 2`. -/
theorem center_eq_r11_sq_of_lucas (R : RootSquare3x3) {C u v : ℤ}
    (hluc : R.toSquare = lucasSquare C u v) :
    C = (R.r11 : ℤ) ^ 2 := by
  have h11 : R.toSquare.a11 = (lucasSquare C u v).a11 := congrArg Square3x3.a11 hluc
  simpa [toSquare, lucasSquare] using h11.symm

/-- In `R.toSquare = lucasSquare C u v`, `C.natAbs = R.r11 ^ 2`. -/
theorem center_natAbs_eq_r11_sq_of_lucas (R : RootSquare3x3) {C u v : ℤ}
    (hluc : R.toSquare = lucasSquare C u v) :
    C.natAbs = R.r11 ^ 2 := by
  rw [center_eq_r11_sq_of_lucas R hluc]
  norm_cast

/-- Equivalence of coprimality with `C.natAbs` and coprimality with `R.r11` whenever
`R.toSquare = lucasSquare C u v`. -/
theorem coprime_center_iff_coprime_r11 (R : RootSquare3x3) {C u v : ℤ}
    (hluc : R.toSquare = lucasSquare C u v) (k : ℕ) :
    Nat.gcd C.natAbs k = 1 ↔ Nat.gcd R.r11 k = 1 := by
  rw [center_natAbs_eq_r11_sq_of_lucas R hluc]
  exact Nat.coprime_pow_left_iff (by decide : 0 < 2) R.r11 k

/-- Minimal-hypothesis coprimality of the center root `R.r11` and `gcd(|u|, |v|)` from
`R.IsPrimitive` alone. -/
theorem coprime_center_root_steps_of_isPrimitive (R : RootSquare3x3) (hprim : R.IsPrimitive)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    Nat.gcd R.r11 (Nat.gcd u.natAbs v.natAbs) = 1 :=
  (coprime_center_iff_coprime_r11 R hluc _).mp (coprime_center_steps_of_isPrimitive R hprim hluc)

/-- **Center-Root Step Coprimality**: in any primitive magic square of squares `R : RootSquare3x3`
(`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) with
`R.toSquare = lucasSquare C u v`, the center root `R.r11` is coprime to `gcd(|u|, |v|)`. -/
theorem primitive_center_root_steps_coprime (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (_hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    Nat.gcd R.r11 (Nat.gcd u.natAbs v.natAbs) = 1 :=
  coprime_center_root_steps_of_isPrimitive R hprim hluc

/-- No prime dividing the center root `R.r11` of a primitive square can divide both `u` and `v`. -/
theorem not_prime_dvd_r11_and_steps {p : ℕ} (hp : Nat.Prime p)
    (R : RootSquare3x3) (hprim : R.IsPrimitive)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) (hc : p ∣ R.r11) :
    ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  rintro ⟨hu, hv⟩
  have hC : (p : ℤ) ∣ C := by
    rw [center_eq_r11_sq_of_lucas R hluc]
    exact dvd_pow (Int.natCast_dvd_natCast.mpr hc) (by decide : 2 ≠ 0)
  exact not_prime_dvd_lucas_of_isPrimitive hp R hprim hluc ⟨hC, hu, hv⟩

/-- The joint `gcd` of all four Lucas step magnitudes `|u|, |v|, |u + v|, |u - v|` equals
`gcd(|u|, |v|)`. -/
theorem four_steps_gcd_eq_uv_gcd (u v : ℤ) :
    Nat.gcd u.natAbs (Nat.gcd v.natAbs (Nat.gcd (u + v).natAbs (u - v).natAbs)) =
      Nat.gcd u.natAbs v.natAbs := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_)
    have hu : (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ u :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hv : (Nat.gcd u.natAbs v.natAbs : ℤ) ∣ v :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Int.natCast_dvd.mp (dvd_add hu hv))
      (Int.natCast_dvd.mp (dvd_sub hu hv))

/-- Four-step form of `primitive_center_steps_coprime` and `primitive_center_root_steps_coprime`. -/
theorem primitive_center_four_steps_coprime (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    Nat.gcd C.natAbs
      (Nat.gcd u.natAbs (Nat.gcd v.natAbs (Nat.gcd (u + v).natAbs (u - v).natAbs))) = 1 ∧
    Nat.gcd R.r11
      (Nat.gcd u.natAbs (Nat.gcd v.natAbs (Nat.gcd (u + v).natAbs (u - v).natAbs))) = 1 := by
  rw [four_steps_gcd_eq_uv_gcd]
  exact ⟨primitive_center_steps_coprime R hpos hprim hmag hluc,
    primitive_center_root_steps_coprime R hpos hprim hmag hluc⟩

/-- Canonical Lucas parameter form: for any primitive magic square of squares `R`, `R.r11` is
coprime to the `gcd` of the canonical diagonal steps `|a22 - a11|` and `|a20 - a11|`. -/
theorem primitive_canonical_steps_coprime (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    Nat.gcd R.r11
      (Nat.gcd (R.toSquare.a22 - R.toSquare.a11).natAbs
        (R.toSquare.a20 - R.toSquare.a11).natAbs) = 1 := by
  obtain ⟨M, hM⟩ := hmag.1
  have hluc : R.toSquare =
      lucasSquare R.toSquare.a11 (R.toSquare.a22 - R.toSquare.a11)
        (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M).mp hM).2
  exact coprime_center_root_steps_of_isPrimitive R hprim hluc

end MagicSquared.Descent.CoprimeStepGCD

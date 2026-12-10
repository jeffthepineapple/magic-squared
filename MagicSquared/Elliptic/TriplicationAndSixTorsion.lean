import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.TwoTorsion
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Elliptic.FourTorsionAbsence
import MagicSquared.Elliptic.PointAdditionLaw
import MagicSquared.Elliptic.SquareAndDoubleSquareTwists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Klein-4 Duplication Fibers, Unique Square-Abscissa Cosets, and Absence of 6-Torsion

On `E_d : Y^2 = X^3 - d^2 * X` (`d ≠ 0`) over `ℚ`, this module proves:
1. `[2](P + T) = [2]P` for all `T ∈ E_d(ℚ)[2]` (`dupPoint_tauZero`, `dupPoint_tauPos`, `dupPoint_tauNeg`).
2. `[X, tauZeroX d X, tauPosX d X, tauNegX d X].Nodup` and the 8-point `Nodup` orbit `eightFoldOrbit`.
3. Unique square-abscissa representative in every Klein-4 coset (`unique_square_abscissa_in_kleinFour_coset`).
4. Chord triplication `[3]P = P + [2]P` and absence of `6`-torsion and `2^n * 3`-torsion (`E_d(ℚ)[2^n * 3] = E_d(ℚ)[2]`).
-/

namespace MagicSquared.Elliptic.TriplicationAndSixTorsion

open MagicSquared.Elliptic.PointAdditionLaw
open MagicSquared.Elliptic.TwoTorsion (two_torsion_iff_rat non_two_torsion_iff_rat)
open MagicSquared.Elliptic.DuplicationFormula
  (X2 Y2 dupRoot dupSubRoot dupAddRoot X2_eq_sq Y2_eq_prod_roots X2_neg_Y Y2_neg_Y
   X2_neg_d Y2_neg_d X_sq_add_d_sq_pos)
open MagicSquared.Elliptic.FourTorsionAbsence
  (sub_numerator_ne_zero add_numerator_ne_zero X2_ne_X doubled_point_isNonTwoTorsionRat
   dupPoint iterDup iterDup_isNonTwoTorsionRat)
open MagicSquared.Elliptic.SquareAndDoubleSquareTwists (square_twist_no_non_two_torsion_rat)

/-! ### 1. Exact Duplication Kernel Invariance `[2](P + T) = [2]P` -/

theorem X2_tauZero (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    X2 d (tauZeroX d X) (tauZeroY d X Y) = X2 d X Y := by
  have hX0 : X ≠ 0 := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hP).1
  have hY : Y ≠ 0 := hP.2
  have hroot : dupRoot d (tauZeroX d X) (tauZeroY d X Y) = dupRoot d X Y := by
    unfold dupRoot tauZeroX tauZeroY
    field_simp [hd, hX0, hY]; ring
  rw [X2_eq_sq, X2_eq_sq]
  exact congrArg (fun t => t ^ 2) hroot

theorem Y2_tauZero (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    Y2 d (tauZeroX d X) (tauZeroY d X Y) = Y2 d X Y := by
  have hX0 : X ≠ 0 := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hP).1
  have hY : Y ≠ 0 := hP.2
  have hY' : tauZeroY d X Y ≠ 0 :=
    (twoTorsion_translations_preserve_nonTwoTorsion hd hP).1.2
  have hr : dupRoot d (tauZeroX d X) (tauZeroY d X Y) = dupRoot d X Y := by
    unfold dupRoot tauZeroX tauZeroY; field_simp [hd, hX0, hY]; ring
  have hs : dupSubRoot d (tauZeroX d X) (tauZeroY d X Y) = -dupSubRoot d X Y := by
    unfold dupSubRoot tauZeroX tauZeroY; field_simp [hd, hX0, hY]; ring
  have ha : dupAddRoot d (tauZeroX d X) (tauZeroY d X Y) = -dupAddRoot d X Y := by
    unfold dupAddRoot tauZeroX tauZeroY; field_simp [hd, hX0, hY]; ring
  rw [Y2_eq_prod_roots d _ _ hY', Y2_eq_prod_roots d X Y hY, hr, hs, ha]
  ring

theorem dupPoint_tauZero (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    dupPoint d (tauZero d X Y) = dupPoint d (X, Y) :=
  Prod.ext (X2_tauZero d X Y hd hP) (Y2_tauZero d X Y hd hP)

theorem X2_tauPos (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    X2 d (tauPosX d X) (tauPosY d X Y) = X2 d X Y := by
  have hXd : X ≠ d := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hP).2.1
  have hsub : X - d ≠ 0 := sub_ne_zero.mpr hXd
  have hY : Y ≠ 0 := hP.2
  have hroot : dupRoot d (tauPosX d X) (tauPosY d X Y) = -dupRoot d X Y := by
    unfold dupRoot tauPosX tauPosY
    field_simp [hd, hsub, hY]; ring
  rw [X2_eq_sq, X2_eq_sq]
  change (dupRoot d (tauPosX d X) (tauPosY d X Y)) ^ 2 = (dupRoot d X Y) ^ 2
  rw [hroot]; ring

theorem Y2_tauPos (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    Y2 d (tauPosX d X) (tauPosY d X Y) = Y2 d X Y := by
  have hXd : X ≠ d := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hP).2.1
  have hsub : X - d ≠ 0 := sub_ne_zero.mpr hXd
  have hY : Y ≠ 0 := hP.2
  have hY' : tauPosY d X Y ≠ 0 :=
    (twoTorsion_translations_preserve_nonTwoTorsion hd hP).2.1.2
  have hr : dupRoot d (tauPosX d X) (tauPosY d X Y) = -dupRoot d X Y := by
    unfold dupRoot tauPosX tauPosY; field_simp [hd, hsub, hY]; ring
  have hs : dupSubRoot d (tauPosX d X) (tauPosY d X Y) = dupSubRoot d X Y := by
    unfold dupSubRoot tauPosX tauPosY; field_simp [hd, hsub, hY]; ring
  have ha : dupAddRoot d (tauPosX d X) (tauPosY d X Y) = -dupAddRoot d X Y := by
    unfold dupAddRoot tauPosX tauPosY; field_simp [hd, hsub, hY]; ring
  rw [Y2_eq_prod_roots d _ _ hY', Y2_eq_prod_roots d X Y hY, hr, hs, ha]
  ring

theorem dupPoint_tauPos (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    dupPoint d (tauPos d X Y) = dupPoint d (X, Y) :=
  Prod.ext (X2_tauPos d X Y hd hP) (Y2_tauPos d X Y hd hP)

theorem X2_tauNeg (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    X2 d (tauNegX d X) (tauNegY d X Y) = X2 d X Y := by
  have hP' : IsNonTwoTorsionPointRat (-d) X Y := by
    refine ⟨?_, hP.2⟩
    have hc := hP.1; unfold OnCongruentCurveRat at hc ⊢; rw [neg_sq]; exact hc
  have h := X2_tauPos (-d) X Y (neg_ne_zero.mpr hd) hP'
  have hx : tauPosX (-d) X = tauNegX d X := by unfold tauPosX tauNegX; ring
  have hy : tauPosY (-d) X Y = tauNegY d X Y := by unfold tauPosY tauNegY; ring
  rw [hx, hy, X2_neg_d, X2_neg_d] at h; exact h

theorem Y2_tauNeg (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    Y2 d (tauNegX d X) (tauNegY d X Y) = Y2 d X Y := by
  have hP' : IsNonTwoTorsionPointRat (-d) X Y := by
    refine ⟨?_, hP.2⟩
    have hc := hP.1; unfold OnCongruentCurveRat at hc ⊢; rw [neg_sq]; exact hc
  have h := Y2_tauPos (-d) X Y (neg_ne_zero.mpr hd) hP'
  have hx : tauPosX (-d) X = tauNegX d X := by unfold tauPosX tauNegX; ring
  have hy : tauPosY (-d) X Y = tauNegY d X Y := by unfold tauPosY tauNegY; ring
  rw [hx, hy, Y2_neg_d, Y2_neg_d] at h; exact h

theorem dupPoint_tauNeg (d X Y : ℚ) (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    dupPoint d (tauNeg d X Y) = dupPoint d (X, Y) :=
  Prod.ext (X2_tauNeg d X Y hd hP) (Y2_tauNeg d X Y hd hP)

/-! ### 2. Strict Distinctness of the 4 Klein-4 Abscissas and 8-Point Orbit -/

theorem kleinFourAbscissas_nodup {d X Y : ℚ}
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    [X, tauZeroX d X, tauPosX d X, tauNegX d X].Nodup := by
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hP with ⟨hX0, hXd, hXnd⟩
  have hsub : X - d ≠ 0 := sub_ne_zero.mpr hXd
  have hadd : X + d ≠ 0 := fun h => hXnd (by linarith)
  have hpos_sq : 0 < X ^ 2 + d ^ 2 := X_sq_add_d_sq_pos d X Y hP.1 hP.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h; unfold tauZeroX at h
    have heq : X ^ 2 + d ^ 2 = 0 := by
      have h1 := (eq_div_iff hX0).mp h; linarith
    linarith
  · intro h; unfold tauPosX at h
    have heq : X ^ 2 - 2 * d * X - d ^ 2 = 0 := by
      have h1 := (eq_div_iff hsub).mp h; linarith
    exact sub_numerator_ne_zero hd X heq
  · intro h; unfold tauNegX at h
    have heq : X ^ 2 + 2 * d * X - d ^ 2 = 0 := by
      have h1 := (eq_div_iff hadd).mp h; linarith
    exact add_numerator_ne_zero hd X heq
  · intro h; unfold tauZeroX tauPosX at h
    have heq : d * (X ^ 2 + 2 * d * X - d ^ 2) = 0 := by
      field_simp [hX0, hsub] at h; linarith
    exact mul_ne_zero hd (add_numerator_ne_zero hd X) heq
  · intro h; unfold tauZeroX tauNegX at h
    have heq : d * (X ^ 2 - 2 * d * X - d ^ 2) = 0 := by
      field_simp [hX0, hadd] at h; linarith
    exact mul_ne_zero hd (sub_numerator_ne_zero hd X) heq
  · intro h; unfold tauPosX tauNegX at h
    have heq : 2 * d * (X ^ 2 + d ^ 2) = 0 := by
      field_simp [hsub, hadd] at h; linarith
    exact mul_ne_zero (mul_ne_zero two_ne_zero hd) (ne_of_gt hpos_sq) heq

/-- Explicit 8-element `E_d(ℚ)[2] × {±1}` non-2-torsion orbit generated by `(X, Y)`. -/
def eightFoldOrbit (d X Y : ℚ) : List (ℚ × ℚ) :=
  [(X, Y), (X, -Y),
   tauZero d X Y, negPoint (tauZeroX d X) (tauZeroY d X Y),
   tauPos d X Y, negPoint (tauPosX d X) (tauPosY d X Y),
   tauNeg d X Y, negPoint (tauNegX d X) (tauNegY d X Y)]

theorem eightFoldOrbit_nodup_and_nonTwoTorsion {d X Y : ℚ}
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    (eightFoldOrbit d X Y).length = 8 ∧
    (eightFoldOrbit d X Y).Nodup ∧
    (∀ Q ∈ eightFoldOrbit d X Y, IsNonTwoTorsionPointRat d Q.1 Q.2) := by
  have htr := twoTorsion_translations_preserve_nonTwoTorsion hd hP
  have hnodupX := kleinFourAbscissas_nodup hd hP
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodupX
  rcases hnodupX with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
  refine ⟨rfl, ?_, ?_⟩
  · unfold eightFoldOrbit tauZero tauPos tauNeg negPoint
    have hneY : ∀ {a b : ℚ}, b ≠ 0 → (a, b) ≠ (a, -b) := fun hb heq =>
      hb (by have h2 : _ = _ := congrArg Prod.snd heq; dsimp at h2; linarith)
    have hneX : ∀ {a₁ b₁ a₂ b₂ : ℚ}, a₁ ≠ a₂ → (a₁, b₁) ≠ (a₂, b₂) :=
      fun hne heq => hne (congrArg Prod.fst heq)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hneY hP.2, hneX h01, hneX h01, hneX h02, hneX h02, hneX h03, hneX h03⟩,
      ⟨hneX h01, hneX h01, hneX h02, hneX h02, hneX h03, hneX h03⟩,
      ⟨hneY htr.1.2, hneX h12, hneX h12, hneX h13, hneX h13⟩,
      ⟨hneX h12, hneX h12, hneX h13, hneX h13⟩,
      ⟨hneY htr.2.1.2, hneX h23, hneX h23⟩,
      ⟨hneX h23, hneX h23⟩,
      hneY htr.2.2.2⟩
  · intro Q hQ
    unfold eightFoldOrbit tauZero tauPos tauNeg negPoint at hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP
    · exact (isNonTwoTorsionPointRat_neg d X Y).mpr hP
    · exact htr.1
    · exact (isNonTwoTorsionPointRat_neg d _ _).mpr htr.1
    · exact htr.2.1
    · exact (isNonTwoTorsionPointRat_neg d _ _).mpr htr.2.1
    · exact htr.2.2
    · exact (isNonTwoTorsionPointRat_neg d _ _).mpr htr.2.2

/-! ### 3. Unique Square-Abscissa Coset Representative -/

/-- If a non-2-torsion point `(X, Y)` on `E_d(ℚ)` (`d ≠ 0`) has a square abscissa `X = r^2`, then
none of its three 2-torsion translates `tauZeroX d X`, `tauPosX d X`, or `tauNegX d X` can be a
rational square. -/
theorem unique_square_abscissa_in_kleinFour_coset {d X Y : ℚ}
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) (hsq : ∃ r : ℚ, X = r ^ 2) :
    (¬ ∃ s : ℚ, tauZeroX d X = s ^ 2) ∧
    (¬ ∃ s : ℚ, tauPosX d X = s ^ 2) ∧
    (¬ ∃ s : ℚ, tauNegX d X = s ^ 2) := by
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hP with ⟨hX0, hXd, hXnd⟩
  rcases hsq with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := fun h0 => hX0 (by rw [hr, h0]; ring)
  have hY : Y ≠ 0 := hP.2
  have hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X := hP.1
  have aux_pos : ∀ {d' : ℚ}, d' ≠ 0 → IsNonTwoTorsionPointRat d' X Y →
      ¬ ∃ s : ℚ, tauPosX d' X = s ^ 2 := by
    intro d' hd' hP' ⟨s, hs⟩
    rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hP' with ⟨_, hXd', hXnd'⟩
    have hsub' : X - d' ≠ 0 := sub_ne_zero.mpr hXd'
    have hadd' : X + d' ≠ 0 := fun h => hXnd' (by linarith)
    have hcurve' : Y ^ 2 = X ^ 3 - d' ^ 2 * X := hP'.1
    have hs_ne : s ≠ 0 := by
      intro hs0
      have h0 : d' * (X + d') / (X - d') = 0 := by unfold tauPosX at hs; rw [hs, hs0]; ring
      exact div_ne_zero (mul_ne_zero hd' hadd') hsub' h0
    set k : ℚ := s * (X - d') * r / Y
    have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hs_ne hsub') hr_ne) hY
    have hmul : s ^ 2 * (X - d') = d' * (X + d') := by
      unfold tauPosX at hs
      exact ((div_eq_iff hsub').mp hs).symm
    have hd_eq : d' = k ^ 2 := by
      dsimp [k]
      field_simp [hY]
      calc
        d' * Y ^ 2 = d' * (X ^ 3 - d' ^ 2 * X) := by rw [hcurve']
        _ = (d' * (X + d')) * (X - d') * X := by ring
        _ = (s ^ 2 * (X - d')) * (X - d') * r ^ 2 := by rw [← hmul, hr]
        _ = (s * (X - d') * r) ^ 2 := by ring
    apply square_twist_no_non_two_torsion_rat hk
    refine ⟨X, Y, ?_⟩
    rw [← hd_eq]
    exact hP'
  refine ⟨?_, aux_pos hd hP, ?_⟩
  · rintro ⟨s, hs⟩
    have hmul : -d ^ 2 = s ^ 2 * X := (div_eq_iff hX0).mp hs
    rw [hr] at hmul
    have hsr : -d ^ 2 = (s * r) ^ 2 := by linear_combination hmul
    have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hnonneg : 0 ≤ (s * r) ^ 2 := sq_nonneg (s * r)
    linarith
  · intro hex
    have hP' : IsNonTwoTorsionPointRat (-d) X Y := by
      refine ⟨?_, hY⟩
      unfold OnCongruentCurveRat; rw [neg_sq]; exact hcurve
    apply aux_pos (neg_ne_zero.mpr hd) hP'
    rcases hex with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have hx : tauPosX (-d) X = tauNegX d X := by unfold tauPosX tauNegX; ring
    rw [hx]; exact hs

/-! ### 4. Chord Triplication `[3]P` and Absence of Rational `6`-Torsion and `2^n * 3`-Torsion -/

/-- Abscissa, ordinate, and pair of `[3]P = P + [2]P` on `E_d(ℚ)`. -/
def tripleX (d X Y : ℚ) : ℚ := addX X Y (X2 d X Y) (Y2 d X Y)
def tripleY (d X Y : ℚ) : ℚ := addY X Y (X2 d X Y) (Y2 d X Y)
def triplePoint (d X Y : ℚ) : ℚ × ℚ := addPoint X Y (X2 d X Y) (Y2 d X Y)

/-- For every `d ≠ 0` and non-2-torsion `(X, Y)` on `E_d(ℚ)`, `[3](X, Y)` lies on `E_d(ℚ)`. -/
theorem triplePoint_on_curve (d X Y : ℚ)
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    OnCongruentCurveRat d (tripleX d X Y) (tripleY d X Y) := by
  have hP2 := doubled_point_isNonTwoTorsionRat d X Y hd hP
  have hne : X ≠ X2 d X Y := (X2_ne_X d X Y hd hP.1 hP.2).symm
  exact chord_addition_on_curve d X Y (X2 d X Y) (Y2 d X Y) hP.1 hP2.1 hne

/-- **Absence of Rational 6-Torsion on Congruent Number Curves (`[3]P ∉ E_d(ℚ)[2]`).**
For every nonzero `d : ℚ` and every non-2-torsion rational point `(X, Y)` on `E_d`, the tripled
point `(tripleX d X Y, tripleY d X Y)` is strictly non-2-torsion (`tripleY ≠ 0` and
`tripleX ∉ {0, d, -d}`). -/
theorem triplePoint_isNonTwoTorsionRat (d X Y : ℚ)
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    IsNonTwoTorsionPointRat d (tripleX d X Y) (tripleY d X Y) := by
  have hcurve3 := triplePoint_on_curve d X Y hd hP
  refine ⟨hcurve3, ?_⟩
  intro hY3
  have hP2 := doubled_point_isNonTwoTorsionRat d X Y hd hP
  have hne12 : X ≠ X2 d X Y := (X2_ne_X d X Y hd hP.1 hP.2).symm
  have hPneg : IsNonTwoTorsionPointRat d X (-Y) := (isNonTwoTorsionPointRat_neg d X Y).mpr hP
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hP with ⟨hX0, hXd, hXnd⟩
  have h4ne : X2 d (X2 d X Y) (Y2 d X Y) ≠ X2 d X Y :=
    X2_ne_X d (X2 d X Y) (Y2 d X Y) hd hP2.1 hP2.2
  rcases (two_torsion_iff_rat hcurve3).mp hY3 with hT0 | hTd | hTnd
  · have hcancel := addPoint_cancel_left X Y (X2 d X Y) (Y2 d X Y) hne12
      (by change tripleX d X Y ≠ X; rw [hT0]; exact hX0.symm)
    change addPoint (tripleX d X Y) (tripleY d X Y) X (-Y) = (X2 d X Y, Y2 d X Y) at hcancel
    rw [hT0, hY3, addPoint_comm X (-Y) 0 0 hX0,
        addPoint_twoTorsion_zero d X (-Y) hPneg.1 hX0] at hcancel
    have hx : X2 d X Y = tauZeroX d X := (congrArg Prod.fst hcancel).symm
    have hy : Y2 d X Y = tauZeroY d X (-Y) := (congrArg Prod.snd hcancel).symm
    have heq : X2 d (X2 d X Y) (Y2 d X Y) = X2 d X Y := by
      rw [hx, hy, X2_tauZero d X (-Y) hd hPneg, X2_neg_Y, ← hx]
    exact h4ne heq
  · have hcancel := addPoint_cancel_left X Y (X2 d X Y) (Y2 d X Y) hne12
      (by change tripleX d X Y ≠ X; rw [hTd]; exact hXd.symm)
    change addPoint (tripleX d X Y) (tripleY d X Y) X (-Y) = (X2 d X Y, Y2 d X Y) at hcancel
    rw [hTd, hY3, addPoint_comm X (-Y) d 0 hXd,
        addPoint_twoTorsion_pos d X (-Y) hPneg.1 hXd] at hcancel
    have hx : X2 d X Y = tauPosX d X := (congrArg Prod.fst hcancel).symm
    have hy : Y2 d X Y = tauPosY d X (-Y) := (congrArg Prod.snd hcancel).symm
    have heq : X2 d (X2 d X Y) (Y2 d X Y) = X2 d X Y := by
      rw [hx, hy, X2_tauPos d X (-Y) hd hPneg, X2_neg_Y, ← hx]
    exact h4ne heq
  · have hcancel := addPoint_cancel_left X Y (X2 d X Y) (Y2 d X Y) hne12
      (by change tripleX d X Y ≠ X; rw [hTnd]; exact hXnd.symm)
    change addPoint (tripleX d X Y) (tripleY d X Y) X (-Y) = (X2 d X Y, Y2 d X Y) at hcancel
    rw [hTnd, hY3, addPoint_comm X (-Y) (-d) 0 hXnd,
        addPoint_twoTorsion_neg d X (-Y) hPneg.1 hXnd] at hcancel
    have hx : X2 d X Y = tauNegX d X := (congrArg Prod.fst hcancel).symm
    have hy : Y2 d X Y = tauNegY d X (-Y) := (congrArg Prod.snd hcancel).symm
    have heq : X2 d (X2 d X Y) (Y2 d X Y) = X2 d X Y := by
      rw [hx, hy, X2_tauNeg d X (-Y) hd hPneg, X2_neg_Y, ← hx]
    exact h4ne heq

/-- Explicit coordinate form of absence of rational 6-torsion on `E_d(ℚ)` (`d ≠ 0`). -/
theorem no_rational_six_torsion_on_congruent_curve (d X Y : ℚ)
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    tripleX d X Y ≠ 0 ∧ tripleX d X Y ≠ d ∧ tripleX d X Y ≠ -d ∧ tripleY d X Y ≠ 0 := by
  have h3 := triplePoint_isNonTwoTorsionRat d X Y hd hP
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion h3 with ⟨h0, hd1, hd2⟩
  exact ⟨h0, hd1, hd2, h3.2⟩

/-- **Absence of All `2^n * 3`-Torsion (`E_d(ℚ)[2^n * 3] = E_d(ℚ)[2]`).**
For every `d ≠ 0`, `n : ℕ`, and non-2-torsion point `(X, Y)` on `E_d(ℚ)`, `[2^n]([3](X, Y))`
remains strictly non-2-torsion (eliminating torsion orders `3, 6, 12, 24, ...` alongside `4, 8, ...`). -/
theorem no_two_pow_mul_three_torsion_on_congruent_curve (d : ℚ) (hd : d ≠ 0) (n : ℕ)
    (X Y : ℚ) (hP : IsNonTwoTorsionPointRat d X Y) :
    IsNonTwoTorsionPointRat d
      (iterDup d n (triplePoint d X Y)).1 (iterDup d n (triplePoint d X Y)).2 ∧
    (iterDup d n (triplePoint d X Y)).1 ∉ [(0 : ℚ), d, -d] := by
  have h3 := triplePoint_isNonTwoTorsionRat d X Y hd hP
  have hiter := iterDup_isNonTwoTorsionRat d hd n (triplePoint d X Y) h3
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hiter with ⟨h0, hd1, hd2⟩
  refine ⟨hiter, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h0, hd1, hd2⟩

end MagicSquared.Elliptic.TriplicationAndSixTorsion

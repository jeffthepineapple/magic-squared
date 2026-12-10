import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Full Equivalence Between Magic Squares of Squares and Four Pythagorean Triangles

`MagicSquared.Core.Pythagorean` proves the forward direction (`four_pythagorean_triangles_of_magic`):
any `3×3` magic square of distinct positive squares with center `c²` (`0 < c`) yields four right
triangles `(pᵢ, qᵢ, c)` (`0 < pᵢ < qᵢ`, `pᵢ² + qᵢ² = c²`) with pairwise distinct step sizes
`2 pᵢ qᵢ` satisfying `p₃ q₃ = p₁ q₁ + p₂ q₂` and `p₄ q₄ = |p₁ q₁ - p₂ q₂|`.

This module establishes the converse construction (`magic_of_four_pythagorean_triangles`) via
`lucasSquare ((c : ℤ) ^ 2) (2 * p₁ * q₁) (2 * p₂ * q₂)` and combines both directions into the
exact equivalence (`four_pythagorean_triangles_iff_exists_magic`).
-/

namespace MagicSquared.Core.PythagoreanEquiv

/-- For a Pythagorean pair `p² + q² = c²` with `0 < p < q`, the symmetric shifts
`c² - 2 p q = (q - p)²` and `c² + 2 p q = (q + p)²` over `ℤ` are identities with positive roots. -/
theorem pythagorean_shift_sq_identities {p q c : ℕ} (h : p ^ 2 + q ^ 2 = c ^ 2) :
    (c : ℤ) ^ 2 - 2 * (p : ℤ) * (q : ℤ) = ((q : ℤ) - (p : ℤ)) ^ 2 ∧
    (c : ℤ) ^ 2 + 2 * (p : ℤ) * (q : ℤ) = ((q : ℤ) + (p : ℤ)) ^ 2 := by
  have hz : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h
  exact ⟨by linarith [sq_sub_sq (q : ℤ) (p : ℤ), sub_sq (q : ℤ) (p : ℤ)],
         by linarith [add_sq (q : ℤ) (p : ℤ)]⟩

/-- A Pythagorean pair `p² + q² = c²` with `0 < p < q` produces positive squares at both
`c² - 2 p q` and `c² + 2 p q`. -/
theorem pythagorean_shifts_are_posSquares {p q c : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : p ^ 2 + q ^ 2 = c ^ 2) :
    IsPosSquare ((c : ℤ) ^ 2 - 2 * (p : ℤ) * (q : ℤ)) ∧
    IsPosSquare ((c : ℤ) ^ 2 + 2 * (p : ℤ) * (q : ℤ)) := by
  obtain ⟨hsub, hadd⟩ := pythagorean_shift_sq_identities h
  refine ⟨(isPosSquare_iff_exists_pos_root _).mpr ⟨(q : ℤ) - (p : ℤ), by omega, hsub⟩,
          (isPosSquare_iff_exists_pos_root _).mpr ⟨(q : ℤ) + (p : ℤ), by omega, hadd⟩⟩

/-- Any Lucas square with ordered positive parameters `0 < v < u` and `u ≠ 2 * v` has all nine
entries pairwise distinct. -/
theorem allDistinct_lucasSquare_of_ordered (C u v : ℤ) (hv : 0 < v) (hvu : v < u)
    (hu2v : u ≠ 2 * v) : AllDistinct (lucasSquare C u v) := by
  rw [distinct_lucas_iff]
  refine ⟨?_, ?_, ?_, ?_, hu2v, ?_, ?_, ?_⟩ <;> omega

/-- Converse with minimal distinctness hypothesis: four Pythagorean triangles with hypotenuse `c`,
`p₂ q₂ < p₁ q₁`, `p₃ q₃ = p₁ q₁ + p₂ q₂`, `p₄ q₄ = p₁ q₁ - p₂ q₂`, and `2 p₂ q₂ ≠ 2 p₄ q₄`
assemble into the valid magic square of squares
`lucasSquare ((c : ℤ) ^ 2) (2 * p₁ * q₁) (2 * p₂ * q₂)`. -/
theorem magic_of_four_pythagorean_triangles_min (c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ)
    (hc : 0 < c)
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (hs24 : 2 * p₂ * q₂ ≠ 2 * p₄ * q₄)
    (hlt : p₂ * q₂ < p₁ * q₁)
    (hsum : p₃ * q₃ = p₁ * q₁ + p₂ * q₂)
    (hdiff : p₄ * q₄ = p₁ * q₁ - p₂ * q₂) :
    IsMagicSquareOfSquares
      (lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * (q₁ : ℤ)) (2 * (p₂ : ℤ) * (q₂ : ℤ))) := by
  set C : ℤ := (c : ℤ) ^ 2
  set u : ℤ := 2 * (p₁ : ℤ) * (q₁ : ℤ)
  set v : ℤ := 2 * (p₂ : ℤ) * (q₂ : ℤ)
  have hp2q2_pos : 0 < p₂ * q₂ := Nat.mul_pos h2.1 (lt_trans h2.1 h2.2.1)
  have hv_pos : 0 < v := by
    have hz : (0 : ℤ) < ((p₂ * q₂ : ℕ) : ℤ) := by exact_mod_cast hp2q2_pos
    push_cast at hz
    dsimp [v]
    linarith
  have hvu : v < u := by
    have hz : ((p₂ * q₂ : ℕ) : ℤ) < ((p₁ * q₁ : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at hz
    dsimp [u, v]
    linarith
  have hdiff_add : p₄ * q₄ + p₂ * q₂ = p₁ * q₁ := by omega
  have hdiff_z : (p₄ : ℤ) * (q₄ : ℤ) + (p₂ : ℤ) * (q₂ : ℤ) = (p₁ : ℤ) * (q₁ : ℤ) := by
    have hz : ((p₄ * q₄ + p₂ * q₂ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) := by exact_mod_cast hdiff_add
    push_cast at hz
    exact hz
  have hsum_z : (p₃ : ℤ) * (q₃ : ℤ) = (p₁ : ℤ) * (q₁ : ℤ) + (p₂ : ℤ) * (q₂ : ℤ) := by
    have hz : ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) := by exact_mod_cast hsum
    push_cast at hz
    exact hz
  have hu2v : u ≠ 2 * v := by
    intro heq
    apply hs24
    have hz : 2 * (p₂ : ℤ) * (q₂ : ℤ) = 2 * (p₄ : ℤ) * (q₄ : ℤ) := by
      dsimp [u, v] at heq
      linarith
    have hnat : ((2 * p₂ * q₂ : ℕ) : ℤ) = ((2 * p₄ * q₄ : ℕ) : ℤ) := by
      push_cast
      exact hz
    exact_mod_cast hnat
  have hdist : AllDistinct (lucasSquare C u v) :=
    allDistinct_lucasSquare_of_ordered C u v hv_pos hvu hu2v
  obtain ⟨h1_sub, h1_add⟩ := pythagorean_shifts_are_posSquares h1.1 h1.2.1 h1.2.2
  obtain ⟨h2_sub, h2_add⟩ := pythagorean_shifts_are_posSquares h2.1 h2.2.1 h2.2.2
  obtain ⟨h3_sub, h3_add⟩ := pythagorean_shifts_are_posSquares h3.1 h3.2.1 h3.2.2
  obtain ⟨h4_sub, h4_add⟩ := pythagorean_shifts_are_posSquares h4.1 h4.2.1 h4.2.2
  have hC_posSq : IsPosSquare C :=
    (isPosSquare_iff_exists_pos_root C).mpr ⟨(c : ℤ), by exact_mod_cast hc, rfl⟩
  have he_01 : C + u + v = (c : ℤ) ^ 2 + 2 * (p₃ : ℤ) * (q₃ : ℤ) := by dsimp [C, u, v]; linarith
  have he_21 : C - u - v = (c : ℤ) ^ 2 - 2 * (p₃ : ℤ) * (q₃ : ℤ) := by dsimp [C, u, v]; linarith
  have he_10 : C + u - v = (c : ℤ) ^ 2 + 2 * (p₄ : ℤ) * (q₄ : ℤ) := by dsimp [C, u, v]; linarith
  have he_12 : C - u + v = (c : ℤ) ^ 2 - 2 * (p₄ : ℤ) * (q₄ : ℤ) := by dsimp [C, u, v]; linarith
  have hpos : AllPositiveSquares (lucasSquare C u v) := by
    intro x hx
    simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1_sub
    · rw [he_01]; exact h3_add
    · exact h2_sub
    · rw [he_10]; exact h4_add
    · exact hC_posSq
    · rw [he_12]; exact h4_sub
    · exact h2_add
    · rw [he_21]; exact h3_sub
    · exact h1_add
  exact ⟨⟨3 * C, lucasSquare_isMagicSum C u v⟩, hdist, hpos⟩

/-- **Converse of `four_pythagorean_triangles_of_magic`.**
Given `0 < c` and four Pythagorean pairs `(pᵢ, qᵢ)` with `0 < pᵢ < qᵢ`, `pᵢ² + qᵢ² = c²`,
pairwise distinct step sizes `2 pᵢ qᵢ`, `p₂ q₂ < p₁ q₁`, `p₃ q₃ = p₁ q₁ + p₂ q₂`, and
`p₄ q₄ = p₁ q₁ - p₂ q₂`, the Lucas square
`lucasSquare ((c : ℤ) ^ 2) (2 * p₁ * q₁) (2 * p₂ * q₂)` is a `3×3` magic square of distinct
positive squares. -/
theorem magic_of_four_pythagorean_triangles (c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ)
    (hc : 0 < c)
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (hsteps :
      2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
      2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
      2 * p₃ * q₃ ≠ 2 * p₄ * q₄)
    (hlt : p₂ * q₂ < p₁ * q₁)
    (hsum : p₃ * q₃ = p₁ * q₁ + p₂ * q₂)
    (hdiff : p₄ * q₄ = p₁ * q₁ - p₂ * q₂) :
    IsMagicSquareOfSquares
      (lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * (q₁ : ℤ)) (2 * (p₂ : ℤ) * (q₂ : ℤ))) :=
  magic_of_four_pythagorean_triangles_min c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄
    hc h1 h2 h3 h4 hsteps.2.2.2.2.1 hlt hsum hdiff

/-- Strengthened forward extraction with canonical area ordering `p₂ q₂ < p₁ q₁` and
`p₄ q₄ = p₁ q₁ - p₂ q₂`. -/
theorem ordered_four_pythagorean_triangles_of_magic (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, _hpairs, hsteps, hsum, hdiff⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have hp4q4_pos : 0 < p₄ * q₄ := Nat.mul_pos h4.1 (lt_trans h4.1 h4.2.1)
  have hne12 : p₂ * q₂ ≠ p₁ * q₁ := by
    intro heq
    apply hsteps.1
    omega
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hsteps, hlt, hsum, ?_⟩
    omega
  · refine ⟨p₂, q₂, p₁, q₁, p₃, q₃, p₄, q₄, h2, h1, h3, h4,
      ⟨hsteps.1.symm, hsteps.2.2.2.1, hsteps.2.2.2.2.1,
       hsteps.2.1, hsteps.2.2.1, hsteps.2.2.2.2.2⟩,
      hgt, by omega, ?_⟩
    omega

/-- **Full Equivalence (`four_pythagorean_triangles_iff_exists_magic`).**
For any `0 < c`, four Pythagorean triangles with hypotenuse `c`, pairwise distinct steps
`2 pᵢ qᵢ`, `p₂ q₂ < p₁ q₁`, `p₃ q₃ = p₁ q₁ + p₂ q₂`, and `p₄ q₄ = p₁ q₁ - p₂ q₂` exist if and
only if there exists a `3×3` magic square of distinct positive squares with center `c²`. -/
theorem four_pythagorean_triangles_iff_exists_magic (c : ℕ) (hc : 0 < c) :
    (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) ↔
    (∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (c : ℤ) ^ 2) := by
  constructor
  · rintro ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hsteps, hlt, hsum, hdiff⟩
    exact ⟨lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * (q₁ : ℤ)) (2 * (p₂ : ℤ) * (q₂ : ℤ)),
      magic_of_four_pythagorean_triangles c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄
        hc h1 h2 h3 h4 hsteps hlt hsum hdiff,
      rfl⟩
  · rintro ⟨S, hS, hcen⟩
    exact ordered_four_pythagorean_triangles_of_magic S hS c hc hcen

/-- Symmetric orientation of `four_pythagorean_triangles_iff_exists_magic` with `(∃ S, ...)` on the
left-hand side. -/
theorem exists_magic_iff_four_pythagorean_triangles (c : ℕ) (hc : 0 < c) :
    (∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (c : ℤ) ^ 2) ↔
    (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) :=
  (four_pythagorean_triangles_iff_exists_magic c hc).symm

/-- Global equivalence (quantifying over `c` as well): a `3×3` magic square of distinct positive
squares exists if and only if there exist `0 < c` and four equal-hypotenuse Pythagorean triangles
satisfying the area sum/difference equations. -/
theorem exists_magic_iff_exists_center_four_pythagorean_triangles :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
    (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      0 < c ∧
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) := by
  constructor
  · rintro ⟨S, hS⟩
    have hcen_sq : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
    obtain ⟨r, hr_pos, hr_eq⟩ := (isPosSquare_iff_exists_pos_root S.a11).mp hcen_sq
    have hc_pos : 0 < r.natAbs := Int.natAbs_pos.mpr (by omega)
    have hcen : S.a11 = ((r.natAbs : ℕ) : ℤ) ^ 2 := by
      rw [hr_eq, Int.natAbs_sq]
    obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hsteps, hlt, hsum, hdiff⟩ :=
      ordered_four_pythagorean_triangles_of_magic S hS r.natAbs hc_pos hcen
    exact ⟨r.natAbs, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hc_pos, h1, h2, h3, h4, hsteps, hlt, hsum, hdiff⟩
  · rintro ⟨c, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, hc, h1, h2, h3, h4, hsteps, hlt, hsum, hdiff⟩
    obtain ⟨S, hS, _⟩ :=
      (four_pythagorean_triangles_iff_exists_magic c hc).mp
        ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hsteps, hlt, hsum, hdiff⟩
    exact ⟨S, hS⟩

end MagicSquared.Core.PythagoreanEquiv

import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Minimum Four Ordered Representations and 36 Circle Lattice Points

For any `3×3` magic square of distinct positive squares `S` with center entry
`S.a11 = (c : ℤ) ^ 2` (`0 < c`), `four_pythagorean_triangles_of_magic` yields four
pairwise distinct ordered positive Pythagorean pairs `(p, q)` (`0 < p < q`, `p² + q² = c²`).

Packaging these into a `Finset (ℕ × ℕ)` gives at least `4` ordered first-octant
representations (`min_four_ordered_representations`). Applying coordinate swap and
independent sign flips produces `8 * F.card ≥ 32` distinct non-axial integer lattice
points `(±p, ±q), (±q, ±p)` on the circle `x² + y² = c²`, and adjoining the `4` axial
points `(±c, 0), (0, ±c)` yields at least `36` distinct integer lattice points
(`min_thirty_six_circle_lattice_points`).
-/

namespace MagicSquared.Gaussian.MinFourRepresentations

/-! ## Symmetry maps on `ℤ × ℤ` generating the 8-element dihedral orbit of `(p, q)` -/

private def toIntPair (pq : ℕ × ℕ) : ℤ × ℤ :=
  ((pq.1 : ℤ), (pq.2 : ℤ))

private def swapPair (xy : ℤ × ℤ) : ℤ × ℤ :=
  (xy.2, xy.1)

private def negFirst (xy : ℤ × ℤ) : ℤ × ℤ :=
  (-xy.1, xy.2)

private def negSecond (xy : ℤ × ℤ) : ℤ × ℤ :=
  (xy.1, -xy.2)

private theorem toIntPair_injective : Function.Injective toIntPair := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  simp only [toIntPair, Prod.mk.injEq, Nat.cast_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

private theorem swapPair_injective : Function.Injective swapPair := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [swapPair, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

private theorem negFirst_injective : Function.Injective negFirst := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [negFirst, Prod.mk.injEq, neg_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

private theorem negSecond_injective : Function.Injective negSecond := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [negSecond, Prod.mk.injEq, neg_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-! ## Stepwise doubling from first-octant representations to 8 non-axial images per pair -/

/-- Casts a finset of `ℕ × ℕ` pairs into `ℤ × ℤ`. -/
def octantLatticePoints (F : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  F.image toIntPair

/-- First-quadrant off-diagonal points `(p, q)` and `(q, p)`. -/
def quadrantOneLatticePoints (F : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  octantLatticePoints F ∪ (octantLatticePoints F).image swapPair

/-- Upper-half-plane non-axial points `(±p, q)` and `(±q, p)`. -/
def upperHalfLatticePoints (F : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  quadrantOneLatticePoints F ∪ (quadrantOneLatticePoints F).image negFirst

/-- All `8 * F.card` non-axial sign/swap images `(±p, ±q)` and `(±q, ±p)`. -/
def nonAxialLatticePoints (F : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  upperHalfLatticePoints F ∪ (upperHalfLatticePoints F).image negSecond

/-- The four axial lattice points `(c, 0), (-c, 0), (0, c), (0, -c)`. -/
def axialLatticePoints (c : ℕ) : Finset (ℤ × ℤ) :=
  [((c : ℤ), (0 : ℤ)), (-(c : ℤ), (0 : ℤ)), ((0 : ℤ), (c : ℤ)), ((0 : ℤ), -(c : ℤ))].toFinset

/-- Combined finset of `8 * F.card + 4` integer lattice points on `x² + y² = c²`. -/
def circleLatticePoints (c : ℕ) (F : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  nonAxialLatticePoints F ∪ axialLatticePoints c

private theorem octantLatticePoints_card (F : Finset (ℕ × ℕ)) :
    (octantLatticePoints F).card = F.card :=
  Finset.card_image_of_injective F toIntPair_injective

private theorem octantLatticePoints_mem {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2)
    {xy : ℤ × ℤ} (hxy : xy ∈ octantLatticePoints F) :
    0 < xy.1 ∧ xy.1 < xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hxy
  obtain ⟨hp, hpq_lt, hsq⟩ := hF (p, q) hpq
  dsimp [toIntPair]
  refine ⟨by omega, by omega, ?_⟩
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hsq
  push_cast at hcast
  exact hcast

private theorem quadrantOneLatticePoints_card {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    (quadrantOneLatticePoints F).card = 2 * F.card := by
  unfold quadrantOneLatticePoints
  have hdisj : Disjoint (octantLatticePoints F) ((octantLatticePoints F).image swapPair) := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    obtain ⟨_, hlt1, _⟩ := octantLatticePoints_mem hF h1
    obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨_, hlt2, _⟩ := octantLatticePoints_mem hF huv
    dsimp [swapPair] at hlt1
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ swapPair_injective,
    octantLatticePoints_card]
  omega

private theorem quadrantOneLatticePoints_mem {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2)
    {xy : ℤ × ℤ} (hxy : xy ∈ quadrantOneLatticePoints F) :
    0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  rcases Finset.mem_union.mp hxy with h1 | h2
  · obtain ⟨hx, hlt, hsq⟩ := octantLatticePoints_mem hF h1
    exact ⟨hx, by omega, hsq⟩
  · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hu, hlt, hsq⟩ := octantLatticePoints_mem hF huv
    dsimp [swapPair]
    refine ⟨by omega, hu, ?_⟩
    linarith

private theorem upperHalfLatticePoints_card {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    (upperHalfLatticePoints F).card = 4 * F.card := by
  unfold upperHalfLatticePoints
  have hdisj :
      Disjoint (quadrantOneLatticePoints F) ((quadrantOneLatticePoints F).image negFirst) := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    obtain ⟨hx1, _, _⟩ := quadrantOneLatticePoints_mem hF h1
    obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hu1, _, _⟩ := quadrantOneLatticePoints_mem hF huv
    dsimp [negFirst] at hx1
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ negFirst_injective,
    quadrantOneLatticePoints_card hF]
  omega

private theorem upperHalfLatticePoints_mem {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2)
    {xy : ℤ × ℤ} (hxy : xy ∈ upperHalfLatticePoints F) :
    xy.1 ≠ 0 ∧ 0 < xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  rcases Finset.mem_union.mp hxy with h1 | h2
  · obtain ⟨hx, hy, hsq⟩ := quadrantOneLatticePoints_mem hF h1
    exact ⟨by omega, hy, hsq⟩
  · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hu, hv, hsq⟩ := quadrantOneLatticePoints_mem hF huv
    dsimp [negFirst]
    refine ⟨by omega, hv, ?_⟩
    have hneg : (-uv.1) ^ 2 + uv.2 ^ 2 = uv.1 ^ 2 + uv.2 ^ 2 := by ring
    rw [hneg, hsq]

/-- Each ordered first-octant representation in `F` generates `8` distinct non-axial integer
lattice points on `x² + y² = c²`. -/
theorem nonAxialLatticePoints_card {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    (nonAxialLatticePoints F).card = 8 * F.card := by
  unfold nonAxialLatticePoints
  have hdisj :
      Disjoint (upperHalfLatticePoints F) ((upperHalfLatticePoints F).image negSecond) := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    obtain ⟨_, hy1, _⟩ := upperHalfLatticePoints_mem hF h1
    obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨_, hv1, _⟩ := upperHalfLatticePoints_mem hF huv
    dsimp [negSecond] at hy1
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ negSecond_injective,
    upperHalfLatticePoints_card hF]
  omega

/-- Every point in `nonAxialLatticePoints F` lies off both coordinate axes and satisfies
`x² + y² = c²`. -/
theorem nonAxialLatticePoints_mem {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2)
    {xy : ℤ × ℤ} (hxy : xy ∈ nonAxialLatticePoints F) :
    xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  rcases Finset.mem_union.mp hxy with h1 | h2
  · obtain ⟨hx, hy, hsq⟩ := upperHalfLatticePoints_mem hF h1
    exact ⟨hx, by omega, hsq⟩
  · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hu, hv, hsq⟩ := upperHalfLatticePoints_mem hF huv
    dsimp [negSecond]
    refine ⟨hu, by omega, ?_⟩
    have hneg : uv.1 ^ 2 + (-uv.2) ^ 2 = uv.1 ^ 2 + uv.2 ^ 2 := by ring
    rw [hneg, hsq]

/-- For `0 < c`, the four axial points `(±c, 0), (0, ±c)` are pairwise distinct. -/
theorem axialLatticePoints_card {c : ℕ} (hc : 0 < c) :
    (axialLatticePoints c).card = 4 := by
  unfold axialLatticePoints
  have hnodup :
      [((c : ℤ), (0 : ℤ)), (-(c : ℤ), (0 : ℤ)), ((0 : ℤ), (c : ℤ)), ((0 : ℤ), -(c : ℤ))].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  exact List.toFinset_card_of_nodup hnodup

/-- Every point in `axialLatticePoints c` lies on a coordinate axis and satisfies `x² + y² = c²`. -/
theorem axialLatticePoints_mem {c : ℕ} {xy : ℤ × ℤ} (hxy : xy ∈ axialLatticePoints c) :
    (xy.1 = 0 ∨ xy.2 = 0) ∧ xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  unfold axialLatticePoints at hxy
  rw [List.mem_toFinset] at hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
  rcases hxy with rfl | rfl | rfl | rfl
  · exact ⟨Or.inr rfl, by ring⟩
  · exact ⟨Or.inr rfl, by ring⟩
  · exact ⟨Or.inl rfl, by ring⟩
  · exact ⟨Or.inl rfl, by ring⟩

/-- Non-axial and axial lattice point finsets are disjoint. -/
theorem disjoint_nonAxial_axial {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    Disjoint (nonAxialLatticePoints F) (axialLatticePoints c) := by
  rw [Finset.disjoint_left]
  intro xy h1 h2
  obtain ⟨hx0, hy0, _⟩ := nonAxialLatticePoints_mem hF h1
  obtain ⟨hax, _⟩ := axialLatticePoints_mem h2
  rcases hax with hx | hy
  · exact hx0 hx
  · exact hy0 hy

/-- Any finset `F` of ordered positive solutions to `p² + q² = c²` (`0 < c`) yields
`8 * F.card + 4` distinct integer lattice points on `x² + y² = c²`. -/
theorem circleLatticePoints_card {c : ℕ} (hc : 0 < c) {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    (circleLatticePoints c F).card = 8 * F.card + 4 := by
  unfold circleLatticePoints
  rw [Finset.card_union_of_disjoint (disjoint_nonAxial_axial hF),
    nonAxialLatticePoints_card hF, axialLatticePoints_card hc]

/-- Every point in `circleLatticePoints c F` satisfies `x² + y² = c²`. -/
theorem circleLatticePoints_mem {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2)
    {xy : ℤ × ℤ} (hxy : xy ∈ circleLatticePoints c F) :
    xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  rcases Finset.mem_union.mp hxy with h1 | h2
  · exact (nonAxialLatticePoints_mem hF h1).2.2
  · exact (axialLatticePoints_mem h2).2

/-! ## Main consequences for a `3×3` magic square of squares -/

/-- **Minimum Four Ordered Representations.** Any `3×3` magic square of squares `S` with center
`S.a11 = (c : ℤ) ^ 2` (`0 < c`) admits a finset `F : Finset (ℕ × ℕ)` of cardinality at least `4`
consisting of ordered positive Pythagorean pairs `0 < p < q` with `p² + q² = c²`. -/
theorem min_four_ordered_representations (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ F : Finset (ℕ × ℕ), 4 ≤ F.card ∧
      ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2 := by
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    h1, h2, h3, h4,
    ⟨hne12, hne13, hne14, hne23, hne24, hne34⟩, -, -, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  let L : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
  have hnodup : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨hne12, hne13, hne14⟩, ⟨hne23, hne24⟩, hne34⟩
  refine ⟨L.toFinset, ?_, ?_⟩
  · have hcard : L.toFinset.card = 4 := List.toFinset_card_of_nodup hnodup
    omega
  · intro pq hpq
    rw [List.mem_toFinset] at hpq
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- **Minimum 32 Non-Axial Lattice Points.** Any `3×3` magic square of squares `S` with center
`S.a11 = (c : ℤ) ^ 2` (`0 < c`) yields at least `32` distinct non-axial integer lattice points
`(x, y) : ℤ × ℤ` (`x ≠ 0`, `y ≠ 0`) satisfying `x² + y² = c²`. -/
theorem min_thirty_two_non_axial_lattice_points (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ N : Finset (ℤ × ℤ), 32 ≤ N.card ∧
      ∀ xy ∈ N, xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  obtain ⟨F, hcard, hF⟩ := min_four_ordered_representations S hS c hc hcen
  refine ⟨nonAxialLatticePoints F, ?_, fun xy hxy => nonAxialLatticePoints_mem hF hxy⟩
  have hN := nonAxialLatticePoints_card hF
  omega

/-- **Minimum 36 Circle Lattice Points.** Any `3×3` magic square of squares `S` with center
`S.a11 = (c : ℤ) ^ 2` (`0 < c`) yields at least `36` distinct integer lattice points
`(x, y) : ℤ × ℤ` satisfying `x² + y² = (c : ℤ) ^ 2` (`32` non-axial sign/swap images plus the `4`
axial points `(±c, 0), (0, ±c)`). -/
theorem min_thirty_six_circle_lattice_points (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ L : Finset (ℤ × ℤ), 36 ≤ L.card ∧
      ∀ xy ∈ L, xy.1 ^ 2 + xy.2 ^ 2 = (c : ℤ) ^ 2 := by
  obtain ⟨F, hcard, hF⟩ := min_four_ordered_representations S hS c hc hcen
  refine ⟨circleLatticePoints c F, ?_, fun xy hxy => circleLatticePoints_mem hF hxy⟩
  have hL := circleLatticePoints_card hc hF
  omega

end MagicSquared.Gaussian.MinFourRepresentations

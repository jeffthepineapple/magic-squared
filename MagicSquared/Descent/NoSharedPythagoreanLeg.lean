import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Disjointness of Pythagorean Legs Across Shared-Hypotenuse Triangles

If two distinct ordered Pythagorean pairs `(p₁, q₁) ≠ (p₂, q₂)` with `0 < p₁ < q₁` and
`0 < p₂ < q₂` share the same hypotenuse `c` (`p₁² + q₁² = c² = p₂² + q₂²`), they cannot share
any leg (`p₁ ≠ p₂`, `p₁ ≠ q₂`, `q₁ ≠ p₂`, `q₁ ≠ q₂`): matching like-ordered legs forces the
other legs to match by cancellation, while matching a smaller leg with a larger leg (`p₁ = q₂` or
`q₁ = p₂`) forces the opposite legs to match as well and contradicts `p₁ < q₁` and `p₂ < q₂`.

Applying this pairwise to the four Pythagorean triangles of a `3×3` magic square of squares
(`four_pythagorean_triangles_of_magic`) shows that all eight positive legs
`[p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄]` are pairwise distinct (`Nodup`).
-/

namespace MagicSquared.Descent.NoSharedPythagoreanLeg

private theorem nat_eq_of_sq_eq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.pow_lt_pow_left hab two_ne_zero).ne
  · exact hab
  · exact absurd h (Nat.pow_lt_pow_left hab two_ne_zero).ne'

/-- Two distinct ordered Pythagorean pairs `(p₁, q₁) ≠ (p₂, q₂)` with `p₁ < q₁`, `p₂ < q₂`, and
common hypotenuse `c` share no leg. -/
theorem no_shared_pythagorean_leg_of_lt {p₁ q₁ p₂ q₂ c : ℕ}
    (hne : (p₁, q₁) ≠ (p₂, q₂))
    (hpq₁ : p₁ < q₁) (hpq₂ : p₂ < q₂)
    (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2) :
    p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    subst hp
    have hq2 : q₁ ^ 2 = q₂ ^ 2 := by omega
    have hq : q₁ = q₂ := nat_eq_of_sq_eq hq2
    subst hq
    exact hne rfl
  · intro hpq
    subst hpq
    have hqp2 : q₁ ^ 2 = p₂ ^ 2 := by omega
    have hqp : q₁ = p₂ := nat_eq_of_sq_eq hqp2
    omega
  · intro hqp
    subst hqp
    have hpq2 : p₁ ^ 2 = q₂ ^ 2 := by omega
    have hpq : p₁ = q₂ := nat_eq_of_sq_eq hpq2
    omega
  · intro hq
    subst hq
    have hp2 : p₁ ^ 2 = p₂ ^ 2 := by omega
    have hp : p₁ = p₂ := nat_eq_of_sq_eq hp2
    subst hp
    exact hne rfl

/-- Two distinct positive ordered Pythagorean pairs `(p₁, q₁) ≠ (p₂, q₂)` with `0 < p₁ < q₁`,
`0 < p₂ < q₂`, and `p₁² + q₁² = c² = p₂² + q₂²` satisfy
`p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂`. -/
theorem no_shared_pythagorean_leg {p₁ q₁ p₂ q₂ c : ℕ}
    (hne : (p₁, q₁) ≠ (p₂, q₂))
    (_hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁)
    (_hp₂ : 0 < p₂) (hpq₂ : p₂ < q₂)
    (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2) :
    p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ :=
  no_shared_pythagorean_leg_of_lt hne hpq₁ hpq₂ h₁ h₂

/-- Two ordered Pythagorean pairs with common hypotenuse `c` and distinct products `p₁ * q₁ ≠ p₂ * q₂`
share no leg. -/
theorem no_shared_pythagorean_leg_of_area_ne {p₁ q₁ p₂ q₂ c : ℕ}
    (hprod : p₁ * q₁ ≠ p₂ * q₂)
    (hpq₁ : p₁ < q₁) (hpq₂ : p₂ < q₂)
    (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2) :
    p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ := by
  refine no_shared_pythagorean_leg_of_lt ?_ hpq₁ hpq₂ h₁ h₂
  rintro ⟨rfl, rfl⟩
  exact hprod rfl

/-- All four legs of two distinct ordered Pythagorean pairs with the same hypotenuse are
pairwise distinct. -/
theorem two_pythagorean_legs_nodup {p₁ q₁ p₂ q₂ c : ℕ}
    (hne : (p₁, q₁) ≠ (p₂, q₂))
    (_hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁)
    (_hp₂ : 0 < p₂) (hpq₂ : p₂ < q₂)
    (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2) :
    [p₁, q₁, p₂, q₂].Nodup := by
  obtain ⟨h11, h12, h21, h22⟩ := no_shared_pythagorean_leg_of_lt hne hpq₁ hpq₂ h₁ h₂
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.nodup_nil, not_or, not_false_eq_true, and_true]
  exact ⟨⟨hpq₁.ne, h11, h12⟩, ⟨h21, h22⟩, hpq₂.ne⟩

/-- Any four pairwise distinct ordered Pythagorean pairs with common hypotenuse `c` have all eight
legs `[p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄]` pairwise distinct (`Nodup`). -/
theorem four_pythagorean_legs_nodup {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ c : ℕ}
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (hne : (p₁, q₁) ≠ (p₂, q₂) ∧ (p₁, q₁) ≠ (p₃, q₃) ∧ (p₁, q₁) ≠ (p₄, q₄) ∧
      (p₂, q₂) ≠ (p₃, q₃) ∧ (p₂, q₂) ≠ (p₄, q₄) ∧ (p₃, q₃) ≠ (p₄, q₄)) :
    [p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄].Nodup := by
  obtain ⟨_, hpq₁, hc₁⟩ := h1
  obtain ⟨_, hpq₂, hc₂⟩ := h2
  obtain ⟨_, hpq₃, hc₃⟩ := h3
  obtain ⟨_, hpq₄, hc₄⟩ := h4
  obtain ⟨hne12, hne13, hne14, hne23, hne24, hne34⟩ := hne
  obtain ⟨hp1p2, hp1q2, hq1p2, hq1q2⟩ := no_shared_pythagorean_leg_of_lt hne12 hpq₁ hpq₂ hc₁ hc₂
  obtain ⟨hp1p3, hp1q3, hq1p3, hq1q3⟩ := no_shared_pythagorean_leg_of_lt hne13 hpq₁ hpq₃ hc₁ hc₃
  obtain ⟨hp1p4, hp1q4, hq1p4, hq1q4⟩ := no_shared_pythagorean_leg_of_lt hne14 hpq₁ hpq₄ hc₁ hc₄
  obtain ⟨hp2p3, hp2q3, hq2p3, hq2q3⟩ := no_shared_pythagorean_leg_of_lt hne23 hpq₂ hpq₃ hc₂ hc₃
  obtain ⟨hp2p4, hp2q4, hq2p4, hq2q4⟩ := no_shared_pythagorean_leg_of_lt hne24 hpq₂ hpq₄ hc₂ hc₄
  obtain ⟨hp3p4, hp3q4, hq3p4, hq3q4⟩ := no_shared_pythagorean_leg_of_lt hne34 hpq₃ hpq₄ hc₃ hc₄
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.nodup_nil, not_or, not_false_eq_true, and_true]
  exact ⟨⟨hpq₁.ne, hp1p2, hp1q2, hp1p3, hp1q3, hp1p4, hp1q4⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3, hq1p4, hq1q4⟩,
    ⟨hpq₂.ne, hp2p3, hp2q3, hp2p4, hp2q4⟩,
    ⟨hq2p3, hq2q3, hq2p4, hq2q4⟩,
    ⟨hpq₃.ne, hp3p4, hp3q4⟩,
    ⟨hq3p4, hq3q4⟩,
    hpq₄.ne⟩

private theorem legs_pos_and_lt_hyp {p q c : ℕ} (hp : 0 < p) (hpq : p < q)
    (hc : p ^ 2 + q ^ 2 = c ^ 2) : p < c ∧ q < c := by
  have hqc : q < c := by
    by_contra hle
    push_neg at hle
    have hq2 : c ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
    have hp2 : 0 < p ^ 2 := by positivity
    omega
  exact ⟨lt_trans hpq hqc, hqc⟩

/-- **Eight distinct Pythagorean legs.** The four Pythagorean triangles produced by
`four_pythagorean_triangles_of_magic` for a `3×3` magic square of squares with center `c²`
have all eight positive legs `[p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄]` pairwise distinct (`Nodup`)
and strictly between `0` and `c`. -/
theorem eight_pythagorean_legs_distinct (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      [p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄].Nodup ∧
      (∀ x ∈ [p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄], 0 < x ∧ x < c) ∧
      ((p₁, q₁) ≠ (p₂, q₂) ∧ (p₁, q₁) ≠ (p₃, q₃) ∧ (p₁, q₁) ≠ (p₄, q₄) ∧
        (p₂, q₂) ≠ (p₃, q₃) ∧ (p₂, q₂) ≠ (p₄, q₄) ∧ (p₃, q₃) ≠ (p₄, q₄)) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) := by
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hne, hsteps, hsum, hdiff⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have hnodup := four_pythagorean_legs_nodup h1 h2 h3 h4 hne
  obtain ⟨hp₁, hpq₁, hc₁⟩ := h1
  obtain ⟨hp₂, hpq₂, hc₂⟩ := h2
  obtain ⟨hp₃, hpq₃, hc₃⟩ := h3
  obtain ⟨hp₄, hpq₄, hc₄⟩ := h4
  obtain ⟨hp₁c, hq₁c⟩ := legs_pos_and_lt_hyp hp₁ hpq₁ hc₁
  obtain ⟨hp₂c, hq₂c⟩ := legs_pos_and_lt_hyp hp₂ hpq₂ hc₂
  obtain ⟨hp₃c, hq₃c⟩ := legs_pos_and_lt_hyp hp₃ hpq₃ hc₃
  obtain ⟨hp₄c, hq₄c⟩ := legs_pos_and_lt_hyp hp₄ hpq₄ hc₄
  refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨hp₁, hpq₁, hc₁⟩, ⟨hp₂, hpq₂, hc₂⟩, ⟨hp₃, hpq₃, hc₃⟩, ⟨hp₄, hpq₄, hc₄⟩,
    hnodup, ?_, hne, hsteps, hsum, hdiff⟩
  intro x hx
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hp₁, hp₁c⟩
  · exact ⟨lt_trans hp₁ hpq₁, hq₁c⟩
  · exact ⟨hp₂, hp₂c⟩
  · exact ⟨lt_trans hp₂ hpq₂, hq₂c⟩
  · exact ⟨hp₃, hp₃c⟩
  · exact ⟨lt_trans hp₃ hpq₃, hq₃c⟩
  · exact ⟨hp₄, hp₄c⟩
  · exact ⟨lt_trans hp₄ hpq₄, hq₄c⟩

/-- Self-contained form of `eight_pythagorean_legs_distinct` extracting the positive center root
`c` directly from `IsMagicSquareOfSquares S`. -/
theorem eight_pythagorean_legs_distinct_of_magic (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    ∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      0 < c ∧ S.a11 = (c : ℤ) ^ 2 ∧
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      [p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄].Nodup ∧
      (∀ x ∈ [p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄], 0 < x ∧ x < c) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) := by
  have ha11 : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
  rw [isPosSquare_iff_exists_pos_root] at ha11
  obtain ⟨r, hr, hcenr⟩ := ha11
  have hc : 0 < r.natAbs := Int.natAbs_pos.mpr hr.ne'
  have hcen : S.a11 = (r.natAbs : ℤ) ^ 2 := by
    rw [hcenr, Int.natAbs_sq]
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hnodup, hbounds, _, _, hsum, hdiff⟩ :=
    eight_pythagorean_legs_distinct S hS r.natAbs hc hcen
  exact ⟨r.natAbs, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, hc, hcen,
    h1, h2, h3, h4, hnodup, hbounds, hsum, hdiff⟩

end MagicSquared.Descent.NoSharedPythagoreanLeg

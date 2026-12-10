import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Main Conjecture Statement and Equivalent Formulations

This module states the classical open conjecture that there is no `3×3` magic square of nine
distinct positive squares (`MagicSquareOfSquaresConjecture`) and establishes its equivalence with:
1. Non-existence of a primitive positive root square (`conjecture_iff_no_primitive`),
2. Non-existence of a normalized Lucas square with `0 < v < u` and `u ≠ 2 * v`
   (`conjecture_iff_no_normalized_lucas`),
3. Non-existence of a primitive normalized Lucas square
   (`conjecture_iff_no_primitive_normalized_lucas`),
4. Non-existence of four Pythagorean triangles of equal hypotenuse `c` whose areas satisfy the
   sum/difference relation (`conjecture_iff_no_four_pythagorean_triangles`),
together with the transfer of any lower bound `B < R.r11` on primitive center roots to an
unconditional lower bound `(B : ℤ) ^ 2 < S.a11` on all `3×3` magic squares of squares
(`center_lower_bound_of_primitive_bound`).
-/

namespace MagicSquared.Core.MainTheoremStatement

/-- The `3×3` Magic Square of Squares Conjecture: there exists no `3×3` magic square whose nine
entries are pairwise distinct positive perfect squares. -/
def MagicSquareOfSquaresConjecture : Prop :=
  ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S

/-- Universal form of `MagicSquareOfSquaresConjecture`. -/
theorem magicSquareOfSquaresConjecture_iff_forall :
    MagicSquareOfSquaresConjecture ↔ ∀ S : Square3x3, ¬ IsMagicSquareOfSquares S :=
  not_exists

/-! ## Primitive root-grid equivalence -/

/-- Equivalence (1): the conjecture holds if and only if no primitive positive `3×3` root grid
produces a magic square of squares. -/
theorem conjecture_iff_no_primitive :
    MagicSquareOfSquaresConjecture ↔
      ¬ ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare := by
  constructor
  · rintro hconj ⟨R, _, _, hmagic⟩
    exact hconj ⟨R.toSquare, hmagic⟩
  · intro hno hex
    exact hno (exists_primitive_of_exists hex)

/-- Universal primitive root-grid form of `MagicSquareOfSquaresConjecture`. -/
theorem conjecture_iff_forall_primitive :
    MagicSquareOfSquaresConjecture ↔
      ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → ¬ IsMagicSquareOfSquares R.toSquare := by
  rw [conjecture_iff_no_primitive]
  constructor
  · intro h R hpos hprim hmagic
    exact h ⟨R, hpos, hprim, hmagic⟩
  · rintro h ⟨R, hpos, hprim, hmagic⟩
    exact h R hpos hprim hmagic

/-! ## Normalized Lucas equivalence -/

private theorem exists_pos_nat_center {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∃ c : ℕ, 0 < c ∧ C = (c : ℤ) ^ 2 := by
  have hC : IsPosSquare C := h.2.2 C (by simp [lucasSquare, Square3x3.toList])
  obtain ⟨r, hr, rfl⟩ := (isPosSquare_iff_exists_pos_root C).mp hC
  refine ⟨r.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hr.le]

/-- Equivalence (2): the conjecture holds if and only if no normalized Lucas square
(`0 < c`, `0 < v < u`, `u ≠ 2 * v`) is a magic square of squares. -/
theorem conjecture_iff_no_normalized_lucas :
    MagicSquareOfSquaresConjecture ↔
      ∀ c : ℕ, 0 < c → ∀ u v : ℤ, 0 < v → v < u → u ≠ 2 * v →
        ¬ IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v) := by
  constructor
  · intro hconj c _hc u v _hv _hvu _hu2v hmagic
    exact hconj ⟨lucasSquare ((c : ℤ) ^ 2) u v, hmagic⟩
  · rintro hno ⟨S, hS⟩
    obtain ⟨C, u, v, hv, hvu, hu2v, hmagic, _⟩ := exists_normalized_lucas_of_magic S hS
    obtain ⟨c, hc, rfl⟩ := exists_pos_nat_center hmagic
    exact hno c hc u v hv hvu hu2v hmagic

/-! ## Combined primitive and normalized Lucas reduction -/

/-- Every magic square of squares reduces simultaneously to a primitive positive root grid `R`
whose associated square is a normalized Lucas square (`0 < v < u`, `u ≠ 2 * v`). -/
theorem exists_primitive_normalized_lucas_of_exists
    (h : ∃ S : Square3x3, IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, ∃ u v : ℤ,
      R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨C, u, v, hv, hvu, hu2v, hT, _⟩ := exists_normalized_lucas_of_magic S hS
  obtain ⟨_, R, g, _, _, hpos, hprim, hR, hg, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit (lucasSquare C u v) hT
  have ⟨⟨M', hM'⟩, _, _⟩ := hR
  have hR_luc : R.toSquare = lucasSquare R.toSquare.a11
      (R.toSquare.a22 - R.toSquare.a11) (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M').mp hM').2
  set u' : ℤ := R.toSquare.a22 - R.toSquare.a11
  set v' : ℤ := R.toSquare.a20 - R.toSquare.a11
  have h11 : C = (g : ℤ) ^ 2 * R.toSquare.a11 := congrArg Square3x3.a11 hscale
  have h22 : C + u = (g : ℤ) ^ 2 * R.toSquare.a22 := congrArg Square3x3.a22 hscale
  have h20 : C + v = (g : ℤ) ^ 2 * R.toSquare.a20 := congrArg Square3x3.a20 hscale
  have hu_eq : u = (g : ℤ) ^ 2 * u' := by dsimp [u']; linarith
  have hv_eq : v = (g : ℤ) ^ 2 * v' := by dsimp [v']; linarith
  have hg2_pos : (0 : ℤ) < (g : ℤ) ^ 2 := by
    have hgz : (0 : ℤ) < g := by exact_mod_cast hg
    nlinarith
  have hv'_pos : 0 < v' := by nlinarith
  have hvu' : v' < u' := by nlinarith
  have hu2v' : u' ≠ 2 * v' := fun heq => hu2v (by rw [hu_eq, hv_eq, heq]; ring)
  exact ⟨R, u', v', hpos, hprim, hR, hv'_pos, hvu', hu2v', hR_luc⟩

/-- Combined primitive + normalized Lucas equivalence for `MagicSquareOfSquaresConjecture`. -/
theorem conjecture_iff_no_primitive_normalized_lucas :
    MagicSquareOfSquaresConjecture ↔
      ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive →
        ∀ u v : ℤ, 0 < v → v < u → u ≠ 2 * v →
          R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v →
          ¬ IsMagicSquareOfSquares R.toSquare := by
  constructor
  · intro hconj R _hpos _hprim _u _v _hv _hvu _hu2v _hS hmagic
    exact hconj ⟨R.toSquare, hmagic⟩
  · intro hno hex
    obtain ⟨R, u, v, hpos, hprim, hmagic, hv, hvu, hu2v, hS⟩ :=
      exists_primitive_normalized_lucas_of_exists hex
    exact hno R hpos hprim u v hv hvu hu2v hS hmagic

/-! ## Four Pythagorean triangles equivalence -/

private theorem isPosSquare_add_sub_of_pythagorean {p q c : ℕ}
    (hp : 0 < p) (hpq : p < q) (h : p ^ 2 + q ^ 2 = c ^ 2) :
    IsPosSquare ((c : ℤ) ^ 2 - 2 * (p : ℤ) * (q : ℤ)) ∧
      IsPosSquare ((c : ℤ) ^ 2 + 2 * (p : ℤ) * (q : ℤ)) := by
  obtain ⟨hqp_pos, _hlt, _hsum, hplus, hminus⟩ :=
    three_ap_squares_of_pythagorean_legs p q c hp hpq h
  have hsum_pos : 0 < q + p := by omega
  have hle1 : (q - p) ^ 2 ≤ c ^ 2 := by
    have hsub : (q - p : ℕ) ≤ q := Nat.sub_le q p
    have hq2 : q ^ 2 ≤ c ^ 2 := by rw [← h]; omega
    exact le_trans (Nat.pow_le_pow_left hsub 2) hq2
  have hle2 : c ^ 2 ≤ (q + p) ^ 2 := by
    have : c ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * p * q := by rw [h]; omega
    have hring : (q + p) ^ 2 = p ^ 2 + q ^ 2 + 2 * p * q := by ring
    omega
  have e_minus : (c : ℤ) ^ 2 - 2 * (p : ℤ) * (q : ℤ) = ((q - p : ℕ) : ℤ) ^ 2 := by
    have hnat : c ^ 2 = (q - p) ^ 2 + 2 * p * q := by omega
    have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast at hz
    linarith
  have e_plus : (c : ℤ) ^ 2 + 2 * (p : ℤ) * (q : ℤ) = ((q + p : ℕ) : ℤ) ^ 2 := by
    have hnat : (q + p) ^ 2 = c ^ 2 + 2 * p * q := by omega
    have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast at hz ⊢
    linarith
  exact ⟨(isPosSquare_iff_exists_pos_root _).mpr ⟨(q - p : ℕ), by exact_mod_cast hqp_pos, e_minus⟩,
    (isPosSquare_iff_exists_pos_root _).mpr ⟨(q + p : ℕ), by exact_mod_cast hsum_pos, e_plus⟩⟩

private theorem two_mul_legs_pos {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    0 < 2 * (p : ℤ) * (q : ℤ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hqz : (0 : ℤ) < q := by exact_mod_cast (lt_trans hp hpq)
  have h2p : (0 : ℤ) < 2 * p := by linarith
  exact mul_pos h2p hqz

private theorem two_mul_add_eq_of_nat {a b c d e f : ℕ} (h : a * b + c * d = e * f) :
    2 * (a : ℤ) * (b : ℤ) + 2 * (c : ℤ) * (d : ℤ) = 2 * (e : ℤ) * (f : ℤ) := by
  have hz : (a : ℤ) * (b : ℤ) + (c : ℤ) * (d : ℤ) = (e : ℤ) * (f : ℤ) := by exact_mod_cast h
  calc
    2 * (a : ℤ) * (b : ℤ) + 2 * (c : ℤ) * (d : ℤ)
        = 2 * ((a : ℤ) * (b : ℤ) + (c : ℤ) * (d : ℤ)) := by ring
    _ = 2 * ((e : ℤ) * (f : ℤ)) := by rw [hz]
    _ = 2 * (e : ℤ) * (f : ℤ) := by ring

/-- Equivalence with non-existence of four Pythagorean triangles sharing hypotenuse `c` whose
half-leg-products satisfy the sum and difference relations. -/
theorem conjecture_iff_no_four_pythagorean_triangles :
    MagicSquareOfSquaresConjecture ↔
      ¬ ∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
        0 < c ∧
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
        (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
          2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
          2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
        p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
        (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) := by
  constructor
  · rintro hconj ⟨c, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, hc,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
      ⟨m12, _m13, m14, _m23, m24, _m34⟩, hsum, hdiff⟩
    have hp4q4_pos : 0 < p₄ * q₄ := Nat.mul_pos h4p (lt_trans h4p h4q)
    have hdiff_z :
        2 * (p₄ : ℤ) * (q₄ : ℤ) + 2 * (p₂ : ℤ) * (q₂ : ℤ) = 2 * (p₁ : ℤ) * (q₁ : ℤ) ∨
        2 * (p₄ : ℤ) * (q₄ : ℤ) + 2 * (p₁ : ℤ) * (q₁ : ℤ) = 2 * (p₂ : ℤ) * (q₂ : ℤ) := by
      rcases hdiff with hd | hd
      · exact Or.inl (two_mul_add_eq_of_nat (by omega))
      · exact Or.inr (two_mul_add_eq_of_nat (by omega))
    have hs1_pos : 0 < 2 * (p₁ : ℤ) * (q₁ : ℤ) := two_mul_legs_pos h1p h1q
    have hs2_pos : 0 < 2 * (p₂ : ℤ) * (q₂ : ℤ) := two_mul_legs_pos h2p h2q
    have hs4_pos : 0 < 2 * (p₄ : ℤ) * (q₄ : ℤ) := two_mul_legs_pos h4p h4q
    have huv_sum :
        2 * (p₁ : ℤ) * (q₁ : ℤ) + 2 * (p₂ : ℤ) * (q₂ : ℤ) = 2 * (p₃ : ℤ) * (q₃ : ℤ) :=
      two_mul_add_eq_of_nat hsum.symm
    have huv_ne : 2 * (p₁ : ℤ) * (q₁ : ℤ) ≠ 2 * (p₂ : ℤ) * (q₂ : ℤ) := by
      intro heq
      apply m12
      exact_mod_cast heq
    have hu2v : 2 * (p₁ : ℤ) * (q₁ : ℤ) ≠ 2 * (2 * (p₂ : ℤ) * (q₂ : ℤ)) := by
      intro heq
      rcases hdiff_z with hd | hd
      · apply m24
        have h4eq : 2 * (p₂ : ℤ) * (q₂ : ℤ) = 2 * (p₄ : ℤ) * (q₄ : ℤ) := by linarith
        exact_mod_cast h4eq
      · linarith
    have hv2u : 2 * (p₂ : ℤ) * (q₂ : ℤ) ≠ 2 * (2 * (p₁ : ℤ) * (q₁ : ℤ)) := by
      intro heq
      rcases hdiff_z with hd | hd
      · linarith
      · apply m14
        have h4eq : 2 * (p₁ : ℤ) * (q₁ : ℤ) = 2 * (p₄ : ℤ) * (q₄ : ℤ) := by linarith
        exact_mod_cast h4eq
    have hdist : AllDistinct
        (lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * (q₁ : ℤ)) (2 * (p₂ : ℤ) * (q₂ : ℤ))) := by
      rw [distinct_lucas_iff]
      exact ⟨by linarith, by linarith, huv_ne, by linarith, hu2v, by linarith, hv2u, by linarith⟩
    obtain ⟨hsq1m, hsq1p⟩ := isPosSquare_add_sub_of_pythagorean h1p h1q h1c
    obtain ⟨hsq2m, hsq2p⟩ := isPosSquare_add_sub_of_pythagorean h2p h2q h2c
    obtain ⟨hsq3m, hsq3p⟩ := isPosSquare_add_sub_of_pythagorean h3p h3q h3c
    obtain ⟨hsq4m, hsq4p⟩ := isPosSquare_add_sub_of_pythagorean h4p h4q h4c
    have hC_sq : IsPosSquare ((c : ℤ) ^ 2) :=
      (isPosSquare_iff_exists_pos_root _).mpr ⟨(c : ℤ), by exact_mod_cast hc, rfl⟩
    have hpos : AllPositiveSquares
        (lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * (q₁ : ℤ)) (2 * (p₂ : ℤ) * (q₂ : ℤ))) := by
      have eq_pos : ∀ {a b : ℤ}, a = b → IsPosSquare b → IsPosSquare a := fun h hb => h ▸ hb
      intro x hx
      simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsq1m
      · exact eq_pos (by linarith) hsq3p
      · exact hsq2m
      · rcases hdiff_z with hd | hd
        · exact eq_pos (by linarith) hsq4p
        · exact eq_pos (by linarith) hsq4m
      · exact hC_sq
      · rcases hdiff_z with hd | hd
        · exact eq_pos (by linarith) hsq4m
        · exact eq_pos (by linarith) hsq4p
      · exact hsq2p
      · exact eq_pos (by linarith) hsq3m
      · exact hsq1p
    exact hconj ⟨_, ⟨_, lucasSquare_isMagicSum _ _ _⟩, hdist, hpos⟩
  · intro hno ⟨S, hS⟩
    obtain ⟨R, hpos, _hprim, hmagic⟩ := exists_primitive_of_exists ⟨S, hS⟩
    have hc : 0 < R.r11 := hpos.2.2.2.2.1
    obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, _hpairs, hsteps, hsum, hdiff⟩ :=
      four_pythagorean_triangles_of_magic R.toSquare hmagic R.r11 hc rfl
    exact hno ⟨R.r11, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, hc, h1, h2, h3, h4, hsteps, hsum, hdiff⟩

/-! ## Lower bound transfer from primitive center roots to arbitrary magic squares of squares -/

/-- Bound transfer (3): any strict lower bound `B < R.r11` on the center root of every primitive
positive root square transfers (via `exists_primitive_divisor_of_magic`) to the lower bound
`(B : ℤ) ^ 2 < S.a11` on the center entry of every `3×3` magic square of squares. -/
theorem center_lower_bound_of_primitive_bound {B : ℕ} :
    (∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      B < R.r11) →
    ∀ S : Square3x3, IsMagicSquareOfSquares S → (B : ℤ) ^ 2 < S.a11 := by
  intro hbound S hS
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hc⟩ := exists_primitive_divisor_of_magic S hS
  have hlt_r : B < R.r11 := hbound R hpos hprim hmagic
  have hle_mul : R.r11 ≤ g * R.r11 := Nat.le_mul_of_pos_left R.r11 hg
  have hlt_mul : B < g * R.r11 := lt_of_lt_of_le hlt_r hle_mul
  have hsq_nat : B ^ 2 < (g * R.r11) ^ 2 := Nat.pow_lt_pow_left hlt_mul two_ne_zero
  have hsq_int : ((B ^ 2 : ℕ) : ℤ) < (((g * R.r11) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hsq_nat
  push_cast at hsq_int
  have hcen : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [hcen] at hc
  have hmul_sq : ((g : ℤ) * (R.r11 : ℤ)) ^ 2 = (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 := by ring
  linarith

/-- Non-strict companion to `center_lower_bound_of_primitive_bound`. -/
theorem center_lower_bound_le_of_primitive_bound_le {B : ℕ} :
    (∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      B ≤ R.r11) →
    ∀ S : Square3x3, IsMagicSquareOfSquares S → (B : ℤ) ^ 2 ≤ S.a11 := by
  intro hbound S hS
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hc⟩ := exists_primitive_divisor_of_magic S hS
  have hle_r : B ≤ R.r11 := hbound R hpos hprim hmagic
  have hle_mul : B ≤ g * R.r11 := le_trans hle_r (Nat.le_mul_of_pos_left R.r11 hg)
  have hsq_nat : B ^ 2 ≤ (g * R.r11) ^ 2 := Nat.pow_le_pow_left hle_mul 2
  have hsq_int : ((B ^ 2 : ℕ) : ℤ) ≤ (((g * R.r11) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hsq_nat
  push_cast at hsq_int
  have hcen : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [hcen] at hc
  have hmul_sq : ((g : ℤ) * (R.r11 : ℤ)) ^ 2 = (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 := by ring
  linarith

/-- Magic-sum lower bound corollary: a primitive center-root bound `B < R.r11` implies
`3 * (B : ℤ) ^ 2 < M` for the magic sum `M` of any `3×3` magic square of squares. -/
theorem magic_sum_lower_bound_of_primitive_bound {B : ℕ}
    (hbound : ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      B < R.r11)
    (S : Square3x3) (M : ℤ) (hS : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) :
    3 * (B : ℤ) ^ 2 < M := by
  have hcen : (B : ℤ) ^ 2 < S.a11 := center_lower_bound_of_primitive_bound hbound S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

end MagicSquared.Core.MainTheoremStatement

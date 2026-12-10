import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational 3×3 Magic Squares of Squares and Clearing Denominators

This file develops the rational theory of `3×3` magic squares of squares (`Square3x3Rat`,
`IsMagicSumRat`, `AllDistinctRat`, `AllPosRatSquares`, `IsMagicSquareOfRatSquares`), proves
`ℚ`-scaling invariance and faithfulness of the integer embedding `Square3x3 → Square3x3Rat`,
constructs an explicit computable denominator-clearing map `Square3x3Rat.clearDenominators`,
and establishes the clearing-denominators and primitive-reduction equivalences:
- `(∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔ (∃ S : Square3x3, IsMagicSquareOfSquares S)`
- `(∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ (∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare)`
- `(∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔ (∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare)`
along with the explicit positive-rational-square homothety decomposition `Q = t ^ 2 • R.toSquare`.
-/

namespace MagicSquared.Core.RationalMagicSquares

/-! ### 1. Rational `3×3` grids and basic operations -/

/-- A `3×3` grid of rational numbers. -/
structure Square3x3Rat where
  a00 : ℚ
  a01 : ℚ
  a02 : ℚ
  a10 : ℚ
  a11 : ℚ
  a12 : ℚ
  a20 : ℚ
  a21 : ℚ
  a22 : ℚ
  deriving DecidableEq, Repr

namespace Square3x3Rat

/-- Entry lookup indexed by `(i, j) : Fin 3 × Fin 3`. -/
def entry (Q : Square3x3Rat) (i j : Fin 3) : ℚ :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => Q.a00 | ⟨0, _⟩, ⟨1, _⟩ => Q.a01 | ⟨0, _⟩, ⟨2, _⟩ => Q.a02
  | ⟨1, _⟩, ⟨0, _⟩ => Q.a10 | ⟨1, _⟩, ⟨1, _⟩ => Q.a11 | ⟨1, _⟩, ⟨2, _⟩ => Q.a12
  | ⟨2, _⟩, ⟨0, _⟩ => Q.a20 | ⟨2, _⟩, ⟨1, _⟩ => Q.a21 | ⟨2, _⟩, ⟨2, _⟩ => Q.a22

/-- Row-major list of the 9 rational entries of `Q`. -/
def toList (Q : Square3x3Rat) : List ℚ :=
  [Q.a00, Q.a01, Q.a02, Q.a10, Q.a11, Q.a12, Q.a20, Q.a21, Q.a22]

/-- Entry-wise scaling of a `Square3x3Rat` by a rational scalar `k`. -/
def scale (k : ℚ) (Q : Square3x3Rat) : Square3x3Rat :=
  ⟨k * Q.a00, k * Q.a01, k * Q.a02, k * Q.a10, k * Q.a11, k * Q.a12,
   k * Q.a20, k * Q.a21, k * Q.a22⟩

theorem scale_toList (k : ℚ) (Q : Square3x3Rat) :
    (Q.scale k).toList = Q.toList.map (fun q => k * q) := rfl

theorem scale_scale (k₁ k₂ : ℚ) (Q : Square3x3Rat) :
    (Q.scale k₂).scale k₁ = Q.scale (k₁ * k₂) := by
  cases Q; simp only [scale, mul_assoc]

@[simp]
theorem scale_one (Q : Square3x3Rat) : Q.scale 1 = Q := by
  cases Q; simp only [scale, one_mul]

/-- Canonical entry-wise cast from an integer `Square3x3` to `Square3x3Rat`. -/
def ofSquare3x3 (S : Square3x3) : Square3x3Rat :=
  ⟨S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22⟩

theorem ofSquare3x3_toList (S : Square3x3) :
    (ofSquare3x3 S).toList = S.toList.map (Int.cast : ℤ → ℚ) := rfl

theorem ofSquare3x3_injective : Function.Injective ofSquare3x3 := by
  intro S₁ S₂ h
  cases S₁; cases S₂
  simp only [ofSquare3x3, mk.injEq, Int.cast_inj] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem ofSquare3x3_scale (k : ℤ) (S : Square3x3) :
    ofSquare3x3 (S.scale k) = (ofSquare3x3 S).scale (k : ℚ) := by
  cases S; simp only [ofSquare3x3, Square3x3.scale, scale, Int.cast_mul]

end Square3x3Rat

/-! ### 2. Rational magic sum, distinctness, and positive-square predicates -/

/-- Explicit rational magic sum predicate: all 3 rows, 3 columns, and 2 main diagonals sum to `M`. -/
def IsMagicSumRat (Q : Square3x3Rat) (M : ℚ) : Prop :=
  Q.a00 + Q.a01 + Q.a02 = M ∧ Q.a10 + Q.a11 + Q.a12 = M ∧ Q.a20 + Q.a21 + Q.a22 = M ∧
  Q.a00 + Q.a10 + Q.a20 = M ∧ Q.a01 + Q.a11 + Q.a21 = M ∧ Q.a02 + Q.a12 + Q.a22 = M ∧
  Q.a00 + Q.a11 + Q.a22 = M ∧ Q.a02 + Q.a11 + Q.a20 = M

/-- All 9 rational entries of `Q` are pairwise distinct. -/
def AllDistinctRat (Q : Square3x3Rat) : Prop := Q.toList.Nodup

/-- A rational number is the square of a rational number. -/
def IsSquareRat (q : ℚ) : Prop := ∃ r : ℚ, q = r ^ 2

/-- A rational number is a positive rational square. -/
def IsPosRatSquare (q : ℚ) : Prop := 0 < q ∧ IsSquareRat q

/-- All 9 entries of `Q` are positive rational squares. -/
def AllPosRatSquares (Q : Square3x3Rat) : Prop := ∀ q ∈ Q.toList, IsPosRatSquare q

/-- A `3×3` magic square of 9 distinct positive rational squares. -/
def IsMagicSquareOfRatSquares (Q : Square3x3Rat) : Prop :=
  (∃ M : ℚ, IsMagicSumRat Q M) ∧ AllDistinctRat Q ∧ AllPosRatSquares Q

/-- The magic sum of any `3×3` rational magic square equals three times its center entry. -/
theorem magic_sum_rat_eq_three_center (Q : Square3x3Rat) (M : ℚ) (h : IsMagicSumRat Q M) :
    M = 3 * Q.a11 := by
  rcases h with ⟨hr0, hr1, hr2, _hc0, hc1, _hc2, hd0, hd1⟩
  linarith

/-- Rational Lucas parametrization with center `C` and step parameters `u, v : ℚ`. -/
def lucasSquareRat (C u v : ℚ) : Square3x3Rat :=
  ⟨C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u⟩

/-- Every rational Lucas square has magic sum `3 * C`. -/
theorem lucasSquareRat_isMagicSumRat (C u v : ℚ) :
    IsMagicSumRat (lucasSquareRat C u v) (3 * C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [lucasSquareRat] <;> ring

/-- Rational Lucas characterization of `IsMagicSumRat`. -/
theorem isMagicSumRat_iff_lucasSquareRat (Q : Square3x3Rat) (M : ℚ) :
    IsMagicSumRat Q M ↔
      M = 3 * Q.a11 ∧ Q = lucasSquareRat Q.a11 (Q.a22 - Q.a11) (Q.a20 - Q.a11) := by
  constructor
  · intro h
    refine ⟨magic_sum_rat_eq_three_center Q M h, ?_⟩
    rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
    cases Q; dsimp [lucasSquareRat] at *; congr 1 <;> linarith
  · rintro ⟨rfl, hQ⟩
    rw [hQ]
    exact lucasSquareRat_isMagicSumRat Q.a11 (Q.a22 - Q.a11) (Q.a20 - Q.a11)

/-- Characterization of `IsPosRatSquare` via existence of a positive rational root. -/
theorem isPosRatSquare_iff_exists_pos_root (q : ℚ) :
    IsPosRatSquare q ↔ ∃ r : ℚ, 0 < r ∧ q = r ^ 2 := by
  constructor
  · rintro ⟨hq, r, rfl⟩
    rcases lt_trichotomy 0 r with hr | rfl | hr
    · exact ⟨r, hr, rfl⟩
    · norm_num at hq
    · exact ⟨-r, by linarith, by ring⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by positivity, r, rfl⟩

/-! ### 3. Scaling invariance over `ℚ` and faithfulness of `ofSquare3x3` -/

/-- Scaling a rational magic square by `c` scales its magic sum by `c`. -/
theorem isMagicSumRat_scale (c : ℚ) (Q : Square3x3Rat) (M : ℚ) (h : IsMagicSumRat Q M) :
    IsMagicSumRat (Q.scale c) (c * M) := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  dsimp [IsMagicSumRat, Square3x3Rat.scale]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination c * hr0
  · linear_combination c * hr1
  · linear_combination c * hr2
  · linear_combination c * hc0
  · linear_combination c * hc1
  · linear_combination c * hc2
  · linear_combination c * hd0
  · linear_combination c * hd1

/-- Scaling by a nonzero rational preserves and reflects pairwise distinctness. -/
theorem allDistinctRat_scale_iff {c : ℚ} (hc : c ≠ 0) (Q : Square3x3Rat) :
    AllDistinctRat (Q.scale c) ↔ AllDistinctRat Q := by
  unfold AllDistinctRat
  rw [Square3x3Rat.scale_toList]
  exact ⟨List.Nodup.of_map _, fun h => h.map (fun _ _ hxy => mul_left_cancel₀ hc hxy)⟩

/-- Scaling by `k ^ 2` (`k ≠ 0`) preserves and reflects `IsPosRatSquare`. -/
theorem isPosRatSquare_mul_sq_iff {k q : ℚ} (hk : k ≠ 0) :
    IsPosRatSquare (k ^ 2 * q) ↔ IsPosRatSquare q := by
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  constructor
  · rintro ⟨hpos, r, hr⟩
    refine ⟨pos_of_mul_pos_right hpos hk2_pos.le, r / k, ?_⟩
    field_simp [hk]; linarith
  · rintro ⟨hq_pos, r, rfl⟩
    exact ⟨mul_pos hk2_pos hq_pos, k * r, by ring⟩

/-- Scaling by `k ^ 2` (`k ≠ 0`) preserves `IsMagicSquareOfRatSquares`. -/
theorem scale_sq_preserves_magicSquareOfRatSquares {k : ℚ} (hk : k ≠ 0) (Q : Square3x3Rat)
    (h : IsMagicSquareOfRatSquares Q) :
    IsMagicSquareOfRatSquares (Q.scale (k ^ 2)) := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  refine ⟨⟨k ^ 2 * M, isMagicSumRat_scale (k ^ 2) Q M hM⟩,
    (allDistinctRat_scale_iff (pow_ne_zero 2 hk) Q).mpr hdist, ?_⟩
  intro y hy
  rw [Square3x3Rat.scale_toList, List.mem_map] at hy
  rcases hy with ⟨q, hq, rfl⟩
  exact (isPosRatSquare_mul_sq_iff hk).mpr (hpos q hq)

/-- Over `ℚ`, scaling by `k ^ 2` (`k ≠ 0`) is an exact equivalence on `IsMagicSquareOfRatSquares`. -/
theorem scale_sq_magicSquareOfRatSquares_iff {k : ℚ} (hk : k ≠ 0) (Q : Square3x3Rat) :
    IsMagicSquareOfRatSquares (Q.scale (k ^ 2)) ↔ IsMagicSquareOfRatSquares Q := by
  refine ⟨fun h => ?_, scale_sq_preserves_magicSquareOfRatSquares hk Q⟩
  have hscaled := scale_sq_preserves_magicSquareOfRatSquares (inv_ne_zero hk) (Q.scale (k ^ 2)) h
  have hmul : k⁻¹ ^ 2 * k ^ 2 = (1 : ℚ) := by field_simp [hk]
  rwa [Square3x3Rat.scale_scale, hmul, Square3x3Rat.scale_one] at hscaled

/-- Gauss's lemma for squares: `(n : ℚ)` is a positive rational square iff `IsPosSquare n`. -/
theorem isPosRatSquare_intCast_iff (n : ℤ) :
    IsPosRatSquare (n : ℚ) ↔ IsPosSquare n := by
  constructor
  · rintro ⟨hn, r, hr⟩
    have hden_sq : (r ^ 2).den = 1 := hr ▸ Rat.den_intCast n
    rw [Rat.den_pow, sq] at hden_sq
    have hcoe : (r.num : ℚ) = r :=
      Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_right hden_sq)
    refine ⟨by exact_mod_cast hn, r.num, Rat.intCast_injective ?_⟩
    push_cast; rw [hcoe, ← hr]
  · rintro ⟨hn, r, rfl⟩
    exact ⟨by exact_mod_cast hn, (r : ℚ), by push_cast; rfl⟩

/-- `ofSquare3x3` preserves and reflects magic sums (`(M : ℚ)`). -/
theorem isMagicSumRat_ofSquare3x3_iff (S : Square3x3) (M : ℤ) :
    IsMagicSumRat (Square3x3Rat.ofSquare3x3 S) (M : ℚ) ↔ IsMagicSum S M := by
  unfold IsMagicSumRat IsMagicSum Square3x3Rat.ofSquare3x3; dsimp only; norm_cast

/-- `ofSquare3x3` preserves and reflects pairwise entry distinctness. -/
theorem allDistinctRat_ofSquare3x3_iff (S : Square3x3) :
    AllDistinctRat (Square3x3Rat.ofSquare3x3 S) ↔ AllDistinct S := by
  unfold AllDistinctRat AllDistinct
  rw [Square3x3Rat.ofSquare3x3_toList]
  exact ⟨List.Nodup.of_map _, fun h => h.map (fun _ _ hxy => Rat.intCast_injective hxy)⟩

/-- `ofSquare3x3` preserves and reflects entry-wise positive squares. -/
theorem allPosRatSquares_ofSquare3x3_iff (S : Square3x3) :
    AllPosRatSquares (Square3x3Rat.ofSquare3x3 S) ↔ AllPositiveSquares S := by
  unfold AllPosRatSquares AllPositiveSquares
  rw [Square3x3Rat.ofSquare3x3_toList]
  refine ⟨fun h x hx => (isPosRatSquare_intCast_iff x).mp (h _ (List.mem_map_of_mem _ hx)), ?_⟩
  intro h q hq
  rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
  exact (isPosRatSquare_intCast_iff x).mpr (h x hx)

/-- An integer `3×3` grid is a magic square of rational squares iff `IsMagicSquareOfSquares S`. -/
theorem isMagicSquareOfRatSquares_ofSquare3x3_iff (S : Square3x3) :
    IsMagicSquareOfRatSquares (Square3x3Rat.ofSquare3x3 S) ↔ IsMagicSquareOfSquares S := by
  unfold IsMagicSquareOfRatSquares IsMagicSquareOfSquares
  refine and_congr ?_ (and_congr (allDistinctRat_ofSquare3x3_iff S)
    (allPosRatSquares_ofSquare3x3_iff S))
  constructor
  · rintro ⟨M, hM⟩
    have hM_eq := magic_sum_rat_eq_three_center _ M hM
    have hcast : M = ((3 * S.a11 : ℤ) : ℚ) := by
      rw [hM_eq]; dsimp [Square3x3Rat.ofSquare3x3]; push_cast; rfl
    rw [hcast] at hM
    exact ⟨3 * S.a11, (isMagicSumRat_ofSquare3x3_iff S (3 * S.a11)).mp hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨(M : ℚ), (isMagicSumRat_ofSquare3x3_iff S M).mpr hM⟩

/-! ### 4. Computable denominator clearing and primitive reduction -/

private theorem rat_den_mul_eq_num (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hdiv : (q.num : ℚ) / (q.den : ℚ) = q := by
    rw [← Int.cast_natCast, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  calc
    (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [hdiv]
    _ = (q.num : ℚ) := mul_div_cancel₀ (q.num : ℚ) hd

/-- Multiply `q : ℚ` by `D ^ 2` as an integer whenever `q.den ∣ D`. -/
private def clearEntry (D : ℕ) (q : ℚ) : ℤ :=
  (D : ℤ) * ((D / q.den : ℕ) : ℤ) * q.num

private theorem clearEntry_cast {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((clearEntry D q : ℤ) : ℚ) = (D : ℚ) ^ 2 * q := by
  unfold clearEntry; push_cast
  have hmul_rat : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  calc
    (D : ℚ) * ((D / q.den : ℕ) : ℚ) * (q.num : ℚ)
        = (D : ℚ) * (((D / q.den : ℕ) : ℚ) * ((q.den : ℚ) * q)) := by
            rw [rat_den_mul_eq_num]; ring
    _ = (D : ℚ) * (((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) * q) := by ring
    _ = (D : ℚ) * ((D : ℚ) * q) := by rw [hmul_rat]
    _ = (D : ℚ) ^ 2 * q := by ring

/-- Product of the denominators of all 9 entries of `Q : Square3x3Rat`. -/
def Square3x3Rat.commonDenom (Q : Square3x3Rat) : ℕ :=
  Q.a00.den * (Q.a01.den * (Q.a02.den * (Q.a10.den * (Q.a11.den *
    (Q.a12.den * (Q.a20.den * (Q.a21.den * Q.a22.den)))))))

/-- `Q.commonDenom` is strictly positive for every `Q : Square3x3Rat`. -/
theorem Square3x3Rat.commonDenom_pos (Q : Square3x3Rat) : 0 < Q.commonDenom := by
  unfold Square3x3Rat.commonDenom
  have := Rat.pos Q.a00; have := Rat.pos Q.a01; have := Rat.pos Q.a02
  have := Rat.pos Q.a10; have := Rat.pos Q.a11; have := Rat.pos Q.a12
  have := Rat.pos Q.a20; have := Rat.pos Q.a21; have := Rat.pos Q.a22
  positivity

/-- Computable denominator-clearing map scaling `Q` by `(Q.commonDenom : ℚ) ^ 2` into `Square3x3`. -/
def Square3x3Rat.clearDenominators (Q : Square3x3Rat) : Square3x3 :=
  ⟨clearEntry Q.commonDenom Q.a00, clearEntry Q.commonDenom Q.a01, clearEntry Q.commonDenom Q.a02,
   clearEntry Q.commonDenom Q.a10, clearEntry Q.commonDenom Q.a11, clearEntry Q.commonDenom Q.a12,
   clearEntry Q.commonDenom Q.a20, clearEntry Q.commonDenom Q.a21, clearEntry Q.commonDenom Q.a22⟩

/-- Casting `Q.clearDenominators` back to `ℚ` equals `Q.scale ((Q.commonDenom : ℚ) ^ 2)`. -/
theorem ofSquare3x3_clearDenominators (Q : Square3x3Rat) :
    Square3x3Rat.ofSquare3x3 Q.clearDenominators = Q.scale ((Q.commonDenom : ℚ) ^ 2) := by
  have r0 : _ ∣ Q.commonDenom := dvd_mul_left _ Q.a00.den
  have r1 : _ ∣ Q.commonDenom := dvd_trans (dvd_mul_left _ Q.a01.den) r0
  have r2 : _ ∣ Q.commonDenom := dvd_trans (dvd_mul_left _ Q.a02.den) r1
  have r3 : _ ∣ Q.commonDenom := dvd_trans (dvd_mul_left _ Q.a10.den) r2
  have r4 : _ ∣ Q.commonDenom := dvd_trans (dvd_mul_left _ Q.a11.den) r3
  have r5 : _ ∣ Q.commonDenom := dvd_trans (dvd_mul_left _ Q.a12.den) r4
  have r6 : _ ∣ Q.commonDenom := dvd_trans (dvd_mul_left _ Q.a20.den) r5
  simp only [Square3x3Rat.ofSquare3x3, Square3x3Rat.clearDenominators, Square3x3Rat.scale]
  congr 1
  · exact clearEntry_cast (dvd_mul_right _ _)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r0)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r1)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r2)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r3)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r4)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r5)
  · exact clearEntry_cast (dvd_trans (dvd_mul_right _ _) r6)
  · exact clearEntry_cast (dvd_trans (dvd_mul_left _ Q.a21.den) r6)

/-- `Q.clearDenominators` is an integer magic square of squares iff `IsMagicSquareOfRatSquares Q`. -/
theorem isMagicSquareOfSquares_clearDenominators_iff (Q : Square3x3Rat) :
    IsMagicSquareOfSquares Q.clearDenominators ↔ IsMagicSquareOfRatSquares Q := by
  have hD : (Q.commonDenom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Q.commonDenom_pos)
  rw [← isMagicSquareOfRatSquares_ofSquare3x3_iff, ofSquare3x3_clearDenominators,
    scale_sq_magicSquareOfRatSquares_iff hD]

/-- Explicit denominator clearing: every rational magic square of squares scales by a positive
integer square `D ^ 2` to an integer magic square of squares. -/
theorem exists_cleared_denominators_of_rat_magic (Q : Square3x3Rat)
    (h : IsMagicSquareOfRatSquares Q) :
    ∃ S : Square3x3, ∃ D : ℕ, 0 < D ∧
      Square3x3Rat.ofSquare3x3 S = Q.scale ((D : ℚ) ^ 2) ∧ IsMagicSquareOfSquares S :=
  ⟨Q.clearDenominators, Q.commonDenom, Q.commonDenom_pos,
    ofSquare3x3_clearDenominators Q, (isMagicSquareOfSquares_clearDenominators_iff Q).mpr h⟩

/-- Explicit primitive homothety decomposition: every rational magic square of squares `Q` equals
`(ofSquare3x3 R.toSquare).scale (t ^ 2)` for `0 < t : ℚ` and a primitive positive `R`. -/
theorem exists_primitive_rat_scale_of_rat_magic (Q : Square3x3Rat)
    (h : IsMagicSquareOfRatSquares Q) :
    ∃ R : RootSquare3x3, ∃ t : ℚ, 0 < t ∧
      R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      Q = (Square3x3Rat.ofSquare3x3 R.toSquare).scale (t ^ 2) := by
  obtain ⟨S, D, hD_pos, hSD, hS_magic⟩ := exists_cleared_denominators_of_rat_magic Q h
  obtain ⟨_, R, g, _, _, hR_pos, hR_prim, hR_magic, hg_pos, _, _, _, _, _, _, hS_scale, _⟩ :=
    exists_primitive_of_magic_explicit S hS_magic
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have ht_pos : 0 < (g : ℚ) / (D : ℚ) :=
    div_pos (Nat.cast_pos.mpr hg_pos) (Nat.cast_pos.mpr hD_pos)
  refine ⟨R, (g : ℚ) / (D : ℚ), ht_pos, hR_pos, hR_prim, hR_magic, ?_⟩
  have hcast : Square3x3Rat.ofSquare3x3 S =
      (Square3x3Rat.ofSquare3x3 R.toSquare).scale ((g : ℚ) ^ 2) := by
    rw [hS_scale, Square3x3Rat.ofSquare3x3_scale]; push_cast; rfl
  rw [hSD] at hcast
  have hinv := congrArg (Square3x3Rat.scale ((D : ℚ)⁻¹ ^ 2)) hcast
  simp only [Square3x3Rat.scale_scale] at hinv
  have h1 : (D : ℚ)⁻¹ ^ 2 * (D : ℚ) ^ 2 = 1 := by field_simp [hD_ne]
  have h2 : (D : ℚ)⁻¹ ^ 2 * (g : ℚ) ^ 2 = ((g : ℚ) / (D : ℚ)) ^ 2 := by field_simp [hD_ne]
  rw [h1, Square3x3Rat.scale_one, h2] at hinv
  exact hinv

/-! ### 5. Main existence equivalences (`ℚ ↔ ℤ ↔ Primitive RootSquare3x3`) -/

/-- Clearing denominators equivalence: existence over `ℚ` iff existence over `ℤ`. -/
theorem exists_rat_magic_iff_exists_int_magic :
    (∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔
      (∃ S : Square3x3, IsMagicSquareOfSquares S) :=
  ⟨fun ⟨Q, hQ⟩ => ⟨Q.clearDenominators, (isMagicSquareOfSquares_clearDenominators_iff Q).mpr hQ⟩,
   fun ⟨S, hS⟩ => ⟨Square3x3Rat.ofSquare3x3 S, (isMagicSquareOfRatSquares_ofSquare3x3_iff S).mpr hS⟩⟩

/-- Primitive reduction equivalence: existence over `ℤ` iff primitive `RootSquare3x3` existence. -/
theorem exists_int_magic_iff_exists_primitive :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare) :=
  ⟨exists_primitive_of_exists, fun ⟨R, _, _, hmagic⟩ => ⟨R.toSquare, hmagic⟩⟩

/-- Combined rational-to-primitive reduction equivalence. -/
theorem exists_rat_magic_iff_exists_primitive :
    (∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔
      (∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare) :=
  exists_rat_magic_iff_exists_int_magic.trans exists_int_magic_iff_exists_primitive

/-- Full equivalence chain: clearing denominators (`ℚ ↔ ℤ`) and primitive reduction (`ℤ ↔ R`). -/
theorem rat_int_primitive_magic_equivalences :
    ((∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔
      (∃ S : Square3x3, IsMagicSquareOfSquares S)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare)) :=
  ⟨exists_rat_magic_iff_exists_int_magic, exists_int_magic_iff_exists_primitive⟩

/-- Impossibility / conjecture form of the rational–integer–primitive equivalence chain. -/
theorem no_rat_magic_iff_no_int_and_primitive :
    ((¬ ∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔
      (¬ ∃ S : Square3x3, IsMagicSquareOfSquares S)) ∧
    ((¬ ∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (¬ ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare)) :=
  ⟨not_congr exists_rat_magic_iff_exists_int_magic,
   not_congr exists_int_magic_iff_exists_primitive⟩

end MagicSquared.Core.RationalMagicSquares

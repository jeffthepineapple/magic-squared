import MagicSquared.Core.Basic
import Mathlib.Tactic.NormNum

/-!
# Multiplicative Magic Squares of Distinct Positive Squares

In sharp contrast to the open additive `3×3` magic square of squares problem
(`IsMagicSquareOfSquares`), its **multiplicative** analogue admits infinitely many explicit
solutions in 9 strictly distinct positive perfect squares.

This file develops the theory and explicit witnesses for `3×3` multiplicative magic squares:
- `IsMultMagicProduct S P` and `IsMultMagicProductFin S P`: explicit and `Fin 3`-indexed
  multiplicative magic predicates and their equivalence.
- `mult_magic_product_eq_center_cube`: the multiplicative analogue of `M = 3 * S.a11`, proving
  `P = S.a11 ^ 3` and the four antipodal product laws `a_ij * a_{2-i,2-j} = S.a11 ^ 2` whenever
  `P ≠ 0`, plus full dihedral `D₄` invariance.
- `powSquare`: the exponential homomorphism `x ↦ b ^ x.toNat` sending any nonnegative additive
  magic square `E` (`IsMagicSum E M`) to a multiplicative magic square of product `b ^ M.toNat`,
  and—when `b = r ^ 2` (`1 < r ^ 2`) and `AllDistinct E`—to a multiplicative magic square of
  9 distinct positive squares.
- `loShuPowersOfFour`: the canonical Lo Shu witness `[[4^4, 4^9, 4^2], [4^3, 4^5, 4^7],
  [4^8, 4^1, 4^6]]` with product `4 ^ 15 = 1073741824`, proving
  **`exists_multiplicative_magic_nine_distinct_pos_squares`**, alongside the two-prime witness
  (`twoThreeMultMagicSquare`, max entry `1296 = 36 ^ 2`) and an infinite injective family.
-/

namespace MagicSquared.Geometry.MultiplicativeMagicSquares

/-- Explicit multiplicative magic predicate: all 3 rows, 3 columns, and 2 main diagonals of `S`
have product `P`. -/
def IsMultMagicProduct (S : Square3x3) (P : ℤ) : Prop :=
  S.a00 * S.a01 * S.a02 = P ∧
  S.a10 * S.a11 * S.a12 = P ∧
  S.a20 * S.a21 * S.a22 = P ∧
  S.a00 * S.a10 * S.a20 = P ∧
  S.a01 * S.a11 * S.a21 = P ∧
  S.a02 * S.a12 * S.a22 = P ∧
  S.a00 * S.a11 * S.a22 = P ∧
  S.a02 * S.a11 * S.a20 = P

/-- Universal `Fin 3`-indexed multiplicative magic predicate. -/
def IsMultMagicProductFin (S : Square3x3) (P : ℤ) : Prop :=
  (∀ i : Fin 3, ∏ j : Fin 3, S.entry i j = P) ∧
  (∀ j : Fin 3, ∏ i : Fin 3, S.entry i j = P) ∧
  (∏ i : Fin 3, S.entry i i = P) ∧
  (∏ i : Fin 3, S.entry i ⟨2 - i.1, by omega⟩ = P)

private theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ ⟨i, hi⟩
  match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2

/-- Equivalence between explicit and `Fin 3`-indexed multiplicative magic predicates. -/
theorem isMultMagicProduct_iff_isMultMagicProductFin (S : Square3x3) (P : ℤ) :
    IsMultMagicProduct S P ↔ IsMultMagicProductFin S P := by
  unfold IsMultMagicProduct IsMultMagicProductFin
  simp only [forall_fin_three, Fin.prod_univ_three, Square3x3.entry]
  tauto

/-- Polynomial identity underlying the center-cube law: the product of the main diagonal,
anti-diagonal, and middle column equals Row 0 times Row 2 times `S.a11 ^ 3`. -/
theorem mult_magic_center_cube_identity (S : Square3x3) :
    (S.a00 * S.a11 * S.a22) * (S.a02 * S.a11 * S.a20) * (S.a01 * S.a11 * S.a21) =
      (S.a00 * S.a01 * S.a02) * (S.a20 * S.a21 * S.a22) * S.a11 ^ 3 := by
  ring

/-- Every multiplicative magic square satisfies `P ^ 3 = P ^ 2 * S.a11 ^ 3`. -/
theorem mult_magic_product_pow_three_eq (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) : P ^ 3 = P ^ 2 * S.a11 ^ 3 := by
  rcases h with ⟨hr0, _hr1, hr2, _hc0, hc1, _hc2, hd0, hd1⟩
  have hid := mult_magic_center_cube_identity S
  rw [hd0, hd1, hc1, hr0, hr2] at hid
  linarith [show P * P * P = P ^ 3 by ring,
            show P * P * S.a11 ^ 3 = P ^ 2 * S.a11 ^ 3 by ring]

/-- Multiplicative analogue of `magic_sum_eq_three_center`: any nonzero magic product `P` of a
`3×3` multiplicative magic square equals the cube of its center entry (`P = S.a11 ^ 3`). -/
theorem mult_magic_product_eq_center_cube (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) (hP : P ≠ 0) : P = S.a11 ^ 3 := by
  have hpow := mult_magic_product_pow_three_eq S P h
  have hzero : P ^ 2 * (P - S.a11 ^ 3) = 0 := by
    calc P ^ 2 * (P - S.a11 ^ 3) = P ^ 3 - P ^ 2 * S.a11 ^ 3 := by ring
      _ = 0 := sub_eq_zero.mpr hpow
  rcases mul_eq_zero.mp hzero with hP2 | hdiff
  · exact absurd (pow_eq_zero hP2) hP
  · linarith

/-- In any `3×3` multiplicative magic square with `P ≠ 0`, each of the four antipodal entry pairs
has product `S.a11 ^ 2`. -/
theorem mult_magic_antipodal_products (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) (hP : P ≠ 0) :
    S.a00 * S.a22 = S.a11 ^ 2 ∧ S.a01 * S.a21 = S.a11 ^ 2 ∧
    S.a02 * S.a20 = S.a11 ^ 2 ∧ S.a10 * S.a12 = S.a11 ^ 2 := by
  have hcube : P = S.a11 ^ 3 := mult_magic_product_eq_center_cube S P h hP
  have ha11 : S.a11 ≠ 0 := fun h0 => hP (by rw [hcube, h0]; norm_num)
  rcases h with ⟨_hr0, hr1, _hr2, _hc0, hc1, _hc2, hd0, hd1⟩
  rw [hcube] at hr1 hc1 hd0 hd1
  have cancel (x y : ℤ) (hxy : x * S.a11 * y = S.a11 ^ 3) : x * y = S.a11 ^ 2 := by
    have hz : S.a11 * (x * y - S.a11 ^ 2) = 0 := by
      calc S.a11 * (x * y - S.a11 ^ 2) = x * S.a11 * y - S.a11 ^ 3 := by ring
        _ = 0 := sub_eq_zero.mpr hxy
    exact (mul_eq_zero.mp hz).resolve_left ha11 |> sub_eq_zero.mp
  exact ⟨cancel S.a00 S.a22 hd0, cancel S.a01 S.a21 hc1,
         cancel S.a02 S.a20 hd1, cancel S.a10 S.a12 hr1⟩

/-- Horizontal reflection preserves `IsMultMagicProduct`. -/
theorem reflectH_preserves_multMagicProduct (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) : IsMultMagicProduct S.reflectH P := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, hc2, hc1, hc0, ?_, ?_⟩ <;> dsimp [Square3x3.reflectH]
  · linarith [show S.a02 * S.a01 * S.a00 = S.a00 * S.a01 * S.a02 by ring]
  · linarith [show S.a12 * S.a11 * S.a10 = S.a10 * S.a11 * S.a12 by ring]
  · linarith [show S.a22 * S.a21 * S.a20 = S.a20 * S.a21 * S.a22 by ring]
  · exact hd1
  · exact hd0

/-- Matrix transpose preserves `IsMultMagicProduct`. -/
theorem transpose_preserves_multMagicProduct (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) : IsMultMagicProduct S.transpose P := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  refine ⟨hc0, hc1, hc2, hr0, hr1, hr2, hd0, ?_⟩
  dsimp [Square3x3.transpose]
  linarith [show S.a20 * S.a11 * S.a02 = S.a02 * S.a11 * S.a20 by ring]

/-- 90° clockwise rotation preserves `IsMultMagicProduct`. -/
theorem rot90_preserves_multMagicProduct (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) : IsMultMagicProduct S.rot90 P := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact reflectH_preserves_multMagicProduct _ P (transpose_preserves_multMagicProduct S P h)

/-- Vertical reflection preserves `IsMultMagicProduct`. -/
theorem reflectV_preserves_multMagicProduct (S : Square3x3) (P : ℤ)
    (h : IsMultMagicProduct S P) : IsMultMagicProduct S.reflectV P := by
  rw [Square3x3.reflectV_eq_rot90_rot90_reflectH]
  exact rot90_preserves_multMagicProduct _ P
    (rot90_preserves_multMagicProduct _ P (reflectH_preserves_multMagicProduct S P h))

/-- Entrywise base-`b` exponentiation `x ↦ b ^ x.toNat` turning nonnegative additive magic squares
into multiplicative magic squares. -/
def powSquare (b : ℤ) (E : Square3x3) : Square3x3 :=
  { a00 := b ^ E.a00.toNat, a01 := b ^ E.a01.toNat, a02 := b ^ E.a02.toNat
    a10 := b ^ E.a10.toNat, a11 := b ^ E.a11.toNat, a12 := b ^ E.a12.toNat
    a20 := b ^ E.a20.toNat, a21 := b ^ E.a21.toNat, a22 := b ^ E.a22.toNat }

theorem powSquare_toList (b : ℤ) (E : Square3x3) :
    (powSquare b E).toList = E.toList.map (fun x => b ^ x.toNat) := rfl

private theorem pow_three_line (b : ℤ) {x y z M : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = M) :
    b ^ x.toNat * b ^ y.toNat * b ^ z.toNat = b ^ M.toNat := by
  have hnat : x.toNat + y.toNat + z.toNat = M.toNat := by omega
  rw [← pow_add, ← pow_add, hnat]

/-- **Exponential Homomorphism Theorem**: if `E` has nonnegative entries and additive magic sum `M`,
then `powSquare b E` has multiplicative magic product `b ^ M.toNat` for every base `b : ℤ`. -/
theorem powSquare_isMultMagicProduct (b : ℤ) (E : Square3x3) (M : ℤ)
    (hnonneg : ∀ x ∈ E.toList, 0 ≤ x) (hM : IsMagicSum E M) :
    IsMultMagicProduct (powSquare b E) (b ^ M.toNat) := by
  have h00 : 0 ≤ E.a00 := hnonneg _ (by simp [Square3x3.toList])
  have h01 : 0 ≤ E.a01 := hnonneg _ (by simp [Square3x3.toList])
  have h02 : 0 ≤ E.a02 := hnonneg _ (by simp [Square3x3.toList])
  have h10 : 0 ≤ E.a10 := hnonneg _ (by simp [Square3x3.toList])
  have h11 : 0 ≤ E.a11 := hnonneg _ (by simp [Square3x3.toList])
  have h12 : 0 ≤ E.a12 := hnonneg _ (by simp [Square3x3.toList])
  have h20 : 0 ≤ E.a20 := hnonneg _ (by simp [Square3x3.toList])
  have h21 : 0 ≤ E.a21 := hnonneg _ (by simp [Square3x3.toList])
  have h22 : 0 ≤ E.a22 := hnonneg _ (by simp [Square3x3.toList])
  rcases hM with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  exact ⟨pow_three_line b h00 h01 h02 hr0, pow_three_line b h10 h11 h12 hr1,
         pow_three_line b h20 h21 h22 hr2, pow_three_line b h00 h10 h20 hc0,
         pow_three_line b h01 h11 h21 hc1, pow_three_line b h02 h12 h22 hc2,
         pow_three_line b h00 h11 h22 hd0, pow_three_line b h02 h11 h20 hd1⟩

private theorem int_pow_lt_pow_right {b : ℤ} (hb : 1 < b) {m n : ℕ} (h : m < n) :
    b ^ m < b ^ n := by
  induction h with
  | refl =>
    have hpos : 0 < b ^ m := by positivity
    simpa [pow_succ] using mul_lt_mul_of_pos_left hb hpos
  | @step k _ ih =>
    have hpos : 0 < b ^ k := by positivity
    exact ih.trans (by simpa [pow_succ] using mul_lt_mul_of_pos_left hb hpos)

private theorem nodup_map_on {l : List ℤ} (hl : l.Nodup) {f : ℤ → ℤ}
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, htnodup⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih htnodup (fun x hx y hy hxy =>
      hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro ⟨y, hyt, hfy⟩
    exact hat (hf a (List.mem_cons_self a t) y (List.mem_cons_of_mem a hyt) hfy.symm ▸ hyt)

/-- When `1 < b` and `E` has distinct nonnegative entries, `powSquare b E` has all 9 entries
distinct. -/
theorem powSquare_allDistinct {b : ℤ} (hb : 1 < b) (E : Square3x3)
    (hnonneg : ∀ x ∈ E.toList, 0 ≤ x) (hdist : AllDistinct E) :
    AllDistinct (powSquare b E) := by
  unfold AllDistinct; rw [powSquare_toList]
  refine nodup_map_on hdist (fun x hx y hy hpow => ?_)
  have hx0 : 0 ≤ x := hnonneg x hx
  have hy0 : 0 ≤ y := hnonneg y hy
  have hnat : x.toNat = y.toNat := by
    rcases lt_trichotomy x.toNat y.toNat with hlt | heq | hgt
    · exact absurd hpow (ne_of_lt (int_pow_lt_pow_right hb hlt))
    · exact heq
    · exact absurd hpow (ne_of_gt (int_pow_lt_pow_right hb hgt))
  omega

/-- For any nonzero integer `r`, every entry of `powSquare (r ^ 2) E` is a positive perfect
square `(r ^ n) ^ 2`. -/
theorem powSquare_allPositiveSquares_sq {r : ℤ} (hr : r ≠ 0) (E : Square3x3) :
    AllPositiveSquares (powSquare (r ^ 2) E) := by
  intro x hx; rw [powSquare_toList] at hx
  rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  exact ⟨by positivity, r ^ y.toNat, pow_right_comm r 2 y.toNat⟩

/-- The Lo Shu powers-of-four multiplicative magic square of squares:
`[[4^4, 4^9, 4^2], [4^3, 4^5, 4^7], [4^8, 4^1, 4^6]]`. -/
def loShuPowersOfFour : Square3x3 :=
  { a00 := 4 ^ 4, a01 := 4 ^ 9, a02 := 4 ^ 2
    a10 := 4 ^ 3, a11 := 4 ^ 5, a12 := 4 ^ 7
    a20 := 4 ^ 8, a21 := 4 ^ 1, a22 := 4 ^ 6 }

/-- All 8 lines (3 rows, 3 columns, 2 main diagonals) of `loShuPowersOfFour` have product
`4 ^ 15 = 1073741824`. -/
theorem loShuPowersOfFour_isMultMagicProduct :
    IsMultMagicProduct loShuPowersOfFour (4 ^ 15) := by
  unfold IsMultMagicProduct loShuPowersOfFour
  norm_num

/-- All 9 entries of `loShuPowersOfFour` (`4^1` through `4^9`) are pairwise distinct. -/
theorem loShuPowersOfFour_allDistinct : AllDistinct loShuPowersOfFour := by
  unfold AllDistinct Square3x3.toList loShuPowersOfFour
  decide

/-- All 9 entries of `loShuPowersOfFour` are positive perfect squares (`2^2, 4^2, ..., 512^2`). -/
theorem loShuPowersOfFour_allPositiveSquares : AllPositiveSquares loShuPowersOfFour := by
  intro x hx
  simp only [Square3x3.toList, loShuPowersOfFour, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 16, by norm_num⟩
  · exact ⟨by norm_num, 512, by norm_num⟩
  · exact ⟨by norm_num, 4, by norm_num⟩
  · exact ⟨by norm_num, 8, by norm_num⟩
  · exact ⟨by norm_num, 32, by norm_num⟩
  · exact ⟨by norm_num, 128, by norm_num⟩
  · exact ⟨by norm_num, 256, by norm_num⟩
  · exact ⟨by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, 64, by norm_num⟩

/-- `loShuPowersOfFour` is purely multiplicative: it does not have an additive magic sum. -/
theorem loShuPowersOfFour_not_isMagicSum (M : ℤ) : ¬ IsMagicSum loShuPowersOfFour M := by
  rintro ⟨hr0, hr1, _, _, _, _, _, _⟩
  dsimp [loShuPowersOfFour] at hr0 hr1
  omega

/-- **Existence of a Multiplicative Magic Square of 9 Distinct Positive Squares**:
there exists a `3×3` grid of 9 strictly distinct positive perfect squares whose 3 rows, 3 columns,
and 2 main diagonals all share a common positive product `P`. -/
theorem exists_multiplicative_magic_nine_distinct_pos_squares :
    ∃ S : Square3x3, (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct S P) ∧
      AllDistinct S ∧ AllPositiveSquares S :=
  ⟨loShuPowersOfFour,
   ⟨4 ^ 15, by norm_num, loShuPowersOfFour_isMultMagicProduct⟩,
   loShuPowersOfFour_allDistinct,
   loShuPowersOfFour_allPositiveSquares⟩

/-- Smaller two-prime multiplicative magic square of 9 distinct positive squares using orthogonal
Latin decomposition `{1, 2, 4} × {1, 3, 9}` squared: roots `[[3, 36, 2], [4, 6, 9], [18, 1, 12]]`,
maximum entry `1296 = 36 ^ 2`, and common line product `46656 = 36 ^ 3`. -/
def twoThreeMultMagicSquare : Square3x3 :=
  { a00 := 9,   a01 := 1296, a02 := 4
    a10 := 16,  a11 := 36,   a12 := 81
    a20 := 324, a21 := 1,    a22 := 144 }

/-- `twoThreeMultMagicSquare` has multiplicative magic product `46656 = 36 ^ 3`, 9 distinct
entries, and 9 positive perfect squares bounded by `1296`. -/
theorem twoThreeMultMagicSquare_verified :
    IsMultMagicProduct twoThreeMultMagicSquare 46656 ∧
    AllDistinct twoThreeMultMagicSquare ∧
    AllPositiveSquares twoThreeMultMagicSquare := by
  refine ⟨by unfold IsMultMagicProduct twoThreeMultMagicSquare; norm_num,
          by unfold AllDistinct Square3x3.toList twoThreeMultMagicSquare; decide, ?_⟩
  intro x hx
  simp only [Square3x3.toList, twoThreeMultMagicSquare, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 3, by norm_num⟩
  · exact ⟨by norm_num, 36, by norm_num⟩
  · exact ⟨by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, 4, by norm_num⟩
  · exact ⟨by norm_num, 6, by norm_num⟩
  · exact ⟨by norm_num, 9, by norm_num⟩
  · exact ⟨by norm_num, 18, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 12, by norm_num⟩

private def loShuExponents : Square3x3 :=
  { a00 := 4, a01 := 9, a02 := 2
    a10 := 3, a11 := 5, a12 := 7
    a20 := 8, a21 := 1, a22 := 6 }

/-- Infinite family of pairwise distinct `3×3` multiplicative magic squares of 9 distinct positive
squares parameterized by base root `r ≥ 2` (`S_r = powSquare (r^2) loShuExponents`). -/
theorem infinite_family_multiplicative_magic_pos_squares :
    ∃ F : ℕ → Square3x3, Function.Injective F ∧
      ∀ n : ℕ, (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct (F n) P) ∧
        AllDistinct (F n) ∧ AllPositiveSquares (F n) := by
  refine ⟨fun n => powSquare (((n + 2 : ℕ) : ℤ) ^ 2) loShuExponents, ?_, ?_⟩
  · intro m n hmn
    have ha21 := congrArg Square3x3.a21 hmn
    dsimp [powSquare, loShuExponents] at ha21
    simp only [pow_one] at ha21
    have hnat : (m + 2) ^ 2 = (n + 2) ^ 2 := by exact_mod_cast ha21
    rcases lt_trichotomy (m + 2) (n + 2) with hlt | heq | hgt
    · exact absurd hnat (ne_of_lt (Nat.pow_lt_pow_left hlt (by decide)))
    · omega
    · exact absurd hnat (ne_of_gt (Nat.pow_lt_pow_left hgt (by decide)))
  · intro n
    set r : ℤ := ((n + 2 : ℕ) : ℤ)
    have hr_ge : 2 ≤ r := by omega
    have hb : 1 < r ^ 2 := by nlinarith
    have hnonneg : ∀ x ∈ loShuExponents.toList, 0 ≤ x := by
      unfold Square3x3.toList loShuExponents; decide
    have hmagic : IsMagicSum loShuExponents 15 := by
      unfold IsMagicSum loShuExponents; norm_num
    have hdist : AllDistinct loShuExponents := by
      unfold AllDistinct Square3x3.toList loShuExponents; decide
    refine ⟨⟨(r ^ 2) ^ (15 : ℕ), by positivity, ?_⟩,
            powSquare_allDistinct hb loShuExponents hnonneg hdist,
            powSquare_allPositiveSquares_sq (by omega) loShuExponents⟩
    simpa using powSquare_isMultMagicProduct (r ^ 2) loShuExponents 15 hnonneg hmagic

end MagicSquared.Geometry.MultiplicativeMagicSquares

export MagicSquared.Geometry.MultiplicativeMagicSquares (
  IsMultMagicProduct
  loShuPowersOfFour
  exists_multiplicative_magic_nine_distinct_pos_squares
)

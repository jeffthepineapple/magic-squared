import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Quadratic-Residue and Mod-24 Obstructions for 8-of-9 Perimeter Squares (Orbit (a))

This module studies **Orbit (a)** of the `3 × 3` 8-of-9 magic square of squares problem: Lucas
grids `lucasSquare C u v` whose **8 non-center (perimeter) entries** `a00, a01, a02, a10, a12,
a20, a21, a22` satisfy `IsPosSquare`, **without** requiring the center `a11 = C` to be a square.

## Main Results
1. **Mod-24 Rigidity (`primitive_perimeter_mod24`)**: For any primitive `(C, u, v)`
   (`Int.gcd C (Int.gcd u v) = 1`) with `AllPerimeterPositiveSquares (lucasSquare C u v)`,
   `C % 24 = 1`, `24 ∣ u`, and `24 ∣ v` (and `12 ∣ u, v` holds even without primitivity).
2. **Prime QR Obstructions Across `{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41}`**:
   - **Automatic QR center (`center_isSquareMod_of_allPerimeterSquaresMod`)**: For all 11 primes,
     the 8 perimeter squares modulo `p` force `C` itself to be a square in `ZMod p`.
   - **Total collapse `p ∣ C → p ∣ gcd(u, v)` (`dvd_uv_of_dvd_center_8of9`,
     `not_dvd_center_of_primitive_8of9`)**: Holds for `p ∈ {3, 7, 11, 19, 23, 31}` (forcing
     `p ∤ C` on primitives), and fails at `C = 0` for `{5, 13, 17, 29, 41}` via `(u, v) = (1, 0)`.
   - **`AllDistinct` mod-`p` obstruction (`not_distinct_mod_and_dvd_step_prod_8of9`,
     `mod29_and_mod41_dichotomy_and_center_zero_distinct_8of9`)**: For all 9 primes
     `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 31}`, `AllDistinct` mod `p` fails for every `C`
     (`p ∣ u * v * (u + v) * (u - v)`), whereas on `{29, 41}`, `(0, 1, 5)` mod `29` and `(0, 1, 9)`
     mod `41` are `Nodup` at `C = 0` while `p ∤ C` forces `AllDistinct` mod `p` to fail.
-/

namespace MagicSquared.Modular.QuadraticResidueObstruction8of9

/-- All 8 non-center (perimeter) entries of `S` are positive perfect squares, without requiring
the center entry `S.a11` to be a square (Orbit (a) of 8-of-9). -/
def AllPerimeterPositiveSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
  IsPosSquare S.a10 ∧ IsPosSquare S.a12 ∧
  IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧ IsPosSquare S.a22

/-- Row-major list of the 8 perimeter entries of `S` (omitting `S.a11`). -/
def perimeterList (S : Square3x3) : List ℤ :=
  [S.a00, S.a01, S.a02, S.a10, S.a12, S.a20, S.a21, S.a22]

theorem allPerimeterPositiveSquares_iff_mem (S : Square3x3) :
    AllPerimeterPositiveSquares S ↔ ∀ x ∈ perimeterList S, IsPosSquare x := by
  unfold AllPerimeterPositiveSquares perimeterList
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ x hx => by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,
    fun h => ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩⟩

theorem allPerimeterPositiveSquares_of_allPositiveSquares {S : Square3x3}
    (h : AllPositiveSquares S) : AllPerimeterPositiveSquares S :=
  ⟨h _ (by simp [Square3x3.toList]), h _ (by simp [Square3x3.toList]),
   h _ (by simp [Square3x3.toList]), h _ (by simp [Square3x3.toList]),
   h _ (by simp [Square3x3.toList]), h _ (by simp [Square3x3.toList]),
   h _ (by simp [Square3x3.toList]), h _ (by simp [Square3x3.toList])⟩

theorem center_pos_of_allPerimeterPositiveSquares {C u v : ℤ}
    (h : AllPerimeterPositiveSquares (lucasSquare C u v)) : 0 < C := by
  have h00 : 0 < C - u := h.1.1; have h22 : 0 < C + u := h.2.2.2.2.2.2.2.1; linarith

/-- Primitivity of Lucas integer parameters `(C, u, v)`: `gcd(C, u, v) = 1`. -/
def IsPrimitiveLucas (C u v : ℤ) : Prop := Int.gcd C (Int.gcd u v) = 1

private theorem not_common_dvd_of_gcd_eq_one {C u v : ℤ}
    (hgcd : Int.gcd C (Int.gcd u v) = 1) (d : ℕ) (hd : 1 < d)
    (hC : (d : ℤ) ∣ C) (hu : (d : ℤ) ∣ u) (hv : (d : ℤ) ∣ v) : False := by
  have hd_all : d ∣ Int.gcd C (Int.gcd u v) := by
    unfold Int.gcd; simpa [Int.natAbs_ofNat] using Nat.dvd_gcd (Int.ofNat_dvd_left.mp hC)
      (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hu) (Int.ofNat_dvd_left.mp hv))
  rw [hgcd] at hd_all; exact absurd (Nat.le_of_dvd (by omega) hd_all) (by omega)

/-- `x : ZMod n` is a square in `ZMod n`. -/
def IsSquareMod (n : ℕ) (x : ZMod n) : Prop := ∃ r : ZMod n, x = r ^ 2

/-- All 8 perimeter entries of `(C, u, v)` are squares in `ZMod n`. -/
def AllPerimeterSquaresMod (n : ℕ) (C u v : ZMod n) : Prop :=
  IsSquareMod n (C - u) ∧ IsSquareMod n (C + u + v) ∧ IsSquareMod n (C - v) ∧
  IsSquareMod n (C + u - v) ∧ IsSquareMod n (C - u + v) ∧
  IsSquareMod n (C + v) ∧ IsSquareMod n (C - u - v) ∧ IsSquareMod n (C + u)

/-- Row-major list of all 9 entries of the Lucas square `(C, u, v)` in `ZMod n`. -/
def lucasModList (n : ℕ) (C u v : ZMod n) : List (ZMod n) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

theorem nodup_lucasModList_steps_ne_zero {n : ℕ} {C u v : ZMod n}
    (hnd : (lucasModList n C u v).Nodup) : u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
  unfold lucasModList at hnd; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨fun hu => hnd.1.2.2.2.1 (by rw [hu]; ring), fun hv => hnd.2.2.1.2.1 (by rw [hv]; ring),
    fun huv => hnd.2.1.2.2.1 (by calc C + u + v = C + (u + v) := by ring
      _ = C := by rw [huv]; ring),
    fun hmuv => hnd.2.2.2.1.1 (by calc C + u - v = C + (u - v) := by ring
      _ = C := by rw [hmuv]; ring)⟩

theorem isSquareMod_of_isPosSquare (n : ℕ) {x : ℤ} (h : IsPosSquare x) :
    IsSquareMod n (x : ZMod n) := by rcases h.2 with ⟨r, rfl⟩; exact ⟨(r : ZMod n), by push_cast; rfl⟩

theorem allPerimeterSquaresMod_of_allPerimeterPositiveSquares (n : ℕ) {C u v : ℤ}
    (h : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    AllPerimeterSquaresMod n (C : ZMod n) (u : ZMod n) (v : ZMod n) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h0,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h1,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h2,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h3,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h4,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h5,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h6,
    by simpa [lucasSquare] using isSquareMod_of_isPosSquare n h7⟩

private theorem isSquareMod_mul_sq {n : ℕ} (k : ZMod n) {x : ZMod n} (h : IsSquareMod n x) :
    IsSquareMod n (k ^ 2 * x) := by rcases h with ⟨r, rfl⟩; exact ⟨k * r, by ring⟩

theorem allPerimeterSquaresMod_mul_sq {n : ℕ} (k : ZMod n) {C u v : ZMod n}
    (h : AllPerimeterSquaresMod n C u v) :
    AllPerimeterSquaresMod n (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨by simpa [mul_sub] using isSquareMod_mul_sq k h0,
    by rw [show k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) by ring]; exact isSquareMod_mul_sq k h1,
    by simpa [mul_sub] using isSquareMod_mul_sq k h2,
    by rw [show k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) by ring]; exact isSquareMod_mul_sq k h3,
    by rw [show k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) by ring]; exact isSquareMod_mul_sq k h4,
    by simpa [mul_add] using isSquareMod_mul_sq k h5,
    by rw [show k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) by ring]; exact isSquareMod_mul_sq k h6,
    by simpa [mul_add] using isSquareMod_mul_sq k h7⟩

private def qrMask (n : ℕ) : ℕ := (List.range n).foldl (fun m r => m ||| (1 <<< ((r * r) % n))) 0
private def isSqMask (mask x : ℕ) : Bool := ((mask >>> x) &&& 1) == 1
private def findSqrt (n x : ℕ) : ℕ := ((List.range n).find? fun r => (r * r) % n == x).getD 0
private def findInv (n x : ℕ) : ℕ := ((List.range n).find? fun s => (x * s) % n == 1).getD 0
private def findQnrScale (n g c : ℕ) : ℕ := ((List.range n).find? fun s => (s * s * c) % n == g % n).getD 0
private def qnrOf (p : ℕ) : ℕ :=
  if p == 23 then 5 else if p == 7 || p == 17 || p == 31 || p == 41 then 3 else 2

private def maskSoundBool (n : ℕ) : Bool :=
  let m := qrMask n
  ((List.range n).all fun r => isSqMask m ((r * r) % n)) &&
  ((List.range n).all fun x => !(isSqMask m x) || ((findSqrt n x * findSqrt n x) % n == x))

private def validAxisSteps (n mask c : ℕ) : List ℕ :=
  (List.range n).filter fun u => isSqMask mask ((c + n - u) % n) && isSqMask mask ((c + u) % n)

private def crossSqBool (n mask c u v : ℕ) : Bool :=
  isSqMask mask ((c + u + v) % n) && isSqMask mask ((c + u + n - v) % n) &&
  isSqMask mask ((c + n + v - u) % n) && isSqMask mask ((c + 2 * n - (u + v)) % n)

private def noPerimAtBool (n c : ℕ) : Bool :=
  let m := qrMask n; let st := validAxisSteps n m c
  st.all fun u => st.all fun v => !(crossSqBool n m c u v)

private def stepZeroAtBool (n c : ℕ) : Bool :=
  let m := qrMask n; let st := validAxisSteps n m c
  st.all fun u => st.all fun v => !(crossSqBool n m c u v) ||
    (u == 0 || v == 0 || (u + v) % n == 0 || (u + n - v) % n == 0)

private def negSqOnlyZeroBool (n : ℕ) : Bool := (validAxisSteps n (qrMask n) 0).all fun u => u == 0

private def scaleCoverBool (n g : ℕ) : Bool :=
  let m := qrMask n
  (List.range n).all fun c => c == 0 ||
    (if isSqMask m c then let r := findSqrt n c; (r * r) % n == c && (r * findInv n r) % n == 1
     else (findQnrScale n g c * findQnrScale n g c * c) % n == g % n)

private def mod3RigidBool : Bool :=
  let m := qrMask 3
  (List.range 3).all fun c => (validAxisSteps 3 m c).all fun u =>
    (validAxisSteps 3 m c).all fun v => !(crossSqBool 3 m c u v) || ((c == 0 || c == 1) && u == 0 && v == 0)

private def mod8RigidBool : Bool :=
  let m := qrMask 8
  (List.range 8).all fun c => (validAxisSteps 8 m c).all fun u =>
    (validAxisSteps 8 m c).all fun v => !(crossSqBool 8 m c u v) ||
      ((c == 1 && u == 0 && v == 0) || ((c == 0 || c == 4) && (u == 0 || u == 4) && (v == 0 || v == 4)))

private theorem master_qr_certificates :
    mod3RigidBool = true ∧ mod8RigidBool = true ∧
    ([3, 5, 7, 8, 11, 13, 17, 19, 23, 29, 31, 41].all maskSoundBool) = true ∧
    ([3, 7, 11, 19, 23, 31].all negSqOnlyZeroBool) = true ∧
    ([3, 5, 7, 11, 13, 17, 19, 23, 31].all fun p => stepZeroAtBool p 0) = true ∧
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41].all fun p =>
      scaleCoverBool p (qnrOf p) && noPerimAtBool p (qnrOf p) && stepZeroAtBool p 1) = true := by
  decide

private theorem val_eq_mod_of_natCast_eq {n k : ℕ} [NeZero n] {z : ZMod n}
    (hz : (k : ZMod n) = z) : z.val = k % n := by
  have hcast : ((k % n : ℕ) : ZMod n) = z := by rwa [ZMod.natCast_mod]
  rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt k (NeZero.pos n))]

private theorem isSqMask_iff_isSquareMod {n : ℕ} [NeZero n] (hs : maskSoundBool n = true)
    (x : ZMod n) : isSqMask (qrMask n) x.val = true ↔ IsSquareMod n x := by
  simp only [maskSoundBool, Bool.and_eq_true] at hs; rcases hs with ⟨h1, h2⟩
  constructor
  · intro hx
    have hsq := List.all_eq_true.mp h2 x.val (List.mem_range.mpr (ZMod.val_lt x))
    rw [hx, Bool.not_true, Bool.false_or, beq_iff_eq] at hsq
    refine ⟨(findSqrt n x.val : ZMod n), ?_⟩
    have hcast : (((findSqrt n x.val * findSqrt n x.val) % n : ℕ) : ZMod n) = (x.val : ZMod n) :=
      congrArg Nat.cast hsq
    rw [ZMod.natCast_mod, ZMod.natCast_zmod_val, Nat.cast_mul] at hcast
    exact hcast.symm.trans (sq _).symm
  · rintro ⟨r, rfl⟩
    rw [val_eq_mod_of_natCast_eq (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, sq])]
    exact List.all_eq_true.mp h1 r.val (List.mem_range.mpr (ZMod.val_lt r))

private theorem perim_vals_in_axis_and_cross {n c : ℕ} [NeZero n] (hs : maskSoundBool n = true)
    {u v : ZMod n} (hp : AllPerimeterSquaresMod n (c : ZMod n) u v) :
    u.val ∈ validAxisSteps n (qrMask n) c ∧ v.val ∈ validAxisSteps n (qrMask n) c ∧
    crossSqBool n (qrMask n) c u.val v.val = true := by
  rcases hp with ⟨h00, h01, h02, h10, h12, h20, h21, h22⟩
  have hu_lt := ZMod.val_lt u; have hv_lt := ZMod.val_lt v
  have toM : ∀ {z : ZMod n} {k : ℕ}, (k : ZMod n) = z → IsSquareMod n z →
      isSqMask (qrMask n) (k % n) = true := fun hkz hz => by
    rw [← val_eq_mod_of_natCast_eq hkz]; exact (isSqMask_iff_isSquareMod hs _).mpr hz
  have e00 : ((c + n - u.val : ℕ) : ZMod n) = (c : ZMod n) - u := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, add_zero]
  have e22 : ((c + u.val : ℕ) : ZMod n) = (c : ZMod n) + u := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
  have e02 : ((c + n - v.val : ℕ) : ZMod n) = (c : ZMod n) - v := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, add_zero]
  have e20 : ((c + v.val : ℕ) : ZMod n) = (c : ZMod n) + v := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
  have e01 : ((c + u.val + v.val : ℕ) : ZMod n) = (c : ZMod n) + u + v := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have e10 : ((c + u.val + n - v.val : ℕ) : ZMod n) = (c : ZMod n) + u - v := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]
  have e12 : ((c + n + v.val - u.val : ℕ) : ZMod n) = (c : ZMod n) - u + v := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  have e21 : ((c + 2 * n - (u.val + v.val) : ℕ) : ZMod n) = (c : ZMod n) - u - v := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, by simp [toM e00 h00, toM e22 h22]⟩,
    List.mem_filter.mpr ⟨List.mem_range.mpr hv_lt, by simp [toM e02 h02, toM e20 h20]⟩, ?_⟩
  simp [crossSqBool, toM e01 h01, toM e10 h10, toM e12 h12, toM e21 h21]

theorem allPerimeterSquaresMod_three {C u v : ZMod 3} (h : AllPerimeterSquaresMod 3 C u v) :
    (C = 0 ∨ C = 1) ∧ u = 0 ∧ v = 0 := by
  have hs : maskSoundBool 3 = true := List.all_eq_true.mp master_qr_certificates.2.2.1 3 (by simp)
  have hC_eq : ((C.val : ℕ) : ZMod 3) = C := ZMod.natCast_zmod_val C
  rw [← hC_eq] at h; rcases perim_vals_in_axis_and_cross hs h with ⟨hu, hv, hcr⟩
  have hm := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp master_qr_certificates.1 C.val (List.mem_range.mpr (ZMod.val_lt C))) u.val hu) v.val hv
  rw [hcr, Bool.not_true, Bool.false_or] at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  refine ⟨?_, by rw [← ZMod.natCast_zmod_val u, hm.1.2]; rfl, by rw [← ZMod.natCast_zmod_val v, hm.2]; rfl⟩
  rcases hm.1.1 with hc | hc <;> [exact Or.inl (by rw [← hC_eq, hc]; rfl); exact Or.inr (by rw [← hC_eq, hc]; rfl)]

theorem allPerimeterSquaresMod_eight {C u v : ZMod 8} (h : AllPerimeterSquaresMod 8 C u v) :
    (C = 1 ∧ u = 0 ∧ v = 0) ∨ ((C = 0 ∨ C = 4) ∧ (u = 0 ∨ u = 4) ∧ (v = 0 ∨ v = 4)) := by
  have hs : maskSoundBool 8 = true := List.all_eq_true.mp master_qr_certificates.2.2.1 8 (by simp)
  have hC_eq : ((C.val : ℕ) : ZMod 8) = C := ZMod.natCast_zmod_val C
  rw [← hC_eq] at h; rcases perim_vals_in_axis_and_cross hs h with ⟨hu, hv, hcr⟩
  have hm := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp master_qr_certificates.2.1 C.val (List.mem_range.mpr (ZMod.val_lt C))) u.val hu) v.val hv
  rw [hcr, Bool.not_true, Bool.false_or] at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨hc, hu0⟩, hv0⟩ | ⟨⟨hc, hu4⟩, hv4⟩
  · exact Or.inl ⟨by rw [← hC_eq, hc]; rfl, by rw [← ZMod.natCast_zmod_val u, hu0]; rfl,
      by rw [← ZMod.natCast_zmod_val v, hv0]; rfl⟩
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rcases hc with hc | hc <;> [exact Or.inl (by rw [← hC_eq, hc]; rfl); exact Or.inr (by rw [← hC_eq, hc]; rfl)]
    · rcases hu4 with hu4 | hu4 <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val u, hu4]; rfl);
        exact Or.inr (by rw [← ZMod.natCast_zmod_val u, hu4]; rfl)]
    · rcases hv4 with hv4 | hv4 <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val v, hv4]; rfl);
        exact Or.inr (by rw [← ZMod.natCast_zmod_val v, hv4]; rfl)]

private theorem four_dvd_of_zmod8_zero_or_four {x : ℤ} (h : (x : ZMod 8) = 0 ∨ (x : ZMod 8) = 4) :
    (4 : ℤ) ∣ x := by
  rcases h with h0 | h4
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd x 8).mp h0 with ⟨k, rfl⟩; exact ⟨2 * k, by ring⟩
  · have hsub : ((x - 4 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h4]; ring
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 4) 8).mp hsub with ⟨k, hk⟩; exact ⟨2 * k + 1, by omega⟩

theorem twelve_dvd_uv_of_allPerimeterPositiveSquares {C u v : ℤ}
    (h : AllPerimeterPositiveSquares (lucasSquare C u v)) : (12 : ℤ) ∣ u ∧ (12 : ℤ) ∣ v := by
  rcases allPerimeterSquaresMod_three (allPerimeterSquaresMod_of_allPerimeterPositiveSquares 3 h) with ⟨_, hu3, hv3⟩
  have h4uv : (4 : ℤ) ∣ u ∧ (4 : ℤ) ∣ v := by
    rcases allPerimeterSquaresMod_eight (allPerimeterSquaresMod_of_allPerimeterPositiveSquares 8 h) with
      ⟨_, hu8, hv8⟩ | ⟨_, hu4, hv4⟩
    · exact ⟨four_dvd_of_zmod8_zero_or_four (Or.inl hu8), four_dvd_of_zmod8_zero_or_four (Or.inl hv8)⟩
    · exact ⟨four_dvd_of_zmod8_zero_or_four hu4, four_dvd_of_zmod8_zero_or_four hv4⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp hu3 with ⟨a3, ha3⟩; rcases h4uv.1 with ⟨a4, ha4⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hv3 with ⟨b3, hb3⟩; rcases h4uv.2 with ⟨b4, hb4⟩
  exact ⟨⟨a3 - a4, by omega⟩, ⟨b3 - b4, by omega⟩⟩

/-- **Part (1) Main Theorem**: For ANY primitive `(C, u, v)` (`Int.gcd C (Int.gcd u v) = 1`) with
`AllPerimeterPositiveSquares (lucasSquare C u v)`, `C % 24 = 1`, `24 ∣ u`, and `24 ∣ v`. -/
theorem primitive_perimeter_mod24 {C u v : ℤ}
    (hprim : Int.gcd C (Int.gcd u v) = 1)
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    C % 24 = 1 ∧ (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v) := by
  rcases allPerimeterSquaresMod_three (allPerimeterSquaresMod_of_allPerimeterPositiveSquares 3 hperim)
    with ⟨hC3, hu3, hv3⟩
  have hd3u : (3 : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp hu3
  have hd3v : (3 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hv3
  have hC3_one : (C : ZMod 3) = 1 := hC3.resolve_left fun hC0 =>
    not_common_dvd_of_gcd_eq_one hprim 3 (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd C 3).mp hC0) hd3u hd3v
  have hd3C1 : (3 : ℤ) ∣ (C - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (C - 1) 3).mp (by push_cast; rw [hC3_one]; ring)
  rcases allPerimeterSquaresMod_eight (allPerimeterSquaresMod_of_allPerimeterPositiveSquares 8 hperim)
    with ⟨hC8_one, hu8, hv8⟩ | ⟨hC4, hu4, hv4⟩
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (C - 1) 8).mp (by push_cast; rw [hC8_one]; ring) with ⟨c8, hc8⟩
    rcases hd3C1 with ⟨c3, hc3⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd u 8).mp hu8 with ⟨u8, hu8'⟩; rcases hd3u with ⟨u3, hu3'⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd v 8).mp hv8 with ⟨v8, hv8'⟩; rcases hd3v with ⟨v3, hv3'⟩
    have hu24 : (24 : ℤ) ∣ u := ⟨3 * u8 - u3, by omega⟩
    have hv24 : (24 : ℤ) ∣ v := ⟨3 * v8 - v3, by omega⟩
    have hC24 : C = 24 * (3 * c8 - c3) + 1 := by omega
    exact ⟨by omega, hu24, hv24, dvd_add hu24 hv24, dvd_sub hu24 hv24⟩
  · exact False.elim (not_common_dvd_of_gcd_eq_one hprim 4 (by omega)
      (four_dvd_of_zmod8_zero_or_four hC4) (four_dvd_of_zmod8_zero_or_four hu4)
      (four_dvd_of_zmod8_zero_or_four hv4))

private theorem step_zero_of_stepZeroAtBool {n c : ℕ} [NeZero n]
    (hs : maskSoundBool n = true) (hsz : stepZeroAtBool n c = true)
    {u v : ZMod n} (hp : AllPerimeterSquaresMod n (c : ZMod n) u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases perim_vals_in_axis_and_cross hs hp with ⟨hu, hv, hcr⟩
  have hm := List.all_eq_true.mp (List.all_eq_true.mp hsz u.val hu) v.val hv
  rw [hcr, Bool.not_true, Bool.false_or] at hm; simp only [Bool.or_eq_true, beq_iff_eq] at hm
  have hu_lt := ZMod.val_lt u; have hv_lt := ZMod.val_lt v
  rcases hm with ((hu0 | hv0) | huv0) | hmuv0
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val u, hu0, Nat.cast_zero])
  · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val v, hv0, Nat.cast_zero]))
  · refine Or.inr (Or.inr (Or.inl ?_))
    have hc : (((u.val + v.val) % n : ℕ) : ZMod n) = (0 : ZMod n) := by rw [huv0, Nat.cast_zero]
    rwa [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hc : (((u.val + n - v.val) % n : ℕ) : ZMod n) = (0 : ZMod n) := by rw [hmuv0, Nat.cast_zero]
    rwa [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero] at hc

private theorem center_qr_and_nonzero_step_zero {p g : ℕ} [NeZero p]
    (hs : maskSoundBool p = true) (hsc : scaleCoverBool p g = true)
    (hno : noPerimAtBool p g = true) (hc1 : stepZeroAtBool p 1 = true)
    {C u v : ZMod p} (hp : AllPerimeterSquaresMod p C u v) :
    IsSquareMod p C ∧ (C = 0 ∨ u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0) := by
  by_cases hC : C = 0
  · subst hC; exact ⟨⟨0, by ring⟩, Or.inl rfl⟩
  · have hc_ne : C.val ≠ 0 := fun h0 => hC (by rw [← ZMod.natCast_zmod_val C, h0, Nat.cast_zero])
    have hcov0 := List.all_eq_true.mp hsc C.val (List.mem_range.mpr (ZMod.val_lt C))
    simp only [Bool.or_eq_true, beq_iff_eq] at hcov0
    have hcov := hcov0.resolve_left hc_ne
    by_cases hsq : isSqMask (qrMask p) C.val = true
    · rw [if_pos hsq] at hcov; simp only [Bool.and_eq_true, beq_iff_eq] at hcov
      rcases hcov with ⟨hrr, hrs⟩
      set r : ZMod p := (findSqrt p C.val : ZMod p)
      set s : ZMod p := (findInv p (findSqrt p C.val) : ZMod p)
      have hrC : r ^ 2 = C := by
        have h1 : (((findSqrt p C.val * findSqrt p C.val) % p : ℕ) : ZMod p) = (C.val : ZMod p) :=
          congrArg Nat.cast hrr
        rw [ZMod.natCast_mod, ZMod.natCast_zmod_val, Nat.cast_mul] at h1; exact (sq r).trans h1
      have hrs1 : r * s = 1 := by
        have h1 : (((findSqrt p C.val * findInv p (findSqrt p C.val)) % p : ℕ) : ZMod p) =
            ((1 % p : ℕ) : ZMod p) := by rw [hrs, Nat.mod_eq_of_lt (by have := ZMod.val_lt C; omega)]
        rwa [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h1
      have hsC1 : s ^ 2 * C = (1 : ℕ) := by
        rw [← hrC, Nat.cast_one]; calc s ^ 2 * r ^ 2 = (r * s) ^ 2 := by ring
          _ = 1 := by rw [hrs1]; ring
      have hscaled : AllPerimeterSquaresMod p (1 : ℕ) (s ^ 2 * u) (s ^ 2 * v) := by
        have hmul := allPerimeterSquaresMod_mul_sq s hp; rwa [hsC1] at hmul
      have cancel_s : ∀ w : ZMod p, s ^ 2 * w = 0 → w = 0 := fun w hw => by
        calc w = (r * s) ^ 2 * w := by rw [hrs1]; ring
          _ = r ^ 2 * (s ^ 2 * w) := by ring
          _ = 0 := by rw [hw]; ring
      refine ⟨⟨r, hrC.symm⟩, Or.inr ?_⟩
      rcases step_zero_of_stepZeroAtBool hs hc1 hscaled with hu | hv | huv | hmuv
      · exact Or.inl (cancel_s u hu)
      · exact Or.inr (Or.inl (cancel_s v hv))
      · exact Or.inr (Or.inr (Or.inl (cancel_s (u + v) (by rw [mul_add]; exact huv))))
      · exact Or.inr (Or.inr (Or.inr (cancel_s (u - v) (by rw [mul_sub]; exact hmuv))))
    · rw [if_neg hsq, beq_iff_eq] at hcov; exfalso
      set s : ZMod p := (findQnrScale p g C.val : ZMod p)
      have hsCg : s ^ 2 * C = (g : ZMod p) := by
        have h1 : (((findQnrScale p g C.val * findQnrScale p g C.val * C.val) % p : ℕ) : ZMod p) =
            ((g % p : ℕ) : ZMod p) := congrArg Nat.cast hcov
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val] at h1
        simpa [sq, mul_assoc] using h1
      have hscaled : AllPerimeterSquaresMod p (g : ZMod p) (s ^ 2 * u) (s ^ 2 * v) := by
        have hmul := allPerimeterSquaresMod_mul_sq s hp; rwa [hsCg] at hmul
      rcases perim_vals_in_axis_and_cross hs hscaled with ⟨hu, hv, hcr⟩
      have hfalse := List.all_eq_true.mp (List.all_eq_true.mp hno _ hu) _ hv
      rw [hcr] at hfalse; exact Bool.noConfusion hfalse

/-- **Automatic QR Center Law**: For all 11 primes `p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41]`,
`AllPerimeterSquaresMod p C u v` forces `C` to be a square in `ZMod p`! -/
theorem center_isSquareMod_of_allPerimeterSquaresMod {p : ℕ}
    (hp_mem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41] : List ℕ))
    {C u v : ZMod p} (h : AllPerimeterSquaresMod p C u v) :
    IsSquareMod p C ∧ (C = 0 ∨ u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0) := by
  haveI : NeZero p := ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
  have hs : maskSoundBool p = true := by
    refine List.all_eq_true.mp master_qr_certificates.2.2.1 p ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem ⊢
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hcert := List.all_eq_true.mp master_qr_certificates.2.2.2.2.2 p hp_mem
  simp only [Bool.and_eq_true] at hcert
  exact center_qr_and_nonzero_step_zero hs hcert.1.1 hcert.1.2 hcert.2 h

theorem allPerimeterSquaresMod_zero_iff_eq_zero {p : ℕ}
    (hp_mem : p ∈ ([3, 7, 11, 19, 23, 31] : List ℕ)) (u v : ZMod p) :
    AllPerimeterSquaresMod p 0 u v ↔ u = 0 ∧ v = 0 := by
  haveI : NeZero p := ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
  constructor
  · intro h
    have hs : maskSoundBool p = true := by
      refine List.all_eq_true.mp master_qr_certificates.2.2.1 p ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem ⊢
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hneg := List.all_eq_true.mp master_qr_certificates.2.2.2.1 p hp_mem
    rcases perim_vals_in_axis_and_cross hs (by simpa using h : AllPerimeterSquaresMod p (0 : ℕ) u v)
      with ⟨hu, hv, _⟩
    have hu0 := of_decide_eq_true (List.all_eq_true.mp hneg u.val hu)
    have hv0 := of_decide_eq_true (List.all_eq_true.mp hneg v.val hv)
    exact ⟨by rw [← ZMod.natCast_zmod_val u, hu0, Nat.cast_zero],
      by rw [← ZMod.natCast_zmod_val v, hv0, Nat.cast_zero]⟩
  · rintro ⟨rfl, rfl⟩; have h0 : IsSquareMod p 0 := ⟨0, by ring⟩; unfold AllPerimeterSquaresMod; simp [h0]

/-- **Integer `p ∣ C → p ∣ gcd(u, v)` Law (`p ∈ [3, 7, 11, 19, 23, 31]`)**. -/
theorem dvd_uv_of_dvd_center_8of9 {p : ℕ}
    (hp_mem : p ∈ ([3, 7, 11, 19, 23, 31] : List ℕ)) {C u v : ℤ}
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) (hC : (p : ℤ) ∣ C) :
    (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ p ∣ Int.gcd u v := by
  have hm := allPerimeterSquaresMod_of_allPerimeterPositiveSquares p hperim
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd C p).mpr hC] at hm
  rcases (allPerimeterSquaresMod_zero_iff_eq_zero hp_mem (u : ZMod p) (v : ZMod p)).mp hm with ⟨hu0, hv0⟩
  have hu : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0
  have hv : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0
  exact ⟨hu, hv, Nat.dvd_gcd (Int.ofNat_dvd_left.mp hu) (Int.ofNat_dvd_left.mp hv)⟩

/-- **Primitive Center Exclusion (`p ∈ [2, 3, 7, 11, 19, 23, 31]`)**: None divides `C`! -/
theorem not_dvd_center_of_primitive_8of9 {p : ℕ}
    (hp_mem : p ∈ ([2, 3, 7, 11, 19, 23, 31] : List ℕ)) {C u v : ℤ}
    (hprim : Int.gcd C (Int.gcd u v) = 1)
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) : ¬ ((p : ℤ) ∣ C) := by
  intro hC
  rcases List.mem_cons.mp hp_mem with rfl | hp_odd
  · have hC24 := (primitive_perimeter_mod24 hprim hperim).1; rcases hC with ⟨k, rfl⟩; omega
  · rcases dvd_uv_of_dvd_center_8of9 hp_odd hperim hC with ⟨hu, hv, _⟩
    have hp_gt1 : 1 < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_odd
      rcases hp_odd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact not_common_dvd_of_gcd_eq_one hprim p hp_gt1 hC hu hv

/-- **Sharpness at `C = 0` for `p ≡ 1 (mod 4)` (`[5, 13, 17, 29, 41]`)**: `(u, v) = (1, 0)` works. -/
theorem center_zero_nonzero_step_witnesses_mod_one_mod_four :
    (AllPerimeterSquaresMod 5 0 1 0 ∧ (1 : ZMod 5) ≠ 0) ∧
    (AllPerimeterSquaresMod 13 0 1 0 ∧ (1 : ZMod 13) ≠ 0) ∧
    (AllPerimeterSquaresMod 17 0 1 0 ∧ (1 : ZMod 17) ≠ 0) ∧
    (AllPerimeterSquaresMod 29 0 1 0 ∧ (1 : ZMod 29) ≠ 0) ∧
    (AllPerimeterSquaresMod 41 0 1 0 ∧ (1 : ZMod 41) ≠ 0) :=
  ⟨⟨⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩,
   ⟨⟨⟨5, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨5, by decide⟩, ⟨0, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩,
   ⟨⟨⟨4, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩,
   ⟨⟨⟨12, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨12, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩,
   ⟨⟨⟨9, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨9, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩⟩

/-- **All 9 QR-Obstruction Primes (`[3, 5, 7, 11, 13, 17, 19, 23, 31]`)**: `AllDistinct` mod `p`
fails for EVERY `(C, u, v) ∈ (ZMod p)³` with `AllPerimeterSquaresMod p C u v`. -/
theorem qr_obstruction_primes_not_nodup_and_step_prod_zero {p : ℕ}
    (hp_mem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 31] : List ℕ))
    {C u v : ZMod p} (h : AllPerimeterSquaresMod p C u v) :
    (u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0) ∧
    u * v * (u + v) * (u - v) = 0 ∧ ¬ (lucasModList p C u v).Nodup := by
  haveI : NeZero p := ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
  have h11 : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem ⊢
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hstep : u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
    rcases (center_isSquareMod_of_allPerimeterSquaresMod h11 h).2 with rfl | hnz
    · have hs : maskSoundBool p = true := by
        refine List.all_eq_true.mp master_qr_certificates.2.2.1 p ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem ⊢
        rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact step_zero_of_stepZeroAtBool hs
        (List.all_eq_true.mp master_qr_certificates.2.2.2.2.1 p hp_mem) (by simpa using h)
    · exact hnz
  refine ⟨hstep, ?_, fun hnd => ?_⟩
  · rcases hstep with rfl | rfl | huv | hmuv <;> [ring; ring; (rw [huv]; ring); (rw [hmuv]; ring)]
  · rcases nodup_lucasModList_steps_ne_zero hnd with ⟨hu, hv, huv, hmuv⟩
    rcases hstep with h0 | h0 | h0 | h0 <;> contradiction

/-- **Integer Lift (`[3, 5, 7, 11, 13, 17, 19, 23, 31]`)**: `AllDistinct` mod `p` fails (so in
particular `p ∤ C` or `AllDistinct` fails mod `p`), and `p ∣ u * v * (u + v) * (u - v)`. -/
theorem not_distinct_mod_and_dvd_step_prod_8of9 {p : ℕ}
    (hp_mem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 31] : List ℕ)) {C u v : ℤ}
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ¬ (lucasModList p (C : ZMod p) (u : ZMod p) (v : ZMod p)).Nodup ∧
    (¬ ((p : ℤ) ∣ C) ∨ ¬ (lucasModList p (C : ZMod p) (u : ZMod p) (v : ZMod p)).Nodup) ∧
    (p : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases qr_obstruction_primes_not_nodup_and_step_prod_zero hp_mem
      (allPerimeterSquaresMod_of_allPerimeterPositiveSquares p hperim) with ⟨_, hprod, hnd⟩
  exact ⟨hnd, Or.inr hnd,
    (ZMod.intCast_zmod_eq_zero_iff_dvd (u * v * (u + v) * (u - v)) p).mp (by push_cast; exact hprod)⟩

/-- **Regime III (`[29, 41]`)**: `p ∤ C` forces `AllDistinct` mod `p` to fail, whereas at `C = 0`
explicit `Nodup` solutions `(0, 1, 5)` mod `29` and `(0, 1, 9)` mod `41` exist! -/
theorem mod29_and_mod41_dichotomy_and_center_zero_distinct_8of9 :
    (∀ {p : ℕ}, p ∈ ([29, 41] : List ℕ) → ∀ {C u v : ℤ},
      AllPerimeterPositiveSquares (lucasSquare C u v) →
      (p : ℤ) ∣ C ∨ (¬ (lucasModList p (C : ZMod p) (u : ZMod p) (v : ZMod p)).Nodup ∧
        (p : ℤ) ∣ u * v * (u + v) * (u - v))) ∧
    (AllPerimeterSquaresMod 29 0 1 5 ∧ (lucasModList 29 0 1 5).Nodup) ∧
    (AllPerimeterSquaresMod 41 0 1 9 ∧ (lucasModList 41 0 1 9).Nodup) := by
  refine ⟨fun {p} hp_mem {C u v} hperim => ?_, ?_, ?_⟩
  · have h11 : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem ⊢
      rcases hp_mem with rfl | rfl <;> simp
    rcases (center_isSquareMod_of_allPerimeterSquaresMod h11
        (allPerimeterSquaresMod_of_allPerimeterPositiveSquares p hperim)).2 with hC0 | hstep
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hC0)
    · refine Or.inr ⟨fun hnd => ?_, ?_⟩
      · rcases nodup_lucasModList_steps_ne_zero hnd with ⟨hu, hv, huv, hmuv⟩
        rcases hstep with h0 | h0 | h0 | h0 <;> contradiction
      · have hprod : (u : ZMod p) * v * (u + v) * (u - v) = 0 := by
          rcases hstep with h0 | h0 | h0 | h0 <;> (rw [h0]; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hprod)
  · exact ⟨⟨⟨12, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩, ⟨5, by decide⟩,
      ⟨2, by decide⟩, ⟨11, by decide⟩, ⟨9, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩
  · exact ⟨⟨⟨9, by decide⟩, ⟨16, by decide⟩, ⟨27, by decide⟩, ⟨22, by decide⟩,
      ⟨7, by decide⟩, ⟨3, by decide⟩, ⟨21, by decide⟩, ⟨1, by decide⟩⟩, by decide⟩

end MagicSquared.Modular.QuadraticResidueObstruction8of9

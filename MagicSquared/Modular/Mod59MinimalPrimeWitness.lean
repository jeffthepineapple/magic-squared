import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Modular.LocalSolvabilityAndHasse
import MagicSquared.Modular.Mod7
import MagicSquared.Modular.Mod11
import MagicSquared.Modular.Mod13
import MagicSquared.Modular.Mod17
import MagicSquared.Modular.Mod19
import MagicSquared.Modular.Mod23
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.Mod27
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod31And47
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Modular.Mod71And79
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Sharp Minimal Moduli (`n = 27`, `p = 29`, `p = 59`) and the 18-Prime `C = 1` Obstruction Census

Companion module to `MagicSquared.Modular.LocalSolvabilityAndHasse` on Frontier Path `P016`,
resolving the exact minimal moduli and prime thresholds for `Nodup` `3 × 3` magic squares of
squares and unit squares over `ZMod n`:

1. **Unique minimal modulus `n = 27` in `ℕ` (`n ≥ 2`)**:
   - `witnessMod27 := lucasSquareMod 27 1 3 9` is a `3 × 3` magic square of 9 pairwise distinct
     unit squares in `ZMod 27`, bijecting onto all 9 unit squares `{1, 4, 7, 10, 13, 16, 19, 22, 25}`.
   - For every `2 ≤ n < 27`, **no** `Nodup` `3 × 3` magic square of squares exists in `ZMod n`
     (`no_nodup_magic_square_of_squares_mod_lt_27`).
2. **Exact 18-prime `C = 1` step-product obstruction exhaustion (`p ≤ 83`)**:
   - Across all 23 primes `p ≤ 83`, normalized center `C = 1` forces
     `u * v * (u + v) * (u - v) = 0` in `ZMod p` **if and only if**
     `p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67]`
     (`prime_le_83_center_one_step_prod_zero_iff`), with explicit `Nodup` nonzero-step `C = 1`
     witnesses at the remaining 5 primes `[59, 71, 73, 79, 83]` and uniform integer divisibility
     `(p : ℤ) ∣ C * u * v * (u + v) * (u - v)` across all 18 obstructed primes.
3. **Sharp minimal prime witnesses `p = 29` (general squares) and `p = 59` (unit squares)**:
   - `p = 29` is the smallest prime admitting a `Nodup` magic square of squares in `ZMod p`
     (`witnessMod29 := lucasSquareMod 29 0 1 5`, `minimal_prime_nodup_magic_square_of_squares`),
     and for primes `p ≤ 83` such a square exists iff `p ∈ [29, 37, 41, 53, 59, 61, 71, 73, 79, 83]`.
   - `p = 59` is the smallest prime admitting a `Nodup` magic square of **9 nonzero (unit) squares**
     in `(ZMod p)ˣ` (`witnessMod59 := lucasSquareMod 59 1 11 14`,
     `minimal_prime_nodup_magic_square_of_unit_squares`), and for primes `p ≤ 83` such a unit-square
     magic square exists iff `p ∈ [59, 73, 83]`.
-/

namespace MagicSquared.Modular.Mod59MinimalPrimeWitness

open MagicSquared.Modular.LocalSolvabilityAndHasse

/-! ### Foundational Helpers on `Square3x3Mod n` and `lucasSquareMod n` -/

private theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] :
    ∀ {L S : List α}, L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, S, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨ha_tl, hnd_tl⟩
    have haS : a ∈ S := hsub a (List.mem_cons_self a tl)
    have hsub' : ∀ y ∈ tl, y ∈ S.erase a := by
      intro y hy
      have hne : y ≠ a := fun h => ha_tl (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem a hy))
    have hle := nodup_length_le_of_subset hnd_tl hsub'
    have hlen : (S.erase a).length + 1 = S.length := List.length_erase_add_one haS
    simp only [List.length_cons]
    omega

private theorem no_magic_of_sq_subset {n : ℕ} (S : List (ZMod n)) (hlen : S.length < 9)
    (hmem : ∀ r : ZMod n, r ^ 2 ∈ S) :
    ¬ ∃ T : Square3x3Mod n, IsMagicSquareOfSquaresMod n T := by
  rintro ⟨T, _, hdist, hsq⟩
  have hle := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
  have hlenT : T.toList.length = 9 := rfl
  omega

/-- Unpacking `AllSquaresMod n (lucasSquareMod n C u v)` into the 9 entrywise square conditions. -/
theorem allSquaresMod_lucas_iff (n : ℕ) (C u v : ZMod n) :
    AllSquaresMod n (lucasSquareMod n C u v) ↔
      (∃ r, C - u = r ^ 2) ∧ (∃ r, C + u + v = r ^ 2) ∧ (∃ r, C - v = r ^ 2) ∧
      (∃ r, C + u - v = r ^ 2) ∧ (∃ r, C = r ^ 2) ∧ (∃ r, C - u + v = r ^ 2) ∧
      (∃ r, C + v = r ^ 2) ∧ (∃ r, C - u - v = r ^ 2) ∧ (∃ r, C + u = r ^ 2) := by
  unfold AllSquaresMod lucasSquareMod Square3x3Mod.toList
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Quadratic scaling `k ^ 2` preserves `AllSquaresMod n (lucasSquareMod n C u v)` for any `n`. -/
theorem allSquaresMod_lucas_scale {n : ℕ} (k C u v : ZMod n)
    (h : AllSquaresMod n (lucasSquareMod n C u v)) :
    AllSquaresMod n (lucasSquareMod n (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v)) := by
  intro x hx
  have hmap : (lucasSquareMod n (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v)).toList =
      (lucasSquareMod n C u v).toList.map (fun y => k ^ 2 * y) := by
    dsimp [lucasSquareMod, Square3x3Mod.toList]
    refine congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
      congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
      congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
      congrArg₂ List.cons (by ring) <| congrArg₂ List.cons (by ring) <|
      congrArg₂ List.cons (by ring) rfl
  rw [hmap, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  rcases h y hy with ⟨r, rfl⟩
  exact ⟨k * r, by ring⟩

/-- Distinctness of the 9 Lucas entries in `ZMod n` forbids degenerate steps and step ratios. -/
theorem allDistinctMod_lucas_step_ne {n : ℕ} {C u v : ZMod n}
    (hnd : AllDistinctMod n (lucasSquareMod n C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 ∧
    2 * u ≠ 0 ∧ 2 * v ≠ 0 ∧ u ≠ 2 * v ∧ u ≠ -2 * v := by
  unfold AllDistinctMod lucasSquareMod Square3x3Mod.toList at hnd
  rcases List.nodup_cons.mp hnd with ⟨h0, hnd1⟩
  rcases List.nodup_cons.mp hnd1 with ⟨h1, hnd2⟩
  rcases List.nodup_cons.mp hnd2 with ⟨h2, hnd3⟩
  rcases List.nodup_cons.mp hnd3 with ⟨h3, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hu; exact h0.2.2.2.1 (by rw [hu]; ring)
  · intro hv; exact h2.2.1 (by rw [hv]; ring)
  · intro huv; exact h1.2.2.1 (by linear_combination huv)
  · intro hmuv; exact h3.1 (by linear_combination hmuv)
  · intro h2u; exact h0.2.2.2.2.2.2.2 (by linear_combination -h2u)
  · intro h2v; exact h2.2.2.2.1 (by linear_combination -h2v)
  · intro hu2v; exact h3.2.2.1 (by linear_combination hu2v)
  · intro hun2v; exact h1.1 (by linear_combination hun2v)

private theorem isMagicSquareOfSquaresMod_of_roots {n : ℕ} (C u v : ZMod n)
    (roots : List (ZMod n))
    (heq : (lucasSquareMod n C u v).toList = roots.map (fun r => r ^ 2))
    (hnd : (lucasSquareMod n C u v).toList.Nodup) :
    IsMagicSquareOfSquaresMod n (lucasSquareMod n C u v) := by
  refine ⟨⟨3 * C, lucasSquareMod_isMagicSumMod n C u v⟩, hnd, ?_⟩
  intro x hx
  rw [heq, List.mem_map] at hx
  rcases hx with ⟨r, _, rfl⟩
  exact ⟨r, rfl⟩

private theorem isMagicSquareOfUnitSquaresMod_prime_of_roots {p : ℕ} (hp : Nat.Prime p)
    (C u v : ZMod p) (roots : List (ZMod p))
    (heq : (lucasSquareMod p C u v).toList = roots.map (fun r => r ^ 2))
    (hnd : (lucasSquareMod p C u v).toList.Nodup)
    (hnz : (0 : ZMod p) ∉ roots) :
    IsMagicSquareOfUnitSquaresMod p (lucasSquareMod p C u v) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨⟨3 * C, lucasSquareMod_isMagicSumMod p C u v⟩, hnd, ?_⟩
  intro x hx
  rw [heq, List.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  exact ⟨r, isUnit_iff_ne_zero.mpr (fun h0 => hnz (h0 ▸ hr)), rfl⟩

/-! ### Part 1: Unique Minimal Modulus `n = 27` in `ℕ` (`n ≥ 2`) -/

/-- Canonical minimal-modulus witness `(C, u, v) = (1, 3, 9)` in `ZMod 27`:
entries `[25, 13, 19, 22, 1, 7, 10, 16, 4]` with magic sum `3`. -/
def witnessMod27 : Square3x3Mod 27 :=
  lucasSquareMod 27 1 3 9

/-- `witnessMod27` is a `3 × 3` magic square of 9 pairwise distinct unit squares in `ZMod 27`. -/
theorem witnessMod27_isMagicSquareOfUnitSquares :
    IsMagicSquareOfUnitSquaresMod 27 witnessMod27 := by
  simpa [witnessMod27] using
    exists_magic_square_of_unit_squares_mod_odd_prime_pow Nat.prime_three (by decide)
      (by decide : 3 ≤ 3)

/-- `witnessMod27` is a `3 × 3` magic square of 9 pairwise distinct squares in `ZMod 27`. -/
theorem witnessMod27_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 27 witnessMod27 :=
  isMagicSquareOfSquaresMod_of_unit witnessMod27_isMagicSquareOfUnitSquares

/-- The 9 entries of `witnessMod27` are precisely `{1, 4, 7, 10, 13, 16, 19, 22, 25}` in `ZMod 27`. -/
theorem witnessMod27_mem_iff_unitSquares9 (x : ZMod 27) :
    x ∈ witnessMod27.toList ↔ x ∈ ([1, 4, 7, 10, 13, 16, 19, 22, 25] : List (ZMod 27)) := by
  revert x; decide

private theorem unit_sq_mem_witnessMod27 :
    ∀ r s : ZMod 27, r * s = 1 → r ^ 2 ∈ witnessMod27.toList := by decide

/-- `witnessMod27` bijects onto the set of **all** unit squares in `ZMod 27`. -/
theorem witnessMod27_mem_iff_isUnitSquareMod (x : ZMod 27) :
    x ∈ witnessMod27.toList ↔ ∃ r : ZMod 27, IsUnit r ∧ x = r ^ 2 := by
  constructor
  · exact fun hx => witnessMod27_isMagicSquareOfUnitSquares.2.2 x hx
  · rintro ⟨r, hu, rfl⟩
    rcases isUnit_iff_exists_inv.mp hu with ⟨s, hrs⟩
    exact unit_sq_mem_witnessMod27 r s hrs

private theorem two_mul_eq_zero_of_castHom_zero {p : ℕ} [NeZero (2 * p)]
    (hdvd : p ∣ 2 * p) (x : ZMod (2 * p))
    (hx : ZMod.castHom hdvd (ZMod p) x = 0) : 2 * x = 0 := by
  have hval : ((x.val : ℤ) : ZMod p) = 0 := by
    have h1 : ZMod.castHom hdvd (ZMod p) (x.val : ZMod (2 * p)) = (x.val : ZMod p) :=
      map_natCast (ZMod.castHom hdvd (ZMod p)) x.val
    rw [ZMod.natCast_zmod_val] at h1
    simpa using h1.symm.trans hx
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val : ℤ) p).mp hval with ⟨k, hk⟩
  have hmul : (((2 * p : ℕ) : ℤ) ∣ (2 * (x.val : ℤ))) :=
    ⟨k, by push_cast; linear_combination 2 * hk⟩
  have h0 : ((2 * (x.val : ℤ) : ℤ) : ZMod (2 * p)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * p)).mpr hmul
  calc 2 * x = 2 * (x.val : ZMod (2 * p)) := by rw [ZMod.natCast_zmod_val]
    _ = ((2 * (x.val : ℤ) : ℤ) : ZMod (2 * p)) := by push_cast; rfl
    _ = 0 := h0

private theorem no_magic_mod17 : ¬ ∃ T : Square3x3Mod 17, IsMagicSquareOfSquaresMod 17 T := by
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 17 T M).mp hM
  rw [hluc] at hdist hsq
  have h17 : Mod17.AllLucasSquaresMod17 T.a11 (T.a22 - T.a11) (T.a20 - T.a11) :=
    (allSquaresMod_lucas_iff 17 _ _ _).mp hsq
  have h0 := Mod17.mod17_survivor_prod_steps_eq_zero h17
  rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, huv, hmuv, _⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hmuv) huv h0

private theorem no_magic_mod19 : ¬ ∃ T : Square3x3Mod 19, IsMagicSquareOfSquaresMod 19 T := by
  haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 19 T M).mp hM
  rw [hluc] at hdist hsq
  rcases (allSquaresMod_lucas_iff 19 _ _ _).mp hsq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h19 : Mod19.lucasSquares19 T.a11 (T.a22 - T.a11) (T.a20 - T.a11) :=
    ⟨(Mod19.isSq19_iff _).mpr h0, (Mod19.isSq19_iff _).mpr h1, (Mod19.isSq19_iff _).mpr h2,
     (Mod19.isSq19_iff _).mpr h3, (Mod19.isSq19_iff _).mpr h4, (Mod19.isSq19_iff _).mpr h5,
     (Mod19.isSq19_iff _).mpr h6, (Mod19.isSq19_iff _).mpr h7, (Mod19.isSq19_iff _).mpr h8⟩
  have h0 := Mod19.mod19_uv_eq_zero _ _ _ h19
  rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, _⟩
  exact mul_ne_zero hu hv h0

private theorem no_magic_mod23 : ¬ ∃ T : Square3x3Mod 23, IsMagicSquareOfSquaresMod 23 T := by
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 23 T M).mp hM
  rw [hluc] at hdist hsq
  have toSq : ∀ {x : ZMod 23}, (∃ r, x = r ^ 2) → IsSquare x :=
    fun ⟨r, hr⟩ => ⟨r, hr.trans (sq r)⟩
  rcases (allSquaresMod_lucas_iff 23 _ _ _).mp hsq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h23 : Mod23.AllLucasSquaresMod23 T.a11 (T.a22 - T.a11) (T.a20 - T.a11) :=
    ⟨toSq h0, toSq h1, toSq h2, toSq h3, toSq h4, toSq h5, toSq h6, toSq h7, toSq h8⟩
  have h0 := Mod23.mod23_step_product_zero _ _ _ h23
  rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, huv, hmuv, _⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) huv) hmuv h0

private theorem no_magic_mod22 : ¬ ∃ T : Square3x3Mod 22, IsMagicSquareOfSquaresMod 22 T := by
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 22 T M).mp hM
  rw [hluc] at hdist hsq
  let hdvd : 11 ∣ 2 * 11 := ⟨2, by ring⟩
  let φ : ZMod 22 →+* ZMod 11 := ZMod.castHom hdvd (ZMod 11)
  have mapSq : ∀ {x : ZMod 22}, (∃ r, x = r ^ 2) → Mod11.IsSquareMod11 (φ x) := by
    rintro x ⟨r, rfl⟩; exact ⟨φ r, (map_pow φ r 2).symm⟩
  rcases (allSquaresMod_lucas_iff 22 _ _ _).mp hsq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h11 : Mod11.AllLucasSquaresMod11 (φ T.a11) (φ (T.a22 - T.a11)) (φ (T.a20 - T.a11)) :=
    ⟨by simpa [map_sub] using mapSq h0, by simpa [map_add] using mapSq h1,
     by simpa [map_sub] using mapSq h2, by simpa [map_add, map_sub] using mapSq h3, mapSq h4,
     by simpa [map_add, map_sub] using mapSq h5, by simpa [map_add] using mapSq h6,
     by simpa [map_sub] using mapSq h7, by simpa [map_add] using mapSq h8⟩
  rcases allDistinctMod_lucas_step_ne hdist with ⟨_, _, _, _, h2u, h2v, _⟩
  rcases Mod11.lucas_u_eq_zero_or_v_eq_zero _ _ _ h11 with hu0 | hv0
  · exact h2u (two_mul_eq_zero_of_castHom_zero (p := 11) hdvd _ hu0)
  · exact h2v (two_mul_eq_zero_of_castHom_zero (p := 11) hdvd _ hv0)

private theorem no_magic_mod26 : ¬ ∃ T : Square3x3Mod 26, IsMagicSquareOfSquaresMod 26 T := by
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 26 T M).mp hM
  rw [hluc] at hdist hsq
  let hdvd : 13 ∣ 2 * 13 := ⟨2, by ring⟩
  let φ : ZMod 26 →+* ZMod 13 := ZMod.castHom hdvd (ZMod 13)
  have mapSq : ∀ {x : ZMod 26}, (∃ r, x = r ^ 2) → IsSquare (φ x) := by
    rintro x ⟨r, rfl⟩; exact ⟨φ r, (map_pow φ r 2).trans (sq (φ r))⟩
  rcases (allSquaresMod_lucas_iff 26 _ _ _).mp hsq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h13 : AllLucasSquaresMod13 (φ T.a11) (φ (T.a22 - T.a11)) (φ (T.a20 - T.a11)) :=
    ⟨by simpa [map_sub] using mapSq h0, by simpa [map_add] using mapSq h1,
     by simpa [map_sub] using mapSq h2, by simpa [map_add, map_sub] using mapSq h3, mapSq h4,
     by simpa [map_add, map_sub] using mapSq h5, by simpa [map_add] using mapSq h6,
     by simpa [map_sub] using mapSq h7, by simpa [map_add] using mapSq h8⟩
  rcases allDistinctMod_lucas_step_ne hdist with ⟨_, _, _, _, h2u, h2v, _⟩
  rcases lucas_mod13_u_eq_zero_or_v_eq_zero _ _ _ h13 with hu0 | hv0
  · exact h2u (two_mul_eq_zero_of_castHom_zero (p := 13) hdvd _ hu0)
  · exact h2v (two_mul_eq_zero_of_castHom_zero (p := 13) hdvd _ hv0)

private theorem zmod25_five_mul_zero_mem :
    ∀ x : ZMod 25, 5 * x = 0 → x ∈ ([0, 5, 10, 15, 20] : List (ZMod 25)) := by decide

private theorem zmod25_five_subgrp_relation :
    ∀ u ∈ ([0, 5, 10, 15, 20] : List (ZMod 25)), ∀ v ∈ ([0, 5, 10, 15, 20] : List (ZMod 25)),
      u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 ∨ u = 2 * v ∨ u = -2 * v := by decide

private theorem no_magic_mod25 : ¬ ∃ T : Square3x3Mod 25, IsMagicSquareOfSquaresMod 25 T := by
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 25 T M).mp hM
  rw [hluc] at hdist hsq
  have toSq : ∀ {x : ZMod 25}, (∃ r, x = r ^ 2) → IsSquare x :=
    fun ⟨r, hr⟩ => ⟨r, hr.trans (sq r)⟩
  rcases (allSquaresMod_lucas_iff 25 _ _ _).mp hsq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h25 : Mod25.AllLucasSquaresMod25 T.a11 (T.a22 - T.a11) (T.a20 - T.a11) :=
    ⟨toSq h0, toSq h1, toSq h2, toSq h3, toSq h4, toSq h5, toSq h6, toSq h7, toSq h8⟩
  rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, huv, hmuv, _, _, hu2v, hun2v⟩
  rcases (Mod25.allLucasSquaresMod25_iff _ _ _).mp h25 with
    ⟨_, ⟨hu0, _⟩ | ⟨hv0, _⟩⟩ | ⟨_, _, h5u, h5v⟩
  · exact hu hu0
  · exact hv hv0
  · rcases zmod25_five_subgrp_relation _ (zmod25_five_mul_zero_mem _ h5u)
      _ (zmod25_five_mul_zero_mem _ h5v) with h | h | h | h | h | h
    · exact hu h
    · exact hv h
    · exact huv h
    · exact hmuv h
    · exact hu2v h
    · exact hun2v h

/-- For every modulus `2 ≤ n < 27`, **no** `Nodup` `3 × 3` magic square of squares exists in `ZMod n`. -/
theorem no_nodup_magic_square_of_squares_mod_lt_27 {n : ℕ} (hn2 : 2 ≤ n) (hn27 : n < 27) :
    ¬ ∃ T : Square3x3Mod n, IsMagicSquareOfSquaresMod n T := by
  interval_cases n
  · exact no_magic_square_of_squares_mod_two_pow_le_six (k := 1) (by decide)
  · exact fun h => absurd ((magic_square_of_squares_mod_three_pow_iff 1).mp h) (by decide)
  · exact no_magic_square_of_squares_mod_two_pow_le_six (k := 2) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 4] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 3, 4] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 2, 4] (by decide) (by decide)
  · exact no_magic_square_of_squares_mod_two_pow_le_six (k := 3) (by decide)
  · exact fun h => absurd ((magic_square_of_squares_mod_three_pow_iff 2).mp h) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 4, 5, 6, 9] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 3, 4, 5, 9] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 4, 9] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 3, 4, 9, 10, 12] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 2, 4, 7, 8, 9, 11] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 4, 6, 9, 10] (by decide) (by decide)
  · exact no_magic_square_of_squares_mod_two_pow_le_six (k := 4) (by decide)
  · exact no_magic_mod17
  · exact no_magic_of_sq_subset [0, 1, 4, 7, 9, 10, 13, 16] (by decide) (by decide)
  · exact no_magic_mod19
  · exact no_magic_of_sq_subset [0, 1, 4, 5, 9, 16] (by decide) (by decide)
  · exact no_magic_of_sq_subset [0, 1, 4, 7, 9, 15, 16, 18] (by decide) (by decide)
  · exact no_magic_mod22
  · exact no_magic_mod23
  · exact no_magic_of_sq_subset [0, 1, 4, 9, 12, 16] (by decide) (by decide)
  · exact no_magic_mod25
  · exact no_magic_mod26

/-- For every modulus `2 ≤ n < 27`, no `Nodup` `3 × 3` magic square of unit squares exists in `ZMod n`. -/
theorem no_nodup_magic_square_of_unit_squares_mod_lt_27 {n : ℕ} (hn2 : 2 ≤ n) (hn27 : n < 27) :
    ¬ ∃ T : Square3x3Mod n, IsMagicSquareOfUnitSquaresMod n T := by
  rintro ⟨T, hT⟩
  exact no_nodup_magic_square_of_squares_mod_lt_27 hn2 hn27 ⟨T, isMagicSquareOfSquaresMod_of_unit hT⟩

/-- **`n = 27` Minimal Modulus Theorem**: `27` is the unique smallest integer modulus `n ≥ 2`
admitting a `Nodup` `3 × 3` magic square of squares (and of unit squares) in `ZMod n`. -/
theorem minimal_modulus_nodup_magic_square_of_squares :
    (∃ T : Square3x3Mod 27, IsMagicSquareOfUnitSquaresMod 27 T) ∧
    (∃ T : Square3x3Mod 27, IsMagicSquareOfSquaresMod 27 T) ∧
    (∀ n : ℕ, 2 ≤ n → n < 27 → ¬ ∃ T : Square3x3Mod n, IsMagicSquareOfSquaresMod n T) :=
  ⟨⟨witnessMod27, witnessMod27_isMagicSquareOfUnitSquares⟩,
   ⟨witnessMod27, witnessMod27_isMagicSquareOfSquares⟩,
   fun _ hn2 hn27 => no_nodup_magic_square_of_squares_mod_lt_27 hn2 hn27⟩

/-! ### Part 2: Exact 18-Prime `C = 1` Obstruction Exhaustion (`p ≤ 83`) and Integer Lifts -/

/-- Complete ordered list of the 23 primes `p ≤ 83`. -/
def primesLe83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

/-- The exact 18 primes `p ≤ 83` at which `C = 1` forces `u * v * (u + v) * (u - v) = 0` in `ZMod p`. -/
def obstructedCenterOnePrimes18 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67]

/-- The 5 complementary primes `p ≤ 83` admitting non-degenerate `C = 1` survivors in `ZMod p`. -/
def nonObstructedCenterOnePrimes5 : List ℕ :=
  [59, 71, 73, 79, 83]

private theorem primesLe83_sound :
    (primesLe83.all fun q => decide (Nat.Prime q ∧ q ≤ 83)) = true := by decide

private theorem primesLe83_complete :
    ((List.range 84).all fun q => !(decide (Nat.Prime q)) || decide (q ∈ primesLe83)) = true := by
  decide

/-- Exact prime census up to `83`. -/
theorem nat_prime_le_83_iff (p : ℕ) : (Nat.Prime p ∧ p ≤ 83) ↔ p ∈ primesLe83 := by
  constructor
  · rintro ⟨hp, hle⟩
    have hm := (List.all_eq_true.mp primesLe83_complete) p (List.mem_range.mpr (by omega))
    simp only [decide_eq_true hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm
  · intro hp
    exact of_decide_eq_true ((List.all_eq_true.mp primesLe83_sound) p hp)

private theorem primesLe83_partition :
    ∀ p ∈ primesLe83, p ∈ obstructedCenterOnePrimes18 ∨ p ∈ nonObstructedCenterOnePrimes5 := by
  decide

private theorem obstructed18_disjoint_5 :
    ∀ p ∈ nonObstructedCenterOnePrimes5, p ∉ obstructedCenterOnePrimes18 := by decide

private theorem obstructed18_all_prime :
    ∀ p ∈ obstructedCenterOnePrimes18, Nat.Prime p := by decide

/-! #### Fast Constant-Bitmask `ZMod p` Engine for `p ∈ {43, 47, 67}` -/

private def isMaskQR (mask : ℕ) {p : ℕ} (x : ZMod p) : Bool :=
  Nat.testBit mask x.val

private def primeMaskValid (p : ℕ) [NeZero p] (mask : ℕ) (allowed : List (ZMod p)) : Bool :=
  ((List.range p).all fun r => isMaskQR mask ((r : ZMod p) ^ 2)) &&
  ((List.range p).all fun x =>
    !(isMaskQR mask (x : ZMod p) && isMaskQR mask (-(x : ZMod p))) || ((x : ZMod p) == 0)) &&
  ((List.range p).all fun t =>
    !(isMaskQR mask (1 - (t : ZMod p)) && isMaskQR mask (1 + (t : ZMod p))) ||
      ((t : ZMod p) == 0) || allowed.any (· == (t : ZMod p))) &&
  (allowed.all fun u => allowed.all fun v =>
    !(isMaskQR mask (1 + u + v) && isMaskQR mask (1 + u - v) &&
      isMaskQR mask (1 - u + v) && isMaskQR mask (1 - u - v)) ||
      (u + v == 0) || (u - v == 0))

private theorem isMaskQR_of_sq {p : ℕ} [NeZero p] {mask : ℕ}
    (hsq : ((List.range p).all fun r => isMaskQR mask ((r : ZMod p) ^ 2)) = true) (r : ZMod p) :
    isMaskQR mask (r ^ 2) = true := by
  have hval := (List.all_eq_true.mp hsq) r.val (List.mem_range.mpr (ZMod.val_lt r))
  rwa [ZMod.natCast_zmod_val] at hval

private theorem step_prod_zero_of_primeMaskValid {p : ℕ} [Fact (Nat.Prime p)]
    {mask : ℕ} {allowed : List (ZMod p)} (hvalid : primeMaskValid p mask allowed = true)
    (C u v : ZMod p) (h : AllSquaresMod p (lucasSquareMod p C u v)) :
    u * v * (u + v) * (u - v) = 0 := by
  unfold primeMaskValid at hvalid
  rcases Bool.and_eq_true_iff.mp hvalid with ⟨h123, hcross⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hallow⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hsq, hzero⟩
  by_cases hC0 : C = 0
  · subst hC0
    rcases (allSquaresMod_lucas_iff p 0 u v).mp h with ⟨⟨rm, hrm⟩, _, _, _, _, _, _, _, ⟨rp, hrp⟩⟩
    rw [zero_sub] at hrm; rw [zero_add] at hrp
    have qm : isMaskQR mask (-u) = true := hrm ▸ isMaskQR_of_sq hsq rm
    have qp : isMaskQR mask u = true := hrp ▸ isMaskQR_of_sq hsq rp
    have hz := (List.all_eq_true.mp hzero) u.val (List.mem_range.mpr (ZMod.val_lt u))
    rw [ZMod.natCast_zmod_val, qp, qm] at hz
    have hu0 : u = 0 := beq_iff_eq.mp (by simpa using hz)
    rw [hu0]; ring
  · rcases ((allSquaresMod_lucas_iff p C u v).mp h).2.2.2.2.1 with ⟨rc, rfl⟩
    have hrc0 : rc ≠ 0 := fun h0 => hC0 (by rw [h0]; ring)
    let k : ZMod p := rc⁻¹
    have hk2 : k ^ 2 * rc ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hrc0, one_pow]
    have hk8_ne : (k ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (pow_ne_zero 2 (inv_ne_zero hrc0))
    have h1 := allSquaresMod_lucas_scale k (rc ^ 2) u v h
    rw [hk2] at h1
    set u1 := k ^ 2 * u; set v1 := k ^ 2 * v
    rcases (allSquaresMod_lucas_iff p 1 u1 v1).mp h1 with
      ⟨⟨r00, h00⟩, ⟨r01, h01⟩, ⟨r02, h02⟩, ⟨r10, h10⟩, _, ⟨r12, h12⟩, ⟨r20, h20⟩, ⟨r21, h21⟩, ⟨r22, h22⟩⟩
    have q00 := h00 ▸ isMaskQR_of_sq hsq r00
    have q01 := h01 ▸ isMaskQR_of_sq hsq r01
    have q02 := h02 ▸ isMaskQR_of_sq hsq r02
    have q10 := h10 ▸ isMaskQR_of_sq hsq r10
    have q12 := h12 ▸ isMaskQR_of_sq hsq r12
    have q20 := h20 ▸ isMaskQR_of_sq hsq r20
    have q21 := h21 ▸ isMaskQR_of_sq hsq r21
    have q22 := h22 ▸ isMaskQR_of_sq hsq r22
    have hprod1 : u1 * v1 * (u1 + v1) * (u1 - v1) = 0 := by
      by_cases hu1 : u1 = 0
      · rw [hu1]; ring
      · by_cases hv1 : v1 = 0
        · rw [hv1]; ring
        · have hu_al : u1 ∈ allowed := by
            have ha := (List.all_eq_true.mp hallow) u1.val (List.mem_range.mpr (ZMod.val_lt u1))
            rw [ZMod.natCast_zmod_val, q00, q22, beq_eq_false_iff_ne.mpr hu1] at ha
            simpa using ha
          have hv_al : v1 ∈ allowed := by
            have ha := (List.all_eq_true.mp hallow) v1.val (List.mem_range.mpr (ZMod.val_lt v1))
            rw [ZMod.natCast_zmod_val, q02, q20, beq_eq_false_iff_ne.mpr hv1] at ha
            simpa using ha
          have hc := List.all_eq_true.mp (List.all_eq_true.mp hcross u1 hu_al) v1 hv_al
          rw [q01, q10, q12, q21] at hc
          have hc' : u1 + v1 = 0 ∨ u1 - v1 = 0 := by simpa using hc
          rcases hc' with hadd | hsub
          · rw [hadd]; ring
          · rw [hsub]; ring
    have hmul : (k ^ 2) ^ 4 * (u * v * (u + v) * (u - v)) = 0 := by
      calc (k ^ 2) ^ 4 * (u * v * (u + v) * (u - v))
          = u1 * v1 * (u1 + v1) * (u1 - v1) := by dsimp [u1, v1]; ring
        _ = 0 := hprod1
    exact (mul_eq_zero.mp hmul).resolve_left hk8_ne

private theorem mask43_valid :
    primeMaskValid 43 3678700564051
      ([3, 8, 9, 13, 20, 23, 30, 34, 35, 40] : List (ZMod 43)) = true := by decide

private theorem mask47_valid :
    primeMaskValid 47 4626135339999
      ([1, 6, 11, 16, 20, 23, 24, 27, 31, 36, 41, 46] : List (ZMod 47)) = true := by decide

private theorem mask67_valid :
    primeMaskValid 67 61808106872519771731
      ([3, 8, 9, 13, 14, 21, 28, 32, 35, 39, 46, 53, 54, 58, 59, 64] : List (ZMod 67)) = true := by
  decide

private theorem zmod2_step_prod_zero : ∀ u v : ZMod 2, u * v * (u + v) * (u - v) = 0 := by decide
private theorem zmod3_step_prod_zero : ∀ u v : ZMod 3, u * v * (u + v) * (u - v) = 0 := by decide
private theorem zmod5_sq_mem : ∀ r : ZMod 5, r ^ 2 ∈ ([0, 1, 4] : List (ZMod 5)) := by decide
private theorem zmod5_c1_step_zero :
    ∀ u : ZMod 5, 1 - u ∈ ([0, 1, 4] : List (ZMod 5)) →
      1 + u ∈ ([0, 1, 4] : List (ZMod 5)) → u = 0 := by decide

/-- For every prime `p` in the 18-prime list `obstructedCenterOnePrimes18`, normalized center `C = 1`
forces `u * v * (u + v) * (u - v) = 0` in `ZMod p`. -/
theorem center_one_step_prod_zero_of_mem_obstructed18 {p : ℕ}
    (hp : p ∈ obstructedCenterOnePrimes18) :
    ∀ u v : ZMod p, AllSquaresMod p (lucasSquareMod p 1 u v) →
      u * v * (u + v) * (u - v) = 0 := by
  simp only [obstructedCenterOnePrimes18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun u v _ => zmod2_step_prod_zero u v
  · exact fun u v _ => zmod3_step_prod_zero u v
  · intro u v h
    rcases (allSquaresMod_lucas_iff 5 1 u v).mp h with ⟨⟨r1, hr1⟩, _, _, _, _, _, _, _, ⟨r2, hr2⟩⟩
    have hu0 := zmod5_c1_step_zero u (hr1 ▸ zmod5_sq_mem r1) (hr2 ▸ zmod5_sq_mem r2)
    rw [hu0]; ring
  · intro u v h
    exact MagicSquared.Mod7.lucasAllSquaresMod7_four_steps_prod_zero 1 u v
      ((allSquaresMod_lucas_iff 7 1 u v).mp h)
  · intro u v h
    rcases (allSquaresMod_lucas_iff 11 1 u v).mp h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have sym : ∀ {x : ZMod 11}, (∃ r, x = r ^ 2) → Mod11.IsSquareMod11 x :=
      fun ⟨r, hr⟩ => ⟨r, hr.symm⟩
    have huv := Mod11.lucas_uv_eq_zero 1 u v
      ⟨sym h0, sym h1, sym h2, sym h3, sym h4, sym h5, sym h6, sym h7, sym h8⟩
    rw [huv]; ring
  · intro u v h
    rcases (allSquaresMod_lucas_iff 13 1 u v).mp h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have toSq : ∀ {x : ZMod 13}, (∃ r, x = r ^ 2) → IsSquare x :=
      fun ⟨r, hr⟩ => ⟨r, hr.trans (sq r)⟩
    exact lucas_mod13_step_prod_eq_zero 1 u v
      ⟨toSq h0, toSq h1, toSq h2, toSq h3, toSq h4, toSq h5, toSq h6, toSq h7, toSq h8⟩
  · intro u v h
    have h0 := Mod17.mod17_survivor_prod_steps_eq_zero ((allSquaresMod_lucas_iff 17 1 u v).mp h)
    linear_combination h0
  · intro u v h
    rcases (allSquaresMod_lucas_iff 19 1 u v).mp h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have huv := Mod19.mod19_uv_eq_zero 1 u v
      ⟨(Mod19.isSq19_iff _).mpr h0, (Mod19.isSq19_iff _).mpr h1, (Mod19.isSq19_iff _).mpr h2,
       (Mod19.isSq19_iff _).mpr h3, (Mod19.isSq19_iff _).mpr h4, (Mod19.isSq19_iff _).mpr h5,
       (Mod19.isSq19_iff _).mpr h6, (Mod19.isSq19_iff _).mpr h7, (Mod19.isSq19_iff _).mpr h8⟩
    rw [huv]; ring
  · intro u v h
    rcases (allSquaresMod_lucas_iff 23 1 u v).mp h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have toSq : ∀ {x : ZMod 23}, (∃ r, x = r ^ 2) → IsSquare x :=
      fun ⟨r, hr⟩ => ⟨r, hr.trans (sq r)⟩
    exact Mod23.mod23_step_product_zero 1 u v
      ⟨toSq h0, toSq h1, toSq h2, toSq h3, toSq h4, toSq h5, toSq h6, toSq h7, toSq h8⟩
  · intro u v h
    have huv := Mod29.lucas_mod29_mul_eq_zero 1 u v ((allSquaresMod_lucas_iff 29 1 u v).mp h)
    rw [one_mul] at huv; rw [huv]; ring
  · intro u v h
    exact Mod31And47.lucas_mod31_step_prod_eq_zero 1 u v ((allSquaresMod_lucas_iff 31 1 u v).mp h)
  · intro u v h
    exact Mod37.lucas_mod37_center_one_step_prod_eq_zero u v
      ((allSquaresMod_lucas_iff 37 1 u v).mp h)
  · intro u v h
    rcases Mod41.lucas_mod41_center_one_step_zero u v
      ((allSquaresMod_lucas_iff 41 1 u v).mp h) with rfl | rfl | huv | hmuv
    · ring
    · ring
    · rw [huv]; ring
    · rw [hmuv]; ring
  · haveI : Fact (Nat.Prime 43) := ⟨by decide⟩
    exact fun u v h => step_prod_zero_of_primeMaskValid mask43_valid 1 u v h
  · haveI : Fact (Nat.Prime 47) := ⟨by decide⟩
    exact fun u v h => step_prod_zero_of_primeMaskValid mask47_valid 1 u v h
  · intro u v h
    rcases Mod53.lucas_mod53_center_one_step_zero u v
      ((allSquaresMod_lucas_iff 53 1 u v).mp h) with rfl | rfl | huv | hmuv
    · ring
    · ring
    · rw [huv]; ring
    · rw [hmuv]; ring
  · intro u v h
    exact Mod61.lucas_mod61_center_one_step_prod_eq_zero u v
      ((allSquaresMod_lucas_iff 61 1 u v).mp h)
  · haveI : Fact (Nat.Prime 67) := ⟨by decide⟩
    exact fun u v h => step_prod_zero_of_primeMaskValid mask67_valid 1 u v h

/-! #### Explicit Witnesses at the 5 Non-Obstructed `C = 1` Primes (`59, 71, 73, 79, 83`) -/

/-- Minimal unit-square prime witness: `(C, u, v) = (1, 11, 14)` in `ZMod 59`
(9 nonzero unit squares `[49, 26, 46, 57, 1, 4, 15, 35, 12]`, roots `[7, 12, 20, 23, 1, 2, 29, 25, 22]`). -/
def witnessMod59 : Square3x3Mod 59 := lucasSquareMod 59 1 11 14

theorem witnessMod59_isMagicSquareOfUnitSquares :
    IsMagicSquareOfUnitSquaresMod 59 witnessMod59 :=
  isMagicSquareOfUnitSquaresMod_prime_of_roots (by decide) 1 11 14
    ([7, 12, 20, 23, 1, 2, 29, 25, 22] : List (ZMod 59)) (by decide) (by decide) (by decide)

/-- Nonzero-step `C = 1` witness `(1, 14, 15)` in `ZMod 71` (with edge entry `a10 = 0`). -/
def witnessMod71 : Square3x3Mod 71 := lucasSquareMod 71 1 14 15

theorem witnessMod71_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 71 witnessMod71 :=
  isMagicSquareOfSquaresMod_of_roots 1 14 15
    ([22, 32, 25, 0, 1, 12, 4, 16, 21] : List (ZMod 71)) (by decide) (by decide)

/-- Unit-square witness `(1, 2, 5)` in `ZMod 73` (`73 ≡ 1 (mod 4)`). -/
def witnessMod73 : Square3x3Mod 73 := lucasSquareMod 73 1 2 5

theorem witnessMod73_isMagicSquareOfUnitSquares :
    IsMagicSquareOfUnitSquaresMod 73 witnessMod73 :=
  isMagicSquareOfUnitSquaresMod_prime_of_roots (by decide) 1 2 5
    ([27, 9, 19, 12, 1, 2, 15, 33, 21] : List (ZMod 73)) (by decide) (by decide) (by decide)

/-- Nonzero-step `C = 1` witness `(1, 7, 8)` in `ZMod 79` (with edge entry `a10 = 0`). -/
def witnessMod79 : Square3x3Mod 79 := lucasSquareMod 79 1 7 8

theorem witnessMod79_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 79 witnessMod79 :=
  isMagicSquareOfSquaresMod_of_roots 1 7 8
    ([28, 4, 25, 0, 1, 9, 3, 12, 18] : List (ZMod 79)) (by decide) (by decide)

/-- Unit-square witness `(1, 6, 9)` in `ZMod 83` (`83 ≡ 3 (mod 4)`). -/
def witnessMod83 : Square3x3Mod 83 := lucasSquareMod 83 1 6 9

theorem witnessMod83_isMagicSquareOfUnitSquares :
    IsMagicSquareOfUnitSquaresMod 83 witnessMod83 :=
  isMagicSquareOfUnitSquaresMod_prime_of_roots (by decide) 1 6 9
    ([24, 4, 18, 9, 1, 2, 33, 22, 16] : List (ZMod 83)) (by decide) (by decide) (by decide)

/-- Every prime in `[59, 71, 73, 79, 83]` admits an explicit `Nodup` `C = 1` magic square of squares
with `u * v * (u + v) * (u - v) ≠ 0` in `ZMod p`. -/
theorem exists_center_one_nonzero_step_prod_of_mem_5 {p : ℕ}
    (hp : p ∈ nonObstructedCenterOnePrimes5) :
    ∃ u v : ZMod p, AllSquaresMod p (lucasSquareMod p 1 u v) ∧
      AllDistinctMod p (lucasSquareMod p 1 u v) ∧
      u * v * (u + v) * (u - v) ≠ 0 := by
  simp only [nonObstructedCenterOnePrimes5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · have h := isMagicSquareOfSquaresMod_of_unit witnessMod59_isMagicSquareOfUnitSquares
    exact ⟨11, 14, h.2.2, h.2.1, by decide⟩
  · exact ⟨14, 15, witnessMod71_isMagicSquareOfSquares.2.2,
      witnessMod71_isMagicSquareOfSquares.2.1, by decide⟩
  · have h := isMagicSquareOfSquaresMod_of_unit witnessMod73_isMagicSquareOfUnitSquares
    exact ⟨2, 5, h.2.2, h.2.1, by decide⟩
  · exact ⟨7, 8, witnessMod79_isMagicSquareOfSquares.2.2,
      witnessMod79_isMagicSquareOfSquares.2.1, by decide⟩
  · have h := isMagicSquareOfSquaresMod_of_unit witnessMod83_isMagicSquareOfUnitSquares
    exact ⟨6, 9, h.2.2, h.2.1, by decide⟩

/-- **Exact 18-Prime `C = 1` Obstruction Exhaustion (`p ≤ 83`)**:
For any prime `p ≤ 83`, normalized center `C = 1` forces `u * v * (u + v) * (u - v) = 0` in `ZMod p`
if and only if `p ∈ obstructedCenterOnePrimes18`. -/
theorem prime_le_83_center_one_step_prod_zero_iff {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 83) :
    (∀ u v : ZMod p, AllSquaresMod p (lucasSquareMod p 1 u v) →
      u * v * (u + v) * (u - v) = 0) ↔ p ∈ obstructedCenterOnePrimes18 := by
  constructor
  · intro hall
    rcases primesLe83_partition p ((nat_prime_le_83_iff p).mp ⟨hp, hle⟩) with h18 | h5
    · exact h18
    · rcases exists_center_one_nonzero_step_prod_of_mem_5 h5 with ⟨u, v, hsq, _, hnz⟩
      exact absurd (hall u v hsq) hnz
  · exact center_one_step_prod_zero_of_mem_obstructed18

/-- Uniform integer divisibility across all 18 `C = 1`-obstructed primes: for every
`p ∈ obstructedCenterOnePrimes18` and every `lucasSquare C u v` of positive squares,
`(p : ℤ) ∣ C * u * v * (u + v) * (u - v)`. -/
theorem int_center_mul_step_prod_dvd_of_mem_obstructed18 {p : ℕ}
    (hp : p ∈ obstructedCenterOnePrimes18) (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (p : ℤ) ∣ C * u * v * (u + v) * (u - v) := by
  haveI : Fact (Nat.Prime p) := ⟨obstructed18_all_prime p hp⟩
  let c0 : ZMod p := (C : ZMod p)
  let u0 : ZMod p := (u : ZMod p)
  let v0 : ZMod p := (v : ZMod p)
  have hsq : AllSquaresMod p (lucasSquareMod p c0 u0 v0) := by
    intro x hx
    rw [lucasSquareMod_eq_ofInt, Square3x3Mod.ofInt_toList, List.mem_map] at hx
    rcases hx with ⟨z, hz, rfl⟩
    rcases (h z hz).2 with ⟨r, rfl⟩
    exact ⟨(r : ZMod p), by push_cast; rfl⟩
  have hzero : c0 * u0 * v0 * (u0 + v0) * (u0 - v0) = 0 := by
    by_cases hc0 : c0 = 0
    · rw [hc0]; ring
    · rcases ((allSquaresMod_lucas_iff p c0 u0 v0).mp hsq).2.2.2.2.1 with ⟨rc, hrc⟩
      have hrc0 : rc ≠ 0 := fun h0 => hc0 (by rw [hrc, h0]; ring)
      let k : ZMod p := rc⁻¹
      have hk2 : k ^ 2 * c0 = 1 := by rw [hrc, ← mul_pow, inv_mul_cancel₀ hrc0, one_pow]
      have hk8_ne : (k ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (pow_ne_zero 2 (inv_ne_zero hrc0))
      have h1 := allSquaresMod_lucas_scale k c0 u0 v0 hsq
      rw [hk2] at h1
      have hp1 := center_one_step_prod_zero_of_mem_obstructed18 hp (k ^ 2 * u0) (k ^ 2 * v0) h1
      have hmul : (k ^ 2) ^ 4 * (u0 * v0 * (u0 + v0) * (u0 - v0)) = 0 := by
        calc (k ^ 2) ^ 4 * (u0 * v0 * (u0 + v0) * (u0 - v0))
            = (k ^ 2 * u0) * (k ^ 2 * v0) * (k ^ 2 * u0 + k ^ 2 * v0) *
                (k ^ 2 * u0 - k ^ 2 * v0) := by ring
          _ = 0 := hp1
      have hstep0 : u0 * v0 * (u0 + v0) * (u0 - v0) = 0 := (mul_eq_zero.mp hmul).resolve_left hk8_ne
      calc c0 * u0 * v0 * (u0 + v0) * (u0 - v0)
          = c0 * (u0 * v0 * (u0 + v0) * (u0 - v0)) := by ring
        _ = 0 := by rw [hstep0, mul_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (C * u * v * (u + v) * (u - v)) p).mp
    (by simpa [c0, u0, v0] using hzero)

/-- Corollary on `IsMagicSquareOfSquares (lucasSquare C u v)` for all 18 obstructed primes. -/
theorem magicSquare_center_mul_step_prod_dvd_of_mem_obstructed18 {p : ℕ}
    (hp : p ∈ obstructedCenterOnePrimes18) (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (p : ℤ) ∣ C * u * v * (u + v) * (u - v) :=
  int_center_mul_step_prod_dvd_of_mem_obstructed18 hp C u v h.2.2

/-! ### Part 3: Sharp Minimal Primes (`p = 29` and `p = 59`) & Complete `p ≤ 83` Classifications -/

/-- Minimal prime `Nodup` witness: `(C, u, v) = (0, 1, 5)` in `ZMod 29`
(entries `[28, 6, 24, 25, 0, 4, 5, 23, 1]`, roots `[12, 8, 13, 5, 0, 2, 11, 9, 1]`). -/
def witnessMod29 : Square3x3Mod 29 := lucasSquareMod 29 0 1 5

theorem witnessMod29_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 29 witnessMod29 :=
  isMagicSquareOfSquaresMod_of_roots 0 1 5
    ([12, 8, 13, 5, 0, 2, 11, 9, 1] : List (ZMod 29)) (by decide) (by decide)

/-- Zero-center `Nodup` witness `(0, 1, 10)` in `ZMod 37`. -/
def witnessMod37 : Square3x3Mod 37 := lucasSquareMod 37 0 1 10

theorem witnessMod37_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 37 witnessMod37 :=
  isMagicSquareOfSquaresMod_of_roots 0 1 10
    ([6, 14, 8, 18, 0, 3, 11, 10, 1] : List (ZMod 37)) (by decide) (by decide)

/-- Zero-center `Nodup` witness `(0, 1, 9)` in `ZMod 41`. -/
def witnessMod41 : Square3x3Mod 41 := lucasSquareMod 41 0 1 9

theorem witnessMod41_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 41 witnessMod41 :=
  isMagicSquareOfSquaresMod_of_roots 0 1 9
    ([9, 16, 14, 19, 0, 7, 3, 20, 1] : List (ZMod 41)) (by decide) (by decide)

/-- Zero-center `Nodup` witness `(0, 1, 10)` in `ZMod 53`. -/
def witnessMod53 : Square3x3Mod 53 := lucasSquareMod 53 0 1 10

theorem witnessMod53_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 53 witnessMod53 :=
  isMagicSquareOfSquaresMod_of_roots 0 1 10
    ([23, 8, 19, 16, 0, 3, 13, 25, 1] : List (ZMod 53)) (by decide) (by decide)

/-- Zero-center `Nodup` witness `(0, 1, 4)` in `ZMod 61`. -/
def witnessMod61 : Square3x3Mod 61 := lucasSquareMod 61 0 1 4

theorem witnessMod61_isMagicSquareOfSquares :
    IsMagicSquareOfSquaresMod 61 witnessMod61 :=
  isMagicSquareOfSquaresMod_of_roots 0 1 4
    ([11, 26, 22, 27, 0, 8, 2, 19, 1] : List (ZMod 61)) (by decide) (by decide)

/-- The exact 10 primes `p ≤ 83` admitting a `Nodup` magic square of squares in `ZMod p`. -/
def nodupMagicPrimesLe83 : List ℕ :=
  [29, 37, 41, 53, 59, 61, 71, 73, 79, 83]

/-- The exact 3 primes `p ≤ 83` admitting a `Nodup` magic square of **unit squares** in `(ZMod p)ˣ`. -/
def unitNodupMagicPrimesLe83 : List ℕ :=
  [59, 73, 83]

private def nonNodupPrimesLe83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 47, 67]

private theorem primesLe83_nodup_partition :
    ∀ p ∈ primesLe83, p ∈ nodupMagicPrimesLe83 ∨ p ∈ nonNodupPrimesLe83 := by decide

private theorem primesLe83_unit_partition :
    ∀ p ∈ primesLe83, p ∈ unitNodupMagicPrimesLe83 ∨
      p ∈ obstructedCenterOnePrimes18 ∨ p = 71 ∨ p = 79 := by decide

private theorem no_magic_of_all_step_prod_zero {p : ℕ} [Fact (Nat.Prime p)]
    (hall : ∀ C u v : ZMod p, AllSquaresMod p (lucasSquareMod p C u v) →
      u * v * (u + v) * (u - v) = 0) :
    ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfSquaresMod p T := by
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod p T M).mp hM
  rw [hluc] at hdist hsq
  have h0 := hall T.a11 (T.a22 - T.a11) (T.a20 - T.a11) hsq
  rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, huv, hmuv, _⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) huv) hmuv h0

private theorem no_nodup_magic_of_mem_nonNodup {p : ℕ} (hp : p ∈ nonNodupPrimesLe83) :
    ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfSquaresMod p T := by
  simp only [nonNodupPrimesLe83, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_nodup_magic_square_of_squares_mod_lt_27 (by decide) (by decide)
  · exact no_nodup_magic_square_of_squares_mod_lt_27 (by decide) (by decide)
  · exact no_nodup_magic_square_of_squares_mod_lt_27 (by decide) (by decide)
  · exact no_nodup_magic_square_of_squares_mod_lt_27 (by decide) (by decide)
  · exact no_nodup_magic_square_of_squares_mod_lt_27 (by decide) (by decide)
  · exact no_nodup_magic_square_of_squares_mod_lt_27 (by decide) (by decide)
  · exact no_magic_mod17
  · exact no_magic_mod19
  · exact no_magic_mod23
  · haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact no_magic_of_all_step_prod_zero fun C u v h =>
      Mod31And47.lucas_mod31_step_prod_eq_zero C u v ((allSquaresMod_lucas_iff 31 C u v).mp h)
  · haveI : Fact (Nat.Prime 43) := ⟨by decide⟩
    exact no_magic_of_all_step_prod_zero (step_prod_zero_of_primeMaskValid mask43_valid)
  · haveI : Fact (Nat.Prime 47) := ⟨by decide⟩
    exact no_magic_of_all_step_prod_zero (step_prod_zero_of_primeMaskValid mask47_valid)
  · haveI : Fact (Nat.Prime 67) := ⟨by decide⟩
    exact no_magic_of_all_step_prod_zero (step_prod_zero_of_primeMaskValid mask67_valid)

private theorem exists_nodup_magic_of_mem {p : ℕ} (hp : p ∈ nodupMagicPrimesLe83) :
    ∃ T : Square3x3Mod p, IsMagicSquareOfSquaresMod p T := by
  simp only [nodupMagicPrimesLe83, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨witnessMod29, witnessMod29_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod37, witnessMod37_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod41, witnessMod41_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod53, witnessMod53_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod59, isMagicSquareOfSquaresMod_of_unit witnessMod59_isMagicSquareOfUnitSquares⟩
  · exact ⟨witnessMod61, witnessMod61_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod71, witnessMod71_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod73, isMagicSquareOfSquaresMod_of_unit witnessMod73_isMagicSquareOfUnitSquares⟩
  · exact ⟨witnessMod79, witnessMod79_isMagicSquareOfSquares⟩
  · exact ⟨witnessMod83, isMagicSquareOfSquaresMod_of_unit witnessMod83_isMagicSquareOfUnitSquares⟩

/-- **Complete General `Nodup` Prime Classification (`p ≤ 83`)**:
For any prime `p ≤ 83`, `ZMod p` admits a `Nodup` `3 × 3` magic square of squares if and only if
`p ∈ [29, 37, 41, 53, 59, 61, 71, 73, 79, 83]`. -/
theorem prime_le_83_exists_nodup_magic_iff {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 83) :
    (∃ T : Square3x3Mod p, IsMagicSquareOfSquaresMod p T) ↔ p ∈ nodupMagicPrimesLe83 := by
  constructor
  · intro hex
    rcases primesLe83_nodup_partition p ((nat_prime_le_83_iff p).mp ⟨hp, hle⟩) with hyes | hno
    · exact hyes
    · exact absurd hex (no_nodup_magic_of_mem_nonNodup hno)
  · exact exists_nodup_magic_of_mem

private theorem no_unit_magic_of_mem_obstructed18 {p : ℕ} (hp : p ∈ obstructedCenterOnePrimes18) :
    ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfUnitSquaresMod p T := by
  haveI : Fact (Nat.Prime p) := ⟨obstructed18_all_prime p hp⟩
  rintro ⟨T, hT⟩
  have hsqT := (isMagicSquareOfSquaresMod_of_unit hT).2.2
  rcases hT with ⟨⟨M, hM⟩, hdist, hunit⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod p T M).mp hM
  rw [hluc] at hdist hsqT hunit
  set C := T.a11; set u := T.a22 - T.a11; set v := T.a20 - T.a11
  rcases hunit C (by simp [lucasSquareMod, Square3x3Mod.toList]) with ⟨rc, hrc_unit, hC⟩
  have hrc0 : rc ≠ 0 := IsUnit.ne_zero hrc_unit
  let k : ZMod p := rc⁻¹
  have hk2 : k ^ 2 * C = 1 := by rw [hC, ← mul_pow, inv_mul_cancel₀ hrc0, one_pow]
  have hk8_ne : (k ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (pow_ne_zero 2 (inv_ne_zero hrc0))
  have h1 := allSquaresMod_lucas_scale k C u v hsqT
  rw [hk2] at h1
  have hp1 := center_one_step_prod_zero_of_mem_obstructed18 hp (k ^ 2 * u) (k ^ 2 * v) h1
  have hmul : (k ^ 2) ^ 4 * (u * v * (u + v) * (u - v)) = 0 := by
    calc (k ^ 2) ^ 4 * (u * v * (u + v) * (u - v))
        = (k ^ 2 * u) * (k ^ 2 * v) * (k ^ 2 * u + k ^ 2 * v) * (k ^ 2 * u - k ^ 2 * v) := by ring
      _ = 0 := hp1
  have hstep0 : u * v * (u + v) * (u - v) = 0 := (mul_eq_zero.mp hmul).resolve_left hk8_ne
  rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, huv, hmuv, _⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) huv) hmuv hstep0

private theorem not_zero_unit_sq_prime {p : ℕ} [Fact (Nat.Prime p)] {L : List (ZMod p)}
    (hunit : ∀ x ∈ L, ∃ r : ZMod p, IsUnit r ∧ x = r ^ 2) (h0 : (0 : ZMod p) ∈ L) : False := by
  rcases hunit 0 h0 with ⟨r, hr, hsq⟩
  exact pow_ne_zero 2 (IsUnit.ne_zero hr) hsq.symm

private theorem no_unit_magic_of_step_or_edge_zero {p : ℕ} [Fact (Nat.Prime p)]
    (hdich : ∀ C u v : ZMod p, AllSquaresMod p (lucasSquareMod p C u v) →
      u * v * (u + v) * (u - v) = 0 ∨
      (C + u + v) * (C + u - v) * (C - u + v) * (C - u - v) = 0) :
    ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfUnitSquaresMod p T := by
  rintro ⟨T, hT⟩
  have hsq := (isMagicSquareOfSquaresMod_of_unit hT).2.2
  rcases hT with ⟨⟨M, hM⟩, hdist, hunit⟩
  obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod p T M).mp hM
  rw [hluc] at hdist hsq hunit
  set C := T.a11; set u := T.a22 - T.a11; set v := T.a20 - T.a11
  rcases hdich C u v hsq with hstep | hedge
  · rcases allDistinctMod_lucas_step_ne hdist with ⟨hu, hv, huv, hmuv, _⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) huv) hmuv hstep
  · rcases mul_eq_zero.mp hedge with h123 | he4
    · rcases mul_eq_zero.mp h123 with h12 | he3
      · rcases mul_eq_zero.mp h12 with he1 | he2
        · exact not_zero_unit_sq_prime hunit (he1 ▸ by simp [lucasSquareMod, Square3x3Mod.toList])
        · exact not_zero_unit_sq_prime hunit (he2 ▸ by simp [lucasSquareMod, Square3x3Mod.toList])
      · exact not_zero_unit_sq_prime hunit (he3 ▸ by simp [lucasSquareMod, Square3x3Mod.toList])
    · exact not_zero_unit_sq_prime hunit (he4 ▸ by simp [lucasSquareMod, Square3x3Mod.toList])

/-- **Complete Unit-Square Prime Classification (`p ≤ 83`)**:
For any prime `p ≤ 83`, `(ZMod p)ˣ` admits a `Nodup` `3 × 3` magic square of 9 nonzero (unit)
squares if and only if `p ∈ [59, 73, 83]`. -/
theorem prime_le_83_exists_unit_magic_iff {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 83) :
    (∃ T : Square3x3Mod p, IsMagicSquareOfUnitSquaresMod p T) ↔ p ∈ unitNodupMagicPrimesLe83 := by
  constructor
  · intro hex
    rcases primesLe83_unit_partition p ((nat_prime_le_83_iff p).mp ⟨hp, hle⟩) with
      hyes | h18 | rfl | rfl
    · exact hyes
    · exact absurd hex (no_unit_magic_of_mem_obstructed18 h18)
    · haveI : Fact (Nat.Prime 71) := ⟨by decide⟩
      exact absurd hex (no_unit_magic_of_step_or_edge_zero fun C u v h =>
        Mod71And79.lucas_mod71_step_or_edge_zero C u v ((allSquaresMod_lucas_iff 71 C u v).mp h))
    · haveI : Fact (Nat.Prime 79) := ⟨by decide⟩
      exact absurd hex (no_unit_magic_of_step_or_edge_zero fun C u v h =>
        Mod71And79.lucas_mod79_step_or_edge_zero C u v ((allSquaresMod_lucas_iff 79 C u v).mp h))
  · intro hm
    simp only [unitNodupMagicPrimesLe83, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨witnessMod59, witnessMod59_isMagicSquareOfUnitSquares⟩
    · exact ⟨witnessMod73, witnessMod73_isMagicSquareOfUnitSquares⟩
    · exact ⟨witnessMod83, witnessMod83_isMagicSquareOfUnitSquares⟩

/-- **`p = 29` Minimal Prime Witness Theorem (General Squares)**:
`29` is the unique smallest prime admitting a `Nodup` `3 × 3` magic square of squares in `ZMod p`. -/
theorem minimal_prime_nodup_magic_square_of_squares :
    Nat.Prime 29 ∧
    (∃ T : Square3x3Mod 29, IsMagicSquareOfSquaresMod 29 T) ∧
    (∀ p : ℕ, Nat.Prime p → p < 29 → ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfSquaresMod p T) := by
  refine ⟨by decide, ⟨witnessMod29, witnessMod29_isMagicSquareOfSquares⟩, ?_⟩
  intro p hp hlt hex
  have hmem := (prime_le_83_exists_nodup_magic_iff hp (by omega)).mp hex
  have hge : ∀ q ∈ nodupMagicPrimesLe83, 29 ≤ q := by decide
  exact absurd (hge p hmem) (by omega)

/-- **`p = 59` Minimal Prime Witness Theorem (Nonzero / Unit Squares)**:
`59` is the unique smallest prime admitting a `Nodup` `3 × 3` magic square of 9 nonzero (unit)
squares in `(ZMod p)ˣ`. -/
theorem minimal_prime_nodup_magic_square_of_unit_squares :
    Nat.Prime 59 ∧
    (∃ T : Square3x3Mod 59, IsMagicSquareOfUnitSquaresMod 59 T) ∧
    (∀ p : ℕ, Nat.Prime p → p < 59 → ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfUnitSquaresMod p T) := by
  refine ⟨by decide, ⟨witnessMod59, witnessMod59_isMagicSquareOfUnitSquares⟩, ?_⟩
  intro p hp hlt hex
  have hmem := (prime_le_83_exists_unit_magic_iff hp (by omega)).mp hex
  have hge : ∀ q ∈ unitNodupMagicPrimesLe83, 59 ≤ q := by decide
  exact absurd (hge p hmem) (by omega)

end MagicSquared.Modular.Mod59MinimalPrimeWitness

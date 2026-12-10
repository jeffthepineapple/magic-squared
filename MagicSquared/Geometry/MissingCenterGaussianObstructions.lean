import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.AffineInvariance
import MagicSquared.Geometry.MissingCenterEightSquares
import MagicSquared.Geometry.MissingCenterSplitAndDescent
import MagicSquared.Geometry.MissingCornerAndEdgeOrbits
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PurePowerCoprime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Infinite-Family Gaussian Obstructions on 8-of-9 Missing-Center Magic Squares

Combining `MissingCenterEightSquares`, `MissingCenterSplitAndDescent`, `MissingCornerAndEdgeOrbits`,
and `GaussianInt` norm factorization (`PurePowerCoprime`), this file proves unconditional
infinite-family impossibility theorems for Orbit-(a) 8-of-9 missing-center magic squares
(`IsEightOfNineMissingAt S (1, 1)` and general distinct `AllPerimeterPositiveSquares S`):

1. **Minimum 4 Ordered Two-Square Representations (`32` Circle Lattice Points)**:
   Every distinct `3×3` magic square with `AllPerimeterPositiveSquares S` satisfies `0 < S.a11`,
   `4 ≤ (orderedTwoSquarePairs S.a11.toNat).card`, and `32 ≤ (fullTwoSquareReps S.a11.toNat).card`
   (where `orderedTwoSquarePairs n = {(a, b) | 0 < a < b ∧ a ^ 2 + b ^ 2 = n}`).
2. **Sharp Circle-Lattice Upper Bounds on `p`, `p * q`, and `p ^ 2 * q`**:
   For **all** primes `p, q` (without congruence or `p ≠ q` restrictions):
   - `(fullTwoSquareReps p).card ≤ 8` and `(orderedTwoSquarePairs p).card ≤ 1`,
   - `(fullTwoSquareReps (p * q)).card ≤ 16` and `(orderedTwoSquarePairs (p * q)).card ≤ 2`,
   - `(fullTwoSquareReps (p ^ 2 * q)).card ≤ 24` and `(orderedTwoSquarePairs (p ^ 2 * q)).card ≤ 3`,
   all strictly below the `< 4` (`< 32`) threshold.
3. **Unconditional Prime-Power Impossibility (`C = p ^ m` for All `m : ℕ`, Even or Odd)**:
   By Gaussian uniqueness of primitive representations of `p ^ n` (`n` even or odd) and coprime-step
   pigeonhole on `[u₀, v₀, u₀ + v₀]`, no primitive `(C₀, u₀, v₀)` divides `(p : ℤ) ^ m`.
4. **Inert-Cofactor & `k ^ 2`-Scaled Infinite-Family Impossibility Suite**:
   For any `IsInertCofactor m` (built from `2` and primes `≡ 3 mod 4`, including `2 ^ a`), all centers
   `m * p`, `m * (p * q)`, `m * (p ^ 2 * q)`, `m * p ^ e`, and `m * 1105` (as well as all entrywise
   `k ^ 2`-scaled grids `T.scale (k ^ 2)` for arbitrary `k : ℤ`) are unconditionally impossible.
-/

namespace MagicSquared.Geometry.MissingCenterGaussianObstructions

open GaussianInt
open MagicSquared.Geometry.MissingCenterEightSquares
open MagicSquared.Geometry.MissingCenterSplitAndDescent
open MagicSquared.Geometry.MissingCornerAndEdgeOrbits
open MagicSquared.Gaussian.PurePowerCoprime

/-! ## 1. Orbit-(a) Bridge, `orderedTwoSquarePairs`, `fullTwoSquareReps`, and `≥ 4` Lower Bound -/

/-- Exact bridge between `MissingCornerAndEdgeOrbits.IsEightOfNineMissingAt S (1, 1)` and
`AllPerimeterPositiveSquares S ∧ ¬ IsPosSquare S.a11`. -/
theorem isEightOfNineMissingAt_center_iff (S : Square3x3) :
    IsEightOfNineMissingAt S (1, 1) ↔
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧
      AllPerimeterPositiveSquares S ∧ ¬ IsPosSquare S.a11 := by
  unfold IsEightOfNineMissingAt
  rw [allPerimeterPositiveSquares_iff_entry]
  have he11 : S.entry 1 1 = S.a11 := rfl
  rw [he11]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => h1 (i, j) hij, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun q hq => h1 q.1 q.2 hq, h2⟩

/-- Ordered positive two-square representations `{(a, b) | 0 < a < b ∧ a² + b² = n}`. -/
def orderedTwoSquarePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter
    fun ab => 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.1 ^ 2 + ab.2 ^ 2 = n

/-- Finite integer interval `[-n, n]` constructed without `LocallyFiniteOrder` overhead. -/
def intBox (n : ℕ) : Finset ℤ :=
  (Finset.range (2 * n + 1)).image fun i : ℕ => (i : ℤ) - (n : ℤ)

/-- All integer lattice points `{(x, y) : ℤ × ℤ | x² + y² = n}` on the circle of radius `√n`. -/
def fullTwoSquareReps (n : ℕ) : Finset (ℤ × ℤ) :=
  (intBox n ×ˢ intBox n).filter fun ab => ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ)

@[simp]
theorem mem_orderedTwoSquarePairs {n : ℕ} {ab : ℕ × ℕ} :
    ab ∈ orderedTwoSquarePairs n ↔ 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.1 ^ 2 + ab.2 ^ 2 = n := by
  simp only [orderedTwoSquarePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => h.2, fun ⟨ha, hab, hsq⟩ => ?_⟩
  have hbn : ab.2 < n := by
    have hb2 : 2 ≤ ab.2 := by omega
    nlinarith
  exact ⟨⟨lt_trans hab hbn, hbn⟩, ha, hab, hsq⟩

private theorem mem_intBox {n : ℕ} {x : ℤ} :
    x ∈ intBox n ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  simp only [intBox, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨i, hi, hix⟩ => ⟨by omega, by omega⟩, fun ⟨hlo, hhi⟩ => ?_⟩
  refine ⟨(x + (n : ℤ)).toNat, ?_, ?_⟩ <;> omega

@[simp]
theorem mem_fullTwoSquareReps {n : ℕ} {ab : ℤ × ℤ} :
    ab ∈ fullTwoSquareReps n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) := by
  simp only [fullTwoSquareReps, Finset.mem_filter, Finset.mem_product, mem_intBox]
  refine ⟨fun h => h.2, fun hsq => ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsq⟩⟩
  · have : 0 ≤ ab.2 ^ 2 := sq_nonneg ab.2
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
    nlinarith
  · have : 0 ≤ ab.2 ^ 2 := sq_nonneg ab.2
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
    nlinarith
  · have : 0 ≤ ab.1 ^ 2 := sq_nonneg ab.1
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
    nlinarith
  · have : 0 ≤ ab.1 ^ 2 := sq_nonneg ab.1
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
    nlinarith

private def octantSign (b : Bool) (x : ℤ) : ℤ :=
  match b with
  | true => x
  | false => -x

private def octantMap (s : Bool × Bool × Bool) (ab : ℕ × ℕ) : ℤ × ℤ :=
  match s with
  | (true, sx, sy) => (octantSign sx (ab.1 : ℤ), octantSign sy (ab.2 : ℤ))
  | (false, sx, sy) => (octantSign sx (ab.2 : ℤ), octantSign sy (ab.1 : ℤ))

/-- Every ordered pair `0 < a < b` generates `8` disjoint lattice points on `x² + y² = n`. -/
theorem eight_mul_orderedTwoSquarePairs_le_fullTwoSquareReps (n : ℕ) :
    8 * (orderedTwoSquarePairs n).card ≤ (fullTwoSquareReps n).card := by
  have hcard : ((Finset.univ : Finset (Bool × Bool × Bool)) ×ˢ orderedTwoSquarePairs n).card =
      8 * (orderedTwoSquarePairs n).card := by
    rw [Finset.card_product, (by decide : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8)]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun p => octantMap p.1 p.2)
    (fun ⟨⟨b1, b2, b3⟩, a, b⟩ hp => ?_)
    (fun ⟨⟨b1, b2, b3⟩, a₁, b₁⟩ h1 ⟨⟨c1, c2, c3⟩, a₂, b₂⟩ h2 heq => ?_)
  · simp only [Finset.mem_product, mem_orderedTwoSquarePairs] at hp
    rcases hp with ⟨_, _, _, hsq⟩
    rw [mem_fullTwoSquareReps]
    have hsqZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsq
    cases b1 <;> cases b2 <;> cases b3 <;>
      (dsimp [octantMap, octantSign]; linear_combination hsqZ)
  · simp only [Finset.mem_coe, Finset.mem_product, mem_orderedTwoSquarePairs] at h1 h2
    rcases h1 with ⟨_, ha1, hab1, _⟩
    rcases h2 with ⟨_, ha2, hab2, _⟩
    cases b1 <;> cases b2 <;> cases b3 <;> cases c1 <;> cases c2 <;> cases c3 <;>
      (dsimp [octantMap, octantSign] at heq;
       rcases Prod.mk.inj heq with ⟨e1, e2⟩;
       first
       | (exfalso; omega)
       | (have ea : a₁ = a₂ := by omega
          have eb : b₁ = b₂ := by omega
          subst ea eb; rfl))

private theorem ordered_pair_of_signed_rep {C d p q : ℤ}
    (hC : 0 < C) (hqp : 0 < q + p) (hqm : 0 < q - p)
    (hc : p ^ 2 + q ^ 2 = C) (hd : d = 2 * p * q) (hd0 : d ≠ 0) :
    (p.natAbs, q.natAbs) ∈ orderedTwoSquarePairs C.toNat ∧
    2 * p.natAbs * q.natAbs = d.natAbs := by
  have hp0 : p ≠ 0 := fun h0 => hd0 (by rw [hd, h0]; ring)
  have ha : 0 < p.natAbs := Int.natAbs_pos.mpr hp0
  have hab : p.natAbs < q.natAbs := by omega
  have hsqZ : (p.natAbs : ℤ) ^ 2 + (q.natAbs : ℤ) ^ 2 = (C.toNat : ℤ) := by
    rw [Int.natAbs_sq, Int.natAbs_sq, hc, Int.toNat_of_nonneg (le_of_lt hC)]
  have hprod : 2 * p.natAbs * q.natAbs = d.natAbs := by
    rw [hd, mul_assoc, Int.natAbs_mul, Int.natAbs_mul]
    simp [mul_assoc]
  exact ⟨mem_orderedTwoSquarePairs.mpr ⟨ha, hab, by exact_mod_cast hsqZ⟩, hprod⟩

/-- **Minimum 4 Ordered Representations Theorem**: Every `3×3` magic square `S` with `AllDistinct S`
and `AllPerimeterPositiveSquares S` satisfies `0 < S.a11`, `4 ≤ (orderedTwoSquarePairs S.a11.toNat).card`,
and `32 ≤ (fullTwoSquareReps S.a11.toNat).card`. -/
theorem four_le_orderedTwoSquarePairs_card_of_8of9 (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hdist : AllDistinct S)
    (hperim : AllPerimeterPositiveSquares S) :
    0 < S.a11 ∧
    4 ≤ (orderedTwoSquarePairs S.a11.toNat).card ∧
    32 ≤ (fullTwoSquareReps S.a11.toNat).card := by
  rcases hM with ⟨M, hM⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  set C := S.a11; set u := S.a22 - S.a11; set v := S.a20 - S.a11
  have hdL : AllDistinct (lucasSquare C u v) := hS ▸ hdist
  have hpL : AllPerimeterPositiveSquares (lucasSquare C u v) := hS ▸ hperim
  have hC : 0 < C := center_pos_of_allPerimeterPositiveSquares_lucas hpL
  rcases lucas_four_steps_distinct C u v hdL with ⟨hnd_steps, hu0, hv0, huv0, humv0⟩
  rcases (allPerimeterPositiveSquares_lucas_iff_four_center_two_squares C u v).mp hpL with
    ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
     r1, s1, r2, s2, r3, s3, r4, s4, hc1, hc2, hc3, hc4, hu, hv, hsum, hdiff⟩
  have huv_eq : u + v = 2 * p₃ * q₃ := by linarith
  have humv_eq : u - v = 2 * p₄ * q₄ := by linarith
  rcases ordered_pair_of_signed_rep hC r1 s1 hc1 hu hu0 with ⟨m1, e1⟩
  rcases ordered_pair_of_signed_rep hC r2 s2 hc2 hv hv0 with ⟨m2, e2⟩
  rcases ordered_pair_of_signed_rep hC r3 s3 hc3 huv_eq huv0 with ⟨m3, e3⟩
  rcases ordered_pair_of_signed_rep hC r4 s4 hc4 humv_eq humv0 with ⟨m4, e4⟩
  let L : List (ℕ × ℕ) :=
    [(p₁.natAbs, q₁.natAbs), (p₂.natAbs, q₂.natAbs), (p₃.natAbs, q₃.natAbs), (p₄.natAbs, q₄.natAbs)]
  have hmap : L.map (fun ab => 2 * ab.1 * ab.2) =
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs] := by
    simp [L, e1, e2, e3, e4]
  have hL_nd : L.Nodup := List.Nodup.of_map _ (hmap.symm ▸ hnd_steps)
  have hcardL : L.toFinset.card = 4 := List.toFinset_card_of_nodup hL_nd
  have hcard4 : 4 ≤ (orderedTwoSquarePairs C.toNat).card := by
    rw [← hcardL]
    refine Finset.card_le_card fun ab hab => ?_
    rw [List.mem_toFinset] at hab
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> assumption
  have h32 := eight_mul_orderedTwoSquarePairs_le_fullTwoSquareReps C.toNat
  exact ⟨hC, hcard4, by omega⟩

/-! ## 2. Universal Circle-Lattice Bounds on `p`, `p * q`, and `p ^ 2 * q` -/

theorem fullTwoSquareReps_card_one : (fullTwoSquareReps 1).card = 4 := by decide

theorem fullTwoSquareReps_card_two_mul (M : ℕ) :
    (fullTwoSquareReps (2 * M)).card = (fullTwoSquareReps M).card := by
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun ab => ((ab.1 + ab.2) / 2, (ab.1 - ab.2) / 2))
      (fun ⟨a, b⟩ hab => ?_) (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq => ?_)
    · rw [mem_fullTwoSquareReps] at hab ⊢
      have hpar : (a + b) % 2 = 0 ∧ (a - b) % 2 = 0 := by
        have := Int.ediv_add_emod a 2; have := Int.ediv_add_emod b 2
        rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
          rcases Int.emod_two_eq_zero_or_one b with hb | hb
        · omega
        · exfalso
          have e1 : a = 2 * (a / 2) := by omega
          have e2 : b = 2 * (b / 2) + 1 := by omega
          push_cast at hab; rw [e1, e2] at hab
          have : (2 * (a / 2)) ^ 2 + (2 * (b / 2) + 1) ^ 2 =
            2 * (2 * (a / 2) ^ 2 + 2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by ring
          omega
        · exfalso
          have e1 : a = 2 * (a / 2) + 1 := by omega
          have e2 : b = 2 * (b / 2) := by omega
          push_cast at hab; rw [e1, e2] at hab
          have : (2 * (a / 2) + 1) ^ 2 + (2 * (b / 2)) ^ 2 =
            2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) + 2 * (b / 2) ^ 2) + 1 := by ring
          omega
        · omega
      set u := (a + b) / 2; set v := (a - b) / 2
      have ha_eq : a = u + v := by have := Int.ediv_add_emod (a + b) 2; have := Int.ediv_add_emod (a - b) 2; omega
      have hb_eq : b = u - v := by have := Int.ediv_add_emod (a + b) 2; have := Int.ediv_add_emod (a - b) 2; omega
      push_cast at hab
      linarith [show (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) by ring,
                show a ^ 2 + b ^ 2 = (u + v) ^ 2 + (u - v) ^ 2 by rw [ha_eq, hb_eq]]
    · rw [Finset.mem_coe, mem_fullTwoSquareReps] at h1 h2
      simp only [Prod.mk.injEq] at heq ⊢
      have hp1 : (a₁ + b₁) % 2 = 0 ∧ (a₁ - b₁) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one a₁ with ha | ha <;>
          rcases Int.emod_two_eq_zero_or_one b₁ with hb | hb
        · omega
        · exfalso
          have e1 : a₁ = 2 * (a₁ / 2) := by have := Int.ediv_add_emod a₁ 2; omega
          have e2 : b₁ = 2 * (b₁ / 2) + 1 := by have := Int.ediv_add_emod b₁ 2; omega
          push_cast at h1; rw [e1, e2] at h1
          have : (2 * (a₁ / 2)) ^ 2 + (2 * (b₁ / 2) + 1) ^ 2 =
            2 * (2 * (a₁ / 2) ^ 2 + 2 * (b₁ / 2) ^ 2 + 2 * (b₁ / 2)) + 1 := by ring
          omega
        · exfalso
          have e1 : a₁ = 2 * (a₁ / 2) + 1 := by have := Int.ediv_add_emod a₁ 2; omega
          have e2 : b₁ = 2 * (b₁ / 2) := by have := Int.ediv_add_emod b₁ 2; omega
          push_cast at h1; rw [e1, e2] at h1
          have : (2 * (a₁ / 2) + 1) ^ 2 + (2 * (b₁ / 2)) ^ 2 =
            2 * (2 * (a₁ / 2) ^ 2 + 2 * (a₁ / 2) + 2 * (b₁ / 2) ^ 2) + 1 := by ring
          omega
        · omega
      have hp2 : (a₂ + b₂) % 2 = 0 ∧ (a₂ - b₂) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one a₂ with ha | ha <;>
          rcases Int.emod_two_eq_zero_or_one b₂ with hb | hb
        · omega
        · exfalso
          have e1 : a₂ = 2 * (a₂ / 2) := by have := Int.ediv_add_emod a₂ 2; omega
          have e2 : b₂ = 2 * (b₂ / 2) + 1 := by have := Int.ediv_add_emod b₂ 2; omega
          push_cast at h2; rw [e1, e2] at h2
          have : (2 * (a₂ / 2)) ^ 2 + (2 * (b₂ / 2) + 1) ^ 2 =
            2 * (2 * (a₂ / 2) ^ 2 + 2 * (b₂ / 2) ^ 2 + 2 * (b₂ / 2)) + 1 := by ring
          omega
        · exfalso
          have e1 : a₂ = 2 * (a₂ / 2) + 1 := by have := Int.ediv_add_emod a₂ 2; omega
          have e2 : b₂ = 2 * (b₂ / 2) := by have := Int.ediv_add_emod b₂ 2; omega
          push_cast at h2; rw [e1, e2] at h2
          have : (2 * (a₂ / 2) + 1) ^ 2 + (2 * (b₂ / 2)) ^ 2 =
            2 * (2 * (a₂ / 2) ^ 2 + 2 * (a₂ / 2) + 2 * (b₂ / 2) ^ 2) + 1 := by ring
          omega
        · omega
      have := Int.ediv_add_emod (a₁ + b₁) 2; have := Int.ediv_add_emod (a₁ - b₁) 2
      have := Int.ediv_add_emod (a₂ + b₂) 2; have := Int.ediv_add_emod (a₂ - b₂) 2
      omega
  · refine Finset.card_le_card_of_injOn (fun uv => (uv.1 + uv.2, uv.1 - uv.2))
      (fun ⟨u, v⟩ huv => ?_) (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq => ?_)
    · rw [mem_fullTwoSquareReps] at huv ⊢
      push_cast; linear_combination 2 * huv
    · simp only [Prod.mk.injEq] at heq ⊢; omega

theorem fullTwoSquareReps_card_inert_not_dvd {p M : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (hnd : ¬ p ∣ M) :
    (fullTwoSquareReps (p * M)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  rintro ⟨a, b⟩ hab
  rw [mem_fullTwoSquareReps] at hab
  have hdvd : (p : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨(M : ℤ), by push_cast at hab; exact hab⟩
  rcases sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 a b hdvd with ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
  have hM : (p : ℤ) * (M : ℤ) = (p : ℤ) * ((p : ℤ) * (ka ^ 2 + kb ^ 2)) := by
    push_cast at hab; linear_combination -hab
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdZ : (p : ℤ) ∣ (M : ℤ) := ⟨ka ^ 2 + kb ^ 2, mul_left_cancel₀ hp0 hM⟩
  exact hnd (Int.natCast_dvd_natCast.mp hdZ)

theorem fullTwoSquareReps_card_inert_sq_mul {p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (M : ℕ) :
    (fullTwoSquareReps (p ^ 2 * M)).card = (fullTwoSquareReps M).card := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun ab => (ab.1 / (p : ℤ), ab.2 / (p : ℤ)))
      (fun ⟨a, b⟩ hab => ?_) (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq => ?_)
    · rw [mem_fullTwoSquareReps] at hab ⊢
      have hdvd : (p : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨(p : ℤ) * (M : ℤ), by push_cast at hab; linear_combination hab⟩
      rcases sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 a b hdvd with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      dsimp only
      rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      push_cast at hab
      linear_combination hab
    · rw [Finset.mem_coe, mem_fullTwoSquareReps] at h1 h2
      rcases sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 a₁ b₁
        ⟨(p : ℤ) * M, by push_cast at h1; linear_combination h1⟩ with ⟨⟨u₁, rfl⟩, ⟨v₁, rfl⟩⟩
      rcases sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 a₂ b₂
        ⟨(p : ℤ) * M, by push_cast at h2; linear_combination h2⟩ with ⟨⟨u₂, rfl⟩, ⟨v₂, rfl⟩⟩
      dsimp only at heq
      rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0,
          Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0] at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
  · refine Finset.card_le_card_of_injOn (fun uv => ((p : ℤ) * uv.1, (p : ℤ) * uv.2))
      (fun ⟨u, v⟩ huv => ?_) (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq => ?_)
    · rw [mem_fullTwoSquareReps] at huv ⊢
      push_cast; linear_combination (p : ℤ) ^ 2 * huv
    · rcases Prod.mk.inj heq with ⟨e1, e2⟩
      exact Prod.ext (mul_left_cancel₀ hp0 e1) (mul_left_cancel₀ hp0 e2)

theorem fullTwoSquareReps_card_split_mul_le {p : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1) (M : ℕ) :
    (fullTwoSquareReps (p * M)).card ≤ 2 * (fullTwoSquareReps M).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨nx, ny, hxyN⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set x₀ : ℤ := (nx : ℤ); set y₀ : ℤ := (ny : ℤ)
  have hxy : x₀ ^ 2 + y₀ ^ 2 = (p : ℤ) := by dsimp [x₀, y₀]; exact_mod_cast hxyN
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  let F : Fin 2 × (ℤ × ℤ) → ℤ × ℤ := fun ⟨i, u, v⟩ =>
    if i = 0 then (u * x₀ - v * y₀, u * y₀ + v * x₀)
    else (u * x₀ + v * y₀, v * x₀ - u * y₀)
  have hsub : fullTwoSquareReps (p * M) ⊆
      ((Finset.univ : Finset (Fin 2)) ×ˢ fullTwoSquareReps M).image F := by
    rintro ⟨a, b⟩ hab
    rw [mem_fullTwoSquareReps] at hab
    push_cast at hab
    have hprod : (p : ℤ) ∣ (a * x₀ + b * y₀) * (a * x₀ - b * y₀) :=
      ⟨a ^ 2 - (M : ℤ) * y₀ ^ 2, by
        linear_combination a ^ 2 * hxy - y₀ ^ 2 * hab⟩
    rcases hpZ.dvd_or_dvd hprod with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hv2 : (p : ℤ) ^ 2 ∣ (b * x₀ - a * y₀) ^ 2 := by
        refine ⟨(M : ℤ) - u ^ 2, ?_⟩
        have hbf : (a * x₀ + b * y₀) ^ 2 + (b * x₀ - a * y₀) ^ 2 =
            (a ^ 2 + b ^ 2) * (x₀ ^ 2 + y₀ ^ 2) := by ring
        rw [hab, hxy, hu] at hbf; linear_combination hbf
      have hdvd_v : (p : ℤ) ∣ (b * x₀ - a * y₀) := by
        rcases hv2 with ⟨k, hk⟩
        have hd1 : (p : ℤ) ∣ (b * x₀ - a * y₀) ^ 2 := ⟨(p : ℤ) * k, by linear_combination hk⟩
        exact hpZ.dvd_of_dvd_pow hd1
      rcases hdvd_v with ⟨v, hv⟩
      have huv : u ^ 2 + v ^ 2 = (M : ℤ) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
        have hbf : (a * x₀ + b * y₀) ^ 2 + (b * x₀ - a * y₀) ^ 2 =
            (a ^ 2 + b ^ 2) * (x₀ ^ 2 + y₀ ^ 2) := by ring
        rw [hu, hv, hab, hxy] at hbf; linear_combination hbf
      have ha : a = u * x₀ - v * y₀ := mul_left_cancel₀ hp0
        (by linear_combination -a * hxy + x₀ * hu - y₀ * hv)
      have hb : b = u * y₀ + v * x₀ := mul_left_cancel₀ hp0
        (by linear_combination -b * hxy + y₀ * hu + x₀ * hv)
      exact Finset.mem_image.mpr ⟨(0, (u, v)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_fullTwoSquareReps.mpr huv⟩,
        by simp [F, ha, hb]⟩
    · have hv2 : (p : ℤ) ^ 2 ∣ (b * x₀ + a * y₀) ^ 2 := by
        refine ⟨(M : ℤ) - u ^ 2, ?_⟩
        have hbf : (a * x₀ - b * y₀) ^ 2 + (b * x₀ + a * y₀) ^ 2 =
            (a ^ 2 + b ^ 2) * (x₀ ^ 2 + y₀ ^ 2) := by ring
        rw [hab, hxy, hu] at hbf; linear_combination hbf
      have hdvd_v : (p : ℤ) ∣ (b * x₀ + a * y₀) := by
        rcases hv2 with ⟨k, hk⟩
        have hd1 : (p : ℤ) ∣ (b * x₀ + a * y₀) ^ 2 := ⟨(p : ℤ) * k, by linear_combination hk⟩
        exact hpZ.dvd_of_dvd_pow hd1
      rcases hdvd_v with ⟨v, hv⟩
      have huv : u ^ 2 + v ^ 2 = (M : ℤ) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
        have hbf : (a * x₀ - b * y₀) ^ 2 + (b * x₀ + a * y₀) ^ 2 =
            (a ^ 2 + b ^ 2) * (x₀ ^ 2 + y₀ ^ 2) := by ring
        rw [hu, hv, hab, hxy] at hbf; linear_combination hbf
      have ha : a = u * x₀ + v * y₀ := mul_left_cancel₀ hp0
        (by linear_combination -a * hxy + x₀ * hu + y₀ * hv)
      have hb : b = v * x₀ - u * y₀ := mul_left_cancel₀ hp0
        (by linear_combination -b * hxy - y₀ * hu + x₀ * hv)
      exact Finset.mem_image.mpr ⟨(1, (u, v)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_fullTwoSquareReps.mpr huv⟩,
        by simp [F, ha, hb]⟩
  calc (fullTwoSquareReps (p * M)).card
      ≤ (((Finset.univ : Finset (Fin 2)) ×ˢ fullTwoSquareReps M).image F).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ fullTwoSquareReps M).card := Finset.card_image_le
    _ = 2 * (fullTwoSquareReps M).card := by simp [Finset.card_product]

private theorem sq_dvd_of_pow_four_dvd_sq {p z k : ℤ} (hp : Prime p)
    (hk : z ^ 2 = p ^ 4 * k) : p ^ 2 ∣ z := by
  have hd1 : p ∣ z ^ 2 := ⟨p ^ 3 * k, by linear_combination hk⟩
  rcases hp.dvd_of_dvd_pow hd1 with ⟨z1, rfl⟩
  have hk1 : z1 ^ 2 = p ^ 2 * k :=
    mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (by linear_combination hk)
  have hd2 : p ∣ z1 ^ 2 := ⟨p * k, by linear_combination hk1⟩
  rcases hp.dvd_of_dvd_pow hd2 with ⟨v, rfl⟩
  exact ⟨v, by ring⟩

theorem fullTwoSquareReps_card_split_sq_mul_le {p : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1) (M : ℕ) :
    (fullTwoSquareReps (p ^ 2 * M)).card ≤ 3 * (fullTwoSquareReps M).card := by
  obtain ⟨π, hπ, hre_pos, him_pos⟩ := exists_gaussian_split_prime hp hp1
  rcases gaussian_pow_parts_coprime hp hp1 hπ (m := 2) (by decide) with ⟨hndX, hndY⟩
  set X₀ : ℤ := (π ^ 2).re; set Y₀ : ℤ := (π ^ 2).im
  have hXY : X₀ ^ 2 + Y₀ ^ 2 = (p : ℤ) ^ 2 := gaussian_pow_re_sq_add_im_sq hπ 2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  have hp_nd2 : ¬ ((p : ℤ) ∣ 2) := by
    rintro ⟨k, hk⟩; have hp5 : (5 : ℤ) ≤ p := by have := hp.two_le; omega
    rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
  let F : Fin 3 × (ℤ × ℤ) → ℤ × ℤ := fun ⟨i, u, v⟩ =>
    if i = 0 then (u * X₀ - v * Y₀, u * Y₀ + v * X₀)
    else if i = 1 then (u * X₀ + v * Y₀, v * X₀ - u * Y₀)
    else ((p : ℤ) * u, (p : ℤ) * v)
  have hsub : fullTwoSquareReps (p ^ 2 * M) ⊆
      ((Finset.univ : Finset (Fin 3)) ×ˢ fullTwoSquareReps M).image F := by
    rintro ⟨a, b⟩ hab
    rw [mem_fullTwoSquareReps] at hab
    push_cast at hab
    set A := a * X₀ + b * Y₀; set B := a * X₀ - b * Y₀
    have hAB : (p : ℤ) ^ 2 ∣ A * B :=
      ⟨a ^ 2 - (M : ℤ) * Y₀ ^ 2, by
        dsimp [A, B]; linear_combination a ^ 2 * hXY - Y₀ ^ 2 * hab⟩
    by_cases hdA : (p : ℤ) ∣ A
    · by_cases hdB : (p : ℤ) ∣ B
      · have hd2Xa : (p : ℤ) ∣ 2 * X₀ * a := by
          have : 2 * X₀ * a = A + B := by dsimp [A, B]; ring
          rw [this]; exact dvd_add hdA hdB
        have hd2Yb : (p : ℤ) ∣ 2 * Y₀ * b := by
          have : 2 * Y₀ * b = A - B := by dsimp [A, B]; ring
          rw [this]; exact dvd_sub hdA hdB
        have hda : (p : ℤ) ∣ a :=
          (hpZ.dvd_or_dvd hd2Xa).resolve_left fun h2X =>
            (hpZ.dvd_or_dvd h2X).elim hp_nd2 hndX
        have hdb : (p : ℤ) ∣ b :=
          (hpZ.dvd_or_dvd hd2Yb).resolve_left fun h2Y =>
            (hpZ.dvd_or_dvd h2Y).elim hp_nd2 hndY
        rcases hda with ⟨u, rfl⟩; rcases hdb with ⟨v, rfl⟩
        have huv : u ^ 2 + v ^ 2 = (M : ℤ) :=
          mul_left_cancel₀ (pow_ne_zero 2 hp0) (by linear_combination hab)
        exact Finset.mem_image.mpr ⟨(2, (u, v)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_fullTwoSquareReps.mpr huv⟩,
          by simp [F]⟩
      · -- `p ∣ A` and `¬ p ∣ B`, while `p^2 ∣ A * B` ⇒ `p^2 ∣ A`
        rcases hdA with ⟨A', hA'⟩
        have hdAB' : (p : ℤ) ∣ A' * B := by
          rcases hAB with ⟨k, hk⟩
          refine ⟨k, mul_left_cancel₀ hp0 ?_⟩
          calc (p : ℤ) * (A' * B) = A * B := by rw [hA']; ring
            _ = (p : ℤ) ^ 2 * k := hk
            _ = (p : ℤ) * ((p : ℤ) * k) := by ring
        rcases (hpZ.dvd_or_dvd hdAB').resolve_right hdB with ⟨u, rfl⟩
        have hu : A = (p : ℤ) ^ 2 * u := by rw [hA']; ring
        have hv4 : (p : ℤ) ^ 4 ∣ (b * X₀ - a * Y₀) ^ 2 := by
          refine ⟨(M : ℤ) - u ^ 2, ?_⟩
          have hbf : A ^ 2 + (b * X₀ - a * Y₀) ^ 2 = (a ^ 2 + b ^ 2) * (X₀ ^ 2 + Y₀ ^ 2) := by
            dsimp [A]; ring
          rw [hu, hab, hXY] at hbf; linear_combination hbf
        rcases hv4 with ⟨k, hk⟩
        rcases sq_dvd_of_pow_four_dvd_sq hpZ hk with ⟨v, hv⟩
        have huv : u ^ 2 + v ^ 2 = (M : ℤ) := by
          apply mul_left_cancel₀ (pow_ne_zero 4 hp0)
          have hbf : A ^ 2 + (b * X₀ - a * Y₀) ^ 2 = (a ^ 2 + b ^ 2) * (X₀ ^ 2 + Y₀ ^ 2) := by
            dsimp [A]; ring
          rw [hu, hv, hab, hXY] at hbf; linear_combination hbf
        have ha : a = u * X₀ - v * Y₀ := mul_left_cancel₀ (pow_ne_zero 2 hp0)
          (by dsimp [A] at hu; linear_combination -a * hXY + X₀ * hu - Y₀ * hv)
        have hb : b = u * Y₀ + v * X₀ := mul_left_cancel₀ (pow_ne_zero 2 hp0)
          (by dsimp [A] at hu; linear_combination -b * hXY + Y₀ * hu + X₀ * hv)
        exact Finset.mem_image.mpr ⟨(0, (u, v)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_fullTwoSquareReps.mpr huv⟩,
          by simp [F, ha, hb]⟩
    · -- `¬ p ∣ A` and `p^2 ∣ A * B` ⇒ `p^2 ∣ B`
      have hdB1 : (p : ℤ) ∣ B := by
        rcases hAB with ⟨k, hk⟩
        exact (hpZ.dvd_or_dvd ⟨(p : ℤ) * k, by linear_combination hk⟩).resolve_left hdA
      rcases hdB1 with ⟨B', hB'⟩
      have hdAB' : (p : ℤ) ∣ A * B' := by
        rcases hAB with ⟨k, hk⟩
        refine ⟨k, mul_left_cancel₀ hp0 ?_⟩
        calc (p : ℤ) * (A * B') = A * B := by rw [hB']; ring
          _ = (p : ℤ) ^ 2 * k := hk
          _ = (p : ℤ) * ((p : ℤ) * k) := by ring
      rcases (hpZ.dvd_or_dvd hdAB').resolve_left hdA with ⟨u, rfl⟩
      have hu : B = (p : ℤ) ^ 2 * u := by rw [hB']; ring
      have hv4 : (p : ℤ) ^ 4 ∣ (b * X₀ + a * Y₀) ^ 2 := by
        refine ⟨(M : ℤ) - u ^ 2, ?_⟩
        have hbf : B ^ 2 + (b * X₀ + a * Y₀) ^ 2 = (a ^ 2 + b ^ 2) * (X₀ ^ 2 + Y₀ ^ 2) := by
          dsimp [B]; ring
        rw [hu, hab, hXY] at hbf; linear_combination hbf
      rcases hv4 with ⟨k, hk⟩
      rcases sq_dvd_of_pow_four_dvd_sq hpZ hk with ⟨v, hv⟩
      have huv : u ^ 2 + v ^ 2 = (M : ℤ) := by
        apply mul_left_cancel₀ (pow_ne_zero 4 hp0)
        have hbf : B ^ 2 + (b * X₀ + a * Y₀) ^ 2 = (a ^ 2 + b ^ 2) * (X₀ ^ 2 + Y₀ ^ 2) := by
          dsimp [B]; ring
        rw [hu, hv, hab, hXY] at hbf; linear_combination hbf
      have ha : a = u * X₀ + v * Y₀ := mul_left_cancel₀ (pow_ne_zero 2 hp0)
        (by dsimp [B] at hu; linear_combination -a * hXY + X₀ * hu + Y₀ * hv)
      have hb : b = v * X₀ - u * Y₀ := mul_left_cancel₀ (pow_ne_zero 2 hp0)
        (by dsimp [B] at hu; linear_combination -b * hXY - Y₀ * hu + X₀ * hv)
      exact Finset.mem_image.mpr ⟨(1, (u, v)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_fullTwoSquareReps.mpr huv⟩,
        by simp [F, ha, hb]⟩
  calc (fullTwoSquareReps (p ^ 2 * M)).card
      ≤ (((Finset.univ : Finset (Fin 3)) ×ˢ fullTwoSquareReps M).image F).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin 3)) ×ˢ fullTwoSquareReps M).card := Finset.card_image_le
    _ = 3 * (fullTwoSquareReps M).card := by simp [Finset.card_product]

/-- Universal bound `(fullTwoSquareReps p).card ≤ 8` and `(orderedTwoSquarePairs p).card ≤ 1`
for **every** prime `p`. -/
theorem twoSquare_card_prime_le {p : ℕ} (hp : Nat.Prime p) :
    (fullTwoSquareReps p).card ≤ 8 ∧ (orderedTwoSquarePairs p).card ≤ 1 := by
  have hfull : (fullTwoSquareReps p).card ≤ 8 := by
    rw [show p = p * 1 from (mul_one p).symm]
    rcases hp.eq_two_or_odd with rfl | hodd
    · rw [fullTwoSquareReps_card_two_mul, fullTwoSquareReps_card_one]; omega
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
      · have := fullTwoSquareReps_card_split_mul_le hp h1 1
        rw [fullTwoSquareReps_card_one] at this; omega
      · rw [fullTwoSquareReps_card_inert_not_dvd hp h3 hp.not_dvd_one]; omega
  have h8 := eight_mul_orderedTwoSquarePairs_le_fullTwoSquareReps p
  exact ⟨hfull, by omega⟩

/-- Universal bound `(fullTwoSquareReps (p * q)).card ≤ 16` and `(orderedTwoSquarePairs (p * q)).card ≤ 2`
for **all** primes `p, q` (equal or distinct). -/
theorem twoSquare_card_semiprime_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (fullTwoSquareReps (p * q)).card ≤ 16 ∧ (orderedTwoSquarePairs (p * q)).card ≤ 2 := by
  have hfull : (fullTwoSquareReps (p * q)).card ≤ 16 := by
    by_cases heq : p = q
    · subst heq; rw [show p * p = p ^ 2 * 1 by ring]
      rcases hp.eq_two_or_odd with rfl | hodd
      · rw [show (2 : ℕ) ^ 2 * 1 = 2 * (2 * 1) by ring, fullTwoSquareReps_card_two_mul,
          fullTwoSquareReps_card_two_mul, fullTwoSquareReps_card_one]; omega
      · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
        · have := fullTwoSquareReps_card_split_sq_mul_le hp h1 1
          rw [fullTwoSquareReps_card_one] at this; omega
        · rw [fullTwoSquareReps_card_inert_sq_mul hp h3 1, fullTwoSquareReps_card_one]; omega
    · have hq8 := (twoSquare_card_prime_le hq).1
      rcases hp.eq_two_or_odd with rfl | hodd
      · rw [fullTwoSquareReps_card_two_mul]; omega
      · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
        · have := fullTwoSquareReps_card_split_mul_le hp h1 q; omega
        · have hnd : ¬ p ∣ q := fun hd =>
            heq ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
          rw [fullTwoSquareReps_card_inert_not_dvd hp h3 hnd]; omega
  have h8 := eight_mul_orderedTwoSquarePairs_le_fullTwoSquareReps (p * q)
  exact ⟨hfull, by omega⟩

/-- Universal bound `(fullTwoSquareReps (p ^ 2 * q)).card ≤ 24` and
`(orderedTwoSquarePairs (p ^ 2 * q)).card ≤ 3` for **all** primes `p, q` (equal or distinct). -/
theorem twoSquare_card_p2q_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (fullTwoSquareReps (p ^ 2 * q)).card ≤ 24 ∧
    (orderedTwoSquarePairs (p ^ 2 * q)).card ≤ 3 := by
  have hq8 := (twoSquare_card_prime_le hq).1
  have hfull : (fullTwoSquareReps (p ^ 2 * q)).card ≤ 24 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · rw [show (2 : ℕ) ^ 2 * q = 2 * (2 * q) by ring, fullTwoSquareReps_card_two_mul,
        fullTwoSquareReps_card_two_mul]; omega
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
      · have := fullTwoSquareReps_card_split_sq_mul_le hp h1 q; omega
      · rw [fullTwoSquareReps_card_inert_sq_mul hp h3 q]; omega
  have h8 := eight_mul_orderedTwoSquarePairs_le_fullTwoSquareReps (p ^ 2 * q)
  exact ⟨hfull, by omega⟩

/-! ## 3. Unconditional Prime-Power Impossibility (`C = p ^ m`, All `m : ℕ`, Even or Odd) -/

private theorem gaussian_unit_coords' {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have hn1 : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  rw [GaussianInt.natAbs_norm_eq] at hn1
  have hcases : (u.re.natAbs = 1 ∧ u.im.natAbs = 0) ∨ (u.re.natAbs = 0 ∧ u.im.natAbs = 1) := by
    rcases hx : u.re.natAbs with _ | _ | x <;> rcases hy : u.im.natAbs with _ | _ | y
    · exfalso; rw [hx, hy] at hn1; omega
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; rw [hx, hy] at hn1; omega
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
  rcases hcases with ⟨hre, him⟩ | ⟨hre, him⟩ <;> omega

private theorem associated_pos_eq' {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨c, d⟩) : a = c ∧ b = d := by
  obtain ⟨u, hu⟩ := h
  have hre : (⟨a, b⟩ * (u : GaussianInt)).re = c := congrArg Zsqrtd.re hu
  have him : (⟨a, b⟩ * (u : GaussianInt)).im = d := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] at hre him
  rcases gaussian_unit_coords' u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ <;>
    rw [ux, uy] at hre him <;> omega

private theorem not_associated_swap' {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hc : 0 < c) (hd : 0 < d) (hcd : c < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨d, c⟩) : False := by
  obtain ⟨u, hu⟩ := h
  have hre : (⟨a, b⟩ * (u : GaussianInt)).re = d := congrArg Zsqrtd.re hu
  have him : (⟨a, b⟩ * (u : GaussianInt)).im = c := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] at hre him
  rcases gaussian_unit_coords' u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ <;>
    rw [ux, uy] at hre him <;> omega

private theorem associated_swap_star' (c d : ℤ) :
    Associated (⟨d, c⟩ : GaussianInt) (star (⟨c, d⟩ : GaussianInt)) := by
  refine ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> decide, by ext <;> decide⟩, ?_⟩
  change (⟨d, c⟩ : GaussianInt) * ⟨0, -1⟩ = star ⟨c, d⟩
  ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_mk] <;> ring

private theorem associated_star_symm' {z w : GaussianInt}
    (h : Associated z (star w)) : Associated (star z) w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨star (u : GaussianInt), star (↑u⁻¹ : GaussianInt),
    by rw [mul_comm, ← star_mul, Units.mul_inv, star_one],
    by rw [mul_comm, ← star_mul, Units.inv_mul, star_one]⟩, ?_⟩
  change star z * star (u : GaussianInt) = w
  have h1 := congrArg star hu; rw [star_mul, star_star, mul_comm] at h1; exact h1

private theorem cancel_prime_pow_gaussian {z a q : GaussianInt} (hq : Prime q)
    (hzq : ¬ q ∣ z) : ∀ (N : ℕ) (w : GaussianInt), z * w = a * q ^ N → ∃ w', z * w' = a
  | 0, w, h => ⟨w, by simpa using h⟩
  | N + 1, w, h => by
      rcases hq.dvd_or_dvd ⟨a * q ^ N, by rw [h, pow_succ', mul_left_comm]⟩ with hdz | ⟨w₁, rfl⟩
      · exact (hzq hdz).elim
      · refine cancel_prime_pow_gaussian hq hzq N w₁ (mul_right_cancel₀ hq.ne_zero ?_)
        calc (z * w₁) * q = z * (q * w₁) := by rw [mul_assoc, mul_comm w₁ q]
          _ = a * q ^ (N + 1) := h
          _ = (a * q ^ N) * q := by rw [pow_succ, mul_assoc]

/-- Uniqueness of primitive ordered two-square representations of `p ^ n` for **all** `n : ℕ`
(both even and odd exponents). -/
theorem primitive_two_square_prime_pow_unique {p n a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ n) (hpa₁ : ¬ p ∣ a₁)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (h₂ : a₂ ^ 2 + b₂ ^ 2 = p ^ n) (hpa₂ : ¬ p ∣ a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨π, hπ, _, _⟩ := exists_gaussian_split_prime hp hp1
  have hp_pi : Prime π := gaussian_prime_of_norm_prime hp hπ
  have hp_star : Prime (star π) := gaussian_prime_star_of_norm_prime hp hπ
  have hna : ¬ Associated (star π) π :=
    fun h => gaussian_split_prime_not_associated_star hp hp1 hπ h.symm
  have hndvd : ¬ (star π ∣ π) := by
    rintro ⟨c, hc⟩
    rcases hp_pi.irreducible.isUnit_or_isUnit hc with hu | ⟨u', rfl⟩
    · exact hp_star.not_unit hu
    · exact hna ⟨u', hc.symm⟩
  have assoc_of : ∀ (a b : ℕ), a ^ 2 + b ^ 2 = p ^ n → ¬ p ∣ a →
      Associated (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) (π ^ n) ∨
      Associated (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) (star (π ^ n)) := by
    intro a b hab hpa
    let z : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
    have hzp : ¬ ((p : GaussianInt) ∣ z) := by
      rw [show (p : GaussianInt) = ((p : ℤ) : GaussianInt) by simp, Zsqrtd.intCast_dvd]
      exact fun ⟨hda, _⟩ => hpa (Int.natCast_dvd_natCast.mp hda)
    have hnot_both : ¬ (π ∣ z) ∨ ¬ (star π ∣ z) := by
      by_contra hb'; push_neg at hb'
      rcases hb' with ⟨⟨z₁, hz₁⟩, hds⟩; rw [hz₁] at hds
      rcases hp_star.dvd_or_dvd hds with hsp | ⟨z₂, rfl⟩
      · exact hndvd hsp
      · exact hzp ⟨z₂, by rw [hz₁, ← mul_assoc, ← gaussian_natCast_eq_mul_star hπ]⟩
    have hznorm : z.norm = (p : ℤ) ^ n := by
      rw [← gaussian_norm_eq_sq_add_sq]
      change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) ^ n
      exact_mod_cast hab
    have hz0 : z.norm ≠ 0 := by rw [hznorm]; exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hprod : z * star z = π ^ n * (star π) ^ n := by
      rw [← mul_pow, ← gaussian_natCast_eq_mul_star hπ, ← Zsqrtd.norm_eq_mul_conj z, hznorm,
        Int.cast_pow, Int.cast_natCast]
    rcases hnot_both with hnpi | hnstar
    · right
      obtain ⟨w', hw'⟩ := cancel_prime_pow_gaussian hp_pi hnpi n (star z) (by rw [hprod, mul_comm])
      have hw1 : w'.norm = 1 := mul_left_cancel₀ hz0
        (by rw [← Zsqrtd.norm_mul, hw', gaussian_pow_norm, Zsqrtd.norm_conj, hπ, hznorm, mul_one])
      obtain ⟨u, rfl⟩ := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) w').mp hw1
      rw [star_pow]; exact ⟨u, hw'⟩
    · left
      obtain ⟨w', hw'⟩ := cancel_prime_pow_gaussian hp_star hnstar n (star z) hprod
      have hw1 : w'.norm = 1 := mul_left_cancel₀ hz0
        (by rw [← Zsqrtd.norm_mul, hw', gaussian_pow_norm, hπ, hznorm, mul_one])
      obtain ⟨u, rfl⟩ := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) w').mp hw1
      exact ⟨u, hw'⟩
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁; have hb₂ : 0 < b₂ := lt_trans ha₂ hab₂
  rcases assoc_of a₁ b₁ h₁ hpa₁ with r₁ | r₁ <;> rcases assoc_of a₂ b₂ h₂ hpa₂ with r₂ | r₂
  · have e := associated_pos_eq' (by omega) (by omega) (by omega) (by omega) (r₁.trans r₂.symm)
    exact ⟨Nat.cast_inj.mp e.1, Nat.cast_inj.mp e.2⟩
  · exfalso
    exact not_associated_swap' (a := a₁) (b := b₁) (c := a₂) (d := b₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (r₁.trans ((associated_swap_star' a₂ b₂).trans (associated_star_symm' r₂)).symm)
  · exfalso
    exact not_associated_swap' (a := a₂) (b := b₂) (c := a₁) (d := b₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (r₂.trans ((associated_swap_star' a₁ b₁).trans (associated_star_symm' r₁)).symm)
  · have e := associated_pos_eq' (by omega) (by omega) (by omega) (by omega) (r₁.trans r₂.symm)
    exact ⟨Nat.cast_inj.mp e.1, Nat.cast_inj.mp e.2⟩

/-- No primitive distinct 8-of-9 perimeter-square Lucas triple has center dividing `p ^ m`
for **any** prime `p` and **any** exponent `m : ℕ` (even or odd). -/
theorem no_primitive_8of9_dvd_prime_pow {C₀ u₀ v₀ : ℤ}
    (hprim : Int.gcd C₀ (Int.gcd u₀ v₀) = 1)
    (hdist : AllDistinct (lucasSquare C₀ u₀ v₀))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C₀ u₀ v₀))
    (p : ℕ) (hp : Nat.Prime p) (m : ℕ) : ¬ (C₀ ∣ (p : ℤ) ^ m) := by
  intro hdvd
  have hge := (unconditional_missing_center_8of9_ge_9793 (lucasSquare C₀ u₀ v₀) (3 * C₀)
    (lucasSquare_isMagicSum C₀ u₀ v₀) hdist hperim).1
  dsimp [lucasSquare] at hge
  have hC_nat_eq : (C₀.toNat : ℤ) = C₀ := Int.toNat_of_nonneg (by omega)
  have hdvdN : C₀.toNat ∣ p ^ m := by
    apply Int.natCast_dvd_natCast.mp
    rw [hC_nat_eq, Nat.cast_pow]; exact hdvd
  rcases (Nat.dvd_prime_pow hp).mp hdvdN with ⟨n, _, hn_eq⟩
  have hn1 : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    rw [this, pow_zero] at hn_eq; omega
  have hC₀_pow : C₀ = (p : ℤ) ^ n := by rw [← hC_nat_eq, hn_eq, Nat.cast_pow]
  have hpC₀ : (p : ℤ) ∣ C₀ := by rw [hC₀_pow]; exact dvd_pow_self _ (by omega)
  have hp1 : p % 4 = 1 := primitive_missing_center_primes_one_mod_four hprim hperim p hp hpC₀
  have hnot_uv : ¬ ((p : ℤ) ∣ u₀ ∧ (p : ℤ) ∣ v₀) := by
    rintro ⟨hu_d, hv_d⟩
    have hpg : p ∣ Int.gcd C₀ (Int.gcd u₀ v₀) := by
      unfold Int.gcd
      simpa [Int.natAbs_ofNat] using Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpC₀)
        (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hu_d) (Int.ofNat_dvd_left.mp hv_d))
    rw [hprim] at hpg; exact hp.not_dvd_one hpg
  rcases lucas_four_steps_distinct C₀ u₀ v₀ hdist with ⟨hnd, hu0, hv0, huv0, _⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨ne_uv, ne_u_uv, _⟩, ⟨ne_v_uv, _⟩, _⟩
  rcases (allPerimeterPositiveSquares_lucas_iff_four_center_two_squares C₀ u₀ v₀).mp hperim with
    ⟨p₁, q₁, p₂, q₂, p₃, q₃, _, _, r1, s1, r2, s2, r3, s3, _, _, hc1, hc2, hc3, _, hu, hv, hsum, _⟩
  have huv_eq : u₀ + v₀ = 2 * p₃ * q₃ := by linarith
  rcases ordered_pair_of_signed_rep (by omega) r1 s1 hc1 hu hu0 with ⟨m1, e1⟩
  rcases ordered_pair_of_signed_rep (by omega) r2 s2 hc2 hv hv0 with ⟨m2, e2⟩
  rcases ordered_pair_of_signed_rep (by omega) r3 s3 hc3 huv_eq huv0 with ⟨m3, e3⟩
  rw [hn_eq] at m1 m2 m3
  rcases mem_orderedTwoSquarePairs.mp m1 with ⟨ha1, hab1, hsq1⟩
  rcases mem_orderedTwoSquarePairs.mp m2 with ⟨ha2, hab2, hsq2⟩
  rcases mem_orderedTwoSquarePairs.mp m3 with ⟨ha3, hab3, hsq3⟩
  dsimp only at ha1 hab1 hsq1 ha2 hab2 hsq2 ha3 hab3 hsq3
  have step_cop : ∀ {d : ℤ} {a b : ℕ}, 2 * a * b = d.natAbs → ¬ (p : ℤ) ∣ d → ¬ p ∣ a := by
    intro d a b he hnd_d hpa
    have hpd_abs : p ∣ d.natAbs := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa 2) b
    have hZ : (p : ℤ) ∣ (d.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hpd_abs
    rcases Int.natAbs_eq d with hd_eq | hd_eq
    · exact hnd_d (hd_eq ▸ hZ)
    · exact hnd_d (hd_eq ▸ dvd_neg.mpr hZ)
  by_cases hpu : (p : ℤ) ∣ u₀
  · have hpv : ¬ (p : ℤ) ∣ v₀ := fun hpv => hnot_uv ⟨hpu, hpv⟩
    have hpuv : ¬ (p : ℤ) ∣ u₀ + v₀ := fun hpuv => hpv (by have := dvd_sub hpuv hpu; simpa using this)
    rcases primitive_two_square_prime_pow_unique hp hp1 ha2 hab2 hsq2 (step_cop e2 hpv)
      ha3 hab3 hsq3 (step_cop e3 hpuv) with ⟨ea, eb⟩
    exact ne_v_uv (by rw [← e2, ← e3, ea, eb])
  · by_cases hpv : (p : ℤ) ∣ v₀
    · have hpuv : ¬ (p : ℤ) ∣ u₀ + v₀ := fun hpuv => hpu (by have := dvd_sub hpuv hpv; simpa using this)
      rcases primitive_two_square_prime_pow_unique hp hp1 ha1 hab1 hsq1 (step_cop e1 hpu)
        ha3 hab3 hsq3 (step_cop e3 hpuv) with ⟨ea, eb⟩
      exact ne_u_uv (by rw [← e1, ← e3, ea, eb])
    · rcases primitive_two_square_prime_pow_unique hp hp1 ha1 hab1 hsq1 (step_cop e1 hpu)
        ha2 hab2 hsq2 (step_cop e2 hpv) with ⟨ea, eb⟩
      exact ne_uv (by rw [← e1, ← e2, ea, eb])

/-! ## 4. Inert-Cofactor & `k ^ 2`-Scaled Infinite-Family Impossibility Suite -/

/-- `m : ℕ` has no prime factors `≡ 1 (mod 4)` (`m` is positive and built from `2` and `3 mod 4` primes). -/
def IsInertCofactor (m : ℕ) : Prop :=
  0 < m ∧ ∀ r : ℕ, Nat.Prime r → r ∣ m → r = 2 ∨ r % 4 = 3

private theorem primitive_center_dvd_of_inert_mul {S : Square3x3}
    (hM : ∃ M : ℤ, IsMagicSum S M) (hdist : AllDistinct S)
    (hperim : AllPerimeterPositiveSquares S)
    {m N : ℕ} (hm : IsInertCofactor m) (hcen : S.a11 = (m : ℤ) * (N : ℤ)) :
    ∃ C₀ u₀ v₀ : ℤ,
      0 < C₀ ∧ Int.gcd C₀ (Int.gcd u₀ v₀) = 1 ∧
      AllDistinct (lucasSquare C₀ u₀ v₀) ∧
      AllPerimeterPositiveSquares (lucasSquare C₀ u₀ v₀) ∧
      C₀.toNat ∣ N := by
  rcases hM with ⟨M, hM⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  obtain ⟨k, C₀, u₀, v₀, hk, hprim₀, hC_scale, _, _, _, hperim₀, hdist_iff, _⟩ :=
    exists_primitive_lucas_scale_of_8of9 (hS ▸ hperim)
  have hdist₀ : AllDistinct (lucasSquare C₀ u₀ v₀) := hdist_iff.mp (hS ▸ hdist)
  have hC₀_pos : 0 < C₀ := center_pos_of_allPerimeterPositiveSquares_lucas hperim₀
  have hC₀_cast : (C₀.toNat : ℤ) = C₀ := Int.toNat_of_nonneg (le_of_lt hC₀_pos)
  have hcop : Nat.Coprime C₀.toNat m := Nat.coprime_of_dvd fun r hr hrC hrm => by
    have hr1 : r % 4 = 1 := primitive_missing_center_primes_one_mod_four hprim₀ hperim₀ r hr
      (by rw [← hC₀_cast]; exact Int.natCast_dvd_natCast.mpr hrC)
    rcases hm.2 r hr hrm with rfl | hr3 <;> omega
  have hdvd_mul : C₀.toNat ∣ m * N := by
    apply Int.natCast_dvd_natCast.mp
    rw [hC₀_cast, Nat.cast_mul, ← hcen, hC_scale]
    exact ⟨(k : ℤ) ^ 2, by ring⟩
  exact ⟨C₀, u₀, v₀, hC₀_pos, hprim₀, hdist₀, hperim₀, hcop.dvd_of_dvd_mul_left hdvd_mul⟩

private theorem card_fullTwoSquareReps_dvd_p2q_le {d p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : d ∣ p ^ 2 * q) :
    (fullTwoSquareReps d).card ≤ 24 := by
  by_cases hqd : q ∣ d
  · rcases hqd with ⟨e, rfl⟩
    have he : e ∣ p ^ 2 := Nat.dvd_of_mul_dvd_mul_left hq.pos (by rw [mul_comm (p ^ 2) q] at hd; exact hd)
    rcases (Nat.dvd_prime_pow hp).mp he with ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simpa using le_trans (twoSquare_card_prime_le hq).1 (by norm_num)
    · simpa [mul_comm] using le_trans (twoSquare_card_semiprime_le hp hq).1 (by norm_num)
    · simpa [mul_comm] using (twoSquare_card_p2q_le hp hq).1
  · have hcop : Nat.Coprime d q :=
      (hq.coprime_iff_not_dvd.mpr hqd).symm
    have hd_p2 : d ∣ p ^ 2 := hcop.dvd_of_dvd_mul_right hd
    rcases (Nat.dvd_prime_pow hp).mp hd_p2 with ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [pow_zero, fullTwoSquareReps_card_one]; norm_num
    · rw [pow_one]; exact le_trans (twoSquare_card_prime_le hp).1 (by norm_num)
    · rw [sq]; exact le_trans (twoSquare_card_semiprime_le hp hp).1 (by norm_num)

/-- **Master Inert-Cofactor Infinite-Family Impossibility Theorem**:
For any `3×3` magic square `S` with `AllDistinct S` and `AllPerimeterPositiveSquares S`, any
`m : ℕ` free of `1 mod 4` prime factors (`IsInertCofactor m`, including `m = 1` and `m = 2 ^ a`),
any primes `p, q`, and any exponent `e : ℕ`:
1. `S.a11 ≠ (m : ℤ) * (p : ℤ) ^ e` (prime-power & inert-scaled prime-power centers, even or odd `e`),
2. `S.a11 ≠ (m : ℤ) * ((p : ℤ) * (q : ℤ))` (semiprime & inert-scaled semiprime centers),
3. `S.a11 ≠ (m : ℤ) * ((p : ℤ) ^ 2 * (q : ℤ))` (`p²q` & inert-scaled `p²q` centers),
4. `S.a11 ≠ (m : ℤ) * (N : ℤ)` for every `N < 9793` (in particular `N ∈ {65, 145, 1105}`). -/
theorem no_8of9_inert_mul_infinite_families (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hdist : AllDistinct S)
    (hperim : AllPerimeterPositiveSquares S) :
    (∀ (m e : ℕ) (p : ℕ), IsInertCofactor m → Nat.Prime p →
      S.a11 ≠ (m : ℤ) * (p : ℤ) ^ e) ∧
    (∀ (m : ℕ) (p q : ℕ), IsInertCofactor m → Nat.Prime p → Nat.Prime q →
      S.a11 ≠ (m : ℤ) * ((p : ℤ) * (q : ℤ))) ∧
    (∀ (m : ℕ) (p q : ℕ), IsInertCofactor m → Nat.Prime p → Nat.Prime q →
      S.a11 ≠ (m : ℤ) * ((p : ℤ) ^ 2 * (q : ℤ))) ∧
    (∀ (m N : ℕ), IsInertCofactor m → N < 9793 →
      S.a11 ≠ (m : ℤ) * (N : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m e p hm hp hcen
    obtain ⟨C₀, u₀, v₀, hC₀_pos, hprim₀, hdist₀, hperim₀, hdvd⟩ :=
      primitive_center_dvd_of_inert_mul (N := p ^ e) hM hdist hperim hm (by push_cast; exact hcen)
    apply no_primitive_8of9_dvd_prime_pow hprim₀ hdist₀ hperim₀ p hp e
    have := Int.natCast_dvd_natCast.mpr hdvd
    rwa [Int.toNat_of_nonneg (le_of_lt hC₀_pos), Nat.cast_pow] at this
  · intro m p q hm hp hq hcen
    obtain ⟨C₀, u₀, v₀, _, _, hdist₀, hperim₀, hdvd⟩ :=
      primitive_center_dvd_of_inert_mul (N := p * q) hM hdist hperim hm (by push_cast; exact hcen)
    have h32 := (four_le_orderedTwoSquarePairs_card_of_8of9 (lucasSquare C₀ u₀ v₀)
      ⟨3 * C₀, lucasSquare_isMagicSum C₀ u₀ v₀⟩ hdist₀ hperim₀).2.2
    dsimp [lucasSquare] at h32
    have hdvd' : C₀.toNat ∣ p ^ 2 * q := hdvd.trans ⟨p, by ring⟩
    have h24 := card_fullTwoSquareReps_dvd_p2q_le hp hq hdvd'
    omega
  · intro m p q hm hp hq hcen
    obtain ⟨C₀, u₀, v₀, _, _, hdist₀, hperim₀, hdvd⟩ :=
      primitive_center_dvd_of_inert_mul (N := p ^ 2 * q) hM hdist hperim hm (by push_cast; exact hcen)
    have h32 := (four_le_orderedTwoSquarePairs_card_of_8of9 (lucasSquare C₀ u₀ v₀)
      ⟨3 * C₀, lucasSquare_isMagicSum C₀ u₀ v₀⟩ hdist₀ hperim₀).2.2
    dsimp [lucasSquare] at h32
    have h24 := card_fullTwoSquareReps_dvd_p2q_le hp hq hdvd
    omega
  · intro m N hm hN hcen
    obtain ⟨C₀, u₀, v₀, hC₀_pos, _, hdist₀, hperim₀, hdvd⟩ :=
      primitive_center_dvd_of_inert_mul hM hdist hperim hm hcen
    have h9793 := (unconditional_missing_center_8of9_ge_9793 (lucasSquare C₀ u₀ v₀) (3 * C₀)
      (lucasSquare_isMagicSum C₀ u₀ v₀) hdist₀ hperim₀).1
    dsimp [lucasSquare] at h9793
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · rw [Nat.cast_zero, mul_zero] at hcen
      have := (four_le_orderedTwoSquarePairs_card_of_8of9 S hM hdist hperim).1
      omega
    · have hle : C₀.toNat ≤ N := Nat.le_of_dvd hN_pos hdvd
      omega

/-- Direct unscaled corollaries on Orbit-(a) `IsEightOfNineMissingAt S (1, 1)`:
no missing-center 8-of-9 magic square has center `p`, `p * q`, `p ^ 2 * q`, `p ^ e` (`∀ e : ℕ`),
or `1105` (so `missingCenter1105` has no 8-of-9 upgrade). -/
theorem no_missing_center_orbit_a_prime_semiprime_p2q_primePow_1105
    (S : Square3x3) (hS : IsEightOfNineMissingAt S (1, 1)) :
    (∀ p : ℕ, Nat.Prime p → S.a11 ≠ (p : ℤ)) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → S.a11 ≠ (p : ℤ) * (q : ℤ)) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → S.a11 ≠ (p : ℤ) ^ 2 * (q : ℤ)) ∧
    (∀ p e : ℕ, Nat.Prime p → S.a11 ≠ (p : ℤ) ^ e) ∧
    S.a11 ≠ 1105 := by
  rcases (isEightOfNineMissingAt_center_iff S).mp hS with ⟨hM, hdist, hperim, _⟩
  have hm1 : IsInertCofactor 1 := ⟨by omega, fun r hr hd => absurd (Nat.le_of_dvd (by omega) hd) (by have := hr.two_le; omega)⟩
  rcases no_8of9_inert_mul_infinite_families S hM hdist hperim with ⟨hpow, hsemi, hp2q, hsmall⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simpa using hpow 1 1 p hm1 hp
  · intro p q hp hq; simpa using hsemi 1 p q hm1 hp hq
  · intro p q hp hq; simpa using hp2q 1 p q hm1 hp hq
  · intro p e hp; simpa using hpow 1 e p hm1 hp
  · simpa using hsmall 1 1105 hm1 (by norm_num)

/-- Entrywise `k ^ 2`-scaling preservation: if no distinct 8-of-9 perimeter-square magic square has
center `C`, then for **every** `k : ℤ`, `(lucasSquare C u v).scale (k ^ 2)` is never a distinct
8-of-9 perimeter-square magic square (including `C ∈ {p, p * q, p ^ 2 * q, p ^ e, 65, 145, 1105}`). -/
theorem no_k_sq_scaled_8of9_of_center_impossible {C : ℤ}
    (himp : ∀ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) → AllDistinct S →
      AllPerimeterPositiveSquares S → S.a11 ≠ C)
    (k : ℤ) (T : Square3x3) (hT : T.a11 = C) :
    ¬ ((∃ M : ℤ, IsMagicSum (T.scale (k ^ 2)) M) ∧
       AllDistinct (T.scale (k ^ 2)) ∧
       AllPerimeterPositiveSquares (T.scale (k ^ 2))) := by
  rintro ⟨⟨M, hM⟩, hdist, hperim⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hpos := hperim.1.1
    dsimp [Square3x3.scale] at hpos; omega
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  have hM_T : IsMagicSum T (3 * T.a11) := Square3x3.isMagicSum_of_scale hk2 T M hM
  have hdist_T : AllDistinct T := (allDistinct_scale_iff hk2 T).mp hdist
  have hdiv_sq : ∀ x : ℤ, IsPosSquare (k ^ 2 * x) → IsPosSquare x := by
    intro x ⟨hx_pos, r, hr⟩
    have hx0 : 0 < x := by
      have : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
      nlinarith
    have hdvd : k ∣ r := by
      -- Factor via rational or gcd: `(r.natAbs : ℤ)^2 = k.natAbs^2 * x` -> `k.natAbs ∣ r.natAbs`
      have hnat : k.natAbs ^ 2 ∣ r.natAbs ^ 2 := by
        refine ⟨x.toNat, ?_⟩
        have e : ((r.natAbs ^ 2 : ℕ) : ℤ) = ((k.natAbs ^ 2 * x.toNat : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq,
            Int.toNat_of_nonneg (le_of_lt hx0), ← hr]
        exact Nat.cast_inj.mp e
      exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff two_ne_zero).mp hnat)
    rcases hdvd with ⟨s, rfl⟩
    exact ⟨hx0, s, mul_left_cancel₀ hk2 (hr.trans (by ring))⟩
  rcases hperim with ⟨p00, p01, p02, p10, p12, p20, p21, p22⟩
  have hperim_T : AllPerimeterPositiveSquares T :=
    ⟨hdiv_sq _ p00, hdiv_sq _ p01, hdiv_sq _ p02, hdiv_sq _ p10,
     hdiv_sq _ p12, hdiv_sq _ p20, hdiv_sq _ p21, hdiv_sq _ p22⟩
  exact himp T ⟨3 * T.a11, hM_T⟩ hdist_T hperim_T hT

end MagicSquared.Geometry.MissingCenterGaussianObstructions

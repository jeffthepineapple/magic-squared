import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Modular.ExtendedMasterDivisor61
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Descent.AlgebraicEnvelopeLowerBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Pure-Kernel Bounded Impossibility (`c > 10,000`, `a₁₁ > 100,000,000`, `M > 300,000,000`)

Without invoking `native_decide` (`VERIFIED`, standard axioms `{propext, Classical.choice, Quot.sound}`
only), this module replaces **both** of the first two computational certificate shards
(`Shard01` `[1..5,000]` and `Shard02` `[5,001..10,000]`) with a 100% pure-kernel proof that every
`3×3` magic square of 9 distinct positive squares satisfies `10,024 < c` (`10,025 ≤ c`, hence
`10,000 < c`), `100,000,000 < S.a11` (`100,500,625 ≤ S.a11`), and `300,000,000 < M`
(`301,501,875 ≤ M`):

1. **Division-Free Pure-`ℕ` Brahmagupta–Fibonacci Exhaustion (`no_magic_of_bfNoMagicNat`)**:
   Peels each Gaussian split prime factor `p = a² + b²` twice to enumerate all normalized
   hypotenuse-`c` Pythagorean pairs in `O(3^{Ω(c)})` using only GMP-accelerated `ℕ` primitives
   (`+`, `-`, `*`, `Nat.ble`, `Nat.beq`, `Nat.blt`), avoiding division, modulo, and square roots.
2. **Extended Master Step-Product Envelope (`no_six_split_primes_center_gt_11898`)**:
   When none of `{5, 29, 37, 41, 53, 61}` divides `R.r11`, `ExtendedMasterDivisor61` upgrades the
   step-product divisor to `38,666,138,636,691,624,532,032,599,040,000 ∣ u * v * (u + v) * (u - v)`,
   forcing `11,898 < R.r11` via the octic sum-of-squares envelope `108 * D² < c¹⁶`.
3. **185-Candidate Certificate Table (`[1 .. 10,024]`)**:
   Combining `AlgebraicEnvelopeLowerBound` (`< 7,585` reduces to 6 survivors) with the 6 modular
   progressions on `[7,585 .. 10,024]` leaves exactly 185 candidate integers: 97 ruled out by an
   inert prime factor (`q % 4 = 3`), 55 by `SemiprimeCenterImpossibility`, and 33 by `bfNoMagicNat`.
-/

namespace MagicSquared.Certificates.PureBoundedImpossibility10000

open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Modular.ExtendedMasterDivisor61
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Descent.AlgebraicEnvelopeLowerBound

/-! ## Part 1: Division-Free Pure-`ℕ` Brahmagupta–Fibonacci Exhaustion Engine -/

def natAbsDiff (x y : ℕ) : ℕ :=
  if Nat.ble x y then y - x else x - y

theorem natAbsDiff_cast_eq (x y : ℕ) :
    ((natAbsDiff x y : ℕ) : ℤ) = |(x : ℤ) - (y : ℤ)| := by
  unfold natAbsDiff
  by_cases h : Nat.ble x y = true
  · rw [if_pos h]
    have hle : x ≤ y := Nat.ble_eq.mp h
    rw [Nat.cast_sub hle, abs_of_nonpos (by omega)]
    ring
  · rw [if_neg h]
    have hgt : y < x := by
      have hne : ¬ x ≤ y := fun hle => h (Nat.ble_eq.mpr hle)
      omega
    rw [Nat.cast_sub (le_of_lt hgt), abs_of_pos (by omega)]

def normPair (pq : ℕ × ℕ) : ℕ × ℕ :=
  if Nat.ble pq.1 pq.2 then pq else (pq.2, pq.1)

theorem normPair_swap (a b : ℕ) : normPair (b, a) = normPair (a, b) := by
  unfold normPair
  by_cases hab : Nat.ble a b = true
  · have hle : a ≤ b := Nat.ble_eq.mp hab
    by_cases hba : Nat.ble b a = true
    · have hge : b ≤ a := Nat.ble_eq.mp hba
      have heq : a = b := le_antisymm hle hge
      subst heq; rfl
    · simp [hab, hba]
  · have hgt : b < a := by
      have hne : ¬ a ≤ b := fun hle => hab (Nat.ble_eq.mpr hle)
      omega
    have hba : Nat.ble b a = true := Nat.ble_eq.mpr (le_of_lt hgt)
    simp [hab, hba]

theorem normPair_of_le {a b : ℕ} (h : a ≤ b) : normPair (a, b) = (a, b) := by
  unfold normPair
  rw [if_pos (Nat.ble_eq.mpr h)]

def insertUniqueNat (x : ℕ) (l : List ℕ) : List ℕ :=
  if l.any (Nat.beq x) then l else x :: l

theorem mem_insertUniqueNat {x y : ℕ} {l : List ℕ} :
    y ∈ insertUniqueNat x l ↔ y = x ∨ y ∈ l := by
  unfold insertUniqueNat
  by_cases h : l.any (Nat.beq x) = true
  · rw [if_pos h]
    obtain ⟨z, hz, hxz⟩ := List.any_eq_true.mp h
    have heq : x = z := Nat.beq_eq.mp hxz
    subst heq
    exact ⟨fun hy => Or.inr hy, fun h2 => h2.elim (fun hy => hy ▸ hz) id⟩
  · rw [if_neg h, List.mem_cons]

def dedupPairs : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | pq :: rest =>
    let np := normPair pq
    let tail := dedupPairs rest
    if tail.any (fun rs => Nat.beq rs.1 np.1 && Nat.beq rs.2 np.2) then tail
    else np :: tail

theorem mem_dedupPairs_of_mem {pq : ℕ × ℕ} :
    ∀ {l : List (ℕ × ℕ)}, pq ∈ l → normPair pq ∈ dedupPairs l
  | [], h => nomatch h
  | hd :: rest, h => by
    simp only [List.mem_cons] at h
    unfold dedupPairs
    dsimp only
    rcases h with rfl | hrest
    · by_cases hany : (dedupPairs rest).any
          (fun rs => Nat.beq rs.1 (normPair pq).1 && Nat.beq rs.2 (normPair pq).2) = true
      · rw [if_pos hany]
        obtain ⟨rs, hrs, heq⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, Nat.beq_eq] at heq
        have hrs_eq : rs = normPair pq := Prod.ext heq.1 heq.2
        rwa [← hrs_eq]
      · rw [if_neg hany]
        exact List.mem_cons_self _ _
    · have ih := mem_dedupPairs_of_mem hrest
      by_cases hany : (dedupPairs rest).any
          (fun rs => Nat.beq rs.1 (normPair hd).1 && Nat.beq rs.2 (normPair hd).2) = true
      · rw [if_pos hany]; exact ih
      · rw [if_neg hany]; exact List.mem_cons_of_mem _ ih

def expandSplitFactorNat (ab : ℕ × ℕ) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let a := ab.1
  let b := ab.2
  let p := a * a + b * b
  let u := natAbsDiff (b * b) (a * a)
  let v := 2 * a * b
  dedupPairs (pairs.flatMap fun xy =>
    let x := xy.1
    let y := xy.2
    [(p * x, p * y),
     (natAbsDiff (x * u) (y * v), x * v + y * u),
     (x * u + y * v, natAbsDiff (y * u) (x * v))])

private theorem peel_prime_once {p a b U V N : ℤ}
    (hp : Prime p) (hab : a ^ 2 + b ^ 2 = p)
    (hUV : U ^ 2 + V ^ 2 = p * N)
    (hdvd : p ∣ (U * a + V * b) * (U * a - V * b)) :
    ∃ C D : ℤ, C ^ 2 + D ^ 2 = N ∧
      ((U = C * a - D * b ∧ V = C * b + D * a) ∨
       (U = C * a + D * b ∧ V = D * a - C * b)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  rcases hp.dvd_or_dvd hdvd with ⟨C, hC⟩ | ⟨C, hC⟩
  · have hbf : (U * a + V * b) ^ 2 + (V * a - U * b) ^ 2 = p ^ 2 * N := by
      calc (U * a + V * b) ^ 2 + (V * a - U * b) ^ 2
        _ = (a ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2) := by ring
        _ = p * (p * N) := by rw [hab, hUV]
        _ = p ^ 2 * N := by ring
    have hd2 : p ∣ (V * a - U * b) ^ 2 := ⟨p * N - p * C ^ 2, by
      calc (V * a - U * b) ^ 2
        _ = (U * a + V * b) ^ 2 + (V * a - U * b) ^ 2 - (U * a + V * b) ^ 2 := by ring
        _ = p ^ 2 * N - (p * C) ^ 2 := by rw [hbf, hC]
        _ = p * (p * N - p * C ^ 2) := by ring⟩
    obtain ⟨D, hD⟩ := hp.dvd_of_dvd_pow hd2
    refine ⟨C, D, ?_, Or.inl ⟨?_, ?_⟩⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      calc p ^ 2 * (C ^ 2 + D ^ 2) = (p * C) ^ 2 + (p * D) ^ 2 := by ring
        _ = (U * a + V * b) ^ 2 + (V * a - U * b) ^ 2 := by rw [← hC, ← hD]
        _ = p ^ 2 * N := hbf
    · apply mul_left_cancel₀ hp0
      calc p * U = U * (a ^ 2 + b ^ 2) := by rw [hab, mul_comm]
        _ = (U * a + V * b) * a - (V * a - U * b) * b := by ring
        _ = (p * C) * a - (p * D) * b := by rw [hC, hD]
        _ = p * (C * a - D * b) := by ring
    · apply mul_left_cancel₀ hp0
      calc p * V = V * (a ^ 2 + b ^ 2) := by rw [hab, mul_comm]
        _ = (U * a + V * b) * b + (V * a - U * b) * a := by ring
        _ = (p * C) * b + (p * D) * a := by rw [hC, hD]
        _ = p * (C * b + D * a) := by ring
  · have hbf : (U * a - V * b) ^ 2 + (V * a + U * b) ^ 2 = p ^ 2 * N := by
      calc (U * a - V * b) ^ 2 + (V * a + U * b) ^ 2
        _ = (a ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2) := by ring
        _ = p * (p * N) := by rw [hab, hUV]
        _ = p ^ 2 * N := by ring
    have hd2 : p ∣ (V * a + U * b) ^ 2 := ⟨p * N - p * C ^ 2, by
      calc (V * a + U * b) ^ 2
        _ = (U * a - V * b) ^ 2 + (V * a + U * b) ^ 2 - (U * a - V * b) ^ 2 := by ring
        _ = p ^ 2 * N - (p * C) ^ 2 := by rw [hbf, hC]
        _ = p * (p * N - p * C ^ 2) := by ring⟩
    obtain ⟨D, hD⟩ := hp.dvd_of_dvd_pow hd2
    refine ⟨C, D, ?_, Or.inr ⟨?_, ?_⟩⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      calc p ^ 2 * (C ^ 2 + D ^ 2) = (p * C) ^ 2 + (p * D) ^ 2 := by ring
        _ = (U * a - V * b) ^ 2 + (V * a + U * b) ^ 2 := by rw [← hC, ← hD]
        _ = p ^ 2 * N := hbf
    · apply mul_left_cancel₀ hp0
      calc p * U = U * (a ^ 2 + b ^ 2) := by rw [hab, mul_comm]
        _ = (U * a - V * b) * a + (V * a + U * b) * b := by ring
        _ = (p * C) * a + (p * D) * b := by rw [hC, hD]
        _ = p * (C * a + D * b) := by ring
    · apply mul_left_cancel₀ hp0
      calc p * V = V * (a ^ 2 + b ^ 2) := by rw [hab, mul_comm]
        _ = (V * a + U * b) * a - (U * a - V * b) * b := by ring
        _ = (p * D) * a - (p * C) * b := by rw [hC, hD]
        _ = p * (D * a - C * b) := by ring

private theorem sign_combo_normPair {A B x y u v : ℕ} {X Y : ℤ}
    (hx : X = (x : ℤ) ∨ X = -(x : ℤ))
    (hy : Y = (y : ℤ) ∨ Y = -(y : ℤ))
    (hA : |(A : ℤ)| = |X * (u : ℤ) + Y * (v : ℤ)|)
    (hB : |(B : ℤ)| = |Y * (u : ℤ) - X * (v : ℤ)|) :
    normPair (A, B) = normPair (natAbsDiff (x * u) (y * v), x * v + y * u) ∨
    normPair (A, B) = normPair (x * u + y * v, natAbsDiff (y * u) (x * v)) := by
  have hcast_eq : ∀ {M N : ℕ}, |(M : ℤ)| = (N : ℤ) → M = N := fun {M N} h => by
    rw [abs_of_nonneg (Nat.cast_nonneg M)] at h; exact_mod_cast h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · right
    have eA : A = x * u + y * v := hcast_eq <| by
      rw [hA, show (x : ℤ) * u + (y : ℤ) * v = ((x * u + y * v : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have eB : B = natAbsDiff (y * u) (x * v) := hcast_eq <| by
      rw [hB, natAbsDiff_cast_eq]; push_cast; rfl
    rw [eA, eB]
  · left
    have eA : A = natAbsDiff (x * u) (y * v) := hcast_eq <| by
      rw [hA, natAbsDiff_cast_eq]; push_cast; congr 1; ring
    have eB : B = x * v + y * u := hcast_eq <| by
      rw [hB, show -(y : ℤ) * u - (x : ℤ) * v = -(((x * v + y * u : ℕ) : ℤ)) by push_cast; ring,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [eA, eB]
  · left
    have eA : A = natAbsDiff (x * u) (y * v) := hcast_eq <| by
      rw [hA, natAbsDiff_cast_eq, ← abs_neg]; push_cast; congr 1; ring
    have eB : B = x * v + y * u := hcast_eq <| by
      rw [hB, show (y : ℤ) * u - -(x : ℤ) * v = ((x * v + y * u : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Nat.cast_nonneg _)]
    rw [eA, eB]
  · right
    have eA : A = x * u + y * v := hcast_eq <| by
      rw [hA, show -(x : ℤ) * u + -(y : ℤ) * v = -(((x * u + y * v : ℕ) : ℤ)) by push_cast; ring,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have eB : B = natAbsDiff (y * u) (x * v) := hcast_eq <| by
      rw [hB, natAbsDiff_cast_eq, ← abs_neg]; push_cast; congr 1; ring
    rw [eA, eB]

private theorem peel_prime_twice {p a b m A B : ℕ}
    (hp : Nat.Prime p) (hab : a * a + b * b = p) (hle : a ≤ b)
    (hAB : A ^ 2 + B ^ 2 = (p * m) ^ 2) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = m ^ 2 ∧
      let u := natAbsDiff (b * b) (a * a)
      let v := 2 * a * b
      (normPair (A, B) = normPair (p * x, p * y) ∨
       normPair (A, B) = normPair (natAbsDiff (x * u) (y * v), x * v + y * u) ∨
       normPair (A, B) = normPair (x * u + y * v, natAbsDiff (y * u) (x * v))) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hab; push_cast at this; linarith
  have hABZ : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = (p : ℤ) * ((p : ℤ) * (m : ℤ) ^ 2) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hAB; push_cast at this; linarith
  have hdvd1 : (p : ℤ) ∣ ((A : ℤ) * a + (B : ℤ) * b) * ((A : ℤ) * a - (B : ℤ) * b) :=
    ⟨(A : ℤ) ^ 2 - (p : ℤ) * (m : ℤ) ^ 2 * (b : ℤ) ^ 2, by
      calc ((A : ℤ) * a + (B : ℤ) * b) * ((A : ℤ) * a - (B : ℤ) * b)
        _ = (A : ℤ) ^ 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2) * (b : ℤ) ^ 2 := by ring
        _ = (p : ℤ) * ((A : ℤ) ^ 2 - (p : ℤ) * (m : ℤ) ^ 2 * (b : ℤ) ^ 2) := by rw [habZ, hABZ]; ring⟩
  obtain ⟨C₁, D₁, hCD₁, hrec₁⟩ := peel_prime_once hpZ habZ hABZ hdvd1
  have hdvd2 : (p : ℤ) ∣ (C₁ * a + D₁ * b) * (C₁ * a - D₁ * b) :=
    ⟨C₁ ^ 2 - (m : ℤ) ^ 2 * (b : ℤ) ^ 2, by
      calc (C₁ * a + D₁ * b) * (C₁ * a - D₁ * b)
        _ = C₁ ^ 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) - (C₁ ^ 2 + D₁ ^ 2) * (b : ℤ) ^ 2 := by ring
        _ = (p : ℤ) * (C₁ ^ 2 - (m : ℤ) ^ 2 * (b : ℤ) ^ 2) := by rw [habZ, hCD₁]; ring⟩
  obtain ⟨X, Y, hXY, hrec₂⟩ := peel_prime_once hpZ habZ hCD₁ hdvd2
  refine ⟨X.natAbs, Y.natAbs, ?_, ?_⟩
  · have hnat : ((X.natAbs ^ 2 + Y.natAbs ^ 2 : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [_root_.sq_abs, _root_.sq_abs, hXY]
    exact_mod_cast hnat
  · dsimp only
    set x := X.natAbs
    set y := Y.natAbs
    set u := natAbsDiff (b * b) (a * a)
    set v := 2 * a * b
    have huZ : (u : ℤ) = (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
      have hbb : ((a * a : ℕ) : ℤ) ≤ ((b * b : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul hle hle
      have hcast := natAbsDiff_cast_eq (b * b) (a * a)
      rw [abs_of_nonneg (by linarith)] at hcast
      push_cast at hcast; linarith
    have hvZ : (v : ℤ) = 2 * (a : ℤ) * (b : ℤ) := by dsimp [v]; push_cast; ring
    have hscale : (A : ℤ) = (p : ℤ) * X ∧ (B : ℤ) = (p : ℤ) * Y →
        normPair (A, B) = normPair (p * x, p * y) := by
      rintro ⟨hA, hB⟩
      have eA : A = p * x := by
        have h1 : |(A : ℤ)| = ((p * x : ℕ) : ℤ) := by
          rw [hA, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), Int.abs_eq_natAbs, Nat.cast_mul]
        rw [abs_of_nonneg (Nat.cast_nonneg A)] at h1; exact_mod_cast h1
      have eB : B = p * y := by
        have h1 : |(B : ℤ)| = ((p * y : ℕ) : ℤ) := by
          rw [hB, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), Int.abs_eq_natAbs, Nat.cast_mul]
        rw [abs_of_nonneg (Nat.cast_nonneg B)] at h1; exact_mod_cast h1
      rw [eA, eB]
    rcases hrec₁ with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩ <;> rcases hrec₂ with ⟨hC2, hD2⟩ | ⟨hC2, hD2⟩
    · right
      refine sign_combo_normPair (Int.natAbs_eq X) (Int.natAbs_eq Y) ?_ ?_
      · rw [hA1, hC2, hD2, show (X * a - Y * b) * a - (X * b + Y * a) * b = -(X * u + Y * v) by
          rw [huZ, hvZ]; ring, abs_neg]
      · rw [hB1, hC2, hD2, show (X * a - Y * b) * b + (X * b + Y * a) * a = -(Y * u - X * v) by
          rw [huZ, hvZ]; ring, abs_neg]
    · left; exact hscale ⟨by rw [hA1, hC2, hD2, ← habZ]; ring, by rw [hB1, hC2, hD2, ← habZ]; ring⟩
    · left; exact hscale ⟨by rw [hA1, hC2, hD2, ← habZ]; ring, by rw [hB1, hC2, hD2, ← habZ]; ring⟩
    · right
      have hnegY : -Y = (y : ℤ) ∨ -Y = -(y : ℤ) :=
        (Int.natAbs_eq Y).elim (fun h => Or.inr (by rw [h])) (fun h => Or.inl (by rw [h, neg_neg]))
      refine sign_combo_normPair (u := u) (v := v) (Int.natAbs_eq X) hnegY ?_ ?_
      · rw [hA1, hC2, hD2, show (X * a + Y * b) * a + (Y * a - X * b) * b = -(X * u + (-Y) * v) by
          rw [huZ, hvZ]; ring, abs_neg]
      · rw [hB1, hC2, hD2, show (Y * a - X * b) * a - (X * a + Y * b) * b = (-Y) * u - X * v by
          rw [huZ, hvZ]; ring]

def splitFactorsProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | ab :: rest => (ab.1 * ab.1 + ab.2 * ab.2) * splitFactorsProd rest

private theorem expand_swap_equiv {p u v x y : ℕ} :
    (let p1 := (p * y, p * x)
     let p2 := (natAbsDiff (y * u) (x * v), y * v + x * u)
     let p3 := (y * u + x * v, natAbsDiff (x * u) (y * v))
     normPair p1 = normPair (p * x, p * y) ∧
     normPair p2 = normPair (x * u + y * v, natAbsDiff (y * u) (x * v)) ∧
     normPair p3 = normPair (natAbsDiff (x * u) (y * v), x * v + y * u)) := by
  refine ⟨normPair_swap _ _, ?_, ?_⟩
  · rw [show y * v + x * u = x * u + y * v by ring]; exact normPair_swap _ _
  · rw [show y * u + x * v = x * v + y * u by ring]; exact normPair_swap _ _

theorem mem_foldr_expandSplitFactorNat :
    ∀ (factors : List (ℕ × ℕ)),
      (∀ ab ∈ factors, ab.1 ≤ ab.2 ∧ Nat.Prime (ab.1 * ab.1 + ab.2 * ab.2)) →
      ∀ {A B : ℕ}, A ^ 2 + B ^ 2 = (splitFactorsProd factors) ^ 2 →
      normPair (A, B) ∈ factors.foldr expandSplitFactorNat [(0, 1)]
  | [], _, A, B, hAB => by
    simp only [splitFactorsProd, one_pow, List.foldr_nil, List.mem_singleton] at hAB ⊢
    rcases eq_or_ne A 0 with rfl | hA0
    · have hB1 : B = 1 := by
        rcases eq_or_ne B 0 with rfl | _
        · norm_num at hAB
        · rcases eq_or_ne B 1 with rfl | _
          · rfl
          · have : 2 ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      subst hB1; exact normPair_of_le (by omega)
    · have hA1 : A = 1 := by
        rcases eq_or_ne A 1 with rfl | _
        · rfl
        · have : 2 ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      subst hA1
      have hB0 : B = 0 := by
        rcases eq_or_ne B 0 with rfl | _
        · rfl
        · have : 1 ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      subst hB0; rw [normPair_swap, normPair_of_le (by omega)]
  | ab :: rest, hfac, A, B, hAB => by
    obtain ⟨hle, hp⟩ := hfac ab (List.mem_cons_self _ _)
    have hrest : ∀ x ∈ rest, x.1 ≤ x.2 ∧ Nat.Prime (x.1 * x.1 + x.2 * x.2) :=
      fun x hx => hfac x (List.mem_cons_of_mem _ hx)
    simp only [splitFactorsProd] at hAB
    obtain ⟨x, y, hxy, hcases⟩ := peel_prime_twice hp rfl hle hAB
    have ih := mem_foldr_expandSplitFactorNat rest hrest hxy
    simp only [List.foldr_cons, expandSplitFactorNat]
    set p := ab.1 * ab.1 + ab.2 * ab.2
    set u := natAbsDiff (ab.2 * ab.2) (ab.1 * ab.1)
    set v := 2 * ab.1 * ab.2
    set sub := rest.foldr expandSplitFactorNat [(0, 1)]
    have hxy_sub : (x, y) ∈ sub ∨ (y, x) ∈ sub := by
      unfold normPair at ih; split_ifs at ih <;> [exact Or.inl ih; exact Or.inr ih]
    rcases hxy_sub with hmem | hmem
    · rcases hcases with h1 | h2 | h3
      · rw [h1]; apply mem_dedupPairs_of_mem; rw [List.mem_flatMap]; exact ⟨(x, y), hmem, by simp⟩
      · rw [h2]; apply mem_dedupPairs_of_mem; rw [List.mem_flatMap]; exact ⟨(x, y), hmem, by simp⟩
      · rw [h3]; apply mem_dedupPairs_of_mem; rw [List.mem_flatMap]; exact ⟨(x, y), hmem, by simp⟩
    · obtain ⟨sw1, sw2, sw3⟩ := expand_swap_equiv (p := p) (u := u) (v := v) (x := x) (y := y)
      rcases hcases with h1 | h2 | h3
      · rw [h1, ← sw1]; apply mem_dedupPairs_of_mem; rw [List.mem_flatMap]; exact ⟨(y, x), hmem, by simp⟩
      · rw [h2, ← sw3]; apply mem_dedupPairs_of_mem; rw [List.mem_flatMap]; exact ⟨(y, x), hmem, by simp⟩
      · rw [h3, ← sw2]; apply mem_dedupPairs_of_mem; rw [List.mem_flatMap]; exact ⟨(y, x), hmem, by simp⟩

def bfAreasNat (factors : List (ℕ × ℕ)) : List ℕ :=
  let rawPairs := factors.foldr expandSplitFactorNat [(0, 1)]
  rawPairs.foldr (fun pq acc =>
    if Nat.beq pq.1 0 || Nat.beq pq.2 0 || Nat.beq pq.1 pq.2 then acc
    else insertUniqueNat (pq.1 * pq.2) acc) []

theorem mem_bfAreasNat_of_pythagorean {factors : List (ℕ × ℕ)}
    (hfac : ∀ ab ∈ factors, ab.1 ≤ ab.2 ∧ Nat.Prime (ab.1 * ab.1 + ab.2 * ab.2))
    {A B : ℕ} (hA : 0 < A) (hAB : A < B) (hsq : A ^ 2 + B ^ 2 = (splitFactorsProd factors) ^ 2) :
    A * B ∈ bfAreasNat factors := by
  have hmem := mem_foldr_expandSplitFactorNat factors hfac hsq
  rw [normPair_of_le (le_of_lt hAB)] at hmem
  unfold bfAreasNat
  generalize factors.foldr expandSplitFactorNat [(0, 1)] = l at hmem
  induction l with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hB : 0 < B := lt_trans hA hAB
      have hcond : (Nat.beq A 0 || Nat.beq B 0 || Nat.beq A B) = false := by
        have e1 : Nat.beq A 0 = false := by
          cases h : Nat.beq A 0; rfl; exact absurd (Nat.beq_eq.mp h) (by omega)
        have e2 : Nat.beq B 0 = false := by
          cases h : Nat.beq B 0; rfl; exact absurd (Nat.beq_eq.mp h) (by omega)
        have e3 : Nat.beq A B = false := by
          cases h : Nat.beq A B; rfl; exact absurd (Nat.beq_eq.mp h) (by omega)
        rw [e1, e2, e3]; rfl
      rw [hcond]; dsimp only [ite_false]
      exact mem_insertUniqueNat.mpr (Or.inl rfl)
    · specialize ih htl
      split_ifs
      · exact ih
      · exact mem_insertUniqueNat.mpr (Or.inr ih)

def bfNoMagicNat (factors : List (ℕ × ℕ)) : Bool :=
  let areas := bfAreasNat factors
  !(areas.any fun a1 =>
      areas.any fun a2 =>
        Nat.blt a2 a1 && areas.any (Nat.beq (a1 + a2)) && areas.any (Nat.beq (a1 - a2)))

theorem no_magic_of_bfNoMagicNat {factors : List (ℕ × ℕ)} {c : ℕ}
    (hc_eq : splitFactorsProd factors = c)
    (hfac : ∀ ab ∈ factors, ab.1 ≤ ab.2 ∧ Nat.Prime (ab.1 * ab.1 + ab.2 * ab.2))
    (hcert : bfNoMagicNat factors = true) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  have hc_pos : 0 < c := by
    by_contra h0; have hc0 : c = 0 := by omega
    subst hc0; have := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1; omega
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
    _, ⟨m12, _, _, _, _, _⟩, hsum, hdiff⟩ :=
      four_pythagorean_triangles_of_magic S hS c hc_pos hcen
  rw [← hc_eq] at h1c h2c h3c h4c
  have ha1 := mem_bfAreasNat_of_pythagorean hfac h1p h1q h1c
  have ha2 := mem_bfAreasNat_of_pythagorean hfac h2p h2q h2c
  have ha3 := mem_bfAreasNat_of_pythagorean hfac h3p h3q h3c
  have ha4 := mem_bfAreasNat_of_pythagorean hfac h4p h4q h4c
  have d12 : p₁ * q₁ ≠ p₂ * q₂ := fun h => m12 (by rw [Nat.mul_assoc, h, ← Nat.mul_assoc])
  unfold bfNoMagicNat at hcert
  rw [Bool.not_eq_true'] at hcert
  have htrue : (bfAreasNat factors).any (fun a1 =>
      (bfAreasNat factors).any fun a2 =>
        Nat.blt a2 a1 && (bfAreasNat factors).any (Nat.beq (a1 + a2)) &&
          (bfAreasNat factors).any (Nat.beq (a1 - a2))) = true := by
    rw [List.any_eq_true]
    rcases lt_or_gt_of_ne d12 with hlt | hgt
    · refine ⟨p₂ * q₂, ha2, List.any_eq_true.mpr ⟨p₁ * q₁, ha1, ?_⟩⟩
      have h4eq : p₄ * q₄ = p₂ * q₂ - p₁ * q₁ := by
        rcases hdiff with h | h
        · have := Nat.mul_pos h4p (lt_trans h4p h4q); omega
        · exact h
      have hsum' : p₂ * q₂ + p₁ * q₁ = p₃ * q₃ := by omega
      simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, Nat.beq_eq]
      exact ⟨⟨hlt, ⟨p₃ * q₃, ha3, hsum'⟩⟩, ⟨p₄ * q₄, ha4, h4eq.symm⟩⟩
    · refine ⟨p₁ * q₁, ha1, List.any_eq_true.mpr ⟨p₂ * q₂, ha2, ?_⟩⟩
      have h4eq : p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
        rcases hdiff with h | h
        · exact h
        · have := Nat.mul_pos h4p (lt_trans h4p h4q); omega
      simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, Nat.beq_eq]
      exact ⟨⟨hgt, ⟨p₃ * q₃, ha3, hsum.symm⟩⟩, ⟨p₄ * q₄, ha4, h4eq.symm⟩⟩
  rw [htrue] at hcert
  cases hcert

/-! ## Part 2: Extended Six-Split-Prime Algebraic Lower Bound (`11,898 < R.r11`) -/

private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩
  rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * (k * b) + y * k * (m * a) := by rw [← hb, ← ha]; ring
    _ = m * k * (x * b + y * a) := by ring

private theorem cancel_prime_r2 {p m r n : ℕ} (hp : Nat.Prime p) (hnr : ¬ p ∣ r)
    (hd : p * m ∣ (r * r) * n) : ∃ k, n = p * k ∧ m ∣ (r * r) * k := by
  have hp_dvd : p ∣ (r * r) * n := dvd_trans ⟨m, by ring⟩ hd
  have hp_n : p ∣ n := (hp.dvd_mul.mp hp_dvd).resolve_left
    (fun hrr => hnr ((hp.dvd_mul.mp hrr).elim id id))
  obtain ⟨k, rfl⟩ := hp_n
  obtain ⟨t, ht⟩ := hd
  refine ⟨k, rfl, t, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith [ht])

/-- When none of `{5, 29, 37, 41, 53, 61}` divides `R.r11`, the full `3.8666 × 10³¹` extended
master divisor divides `u * v * (u + v) * (u - v)`, forcing `11,898 < R.r11`. -/
theorem no_six_split_primes_center_gt_11898 (R : RootSquare3x3)
    (_hpos : R.AllPos) (_hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (h5 : ¬ 5 ∣ R.r11) (h29 : ¬ 29 ∣ R.r11) (h37 : ¬ 37 ∣ R.r11)
    (h41 : ¬ 41 ∣ R.r11) (h53 : ¬ 53 ∣ R.r11) (h61 : ¬ 61 ∣ R.r11) :
    11898 < R.r11 := by
  rcases hmag.1 with ⟨M, hM⟩
  have hluc := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  let C := R.toSquare.a11
  let u := R.toSquare.a22 - R.toSquare.a11
  let v := R.toSquare.a20 - R.toSquare.a11
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hC_eq : C = (R.r11 : ℤ) ^ 2 := rfl
  set P : ℤ := u * v * (u + v) * (u - v)
  have hext : extendedCenterSqStepDivisor ∣ C * P := by
    rw [show C * P = C * u * v * (u + v) * (u - v) by dsimp [P]; ring]
    exact extended_center_sq_step_divisor C u v hmagL
  have hQ_CP : (88893355625 : ℤ) ∣ C * P :=
    dvd_trans ⟨434972201969809760256, rfl⟩ hext
  have hQ_nat : 88893355625 ∣ (R.r11 * R.r11) * P.natAbs := by
    have hn : 88893355625 ∣ (C * P).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hQ_CP
    rwa [hC_eq, sq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_ofNat] at hn
  obtain ⟨k1, hk1, d1⟩ := cancel_prime_r2 (p := 5) (m := 17778671125) (by norm_num) h5 hQ_nat
  obtain ⟨k2, hk2, d2⟩ := cancel_prime_r2 (p := 5) (m := 3555734225) (by norm_num) h5 d1
  obtain ⟨k3, hk3, d3⟩ := cancel_prime_r2 (p := 5) (m := 711146845) (by norm_num) h5 d2
  obtain ⟨k4, hk4, d4⟩ := cancel_prime_r2 (p := 5) (m := 142229369) (by norm_num) h5 d3
  obtain ⟨k5, hk5, d5⟩ := cancel_prime_r2 (p := 29) (m := 4904461) (by norm_num) h29 d4
  obtain ⟨k6, hk6, d6⟩ := cancel_prime_r2 (p := 37) (m := 132553) (by norm_num) h37 d5
  obtain ⟨k7, hk7, d7⟩ := cancel_prime_r2 (p := 41) (m := 3233) (by norm_num) h41 d6
  obtain ⟨k8, hk8, d8⟩ := cancel_prime_r2 (p := 53) (m := 61) (by norm_num) h53 d7
  obtain ⟨k9, hk9, _⟩ := cancel_prime_r2 (p := 61) (m := 1) (by norm_num) h61
    (by rwa [mul_one])
  have hQ_Pn : 88893355625 ∣ P.natAbs :=
    ⟨k9, by rw [hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9]; ring⟩
  have hQ_P : (88893355625 : ℤ) ∣ P := Int.ofNat_dvd_left.mpr hQ_Pn
  have hd_no5 : (434972201969809760256 : ℤ) ∣ P :=
    dvd_trans ⟨25, rfl⟩ (master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmagL rfl)
  have hD_ext : (38666138636691624532032599040000 : ℤ) ∣ P := by
    simpa using mul_dvd_of_bezout
      (x := -23237677229) (y := 113706402035285268953) rfl hd_no5 hQ_P
  obtain ⟨_, _, hlt16⟩ := octic_dvd_step_prod_lt_center_root_pow_sixteen
    (lucasSquare C u v) C u v 38666138636691624532032599040000 R.r11 hmagL rfl hC_eq hD_ext
  by_contra hle_neg
  have hle : R.r11 ≤ 11898 := Nat.le_of_not_lt hle_neg
  have hpow_nat : R.r11 ^ 16 ≤ 11898 ^ 16 := Nat.pow_le_pow_left hle 16
  have hpow_int : (R.r11 : ℤ) ^ 16 ≤ (11898 : ℤ) ^ 16 := by exact_mod_cast hpow_nat
  have hnum : (11898 : ℤ) ^ 16 < 108 * (38666138636691624532032599040000 : ℤ) ^ 2 := by norm_num
  linarith

/-! ## Part 3: Certificate Witness Table for the 185 Algebraic Survivors up to `10,024` -/

private def inertPrimeList : List ℕ := [3, 7, 11, 19, 23, 31, 43]

private theorem inertPrimeList_spec : ∀ q ∈ inertPrimeList, Nat.Prime q ∧ q % 4 ≠ 1 := by decide

private def splitPrimeList : List ℕ := [
  5, 13, 17, 29, 37, 41, 53, 61, 73, 97, 101, 109,
  113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257,
  269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397,
  1549, 1553, 1597, 1601, 1609, 1613, 1621, 1637, 1657, 1669, 1693, 1697,
  1709, 1721, 1733, 1741, 1753, 1777, 1789, 1801, 1861, 1873, 1877, 1889,
  1901, 1913, 1933, 1949, 1973, 1993, 1997
]

private theorem splitPrimeList_prime : ∀ p ∈ splitPrimeList, Nat.Prime p := by
  intro p hp
  simp only [splitPrimeList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def beqPairs : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.1 y.1 && Nat.beq x.2 y.2 && beqPairs xs ys
  | _, _ => false

private theorem beqPairs_eq {l1 l2 : List (ℕ × ℕ)} (h : beqPairs l1 l2 = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [beqPairs] at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp [beqPairs] at h
    | cons y ys =>
      simp only [beqPairs, Bool.and_eq_true, Nat.beq_eq] at h
      rw [Prod.ext h.1.1 h.1.2, ih h.2]

private def bfFactorsBatch1 : List (List (ℕ × ℕ)) := [
  [(1, 2), (1, 2), (1, 2), (4, 5)],
  [(1, 2), (1, 4), (5, 6)],
  [(1, 2), (2, 5), (1, 6)],
  [(1, 2), (2, 5), (4, 5)],
  [(1, 2), (1, 2), (1, 2), (2, 7)],
  [(1, 2), (1, 6), (1, 6)],
  [(1, 2), (1, 6), (4, 5)],
  [(1, 2), (1, 2), (1, 2), (5, 6)],
  [(1, 2), (2, 5), (2, 7)],
  [(1, 2), (1, 2), (12, 13)],
  [(1, 2), (1, 2), (11, 14)]
]

private def bfFactorsBatch2 : List (List (ℕ × ℕ)) := [
  [(1, 2), (1, 2), (1, 2), (1, 2), (2, 3)],
  [(2, 3), (1, 4), (1, 6)],
  [(1, 2), (1, 4), (4, 9)],
  [(1, 4), (1, 4), (2, 5)],
  [(1, 2), (4, 5), (4, 5)],
  [(1, 2), (1, 2), (9, 16)],
  [(1, 2), (1, 4), (1, 10)],
  [(1, 2), (1, 2), (5, 18)],
  [(1, 2), (1, 2), (8, 17)],
  [(1, 2), (2, 5), (5, 6)],
  [(1, 2), (2, 3), (4, 11)]
]

private def bfFactorsBatch3 : List (List (ℕ × ℕ)) := [
  [(2, 3), (2, 3), (2, 7)],
  [(2, 3), (1, 4), (4, 5)],
  [(1, 2), (1, 2), (1, 2), (3, 8)],
  [(1, 2), (1, 4), (3, 10)],
  [(1, 2), (1, 2), (7, 18)],
  [(1, 2), (1, 2), (2, 3), (2, 5)],
  [(1, 2), (1, 4), (7, 8)],
  [(1, 2), (2, 3), (7, 10)],
  [(1, 2), (1, 2), (10, 17)],
  [(1, 2), (1, 6), (2, 7)],
  [(1, 2), (1, 2), (6, 19)]
]

private theorem bfBatch1_ok : bfFactorsBatch1.all bfNoMagicNat = true := by decide
private theorem bfBatch2_ok : bfFactorsBatch2.all bfNoMagicNat = true := by decide
private theorem bfBatch3_ok : bfFactorsBatch3.all bfNoMagicNat = true := by decide

private inductive CertEntry where
  | inert (r q k : ℕ)
  | semi (r p1 p2 : ℕ)
  | bf (r : ℕ) (fs : List (ℕ × ℕ))

private def CertEntry.target : CertEntry → ℕ
  | .inert r _ _ => r
  | .semi r _ _ => r
  | .bf r _ => r

private def validEntryStruct : CertEntry → Bool
  | .inert r q k =>
    inertPrimeList.any (Nat.beq q) && Nat.beq (q * k) r
  | .semi r p1 p2 =>
    splitPrimeList.any (Nat.beq p1) && splitPrimeList.any (Nat.beq p2) && Nat.beq (p1 * p2) r
  | .bf r fs =>
    Nat.beq (splitFactorsProd fs) r &&
    fs.all (fun ab => Nat.ble ab.1 ab.2 && splitPrimeList.any (Nat.beq (ab.1 * ab.1 + ab.2 * ab.2))) &&
    (bfFactorsBatch1.any (beqPairs fs) || bfFactorsBatch2.any (beqPairs fs) ||
      bfFactorsBatch3.any (beqPairs fs))

private def certEntries1 : List CertEntry := [
  .bf 5125 [(1, 2), (1, 2), (1, 2), (4, 5)], .bf 5185 [(1, 2), (1, 4), (5, 6)], .bf 5365 [(1, 2), (2, 5), (1, 6)], .bf 5945 [(1, 2), (2, 5), (4, 5)],
  .bf 6625 [(1, 2), (1, 2), (1, 2), (2, 7)], .bf 6845 [(1, 2), (1, 6), (1, 6)], .bf 7585 [(1, 2), (1, 6), (4, 5)], .inert 7605 3 2535,
  .bf 7625 [(1, 2), (1, 2), (1, 2), (5, 6)], .inert 7645 11 695, .inert 7665 3 2555, .bf 7685 [(1, 2), (2, 5), (2, 7)],
  .inert 7705 23 335, .inert 7725 3 2575, .inert 7733 11 703, .semi 7745 5 1549,
  .inert 7749 3 2583, .semi 7765 5 1553, .inert 7785 3 2595, .semi 7801 29 269,
  .inert 7805 7 1115, .bf 7825 [(1, 2), (1, 2), (12, 13)], .inert 7845 3 2615, .inert 7865 11 715,
  .inert 7869 3 2623, .inert 7881 3 2627, .inert 7885 19 415, .semi 7897 53 149,
  .inert 7905 3 2635, .semi 7913 41 193, .inert 7917 3 2639, .bf 7925 [(1, 2), (1, 2), (11, 14)],
  .inert 7945 7 1135, .inert 7965 3 2655, .semi 7985 5 1597, .semi 8005 5 1601,
  .inert 8025 3 2675, .inert 8029 7 1147, .semi 8033 29 277, .semi 8045 5 1609,
  .semi 8065 5 1613, .semi 8077 41 197, .inert 8085 3 2695, .semi 8105 5 1621,
  .inert 8109 3 2703, .inert 8113 7 1159, .bf 8125 [(1, 2), (1, 2), (1, 2), (1, 2), (2, 3)]
]
private def certEntries2 : List CertEntry := [
  .inert 8145 3 2715, .semi 8149 29 281, .inert 8165 23 355, .bf 8177 [(2, 3), (1, 4), (1, 6)],
  .semi 8185 5 1637, .inert 8205 3 2735, .inert 8225 7 1175, .inert 8241 3 2747,
  .bf 8245 [(1, 2), (1, 4), (4, 9)], .inert 8265 3 2755, .semi 8285 5 1657, .inert 8305 11 755,
  .semi 8321 53 157, .inert 8325 3 2775, .semi 8345 5 1669, .semi 8357 61 137,
  .inert 8365 7 1195, .bf 8381 [(1, 4), (1, 4), (2, 5)], .inert 8385 3 2795, .bf 8405 [(1, 2), (4, 5), (4, 5)],
  .bf 8425 [(1, 2), (1, 2), (9, 16)], .inert 8445 3 2815, .semi 8465 5 1693, .semi 8473 37 229,
  .semi 8485 5 1697, .semi 8497 29 293, .inert 8505 3 2835, .inert 8525 11 775,
  .inert 8533 7 1219, .semi 8545 5 1709, .inert 8565 3 2855, .inert 8569 11 779,
  .bf 8585 [(1, 2), (1, 4), (1, 10)], .inert 8601 3 2867, .semi 8605 5 1721, .inert 8613 3 2871,
  .semi 8621 37 233, .inert 8625 3 2875, .inert 8645 7 1235, .semi 8665 5 1733,
  .inert 8685 3 2895, .semi 8705 5 1741, .bf 8725 [(1, 2), (1, 2), (5, 18)], .inert 8729 7 1247,
  .inert 8733 3 2911, .inert 8745 3 2915, .semi 8765 5 1753
]
private def certEntries3 : List CertEntry := [
  .inert 8769 3 2923, .inert 8785 7 1255, .inert 8805 3 2935, .bf 8825 [(1, 2), (1, 2), (8, 17)],
  .bf 8845 [(1, 2), (2, 5), (5, 6)], .inert 8865 3 2955, .semi 8885 5 1777, .inert 8897 7 1271,
  .bf 8905 [(1, 2), (2, 3), (4, 11)], .semi 8917 37 241, .inert 8925 3 2975, .semi 8945 5 1789,
  .bf 8957 [(2, 3), (2, 3), (2, 7)], .inert 8961 3 2987, .inert 8965 11 815, .inert 8985 3 2995,
  .semi 9005 5 1801, .inert 9025 19 475, .inert 9045 3 3015, .bf 9061 [(2, 3), (1, 4), (4, 5)],
  .inert 9065 7 1295, .semi 9077 29 313, .inert 9085 23 395, .semi 9089 61 149,
  .inert 9105 3 3035, .bf 9125 [(1, 2), (1, 2), (1, 2), (3, 8)], .inert 9145 31 295, .inert 9165 3 3055,
  .semi 9169 53 173, .inert 9185 11 835, .semi 9193 29 317, .inert 9205 7 1315,
  .inert 9213 3 3071, .inert 9225 3 3075, .inert 9245 43 215, .bf 9265 [(1, 2), (1, 4), (3, 10)],
  .inert 9285 3 3095, .semi 9305 5 1861, .inert 9309 3 3103, .bf 9325 [(1, 2), (1, 2), (7, 18)],
  .inert 9333 3 3111, .inert 9345 3 3115, .inert 9361 11 851, .semi 9365 5 1873,
  .inert 9381 3 3127, .semi 9385 5 1877
]
private def certEntries4 : List CertEntry := [
  .semi 9389 41 229, .inert 9405 3 3135, .bf 9425 [(1, 2), (1, 2), (2, 3), (2, 5)], .semi 9445 5 1889,
  .inert 9465 3 3155, .inert 9485 7 1355, .semi 9505 5 1901, .semi 9509 37 257,
  .inert 9525 3 3175, .inert 9541 7 1363, .inert 9545 23 415, .semi 9553 41 233,
  .semi 9565 5 1913, .semi 9577 61 157, .inert 9585 3 3195, .semi 9593 53 181,
  .bf 9605 [(1, 2), (1, 4), (7, 8)], .inert 9625 7 1375, .inert 9645 3 3215, .inert 9657 3 3219,
  .semi 9665 5 1933, .bf 9685 [(1, 2), (2, 3), (7, 10)], .inert 9705 3 3235, .inert 9717 3 3239,
  .bf 9725 [(1, 2), (1, 2), (10, 17)], .semi 9745 5 1949, .inert 9765 3 3255, .semi 9773 29 337,
  .inert 9785 19 515, .bf 9805 [(1, 2), (1, 6), (2, 7)], .inert 9821 7 1403, .inert 9825 3 3275,
  .inert 9845 11 895, .semi 9865 5 1973, .semi 9881 41 241, .inert 9885 3 3295,
  .inert 9889 11 899, .inert 9905 7 1415, .bf 9925 [(1, 2), (1, 2), (6, 19)], .inert 9945 3 3315,
  .semi 9953 37 269, .semi 9965 5 1993, .semi 9985 5 1997, .inert 10005 3 3335,
  .inert 10017 3 3339
]

set_option maxRecDepth 4096 in
private theorem certEntries1_valid : certEntries1.all validEntryStruct = true := by decide
set_option maxRecDepth 4096 in
private theorem certEntries2_valid : certEntries2.all validEntryStruct = true := by decide
set_option maxRecDepth 4096 in
private theorem certEntries3_valid : certEntries3.all validEntryStruct = true := by decide
set_option maxRecDepth 4096 in
private theorem certEntries4_valid : certEntries4.all validEntryStruct = true := by decide

private def isCoveredTarget (x : ℕ) : Bool :=
  (certEntries1.map CertEntry.target).any (Nat.beq x) ||
  (certEntries2.map CertEntry.target).any (Nat.beq x) ||
  (certEntries3.map CertEntry.target).any (Nat.beq x) ||
  (certEntries4.map CertEntry.target).any (Nat.beq x)

set_option maxRecDepth 4096 in
private theorem cov_lt7585 :
    ([5125, 5185, 5365, 5945, 6625, 6845] : List ℕ).all isCoveredTarget = true := by decide
set_option maxRecDepth 4096 in
private theorem cov_p29 :
    ((List.range 21).map (fun i => 29 * (4 * (66 + i) + 1))).all isCoveredTarget = true := by decide
set_option maxRecDepth 4096 in
private theorem cov_p37 :
    ((List.range 17).map (fun i => 37 * (4 * (51 + i) + 1))).all isCoveredTarget = true := by decide
set_option maxRecDepth 4096 in
private theorem cov_p41 :
    ((List.range 15).map (fun i => 41 * (4 * (46 + i) + 1))).all isCoveredTarget = true := by decide
set_option maxRecDepth 4096 in
private theorem cov_p53 :
    ((List.range 12).map (fun i => 53 * (4 * (36 + i) + 1))).all isCoveredTarget = true := by decide
set_option maxRecDepth 4096 in
private theorem cov_p61 :
    ((List.range 10).map (fun i => 61 * (4 * (31 + i) + 1))).all isCoveredTarget = true := by decide
set_option maxRecDepth 4096 in
private theorem cov_p5 :
    ((List.range 122).map (fun i => 5 * (4 * (379 + i) + 1))).all isCoveredTarget = true := by decide

private theorem mem_of_any_beq {x : ℕ} {l : List ℕ} (h : l.any (Nat.beq x) = true) : x ∈ l := by
  obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h
  exact (Nat.beq_eq.mp hxy) ▸ hy

private theorem mem_of_any_beqPairs {fs : List (ℕ × ℕ)} {ll : List (List (ℕ × ℕ))}
    (h : ll.any (beqPairs fs) = true) : fs ∈ ll := by
  obtain ⟨gs, hgs, heq⟩ := List.any_eq_true.mp h
  exact (beqPairs_eq heq) ▸ hgs

private theorem not_magic_of_validEntryStruct {e : CertEntry}
    (hv : validEntryStruct e = true)
    {R : RootSquare3x3} (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hr : R.r11 = e.target) : False := by
  cases e with
  | inert r q k =>
    simp only [CertEntry.target] at hr
    simp only [validEntryStruct, Bool.and_eq_true, Nat.beq_eq] at hv
    obtain ⟨hq_prime, hq_mod⟩ := inertPrimeList_spec q (mem_of_any_beq hv.1)
    have hdvd : q ∣ R.r11 := ⟨k, by rw [hr, ← hv.2]⟩
    exact hq_mod ((primitive_center_primes_one_mod_four R hpos hprim hmag).1 q hq_prime hdvd)
  | semi r p1 p2 =>
    simp only [CertEntry.target] at hr
    simp only [validEntryStruct, Bool.and_eq_true, Nat.beq_eq] at hv
    have hp1 : Nat.Prime p1 := splitPrimeList_prime p1 (mem_of_any_beq hv.1.1)
    have hp2 : Nat.Prime p2 := splitPrimeList_prime p2 (mem_of_any_beq hv.1.2)
    apply no_magic_square_semiprime_center p1 p2 hp1 hp2 R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p1 * p2 : ℕ) : ℤ) ^ 2
    rw [hr, hv.2]
  | bf r fs =>
    simp only [CertEntry.target] at hr
    simp only [validEntryStruct, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hv
    have hfac : ∀ ab ∈ fs, ab.1 ≤ ab.2 ∧ Nat.Prime (ab.1 * ab.1 + ab.2 * ab.2) := by
      intro ab hab
      have hab_ok := List.all_eq_true.mp hv.1.2 ab hab
      simp only [Bool.and_eq_true, Nat.ble_eq] at hab_ok
      exact ⟨hab_ok.1, splitPrimeList_prime _ (mem_of_any_beq hab_ok.2)⟩
    have hbf : bfNoMagicNat fs = true := by
      rcases hv.2 with (hb1 | hb2) | hb3
      · exact List.all_eq_true.mp bfBatch1_ok fs (mem_of_any_beqPairs hb1)
      · exact List.all_eq_true.mp bfBatch2_ok fs (mem_of_any_beqPairs hb2)
      · exact List.all_eq_true.mp bfBatch3_ok fs (mem_of_any_beqPairs hb3)
    apply no_magic_of_bfNoMagicNat hv.1.1 hfac hbf R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = (r : ℤ) ^ 2
    rw [hr]

private theorem not_magic_of_isCoveredTarget {R : RootSquare3x3}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hcov : isCoveredTarget R.r11 = true) : False := by
  unfold isCoveredTarget at hcov
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with ((h1 | h2) | h3) | h4
  · obtain ⟨e, he, hteq⟩ := List.mem_map.mp (mem_of_any_beq h1)
    exact not_magic_of_validEntryStruct (List.all_eq_true.mp certEntries1_valid e he) hpos hprim hmag hteq.symm
  · obtain ⟨e, he, hteq⟩ := List.mem_map.mp (mem_of_any_beq h2)
    exact not_magic_of_validEntryStruct (List.all_eq_true.mp certEntries2_valid e he) hpos hprim hmag hteq.symm
  · obtain ⟨e, he, hteq⟩ := List.mem_map.mp (mem_of_any_beq h3)
    exact not_magic_of_validEntryStruct (List.all_eq_true.mp certEntries3_valid e he) hpos hprim hmag hteq.symm
  · obtain ⟨e, he, hteq⟩ := List.mem_map.mp (mem_of_any_beq h4)
    exact not_magic_of_validEntryStruct (List.all_eq_true.mp certEntries4_valid e he) hpos hprim hmag hteq.symm

private theorem mem_map_range_prog {d tLo cnt r : ℕ}
    (hd1 : d % 4 = 1) (hdvd : d ∣ r) (hr1 : r % 4 = 1)
    (hlo : d * (4 * tLo - 3) < r) (hhi : r < d * (4 * (tLo + cnt) + 1)) :
    r ∈ (List.range cnt).map (fun i => d * (4 * (tLo + i) + 1)) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_lo : 4 * tLo - 3 < k := by
    by_contra h; have := Nat.mul_le_mul_left d (by omega : k ≤ 4 * tLo - 3); omega
  have hk_hi : k < 4 * (tLo + cnt) + 1 := by
    by_contra h; have := Nat.mul_le_mul_left d (by omega : 4 * (tLo + cnt) + 1 ≤ k); omega
  have hk1 : k % 4 = 1 := by
    have hm : (d * k) % 4 = ((d % 4) * (k % 4)) % 4 := Nat.mul_mod d k 4
    rw [hr1, hd1, one_mul, Nat.mod_mod] at hm
    exact hm.symm
  rw [List.mem_map]
  refine ⟨k / 4 - tLo, List.mem_range.mpr (by omega), ?_⟩
  exact congrArg (d * ·) (by omega)

/-! ## Part 4: Main Pure-Kernel Bounded Impossibility Theorems (`c > 10,024`, `c > 10,000`) -/

/-- **Pure-Kernel Primitive Center Lower Bound (`10,024 < R.r11`)**: every primitive `3×3` magic
square of 9 distinct positive squares has center root `R.r11 ≥ 10,025` (`10025 = 5² × 401`). -/
theorem pure_no_primitive_magic_center_le_10024 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → 10024 < R.r11 := by
  intro R hpos hprim hmag
  by_contra hle_neg
  have hle : R.r11 ≤ 10024 := Nat.le_of_not_lt hle_neg
  rcases lt_or_ge R.r11 7585 with hlt | hge
  · have hmem6 := algebraic_primitive_center_lt_7585_mem R hpos hprim hmag hlt
    exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_lt7585 R.r11 hmem6)
  · have hr1 : R.r11 % 4 = 1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).2
    by_cases h29 : 29 ∣ R.r11
    · have hp := mem_map_range_prog (tLo := 66) (cnt := 21) (by decide) h29 hr1 (by omega) (by omega)
      exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_p29 R.r11 hp)
    · by_cases h37 : 37 ∣ R.r11
      · have hp := mem_map_range_prog (tLo := 51) (cnt := 17) (by decide) h37 hr1 (by omega) (by omega)
        exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_p37 R.r11 hp)
      · by_cases h41 : 41 ∣ R.r11
        · have hp := mem_map_range_prog (tLo := 46) (cnt := 15) (by decide) h41 hr1 (by omega) (by omega)
          exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_p41 R.r11 hp)
        · by_cases h53 : 53 ∣ R.r11
          · have hp := mem_map_range_prog (tLo := 36) (cnt := 12) (by decide) h53 hr1 (by omega) (by omega)
            exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_p53 R.r11 hp)
          · by_cases h61 : 61 ∣ R.r11
            · have hp := mem_map_range_prog (tLo := 31) (cnt := 10) (by decide) h61 hr1 (by omega) (by omega)
              exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_p61 R.r11 hp)
            · by_cases h5 : 5 ∣ R.r11
              · have hp := mem_map_range_prog (tLo := 379) (cnt := 122) (by decide) h5 hr1 (by omega) (by omega)
                exact not_magic_of_isCoveredTarget hpos hprim hmag (List.all_eq_true.mp cov_p5 R.r11 hp)
              · have hgt := no_six_split_primes_center_gt_11898 R hpos hprim hmag h5 h29 h37 h41 h53 h61
                omega

/-- **Pure-Kernel Primitive Center Lower Bound (`10,000 < R.r11`)** — pure `VERIFIED` replacement of
`Shard01` and `Shard02` (`1 ≤ c ≤ 10,000`). -/
theorem pure_no_primitive_magic_center_le_10000 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → 10000 < R.r11 := by
  intro R hpos hprim hmag
  exact lt_trans (by decide : 10000 < 10024) (pure_no_primitive_magic_center_le_10024 R hpos hprim hmag)

/-- **Pure-Kernel Universal Center Root Lower Bound (`10,024 < c`)** across all primitive and
non-primitive `3×3` magic squares of 9 distinct positive squares. -/
theorem pure_no_magic_square_center_root_le_10024 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10024 < c := by
  intro S hS c hc
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : 10024 < R.r11 := pure_no_primitive_magic_center_le_10024 R hpos hprim hmagic
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11, hc] at hscale
  have hsq : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by push_cast; linarith
  have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  have hgc : g * R.r11 = c := by
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  exact lt_of_lt_of_le hr (hgc ▸ Nat.le_mul_of_pos_left R.r11 hg)

/-- **Pure-Kernel Universal Center Root Lower Bound (`10,000 < c`)** — pure `VERIFIED` replacement of
`Shard01` and `Shard02` across all primitive and non-primitive `3×3` magic squares of squares. -/
theorem pure_no_magic_square_center_root_le_10000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10000 < c := by
  intro S hS c hc
  exact lt_trans (by decide : 10000 < 10024) (pure_no_magic_square_center_root_le_10024 S hS c hc)

/-- **Pure-Kernel Universal Center Entry Bound (`100,000,000 < S.a11`)** (`10,000² = 100,000,000`). -/
theorem pure_center_entry_gt_100000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 100000000 < S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 10024 < R.r11 := pure_no_magic_square_center_root_le_10024 S hS R.r11 ha11
  have hc_int : (10025 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Sharp Pure-Kernel Center Entry Bound (`100,500,625 ≤ S.a11`)** (`10,025² = 100,500,625`). -/
theorem pure_center_entry_ge_100500625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 100500625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 10024 < R.r11 := pure_no_magic_square_center_root_le_10024 S hS R.r11 ha11
  have hc_int : (10025 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Pure-Kernel Universal Magic Sum Bound (`300,000,000 < M`)** (`3 × 10,000² = 300,000,000`). -/
theorem pure_magic_sum_gt_300000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 300000000 < M := by
  intro S M hS hM
  have hcen : 100000000 < S.a11 := pure_center_entry_gt_100000000 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- **Sharp Pure-Kernel Magic Sum Bound (`301,501,875 ≤ M`)** (`3 × 10,025² = 301,501,875`). -/
theorem pure_magic_sum_ge_301501875 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 301501875 ≤ M := by
  intro S M hS hM
  have hcen : 100500625 ≤ S.a11 := pure_center_entry_ge_100500625 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has
`S.a11 ≤ 100,000,000` (`10,000²`), proved with standard axioms only. -/
theorem pure_not_exists_magic_square_center_le_100000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 100000000 := by
  rintro ⟨S, hS, hle⟩
  have hgt : 100000000 < S.a11 := pure_center_entry_gt_100000000 S hS
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has magic sum
`M ≤ 300,000,000` (`3 × 10,000²`), proved with standard axioms only. -/
theorem pure_not_exists_magic_square_sum_le_300000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 300000000 := by
  rintro ⟨S, M, hS, hM, hle⟩
  have hgt : 300000000 < M := pure_magic_sum_gt_300000000 S M hS hM
  linarith

end MagicSquared.Certificates.PureBoundedImpossibility10000

namespace MagicSquared.Certificates
export PureBoundedImpossibility10000 (
  no_magic_of_bfNoMagicNat
  no_six_split_primes_center_gt_11898
  pure_no_primitive_magic_center_le_10024
  pure_no_primitive_magic_center_le_10000
  pure_no_magic_square_center_root_le_10024
  pure_no_magic_square_center_root_le_10000
  pure_center_entry_gt_100000000
  pure_center_entry_ge_100500625
  pure_magic_sum_gt_300000000
  pure_magic_sum_ge_301501875
  pure_not_exists_magic_square_center_le_100000000
  pure_not_exists_magic_square_sum_le_300000000
)
end MagicSquared.Certificates

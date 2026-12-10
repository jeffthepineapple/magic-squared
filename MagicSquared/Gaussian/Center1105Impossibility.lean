import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Certificates.CheckerSoundness
import Mathlib.Tactic.NormNum

/-!
# Pure-Kernel Impossibility of Three-Split-Prime Centers `1105²`, `1885²`, and `2465²`

After Milestone A (`PrimePowerImpossibility`, ruling out `ω_split(c) ≤ 1`) and Milestone B
(`SemiprimeCenterImpossibility`, ruling out all semiprimes `p * q` and inert-scaled semiprime
families `2 ^ a * m * p * q`), the arithmetic `ω(c)` frontier begins at products of **three**
distinct primes `p ≡ 1 (mod 4)`:

* **`1105 = 5 × 13 × 17`** (`1105² = 1,221,025`): the smallest positive integer with three
  distinct prime factors `≡ 1 (mod 4)`, Euler's classic `13`-decomposition hypotenuse, and the
  second Carmichael number (`561` has inert factors `3` and `11`).
* **`1885 = 5 × 13 × 29`** (`1885² = 3,553,225`): the second smallest 3-split-prime hypotenuse.
* **`2465 = 5 × 17 × 29`** (`2465² = 6,076,225`): the third smallest 3-split-prime hypotenuse
  (and third Carmichael number, with all prime factors `≡ 1 (mod 4)`).

Each of `1105`, `1885`, and `2465` admits `(3³ - 1) / 2 = 13` ordered positive Pythagorean
decompositions `0 < p < q` with `p² + q² = c²`. Every **proper** divisor of `p * q * r` has at most
two prime factors, so every non-primitive (`g > 1`) scaling of a hypothetical magic square with
center `(p * q * r)²` is unconditionally impossible by `SemiprimeCenterImpossibility` and
`PrimePowerImpossibility`. The remaining primitive case `R.r11 = p * q * r` is eliminated in pure
Lean kernel arithmetic (`decide`, zero `native_decide`) via `checkCenterCandidate` and
`not_magic_primitive_of_check_false`.
-/

namespace MagicSquared.Gaussian.Center1105Impossibility

open MagicSquared.Certificates
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility

/-! ## Chunked Pure-Kernel Evaluation of `collectAreasLoop` -/

/-- State-tracking counterpart of `collectAreasLoop`, allowing long two-pointer scans to be split
across small kernel-decidable checkpoints without exceeding elaborator recursion/memory bounds. -/
private def collectAreasState (cc p q : ℕ) (acc : List ℕ) : ℕ → ℕ × ℕ × List ℕ
  | 0 => (p, q, acc)
  | fuel + 1 =>
    if p < q then
      if p * p + q * q == cc then
        collectAreasState cc (p + 1) (q - 1) ((p * q) :: acc) fuel
      else if p * p + q * q < cc then
        collectAreasState cc (p + 1) q acc fuel
      else
        collectAreasState cc p (q - 1) acc fuel
    else
      (p, q, acc)

private theorem collectAreasLoop_eq_of_state (cc rest : ℕ) :
    ∀ (k p q : ℕ) (acc : List ℕ),
      let s := collectAreasState cc p q acc k
      collectAreasLoop cc p q acc (rest + k) = collectAreasLoop cc s.1 s.2.1 s.2.2 rest
  | 0, _, _, _ => rfl
  | k + 1, p, q, acc => by
    dsimp only [collectAreasState]
    rw [Nat.add_succ]
    conv_lhs => unfold collectAreasLoop
    split_ifs with h1 h2 h3
    · exact collectAreasLoop_eq_of_state cc rest k (p + 1) (q - 1) ((p * q) :: acc)
    · exact collectAreasLoop_eq_of_state cc rest k (p + 1) q acc
    · exact collectAreasLoop_eq_of_state cc rest k p (q - 1) acc
    · dsimp only
      cases rest with
      | zero => rfl
      | succ r => simp [collectAreasLoop, h1]

private theorem collectAreasLoop_split {cc rest k p q p' q' : ℕ} {acc acc' : List ℕ}
    (h : collectAreasState cc p q acc k = (p', q', acc')) :
    collectAreasLoop cc p q acc (rest + k) = collectAreasLoop cc p' q' acc' rest := by
  have heq := collectAreasLoop_eq_of_state cc rest k p q acc
  dsimp only at heq
  rw [h] at heq
  exact heq

/-! ## General Three-Prime Center Reduction (`ω(c) = 3` + Inert Scaling) -/

private theorem dvd_of_scale_center_sq {g d c : ℕ}
    (h : (g : ℤ) ^ 2 * (d : ℤ) ^ 2 = (c : ℤ) ^ 2) : d ∣ c := by
  have hsq : ((g * d : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by push_cast; linarith
  have hnat : (g * d) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  have heq : g * d = c := by
    rcases lt_trichotomy (g * d) c with hlt | heq | hgt
    · exact absurd hnat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hnat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  exact ⟨g, by rw [← heq, mul_comm]⟩

private theorem dvd_two_primes_cases {d p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : d ∣ p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd d p) (Nat.gcd_dvd_right d p) with hg1 | hgp
  · have hcop : Nat.Coprime d p := hg1
    rcases hq.eq_one_or_self_of_dvd d (hcop.dvd_of_dvd_mul_left hd) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨d', rfl⟩ : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
    have hd'q : d' ∣ q := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    rcases hq.eq_one_or_self_of_dvd d' hd'q with rfl | rfl
    · exact Or.inr (Or.inl (mul_one p))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- **Divisor-closed three-prime + inert-factor center impossibility.**
If `p, q, r` are primes with `checkCenterCandidate (p * q * r) = false` and `k` has no prime
divisor `≡ 1 (mod 4)`, then for every `c ∣ k * (p * q * r)`, no `3 × 3` magic square of distinct
positive squares has center `c²`:
* Proper divisors of `p * q * r` have `≤ 2` prime factors and are ruled out unconditionally by
  `PrimePowerImpossibility` and `SemiprimeCenterImpossibility`.
* The full primitive root `R.r11 = p * q * r` is ruled out by `not_magic_primitive_of_check_false`. -/
theorem no_magic_square_dvd_inert_mul_three_prime_center_of_check_false {c k p q r : ℕ}
    (hk : ∀ t : ℕ, Nat.Prime t → t ∣ k → t % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hcheck : checkCenterCandidate (p * q * r) = false)
    (hdvd : c ∣ k * (p * q * r)) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  rcases Nat.eq_zero_or_pos c with rfl | _hc_pos
  · have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    norm_num at hcen; omega
  · obtain ⟨R, hpos, hprim, hmag, g, _hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
    have hrdvd_c : R.r11 ∣ c := dvd_of_scale_center_sq (g := g)
      (by calc (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 = (g : ℤ) ^ 2 * R.toSquare.a11 := rfl
        _ = S.a11 := hscale
        _ = (c : ℤ) ^ 2 := hcen)
    have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
    have hcop_k : Nat.Coprime R.r11 k :=
      Nat.coprime_of_dvd fun t ht htR htk => hk t ht htk (hmod t ht htR)
    have hdvd_pqr : R.r11 ∣ p * q * r := hcop_k.dvd_of_dvd_mul_left (dvd_trans hrdvd_c hdvd)
    rcases hr.eq_one_or_self_of_dvd (Nat.gcd R.r11 r) (Nat.gcd_dvd_right R.r11 r) with hg1 | hgr
    · have hcop_r : Nat.Coprime R.r11 r := hg1
      have hdvd_pq : R.r11 ∣ p * q :=
        hcop_r.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hdvd_pqr)
      exact no_magic_square_dvd_inert_mul_semiprime_center (c := R.r11) (k := 1)
        (fun t ht h1 => absurd h1 ht.not_dvd_one) hp hq (by simpa using hdvd_pq)
        R.toSquare hmag rfl
    · obtain ⟨d', hd'eq⟩ : r ∣ R.r11 := hgr ▸ Nat.gcd_dvd_left R.r11 r
      have hrd'_dvd : r * d' ∣ r * (p * q) := by
        rw [← hd'eq, mul_comm r (p * q)]
        exact hdvd_pqr
      have hd'_pq : d' ∣ p * q := (mul_dvd_mul_iff_left hr.ne_zero).mp hrd'_dvd
      rcases dvd_two_primes_cases hp hq hd'_pq with hd1 | hdp | hdq | hdpq
      · apply no_magic_square_prime_center_of_prime_power r hr R.toSquare hmag
        change (R.r11 : ℤ) ^ 2 = (r : ℤ) ^ 2
        rw [hd'eq, hd1, mul_one]
      · apply no_magic_square_semiprime_center r p hr hp R.toSquare hmag
        change (R.r11 : ℤ) ^ 2 = ((r * p : ℕ) : ℤ) ^ 2
        rw [hd'eq, hdp]
      · apply no_magic_square_semiprime_center r q hr hq R.toSquare hmag
        change (R.r11 : ℤ) ^ 2 = ((r * q : ℕ) : ℤ) ^ 2
        rw [hd'eq, hdq]
      · have hR_eq : R.r11 = p * q * r := by rw [hd'eq, hdpq, mul_comm]
        exact not_magic_primitive_of_check_false R (hR_eq ▸ hcheck) hpos hprim hmag

/-- Direct specialization of `no_magic_square_dvd_inert_mul_three_prime_center_of_check_false` to
`c = p * q * r` (`k = 1`). -/
theorem no_magic_square_three_prime_center_of_check_false {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hcheck : checkCenterCandidate (p * q * r) = false) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ ((p * q * r : ℕ) : ℤ) ^ 2 :=
  no_magic_square_dvd_inert_mul_three_prime_center_of_check_false (k := 1)
    (fun _ ht h1 => absurd h1 ht.not_dvd_one) hp hq hr hcheck (by simp)

/-! ## Pure-Kernel Exclusion 1: `c = 1105 = 5 × 13 × 17` (`1105² = 1,221,025`) -/

set_option maxRecDepth 3000 in
private theorem state_1105_1 :
    collectAreasState 1221025 1 1104 [] 600 =
      (493, 989, [468468, 433500, 291312, 283272, 184548, 115500, 51888]) := by decide

set_option maxRecDepth 3000 in
private theorem state_1105_2 :
    collectAreasState 1221025 493 989
      [468468, 433500, 291312, 283272, 184548, 115500, 51888] 503 =
      (781, 781, [607848, 598500, 586092, 543168, 534072, 507000, 468468,
                  433500, 291312, 283272, 184548, 115500, 51888]) := by decide

/-- Exact list of all `13` Pythagorean half-step area products `p * q` (`0 < p < q`,
`p² + q² = 1105²`) for `1105 = 5 × 13 × 17`. -/
theorem pythagoreanAreas_1105 :
    pythagoreanAreas 1105 =
      [607848, 598500, 586092, 543168, 534072, 507000, 468468,
       433500, 291312, 283272, 184548, 115500, 51888] := by
  unfold pythagoreanAreas
  rw [show 1105 * 1105 = 1221025 from rfl, show 1105 - 1 = 1104 from rfl,
      show 2 * 1105 = 1610 + 600 from rfl,
      collectAreasLoop_split state_1105_1,
      show (1610 : ℕ) = 1107 + 503 from rfl,
      collectAreasLoop_split state_1105_2]
  rfl

/-- Pure-kernel certificate that `1105` cannot be a primitive magic-square center root. -/
theorem checkCenterCandidate_1105 : checkCenterCandidate 1105 = false := by
  unfold checkCenterCandidate
  rw [pythagoreanAreas_1105]
  decide

/-- **Impossibility of center `1105²` (`1105 = 5 × 13 × 17`).**
No `3 × 3` magic square of 9 distinct positive squares has center entry `1105² = 1,221,025`. -/
theorem no_magic_square_center_1105 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (1105 : ℤ) ^ 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  simpa using no_magic_square_three_prime_center_of_check_false hp5 hp13 hp17
    checkCenterCandidate_1105

/-- Explicit literal variant of `no_magic_square_center_1105` (`1105² = 1,221,025`). -/
theorem no_magic_square_center_1221025 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 1221025 := by
  intro hcen
  exact no_magic_square_center_1105 S hS (by norm_num [hcen])

/-- Infinite inert-scaled `2 ^ a * m * 1105` family impossibility (`∀ r ∣ m, r % 4 = 3`). -/
theorem no_magic_square_two_pow_inert_1105_center (a m : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((2 ^ a * m * 1105 : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · intro hcen
    have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    simp at hcen; omega
  · refine no_magic_square_dvd_inert_mul_three_prime_center_of_check_false
      (k := 2 ^ a * m) (p := 5) (q := 13) (r := 17) ?_
      (by decide) (by decide) (by decide) checkCenterCandidate_1105 (by simp) S hS
    intro t ht htdvd
    rcases ht.dvd_mul.mp htdvd with ht2 | htm
    · have ht_eq_2 : t = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd t (ht.dvd_of_dvd_pow ht2)).resolve_left ht.ne_one
      subst ht_eq_2; decide
    · have ht3 := hm t ht htm
      omega

/-! ## Pure-Kernel Exclusion 2: `c = 1885 = 5 × 13 × 29` (`1885² = 3,553,225`) -/

set_option maxRecDepth 3000 in
private theorem state_1885_1 :
    collectAreasState 3553225 1 1884 [] 650 =
      (569, 1797, [935508, 847728, 783972, 580008, 413712]) := by decide

set_option maxRecDepth 3000 in
private theorem state_1885_2 :
    collectAreasState 3553225 569 1797 [935508, 847728, 783972, 580008, 413712] 650 =
      (1016, 1588, [1600788, 1554168, 1518132, 1311000, 1261500, 1188000,
                    935508, 847728, 783972, 580008, 413712]) := by decide

set_option maxRecDepth 3000 in
private theorem state_1885_3 :
    collectAreasState 3553225 1016 1588
      [1600788, 1554168, 1518132, 1311000, 1261500, 1188000,
       935508, 847728, 783972, 580008, 413712] 583 =
      (1333, 1333, [1774500, 1705548, 1600788, 1554168, 1518132, 1311000, 1261500,
                    1188000, 935508, 847728, 783972, 580008, 413712]) := by decide

/-- Exact list of all `13` Pythagorean half-step area products `p * q` (`0 < p < q`,
`p² + q² = 1885²`) for `1885 = 5 × 13 × 29`. -/
theorem pythagoreanAreas_1885 :
    pythagoreanAreas 1885 =
      [1774500, 1705548, 1600788, 1554168, 1518132, 1311000, 1261500,
       1188000, 935508, 847728, 783972, 580008, 413712] := by
  unfold pythagoreanAreas
  rw [show 1885 * 1885 = 3553225 from rfl, show 1885 - 1 = 1884 from rfl,
      show 2 * 1885 = 3120 + 650 from rfl,
      collectAreasLoop_split state_1885_1,
      show (3120 : ℕ) = 2470 + 650 from rfl,
      collectAreasLoop_split state_1885_2,
      show (2470 : ℕ) = 1887 + 583 from rfl,
      collectAreasLoop_split state_1885_3]
  rfl

/-- Pure-kernel certificate that `1885` cannot be a primitive magic-square center root. -/
theorem checkCenterCandidate_1885 : checkCenterCandidate 1885 = false := by
  unfold checkCenterCandidate
  rw [pythagoreanAreas_1885]
  decide

/-- **Impossibility of center `1885²` (`1885 = 5 × 13 × 29`).**
No `3 × 3` magic square of 9 distinct positive squares has center entry `1885² = 3,553,225`. -/
theorem no_magic_square_center_1885 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (1885 : ℤ) ^ 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp29 : Nat.Prime 29 := by decide
  simpa using no_magic_square_three_prime_center_of_check_false hp5 hp13 hp29
    checkCenterCandidate_1885

/-- Explicit literal variant of `no_magic_square_center_1885` (`1885² = 3,553,225`). -/
theorem no_magic_square_center_3553225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 3553225 := by
  intro hcen
  exact no_magic_square_center_1885 S hS (by norm_num [hcen])

/-! ## Pure-Kernel Exclusion 3: `c = 2465 = 5 × 17 × 29` (`2465² = 6,076,225`) -/

set_option maxRecDepth 3000 in
private theorem state_2465_1 :
    collectAreasState 6076225 1 2464 [] 650 =
      (584, 2394, [991848, 918372, 707472]) := by decide

set_option maxRecDepth 3000 in
private theorem state_2465_2 :
    collectAreasState 6076225 584 2394 [991848, 918372, 707472] 650 =
      (1067, 2222, [2331252, 2059512, 1832208, 1813500, 1567500,
                    991848, 918372, 707472]) := by decide

set_option maxRecDepth 3000 in
private theorem state_2465_3 :
    collectAreasState 6076225 1067 2222
      [2331252, 2059512, 1832208, 1813500, 1567500, 991848, 918372, 707472] 650 =
      (1473, 1976, [2847768, 2523000, 2331252, 2059512, 1832208, 1813500, 1567500,
                    991848, 918372, 707472]) := by decide

set_option maxRecDepth 3000 in
private theorem state_2465_4 :
    collectAreasState 6076225 1473 1976
      [2847768, 2523000, 2331252, 2059512, 1832208, 1813500, 1567500,
       991848, 918372, 707472] 513 =
      (1743, 1743, [3034500, 2937312, 2916588, 2847768, 2523000, 2331252, 2059512,
                    1832208, 1813500, 1567500, 991848, 918372, 707472]) := by decide

/-- Exact list of all `13` Pythagorean half-step area products `p * q` (`0 < p < q`,
`p² + q² = 2465²`) for `2465 = 5 × 17 × 29`. -/
theorem pythagoreanAreas_2465 :
    pythagoreanAreas 2465 =
      [3034500, 2937312, 2916588, 2847768, 2523000, 2331252, 2059512,
       1832208, 1813500, 1567500, 991848, 918372, 707472] := by
  unfold pythagoreanAreas
  rw [show 2465 * 2465 = 6076225 from rfl, show 2465 - 1 = 2464 from rfl,
      show 2 * 2465 = 4280 + 650 from rfl,
      collectAreasLoop_split state_2465_1,
      show (4280 : ℕ) = 3630 + 650 from rfl,
      collectAreasLoop_split state_2465_2,
      show (3630 : ℕ) = 2980 + 650 from rfl,
      collectAreasLoop_split state_2465_3,
      show (2980 : ℕ) = 2467 + 513 from rfl,
      collectAreasLoop_split state_2465_4]
  rfl

/-- Pure-kernel certificate that `2465` cannot be a primitive magic-square center root. -/
theorem checkCenterCandidate_2465 : checkCenterCandidate 2465 = false := by
  unfold checkCenterCandidate
  rw [pythagoreanAreas_2465]
  decide

/-- **Impossibility of center `2465²` (`2465 = 5 × 17 × 29`).**
No `3 × 3` magic square of 9 distinct positive squares has center entry `2465² = 6,076,225`. -/
theorem no_magic_square_center_2465 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (2465 : ℤ) ^ 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp29 : Nat.Prime 29 := by decide
  simpa using no_magic_square_three_prime_center_of_check_false hp5 hp17 hp29
    checkCenterCandidate_2465

/-- Explicit literal variant of `no_magic_square_center_2465` (`2465² = 6,076,225`). -/
theorem no_magic_square_center_6076225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 6076225 := by
  intro hcen
  exact no_magic_square_center_2465 S hS (by norm_num [hcen])

/-! ## Unified Three-Split-Prime Frontier Summary -/

/-- Unified pure-kernel exclusion of the three smallest 3-split-prime center roots
`1105 = 5 × 13 × 17`, `1885 = 5 × 13 × 29`, and `2465 = 5 × 17 × 29`. -/
theorem three_split_prime_frontier_exclusions (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (1105 : ℤ) ^ 2 ∧
    S.a11 ≠ (1885 : ℤ) ^ 2 ∧
    S.a11 ≠ (2465 : ℤ) ^ 2 :=
  ⟨no_magic_square_center_1105 S hS,
   no_magic_square_center_1885 S hS,
   no_magic_square_center_2465 S hS⟩

end MagicSquared.Gaussian.Center1105Impossibility

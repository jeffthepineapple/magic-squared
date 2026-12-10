import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.Center1105Impossibility
import MagicSquared.Gaussian.UniversalPureLowerBound1000
import MagicSquared.Certificates.CheckerSoundness
import Mathlib.Tactic.NormNum

/-!
# Pure-Kernel Exclusions of Multi-Factor Split-Prime Centers up to `5124` (`P001` & `P008`)

Proves in **pure Lean kernel arithmetic (`decide`, zero `native_decide`, `VERIFIED`)**:
1. General `Ω(c) = 4` divisor-closed + inert-scaled reduction
   (`no_magic_square_dvd_inert_mul_four_prime_center_of_check_false`), covering `p³*q`, `p²*q²`,
   `p²*q*r`, and `p*q*r*s` uniformly.
2. Pure-kernel `pythagoreanAreas_<c>`, `checkCenterCandidate_<c> : checkCenterCandidate c = false`,
   and unconditional non-primitive `no_magic_square_center_<c>` across all 33 `1 (mod 4)`-only
   integers in `[1525..5124]` with `Ω(c) ≥ 3` and `ω(c) ≥ 2` (`14` in `[1525..3144]` and `19` in
   `[3145..5124]`, including `4225 = 65² = 5² × 13²` and `p³*q` centers `1625, 2125, 3625, 4625`).
-/

namespace MagicSquared.Gaussian.SmallP2QPureExclusions

open MagicSquared.Certificates
open MagicSquared.Gaussian.Center1105Impossibility
open MagicSquared.Gaussian.UniversalPureLowerBound1000

private def collectAreasState (cc p q : ℕ) (acc : List ℕ) : ℕ → ℕ × ℕ × List ℕ
  | 0 => (p, q, acc)
  | fuel + 1 =>
    if p < q then
      if p * p + q * q == cc then collectAreasState cc (p + 1) (q - 1) ((p * q) :: acc) fuel
      else if p * p + q * q < cc then collectAreasState cc (p + 1) q acc fuel
      else collectAreasState cc p (q - 1) acc fuel
    else (p, q, acc)

private theorem collectAreasLoop_eq_of_state (cc rest : ℕ) :
    ∀ (k p q : ℕ) (acc : List ℕ),
      let s := collectAreasState cc p q acc k
      collectAreasLoop cc p q acc (rest + k) = collectAreasLoop cc s.1 s.2.1 s.2.2 rest
  | 0, _, _, _ => rfl
  | k + 1, p, q, acc => by
    dsimp only [collectAreasState]; rw [Nat.add_succ]; conv_lhs => unfold collectAreasLoop
    split_ifs with h1 h2 h3
    · exact collectAreasLoop_eq_of_state cc rest k (p + 1) (q - 1) ((p * q) :: acc)
    · exact collectAreasLoop_eq_of_state cc rest k (p + 1) q acc
    · exact collectAreasLoop_eq_of_state cc rest k p (q - 1) acc
    · dsimp only; cases rest with | zero => rfl | succ r => simp [collectAreasLoop, h1]

private theorem collectAreasLoop_split {cc rest k p q p' q' : ℕ} {acc acc' : List ℕ}
    (h : collectAreasState cc p q acc k = (p', q', acc')) :
    collectAreasLoop cc p q acc (rest + k) = collectAreasLoop cc p' q' acc' rest := by
  have heq := collectAreasLoop_eq_of_state cc rest k p q acc; dsimp only at heq; rw [h] at heq; exact heq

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

/-- **Divisor-closed four-prime (`Ω(c) = 4`) + inert-factor center impossibility.** -/
theorem no_magic_square_dvd_inert_mul_four_prime_center_of_check_false {c k p q r s : ℕ}
    (hk : ∀ t : ℕ, Nat.Prime t → t ∣ k → t % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (h123 : checkCenterCandidate (p * q * r) = false)
    (h124 : checkCenterCandidate (p * q * s) = false)
    (h134 : checkCenterCandidate (p * r * s) = false)
    (h234 : checkCenterCandidate (q * r * s) = false)
    (h1234 : checkCenterCandidate (p * q * r * s) = false)
    (hdvd : c ∣ k * (p * q * r * s)) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  rcases Nat.eq_zero_or_pos c with rfl | _hc_pos
  · have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1; norm_num at hcen; omega
  · obtain ⟨R, hpos, hprim, hmag, g, _hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
    have hrdvd_c : R.r11 ∣ c := dvd_of_scale_center_sq (g := g)
      (by calc (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 = S.a11 := hscale
        _ = (c : ℤ) ^ 2 := hcen)
    have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
    have hcop_k : Nat.Coprime R.r11 k :=
      Nat.coprime_of_dvd fun t ht htR htk => hk t ht htk (hmod t ht htR)
    have hdvd4 : R.r11 ∣ p * q * r * s := hcop_k.dvd_of_dvd_mul_left (dvd_trans hrdvd_c hdvd)
    have hk1 : ∀ t : ℕ, Nat.Prime t → t ∣ 1 → t % 4 ≠ 1 := fun _ ht h1 => absurd h1 ht.not_dvd_one
    rcases hs.eq_one_or_self_of_dvd (Nat.gcd R.r11 s) (Nat.gcd_dvd_right R.r11 s) with hgs1 | hgss
    · have hd123 : R.r11 ∣ p * q * r :=
        Nat.Coprime.dvd_of_dvd_mul_left hgs1 (by rw [mul_comm]; exact hdvd4)
      exact no_magic_square_dvd_inert_mul_three_prime_center_of_check_false hk1 hp hq hr h123
        (by simpa using hd123) R.toSquare hmag rfl
    · obtain ⟨d₁, hd₁eq⟩ : s ∣ R.r11 := hgss ▸ Nat.gcd_dvd_left R.r11 s
      have hd₁_dvd : d₁ ∣ p * q * r := (mul_dvd_mul_iff_left hs.ne_zero).mp
        (by rw [← hd₁eq, mul_comm s (p * q * r)]; exact hdvd4)
      rcases hr.eq_one_or_self_of_dvd (Nat.gcd d₁ r) (Nat.gcd_dvd_right d₁ r) with hgr1 | hgrr
      · have hd₁_pq : d₁ ∣ p * q :=
          Nat.Coprime.dvd_of_dvd_mul_left hgr1 (by rw [mul_comm]; exact hd₁_dvd)
        have hd124 : R.r11 ∣ p * q * s := by
          rw [hd₁eq, mul_comm (p * q) s]; exact mul_dvd_mul_left s hd₁_pq
        exact no_magic_square_dvd_inert_mul_three_prime_center_of_check_false hk1 hp hq hs h124
          (by simpa using hd124) R.toSquare hmag rfl
      · obtain ⟨d₂, hd₂eq⟩ : r ∣ d₁ := hgrr ▸ Nat.gcd_dvd_left d₁ r
        have hd₂_pq : d₂ ∣ p * q := (mul_dvd_mul_iff_left hr.ne_zero).mp
          (by rw [← hd₂eq, mul_comm r (p * q)]; exact hd₁_dvd)
        rcases hq.eq_one_or_self_of_dvd (Nat.gcd d₂ q) (Nat.gcd_dvd_right d₂ q) with hgq1 | hgqq
        · have hd₂_p : d₂ ∣ p :=
            Nat.Coprime.dvd_of_dvd_mul_left hgq1 (by rw [mul_comm]; exact hd₂_pq)
          have hd134 : R.r11 ∣ p * r * s := by
            obtain ⟨u, hu⟩ := hd₂_p; exact ⟨u, by rw [hd₁eq, hd₂eq, hu]; ring⟩
          exact no_magic_square_dvd_inert_mul_three_prime_center_of_check_false hk1 hp hr hs h134
            (by simpa using hd134) R.toSquare hmag rfl
        · obtain ⟨d₃, hd₃eq⟩ : q ∣ d₂ := hgqq ▸ Nat.gcd_dvd_left d₂ q
          have hd₃_p : d₃ ∣ p := (mul_dvd_mul_iff_left hq.ne_zero).mp
            (by rw [← hd₃eq, mul_comm q p]; exact hd₂_pq)
          rcases hp.eq_one_or_self_of_dvd d₃ hd₃_p with hd₃1 | hd₃p
          · have hReq : R.r11 = q * r * s := by rw [hd₁eq, hd₂eq, hd₃eq, hd₃1]; ring
            exact not_magic_primitive_of_check_false R (hReq ▸ h234) hpos hprim hmag
          · have hReq : R.r11 = p * q * r * s := by rw [hd₁eq, hd₂eq, hd₃eq, hd₃p]; ring
            exact not_magic_primitive_of_check_false R (hReq ▸ h1234) hpos hprim hmag

theorem no_magic_square_four_prime_center_of_check_false {p q r s : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (h123 : checkCenterCandidate (p * q * r) = false)
    (h124 : checkCenterCandidate (p * q * s) = false)
    (h134 : checkCenterCandidate (p * r * s) = false)
    (h234 : checkCenterCandidate (q * r * s) = false)
    (h1234 : checkCenterCandidate (p * q * r * s) = false) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ ((p * q * r * s : ℕ) : ℤ) ^ 2 :=
  no_magic_square_dvd_inert_mul_four_prime_center_of_check_false (k := 1)
    (fun _ ht h1 => absurd h1 ht.not_dvd_one) hp hq hr hs h123 h124 h134 h234 h1234 (by simp)

theorem checkCenterCandidate_125 : checkCenterCandidate 125 = false := by decide

set_option maxRecDepth 10000 in
private theorem st_1525_1 : collectAreasState 2325625 1 1524 [] 1800 = (1078, 1078, [1159200, 1116300, 932292, 928200, 625128, 412500, 236652]) := by decide
theorem pythagoreanAreas_1525 : pythagoreanAreas 1525 = [1159200, 1116300, 932292, 928200, 625128, 412500, 236652] := by
  unfold pythagoreanAreas; rw [show 1525 * 1525 = 2325625 from rfl, show 1525 - 1 = 1524 from rfl, show 2 * 1525 = 1250 + 1800 from rfl, collectAreasLoop_split st_1525_1]; rfl
theorem checkCenterCandidate_1525 : checkCenterCandidate 1525 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_1525]; decide
set_option maxRecDepth 10000 in
private theorem st_1625_1 : collectAreasState 2640625 1 1624 [] 1800 = (1149, 1149, [1317792, 1290300, 1267500, 1155000, 937500, 870012, 709800, 630000, 290700, 92568]) := by decide
theorem pythagoreanAreas_1625 : pythagoreanAreas 1625 = [1317792, 1290300, 1267500, 1155000, 937500, 870012, 709800, 630000, 290700, 92568] := by
  unfold pythagoreanAreas; rw [show 1625 * 1625 = 2640625 from rfl, show 1625 - 1 = 1624 from rfl, show 2 * 1625 = 1450 + 1800 from rfl, collectAreasLoop_split st_1625_1]; rfl
theorem checkCenterCandidate_1625 : checkCenterCandidate 1625 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_1625]; decide
set_option maxRecDepth 10000 in
private theorem st_1825_1 : collectAreasState 3330625 1 1824 [] 1800 = (1282, 1298, [1650000, 1598700, 1512408, 1270152, 895272, 678300, 245700]) := by decide
set_option maxRecDepth 10000 in
private theorem st_1825_2 : collectAreasState 3330625 1282 1298 [1650000, 1598700, 1512408, 1270152, 895272, 678300, 245700] 1800 = (1290, 1290, [1650000, 1598700, 1512408, 1270152, 895272, 678300, 245700]) := by decide
theorem pythagoreanAreas_1825 : pythagoreanAreas 1825 = [1650000, 1598700, 1512408, 1270152, 895272, 678300, 245700] := by
  unfold pythagoreanAreas; rw [show 1825 * 1825 = 3330625 from rfl, show 1825 - 1 = 1824 from rfl, show 2 * 1825 = 1850 + 1800 from rfl, collectAreasLoop_split st_1825_1, show (1850 : ℕ) = 50 + 1800 from rfl, collectAreasLoop_split st_1825_2]; rfl
theorem checkCenterCandidate_1825 : checkCenterCandidate 1825 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_1825]; decide
set_option maxRecDepth 10000 in
private theorem st_2125_1 : collectAreasState 4515625 1 2124 [] 1800 = (1337, 1652, [2167500, 1875000, 1732500, 1487772, 1213800, 904800, 682500, 581532]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2125_2 : collectAreasState 4515625 1337 1652 [2167500, 1875000, 1732500, 1487772, 1213800, 904800, 682500, 581532] 1800 = (1503, 1503, [2257200, 2239188, 2167500, 1875000, 1732500, 1487772, 1213800, 904800, 682500, 581532]) := by decide
theorem pythagoreanAreas_2125 : pythagoreanAreas 2125 = [2257200, 2239188, 2167500, 1875000, 1732500, 1487772, 1213800, 904800, 682500, 581532] := by
  unfold pythagoreanAreas; rw [show 2125 * 2125 = 4515625 from rfl, show 2125 - 1 = 2124 from rfl, show 2 * 2125 = 2450 + 1800 from rfl, collectAreasLoop_split st_2125_1, show (2450 : ℕ) = 650 + 1800 from rfl, collectAreasLoop_split st_2125_2]; rfl
theorem checkCenterCandidate_2125 : checkCenterCandidate 2125 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2125]; decide
set_option maxRecDepth 10000 in
private theorem st_2225_1 : collectAreasState 4950625 1 2224 [] 1800 = (1351, 1768, [2376300, 2009700, 1950000, 1330728, 917700, 824568]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2225_2 : collectAreasState 4950625 1351 1768 [2376300, 2009700, 1950000, 1330728, 917700, 824568] 1800 = (1573, 1573, [2463912, 2376300, 2009700, 1950000, 1330728, 917700, 824568]) := by decide
theorem pythagoreanAreas_2225 : pythagoreanAreas 2225 = [2463912, 2376300, 2009700, 1950000, 1330728, 917700, 824568] := by
  unfold pythagoreanAreas; rw [show 2225 * 2225 = 4950625 from rfl, show 2225 - 1 = 2224 from rfl, show 2 * 2225 = 2650 + 1800 from rfl, collectAreasLoop_split st_2225_1, show (2650 : ℕ) = 850 + 1800 from rfl, collectAreasLoop_split st_2225_2]; rfl
theorem checkCenterCandidate_2225 : checkCenterCandidate 2225 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2225]; decide
set_option maxRecDepth 10000 in
private theorem st_2405_1 : collectAreasState 5784025 1 2404 [] 1800 = (1378, 1971, [2689128, 2649108, 2529912, 2053500, 1774500, 1695408, 1379952, 1137948, 469812, 372000]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2405_2 : collectAreasState 5784025 1378 1971 [2689128, 2649108, 2529912, 2053500, 1774500, 1695408, 1379952, 1137948, 469812, 372000] 1800 = (1701, 1701, [2871000, 2857428, 2776332, 2689128, 2649108, 2529912, 2053500, 1774500, 1695408, 1379952, 1137948, 469812, 372000]) := by decide
theorem pythagoreanAreas_2405 : pythagoreanAreas 2405 = [2871000, 2857428, 2776332, 2689128, 2649108, 2529912, 2053500, 1774500, 1695408, 1379952, 1137948, 469812, 372000] := by
  unfold pythagoreanAreas; rw [show 2405 * 2405 = 5784025 from rfl, show 2405 - 1 = 2404 from rfl, show 2 * 2405 = 3010 + 1800 from rfl, collectAreasLoop_split st_2405_1, show (3010 : ℕ) = 1210 + 1800 from rfl, collectAreasLoop_split st_2405_2]; rfl
theorem checkCenterCandidate_2405 : checkCenterCandidate 2405 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2405]; decide
set_option maxRecDepth 10000 in
private theorem st_2425_1 : collectAreasState 5880625 1 2424 [] 1800 = (1378, 1996, [2627472, 2305248, 1580712, 1106700, 531300]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2425_2 : collectAreasState 5880625 1378 1996 [2627472, 2305248, 1580712, 1106700, 531300] 1800 = (1715, 1715, [2925000, 2822700, 2627472, 2305248, 1580712, 1106700, 531300]) := by decide
theorem pythagoreanAreas_2425 : pythagoreanAreas 2425 = [2925000, 2822700, 2627472, 2305248, 1580712, 1106700, 531300] := by
  unfold pythagoreanAreas; rw [show 2425 * 2425 = 5880625 from rfl, show 2425 - 1 = 2424 from rfl, show 2 * 2425 = 3050 + 1800 from rfl, collectAreasLoop_split st_2425_1, show (3050 : ℕ) = 1250 + 1800 from rfl, collectAreasLoop_split st_2425_2]; rfl
theorem checkCenterCandidate_2425 : checkCenterCandidate 2425 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2425]; decide
set_option maxRecDepth 10000 in
private theorem st_2525_1 : collectAreasState 6375625 1 2524 [] 1800 = (1390, 2108, [2622828, 2473800, 1713768, 1237500, 535908]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2525_2 : collectAreasState 6375625 1390 2108 [2622828, 2473800, 1713768, 1237500, 535908] 1800 = (1785, 1785, [3166800, 3060300, 2622828, 2473800, 1713768, 1237500, 535908]) := by decide
theorem pythagoreanAreas_2525 : pythagoreanAreas 2525 = [3166800, 3060300, 2622828, 2473800, 1713768, 1237500, 535908] := by
  unfold pythagoreanAreas; rw [show 2525 * 2525 = 6375625 from rfl, show 2525 - 1 = 2524 from rfl, show 2 * 2525 = 3250 + 1800 from rfl, collectAreasLoop_split st_2525_1, show (3250 : ℕ) = 1450 + 1800 from rfl, collectAreasLoop_split st_2525_2]; rfl
theorem checkCenterCandidate_2525 : checkCenterCandidate 2525 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2525]; decide
set_option maxRecDepth 10000 in
private theorem st_2665_1 : collectAreasState 7102225 1 2664 [] 1800 = (1408, 2262, [3106488, 2867832, 2654652, 2521500, 2070192, 1694448, 1521000, 1207500, 194472]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2665_2 : collectAreasState 7102225 1408 2262 [3106488, 2867832, 2654652, 2521500, 2070192, 1694448, 1521000, 1207500, 194472] 1800 = (1884, 1884, [3544032, 3506412, 3409068, 3349500, 3106488, 2867832, 2654652, 2521500, 2070192, 1694448, 1521000, 1207500, 194472]) := by decide
theorem pythagoreanAreas_2665 : pythagoreanAreas 2665 = [3544032, 3506412, 3409068, 3349500, 3106488, 2867832, 2654652, 2521500, 2070192, 1694448, 1521000, 1207500, 194472] := by
  unfold pythagoreanAreas; rw [show 2665 * 2665 = 7102225 from rfl, show 2665 - 1 = 2664 from rfl, show 2 * 2665 = 3530 + 1800 from rfl, collectAreasLoop_split st_2665_1, show (3530 : ℕ) = 1730 + 1800 from rfl, collectAreasLoop_split st_2665_2]; rfl
theorem checkCenterCandidate_2665 : checkCenterCandidate 2665 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2665]; decide
set_option maxRecDepth 10000 in
private theorem st_2725_1 : collectAreasState 7425625 1 2724 [] 1800 = (1412, 2331, [2359800, 2091012, 1996008, 448800]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2725_2 : collectAreasState 7425625 1412 2331 [2359800, 2091012, 1996008, 448800] 1800 = (1927, 1927, [3663828, 3564300, 3412500, 2359800, 2091012, 1996008, 448800]) := by decide
theorem pythagoreanAreas_2725 : pythagoreanAreas 2725 = [3663828, 3564300, 3412500, 2359800, 2091012, 1996008, 448800] := by
  unfold pythagoreanAreas; rw [show 2725 * 2725 = 7425625 from rfl, show 2725 - 1 = 2724 from rfl, show 2 * 2725 = 3650 + 1800 from rfl, collectAreasLoop_split st_2725_1, show (3650 : ℕ) = 1850 + 1800 from rfl, collectAreasLoop_split st_2725_2]; rfl
theorem checkCenterCandidate_2725 : checkCenterCandidate 2725 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2725]; decide
set_option maxRecDepth 10000 in
private theorem st_2825_1 : collectAreasState 7980625 1 2824 [] 1800 = (1423, 2441, [3401700, 2954952, 2145192, 1184232, 1050000]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2825_2 : collectAreasState 7980625 1423 2441 [3401700, 2954952, 2145192, 1184232, 1050000] 1800 = (1998, 1998, [3989700, 3830700, 3401700, 2954952, 2145192, 1184232, 1050000]) := by decide
theorem pythagoreanAreas_2825 : pythagoreanAreas 2825 = [3989700, 3830700, 3401700, 2954952, 2145192, 1184232, 1050000] := by
  unfold pythagoreanAreas; rw [show 2825 * 2825 = 7980625 from rfl, show 2825 - 1 = 2824 from rfl, show 2 * 2825 = 3850 + 1800 from rfl, collectAreasLoop_split st_2825_1, show (3850 : ℕ) = 2050 + 1800 from rfl, collectAreasLoop_split st_2825_2]; rfl
theorem checkCenterCandidate_2825 : checkCenterCandidate 2825 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2825]; decide
set_option maxRecDepth 10000 in
private theorem st_2873_1 : collectAreasState 8254129 1 2872 [] 1800 = (1427, 2493, [3427320, 2930460, 2327760, 2270400, 780780]) := by decide
set_option maxRecDepth 10000 in
private theorem st_2873_2 : collectAreasState 8254129 1427 2493 [3427320, 2930460, 2327760, 2270400, 780780] 1800 = (2032, 2032, [4126920, 4045860, 3427320, 2930460, 2327760, 2270400, 780780]) := by decide
theorem pythagoreanAreas_2873 : pythagoreanAreas 2873 = [4126920, 4045860, 3427320, 2930460, 2327760, 2270400, 780780] := by
  unfold pythagoreanAreas; rw [show 2873 * 2873 = 8254129 from rfl, show 2873 - 1 = 2872 from rfl, show 2 * 2873 = 3946 + 1800 from rfl, collectAreasLoop_split st_2873_1, show (3946 : ℕ) = 2146 + 1800 from rfl, collectAreasLoop_split st_2873_2]; rfl
theorem checkCenterCandidate_2873 : checkCenterCandidate 2873 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_2873]; decide
set_option maxRecDepth 10000 in
private theorem st_3145_1 : collectAreasState 9891025 1 3144 [] 1800 = (1453, 2789, [3794868, 3034500, 2899248, 1712088, 1552500, 1494948, 1050672]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3145_2 : collectAreasState 9891025 1453 2789 [3794868, 3034500, 2899248, 1712088, 1552500, 1494948, 1050672] 1800 = (2224, 2224, [4942392, 4933500, 4747692, 4598568, 4107000, 4072992, 3794868, 3034500, 2899248, 1712088, 1552500, 1494948, 1050672]) := by decide
theorem pythagoreanAreas_3145 : pythagoreanAreas 3145 = [4942392, 4933500, 4747692, 4598568, 4107000, 4072992, 3794868, 3034500, 2899248, 1712088, 1552500, 1494948, 1050672] := by
  unfold pythagoreanAreas; rw [show 3145 * 3145 = 9891025 from rfl, show 3145 - 1 = 3144 from rfl, show 2 * 3145 = 4490 + 1800 from rfl, collectAreasLoop_split st_3145_1, show (4490 : ℕ) = 2690 + 1800 from rfl, collectAreasLoop_split st_3145_2]; rfl
theorem checkCenterCandidate_3145 : checkCenterCandidate 3145 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3145]; decide
set_option maxRecDepth 10000 in
private theorem st_3425_1 : collectAreasState 11730625 1 3424 [] 1800 = (1473, 3092, [4318272, 3153192, 2601300, 632700]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3425_2 : collectAreasState 11730625 1473 3092 [4318272, 3153192, 2601300, 632700] 1800 = (2422, 2422, [5775000, 5630700, 5420688, 4318272, 3153192, 2601300, 632700]) := by decide
theorem pythagoreanAreas_3425 : pythagoreanAreas 3425 = [5775000, 5630700, 5420688, 4318272, 3153192, 2601300, 632700] := by
  unfold pythagoreanAreas; rw [show 3425 * 3425 = 11730625 from rfl, show 3425 - 1 = 3424 from rfl, show 2 * 3425 = 5050 + 1800 from rfl, collectAreasLoop_split st_3425_1, show (5050 : ℕ) = 3250 + 1800 from rfl, collectAreasLoop_split st_3425_2]; rfl
theorem checkCenterCandidate_3425 : checkCenterCandidate 3425 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3425]; decide
set_option maxRecDepth 10000 in
private theorem st_3445_1 : collectAreasState 11868025 1 3444 [] 1800 = (1476, 3112, [4213500, 4007328, 3427452, 2831472, 1887000, 1026168, 285852]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3445_2 : collectAreasState 11868025 1476 3112 [4213500, 4007328, 3427452, 2831472, 1887000, 1026168, 285852] 1800 = (2436, 2436, [5929308, 5696652, 5610000, 5323500, 5191032, 4872588, 4213500, 4007328, 3427452, 2831472, 1887000, 1026168, 285852]) := by decide
theorem pythagoreanAreas_3445 : pythagoreanAreas 3445 = [5929308, 5696652, 5610000, 5323500, 5191032, 4872588, 4213500, 4007328, 3427452, 2831472, 1887000, 1026168, 285852] := by
  unfold pythagoreanAreas; rw [show 3445 * 3445 = 11868025 from rfl, show 3445 - 1 = 3444 from rfl, show 2 * 3445 = 5090 + 1800 from rfl, collectAreasLoop_split st_3445_1, show (5090 : ℕ) = 3290 + 1800 from rfl, collectAreasLoop_split st_3445_2]; rfl
theorem checkCenterCandidate_3445 : checkCenterCandidate 3445 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3445]; decide
set_option maxRecDepth 10000 in
private theorem st_3485_1 : collectAreasState 12145225 1 3484 [] 1800 = (1480, 3155, [4659732, 4539612, 4138068, 3108000, 2601000, 2542788, 1835652, 820572]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3485_2 : collectAreasState 12145225 1480 3155 [4659732, 4539612, 4138068, 3108000, 2601000, 2542788, 1835652, 820572] 1800 = (2464, 2464, [6006000, 5996172, 5878548, 5829708, 5043000, 4659732, 4539612, 4138068, 3108000, 2601000, 2542788, 1835652, 820572]) := by decide
theorem pythagoreanAreas_3485 : pythagoreanAreas 3485 = [6006000, 5996172, 5878548, 5829708, 5043000, 4659732, 4539612, 4138068, 3108000, 2601000, 2542788, 1835652, 820572] := by
  unfold pythagoreanAreas; rw [show 3485 * 3485 = 12145225 from rfl, show 3485 - 1 = 3484 from rfl, show 2 * 3485 = 5170 + 1800 from rfl, collectAreasLoop_split st_3485_1, show (5170 : ℕ) = 3370 + 1800 from rfl, collectAreasLoop_split st_3485_2]; rfl
theorem checkCenterCandidate_3485 : checkCenterCandidate 3485 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3485]; decide
set_option maxRecDepth 10000 in
private theorem st_3625_1 : collectAreasState 13140625 1 3624 [] 1800 = (1487, 3305, [4725192, 4329468, 3532200, 2145000, 1530000]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3625_2 : collectAreasState 13140625 1487 3305 [4725192, 4329468, 3532200, 2145000, 1530000] 1800 = (2557, 2570, [6562500, 6307500, 5705700, 5361300, 5147328, 4725192, 4329468, 3532200, 2145000, 1530000]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3625_3 : collectAreasState 13140625 2557 2570 [6562500, 6307500, 5705700, 5361300, 5147328, 4725192, 4329468, 3532200, 2145000, 1530000] 1800 = (2563, 2563, [6562500, 6307500, 5705700, 5361300, 5147328, 4725192, 4329468, 3532200, 2145000, 1530000]) := by decide
theorem pythagoreanAreas_3625 : pythagoreanAreas 3625 = [6562500, 6307500, 5705700, 5361300, 5147328, 4725192, 4329468, 3532200, 2145000, 1530000] := by
  unfold pythagoreanAreas; rw [show 3625 * 3625 = 13140625 from rfl, show 3625 - 1 = 3624 from rfl, show 2 * 3625 = 5450 + 1800 from rfl, collectAreasLoop_split st_3625_1, show (5450 : ℕ) = 3650 + 1800 from rfl, collectAreasLoop_split st_3625_2, show (3650 : ℕ) = 1850 + 1800 from rfl, collectAreasLoop_split st_3625_3]; rfl
theorem checkCenterCandidate_3625 : checkCenterCandidate 3625 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3625]; decide
set_option maxRecDepth 10000 in
private theorem st_3725_1 : collectAreasState 13875625 1 3724 [] 1800 = (1493, 3412, [4462500, 3850200, 3729768, 906948]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3725_2 : collectAreasState 13875625 1493 3412 [4462500, 3850200, 3729768, 906948] 1800 = (2575, 2691, [6660300, 6618612, 6349200, 4462500, 3850200, 3729768, 906948]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3725_3 : collectAreasState 13875625 2575 2691 [6660300, 6618612, 6349200, 4462500, 3850200, 3729768, 906948] 1800 = (2634, 2634, [6660300, 6618612, 6349200, 4462500, 3850200, 3729768, 906948]) := by decide
theorem pythagoreanAreas_3725 : pythagoreanAreas 3725 = [6660300, 6618612, 6349200, 4462500, 3850200, 3729768, 906948] := by
  unfold pythagoreanAreas; rw [show 3725 * 3725 = 13875625 from rfl, show 3725 - 1 = 3724 from rfl, show 2 * 3725 = 5650 + 1800 from rfl, collectAreasLoop_split st_3725_1, show (5650 : ℕ) = 3850 + 1800 from rfl, collectAreasLoop_split st_3725_2, show (3850 : ℕ) = 2050 + 1800 from rfl, collectAreasLoop_split st_3725_3]; rfl
theorem checkCenterCandidate_3725 : checkCenterCandidate 3725 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3725]; decide
set_option maxRecDepth 10000 in
private theorem st_3757_1 : collectAreasState 14115049 1 3756 [] 1800 = (1495, 3447, [5011260, 2697420, 1335180]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3757_2 : collectAreasState 14115049 1495 3447 [5011260, 2697420, 1335180] 1800 = (2582, 2730, [6918660, 6530160, 6498900, 5860920, 5011260, 2697420, 1335180]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3757_3 : collectAreasState 14115049 2582 2730 [6918660, 6530160, 6498900, 5860920, 5011260, 2697420, 1335180] 1800 = (2657, 2657, [6918660, 6530160, 6498900, 5860920, 5011260, 2697420, 1335180]) := by decide
theorem pythagoreanAreas_3757 : pythagoreanAreas 3757 = [6918660, 6530160, 6498900, 5860920, 5011260, 2697420, 1335180] := by
  unfold pythagoreanAreas; rw [show 3757 * 3757 = 14115049 from rfl, show 3757 - 1 = 3756 from rfl, show 2 * 3757 = 5714 + 1800 from rfl, collectAreasLoop_split st_3757_1, show (5714 : ℕ) = 3914 + 1800 from rfl, collectAreasLoop_split st_3757_2, show (3914 : ℕ) = 2114 + 1800 from rfl, collectAreasLoop_split st_3757_3]; rfl
theorem checkCenterCandidate_3757 : checkCenterCandidate 3757 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3757]; decide
set_option maxRecDepth 10000 in
private theorem st_3925_1 : collectAreasState 15405625 1 3924 [] 1800 = (1505, 3624, [5023200, 4199508, 4141032, 1096200]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3925_2 : collectAreasState 15405625 1505 3624 [5023200, 4199508, 4141032, 1096200] 1800 = (2613, 2929, [7626372, 7394700, 7012500, 5023200, 4199508, 4141032, 1096200]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3925_3 : collectAreasState 15405625 2613 2929 [7626372, 7394700, 7012500, 5023200, 4199508, 4141032, 1096200] 1800 = (2775, 2775, [7626372, 7394700, 7012500, 5023200, 4199508, 4141032, 1096200]) := by decide
theorem pythagoreanAreas_3925 : pythagoreanAreas 3925 = [7626372, 7394700, 7012500, 5023200, 4199508, 4141032, 1096200] := by
  unfold pythagoreanAreas; rw [show 3925 * 3925 = 15405625 from rfl, show 3925 - 1 = 3924 from rfl, show 2 * 3925 = 6050 + 1800 from rfl, collectAreasLoop_split st_3925_1, show (6050 : ℕ) = 4250 + 1800 from rfl, collectAreasLoop_split st_3925_2, show (4250 : ℕ) = 2450 + 1800 from rfl, collectAreasLoop_split st_3925_3]; rfl
theorem checkCenterCandidate_3925 : checkCenterCandidate 3925 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3925]; decide
set_option maxRecDepth 10000 in
private theorem st_3965_1 : collectAreasState 15721225 1 3964 [] 1800 = (1509, 3667, [5078172, 3750768, 3255000, 2788500, 1056252]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3965_2 : collectAreasState 15721225 1509 3667 [5078172, 3750768, 3255000, 2788500, 1056252] 1800 = (2623, 2974, [7780212, 7546188, 7182000, 6876408, 6274632, 5957412, 5581500, 5078172, 3750768, 3255000, 2788500, 1056252]) := by decide
set_option maxRecDepth 10000 in
private theorem st_3965_3 : collectAreasState 15721225 2623 2974 [7780212, 7546188, 7182000, 6876408, 6274632, 5957412, 5581500, 5078172, 3750768, 3255000, 2788500, 1056252] 1800 = (2804, 2804, [7836192, 7780212, 7546188, 7182000, 6876408, 6274632, 5957412, 5581500, 5078172, 3750768, 3255000, 2788500, 1056252]) := by decide
theorem pythagoreanAreas_3965 : pythagoreanAreas 3965 = [7836192, 7780212, 7546188, 7182000, 6876408, 6274632, 5957412, 5581500, 5078172, 3750768, 3255000, 2788500, 1056252] := by
  unfold pythagoreanAreas; rw [show 3965 * 3965 = 15721225 from rfl, show 3965 - 1 = 3964 from rfl, show 2 * 3965 = 6130 + 1800 from rfl, collectAreasLoop_split st_3965_1, show (6130 : ℕ) = 4330 + 1800 from rfl, collectAreasLoop_split st_3965_2, show (4330 : ℕ) = 2530 + 1800 from rfl, collectAreasLoop_split st_3965_3]; rfl
theorem checkCenterCandidate_3965 : checkCenterCandidate 3965 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_3965]; decide
set_option maxRecDepth 10000 in
private theorem st_4205_1 : collectAreasState 17682025 1 4204 [] 1800 = (1520, 3920, [2886312, 2058768, 861000]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4205_2 : collectAreasState 17682025 1520 3920 [2886312, 2058768, 861000] 1800 = (2659, 3257, [8487372, 8205948, 2886312, 2058768, 861000]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4205_3 : collectAreasState 17682025 2659 3257 [8487372, 8205948, 2886312, 2058768, 861000] 1800 = (2973, 2973, [8830500, 8688108, 8487372, 8205948, 2886312, 2058768, 861000]) := by decide
theorem pythagoreanAreas_4205 : pythagoreanAreas 4205 = [8830500, 8688108, 8487372, 8205948, 2886312, 2058768, 861000] := by
  unfold pythagoreanAreas; rw [show 4205 * 4205 = 17682025 from rfl, show 4205 - 1 = 4204 from rfl, show 2 * 4205 = 6610 + 1800 from rfl, collectAreasLoop_split st_4205_1, show (6610 : ℕ) = 4810 + 1800 from rfl, collectAreasLoop_split st_4205_2, show (4810 : ℕ) = 3010 + 1800 from rfl, collectAreasLoop_split st_4205_3]; rfl
theorem checkCenterCandidate_4205 : checkCenterCandidate 4205 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4205]; decide
set_option maxRecDepth 10000 in
private theorem st_4225_1 : collectAreasState 17850625 1 4224 [] 1800 = (1523, 3941, [4798248, 4258800, 2570700, 2427300, 1965132]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4225_2 : collectAreasState 17850625 1523 3941 [4798248, 4258800, 2570700, 2427300, 1965132] 1800 = (2666, 3278, [8722428, 8568300, 7807800, 7565712, 7485408, 6337500, 4798248, 4258800, 2570700, 2427300, 1965132]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4225_3 : collectAreasState 17850625 2666 3278 [8722428, 8568300, 7807800, 7565712, 7485408, 6337500, 4798248, 4258800, 2570700, 2427300, 1965132] 1800 = (2988, 2988, [8925000, 8722428, 8568300, 7807800, 7565712, 7485408, 6337500, 4798248, 4258800, 2570700, 2427300, 1965132]) := by decide
theorem pythagoreanAreas_4225 : pythagoreanAreas 4225 = [8925000, 8722428, 8568300, 7807800, 7565712, 7485408, 6337500, 4798248, 4258800, 2570700, 2427300, 1965132] := by
  unfold pythagoreanAreas; rw [show 4225 * 4225 = 17850625 from rfl, show 4225 - 1 = 4224 from rfl, show 2 * 4225 = 6650 + 1800 from rfl, collectAreasLoop_split st_4225_1, show (6650 : ℕ) = 4850 + 1800 from rfl, collectAreasLoop_split st_4225_2, show (4850 : ℕ) = 3050 + 1800 from rfl, collectAreasLoop_split st_4225_3]; rfl
theorem checkCenterCandidate_4225 : checkCenterCandidate 4225 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4225]; decide
set_option maxRecDepth 10000 in
private theorem st_4325_1 : collectAreasState 18705625 1 4324 [] 1800 = (1527, 4046, [5854800, 5362500, 5028072, 402132]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4325_2 : collectAreasState 18705625 1527 4046 [5854800, 5362500, 5028072, 402132] 1800 = (2679, 3395, [8978700, 8857800, 8641188, 5854800, 5362500, 5028072, 402132]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4325_3 : collectAreasState 18705625 2679 3395 [8978700, 8857800, 8641188, 5854800, 5362500, 5028072, 402132] 1800 = (3058, 3058, [8978700, 8857800, 8641188, 5854800, 5362500, 5028072, 402132]) := by decide
theorem pythagoreanAreas_4325 : pythagoreanAreas 4325 = [8978700, 8857800, 8641188, 5854800, 5362500, 5028072, 402132] := by
  unfold pythagoreanAreas; rw [show 4325 * 4325 = 18705625 from rfl, show 4325 - 1 = 4324 from rfl, show 2 * 4325 = 6850 + 1800 from rfl, collectAreasLoop_split st_4325_1, show (6850 : ℕ) = 5050 + 1800 from rfl, collectAreasLoop_split st_4325_2, show (5050 : ℕ) = 3250 + 1800 from rfl, collectAreasLoop_split st_4325_3]; rfl
theorem checkCenterCandidate_4325 : checkCenterCandidate 4325 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4325]; decide
set_option maxRecDepth 10000 in
private theorem st_4505_1 : collectAreasState 20295025 1 4504 [] 1800 = (1536, 4235, [3067428, 2397528, 1754808, 1348500]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4505_2 : collectAreasState 20295025 1536 4235 [3067428, 2397528, 1754808, 1348500] 1800 = (2709, 3600, [9741612, 9277632, 9103500, 8794500, 8427000, 7786548, 7322448, 6852768, 3067428, 2397528, 1754808, 1348500]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4505_3 : collectAreasState 20295025 2709 3600 [9741612, 9277632, 9103500, 8794500, 8427000, 7786548, 7322448, 6852768, 3067428, 2397528, 1754808, 1348500] 1800 = (3186, 3186, [10032792, 9741612, 9277632, 9103500, 8794500, 8427000, 7786548, 7322448, 6852768, 3067428, 2397528, 1754808, 1348500]) := by decide
theorem pythagoreanAreas_4505 : pythagoreanAreas 4505 = [10032792, 9741612, 9277632, 9103500, 8794500, 8427000, 7786548, 7322448, 6852768, 3067428, 2397528, 1754808, 1348500] := by
  unfold pythagoreanAreas; rw [show 4505 * 4505 = 20295025 from rfl, show 4505 - 1 = 4504 from rfl, show 2 * 4505 = 7210 + 1800 from rfl, collectAreasLoop_split st_4505_1, show (7210 : ℕ) = 5410 + 1800 from rfl, collectAreasLoop_split st_4505_2, show (5410 : ℕ) = 3610 + 1800 from rfl, collectAreasLoop_split st_4505_3]; rfl
theorem checkCenterCandidate_4505 : checkCenterCandidate 4505 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4505]; decide
set_option maxRecDepth 10000 in
private theorem st_4525_1 : collectAreasState 20475625 1 4524 [] 1800 = (1536, 4256, [5503848, 3580212, 2137500]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4525_2 : collectAreasState 20475625 1536 4256 [5503848, 3580212, 2137500] 1800 = (2707, 3625, [9013200, 7184892, 5503848, 3580212, 2137500]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4525_3 : collectAreasState 20475625 2707 3625 [9013200, 7184892, 5503848, 3580212, 2137500] 1800 = (3200, 3200, [10210200, 9828300, 9013200, 7184892, 5503848, 3580212, 2137500]) := by decide
theorem pythagoreanAreas_4525 : pythagoreanAreas 4525 = [10210200, 9828300, 9013200, 7184892, 5503848, 3580212, 2137500] := by
  unfold pythagoreanAreas; rw [show 4525 * 4525 = 20475625 from rfl, show 4525 - 1 = 4524 from rfl, show 2 * 4525 = 7250 + 1800 from rfl, collectAreasLoop_split st_4525_1, show (7250 : ℕ) = 5450 + 1800 from rfl, collectAreasLoop_split st_4525_2, show (5450 : ℕ) = 3650 + 1800 from rfl, collectAreasLoop_split st_4525_3]; rfl
theorem checkCenterCandidate_4525 : checkCenterCandidate 4525 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4525]; decide
set_option maxRecDepth 10000 in
private theorem st_4625_1 : collectAreasState 21390625 1 4624 [] 1800 = (1542, 4360, [6562500, 6270000, 5749800, 993300, 628728]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4625_2 : collectAreasState 21390625 1542 4360 [6562500, 6270000, 5749800, 993300, 628728] 1800 = (2723, 3738, [10073700, 9945000, 7047612, 6562500, 6270000, 5749800, 993300, 628728]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4625_3 : collectAreasState 21390625 2723 3738 [10073700, 9945000, 7047612, 6562500, 6270000, 5749800, 993300, 628728] 1800 = (3270, 3270, [10501248, 10267500, 10073700, 9945000, 7047612, 6562500, 6270000, 5749800, 993300, 628728]) := by decide
theorem pythagoreanAreas_4625 : pythagoreanAreas 4625 = [10501248, 10267500, 10073700, 9945000, 7047612, 6562500, 6270000, 5749800, 993300, 628728] := by
  unfold pythagoreanAreas; rw [show 4625 * 4625 = 21390625 from rfl, show 4625 - 1 = 4624 from rfl, show 2 * 4625 = 7450 + 1800 from rfl, collectAreasLoop_split st_4625_1, show (7450 : ℕ) = 5650 + 1800 from rfl, collectAreasLoop_split st_4625_2, show (5650 : ℕ) = 3850 + 1800 from rfl, collectAreasLoop_split st_4625_3]; rfl
theorem checkCenterCandidate_4625 : checkCenterCandidate 4625 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4625]; decide
set_option maxRecDepth 10000 in
private theorem st_4745_1 : collectAreasState 22515025 1 4744 [] 1800 = (1548, 4485, [6772500, 6736488, 5371632, 4585308, 4071672, 1660932]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4745_2 : collectAreasState 22515025 1548 4485 [6772500, 6736488, 5371632, 4585308, 4071672, 1660932] 1800 = (2741, 3873, [10529088, 9847992, 9075552, 8935500, 7993500, 6772500, 6736488, 5371632, 4585308, 4071672, 1660932]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4745_3 : collectAreasState 22515025 2741 3873 [10529088, 9847992, 9075552, 8935500, 7993500, 6772500, 6736488, 5371632, 4585308, 4071672, 1660932] 1800 = (3355, 3355, [11154000, 10807212, 10529088, 9847992, 9075552, 8935500, 7993500, 6772500, 6736488, 5371632, 4585308, 4071672, 1660932]) := by decide
theorem pythagoreanAreas_4745 : pythagoreanAreas 4745 = [11154000, 10807212, 10529088, 9847992, 9075552, 8935500, 7993500, 6772500, 6736488, 5371632, 4585308, 4071672, 1660932] := by
  unfold pythagoreanAreas; rw [show 4745 * 4745 = 22515025 from rfl, show 4745 - 1 = 4744 from rfl, show 2 * 4745 = 7690 + 1800 from rfl, collectAreasLoop_split st_4745_1, show (7690 : ℕ) = 5890 + 1800 from rfl, collectAreasLoop_split st_4745_2, show (5890 : ℕ) = 4090 + 1800 from rfl, collectAreasLoop_split st_4745_3]; rfl
theorem checkCenterCandidate_4745 : checkCenterCandidate 4745 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4745]; decide
set_option maxRecDepth 10000 in
private theorem st_4825_1 : collectAreasState 23280625 1 4824 [] 1800 = (1549, 4569, [6257832, 5185488, 2966700]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4825_2 : collectAreasState 23280625 1549 4569 [6257832, 5185488, 2966700] 1800 = (2748, 3966, [9975000, 8552700, 6257832, 5185488, 2966700]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4825_3 : collectAreasState 23280625 2748 3966 [9975000, 8552700, 6257832, 5185488, 2966700] 1800 = (3412, 3412, [11636352, 11174700, 9975000, 8552700, 6257832, 5185488, 2966700]) := by decide
theorem pythagoreanAreas_4825 : pythagoreanAreas 4825 = [11636352, 11174700, 9975000, 8552700, 6257832, 5185488, 2966700] := by
  unfold pythagoreanAreas; rw [show 4825 * 4825 = 23280625 from rfl, show 4825 - 1 = 4824 from rfl, show 2 * 4825 = 7850 + 1800 from rfl, collectAreasLoop_split st_4825_1, show (7850 : ℕ) = 6050 + 1800 from rfl, collectAreasLoop_split st_4825_2, show (6050 : ℕ) = 4250 + 1800 from rfl, collectAreasLoop_split st_4825_3]; rfl
theorem checkCenterCandidate_4825 : checkCenterCandidate 4825 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4825]; decide
set_option maxRecDepth 10000 in
private theorem st_4901_1 : collectAreasState 24019801 1 4900 [] 1800 = (1552, 4649, [685860, 485100]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4901_2 : collectAreasState 24019801 1552 4649 [685860, 485100] 1800 = (2758, 4052, [8862360, 8527740, 8030880, 685860, 485100]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4901_3 : collectAreasState 24019801 2758 4052 [8862360, 8527740, 8030880, 685860, 485100] 1800 = (3466, 3466, [12009480, 11995620, 8862360, 8527740, 8030880, 685860, 485100]) := by decide
theorem pythagoreanAreas_4901 : pythagoreanAreas 4901 = [12009480, 11995620, 8862360, 8527740, 8030880, 685860, 485100] := by
  unfold pythagoreanAreas; rw [show 4901 * 4901 = 24019801 from rfl, show 4901 - 1 = 4900 from rfl, show 2 * 4901 = 8002 + 1800 from rfl, collectAreasLoop_split st_4901_1, show (8002 : ℕ) = 6202 + 1800 from rfl, collectAreasLoop_split st_4901_2, show (6202 : ℕ) = 4402 + 1800 from rfl, collectAreasLoop_split st_4901_3]; rfl
theorem checkCenterCandidate_4901 : checkCenterCandidate 4901 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4901]; decide
set_option maxRecDepth 10000 in
private theorem st_4925_1 : collectAreasState 24255625 1 4924 [] 1800 = (1553, 4673, [6519912, 3412500, 3379068]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4925_2 : collectAreasState 24255625 1553 4673 [6519912, 3412500, 3379068] 1800 = (2760, 4078, [10216800, 9133908, 6519912, 3412500, 3379068]) := by decide
set_option maxRecDepth 10000 in
private theorem st_4925_3 : collectAreasState 24255625 2760 4078 [10216800, 9133908, 6519912, 3412500, 3379068] 1800 = (3483, 3483, [12127800, 11642700, 10216800, 9133908, 6519912, 3412500, 3379068]) := by decide
theorem pythagoreanAreas_4925 : pythagoreanAreas 4925 = [12127800, 11642700, 10216800, 9133908, 6519912, 3412500, 3379068] := by
  unfold pythagoreanAreas; rw [show 4925 * 4925 = 24255625 from rfl, show 4925 - 1 = 4924 from rfl, show 2 * 4925 = 8050 + 1800 from rfl, collectAreasLoop_split st_4925_1, show (8050 : ℕ) = 6250 + 1800 from rfl, collectAreasLoop_split st_4925_2, show (6250 : ℕ) = 4450 + 1800 from rfl, collectAreasLoop_split st_4925_3]; rfl
theorem checkCenterCandidate_4925 : checkCenterCandidate 4925 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_4925]; decide

def splitCandidates1525To3144 : List ℕ := [1525, 1625, 1825, 1885, 2125, 2225, 2405, 2425, 2465, 2525, 2665, 2725, 2825, 2873]
def splitCandidates3145To5124 : List ℕ := [3145, 3425, 3445, 3485, 3625, 3725, 3757, 3925, 3965, 4205, 4225, 4325, 4505, 4525, 4625, 4745, 4825, 4901, 4925]
def splitCandidates1525To5124 : List ℕ := splitCandidates1525To3144 ++ splitCandidates3145To5124

theorem checkCenterCandidate_false_of_mem_1525_3144 {r : ℕ} (hr : r ∈ splitCandidates1525To3144) :
    checkCenterCandidate r = false := by
  simp only [splitCandidates1525To3144, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCenterCandidate_1525
  · exact checkCenterCandidate_1625
  · exact checkCenterCandidate_1825
  · exact checkCenterCandidate_1885
  · exact checkCenterCandidate_2125
  · exact checkCenterCandidate_2225
  · exact checkCenterCandidate_2405
  · exact checkCenterCandidate_2425
  · exact checkCenterCandidate_2465
  · exact checkCenterCandidate_2525
  · exact checkCenterCandidate_2665
  · exact checkCenterCandidate_2725
  · exact checkCenterCandidate_2825
  · exact checkCenterCandidate_2873

theorem checkCenterCandidate_false_of_mem_3145_5124 {r : ℕ} (hr : r ∈ splitCandidates3145To5124) :
    checkCenterCandidate r = false := by
  simp only [splitCandidates3145To5124, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCenterCandidate_3145
  · exact checkCenterCandidate_3425
  · exact checkCenterCandidate_3445
  · exact checkCenterCandidate_3485
  · exact checkCenterCandidate_3625
  · exact checkCenterCandidate_3725
  · exact checkCenterCandidate_3757
  · exact checkCenterCandidate_3925
  · exact checkCenterCandidate_3965
  · exact checkCenterCandidate_4205
  · exact checkCenterCandidate_4225
  · exact checkCenterCandidate_4325
  · exact checkCenterCandidate_4505
  · exact checkCenterCandidate_4525
  · exact checkCenterCandidate_4625
  · exact checkCenterCandidate_4745
  · exact checkCenterCandidate_4825
  · exact checkCenterCandidate_4901
  · exact checkCenterCandidate_4925

theorem checkCenterCandidate_false_of_mem_1525_5124 {r : ℕ} (hr : r ∈ splitCandidates1525To5124) :
    checkCenterCandidate r = false :=
  (List.mem_append.mp hr).elim checkCenterCandidate_false_of_mem_1525_3144
    checkCenterCandidate_false_of_mem_3145_5124

set_option maxRecDepth 3000 in
private theorem hp_5 : Nat.Prime 5 := by decide
set_option maxRecDepth 3000 in
private theorem hp_13 : Nat.Prime 13 := by decide
set_option maxRecDepth 3000 in
private theorem hp_17 : Nat.Prime 17 := by decide
set_option maxRecDepth 3000 in
private theorem hp_29 : Nat.Prime 29 := by decide
set_option maxRecDepth 3000 in
private theorem hp_37 : Nat.Prime 37 := by decide
set_option maxRecDepth 3000 in
private theorem hp_41 : Nat.Prime 41 := by decide
set_option maxRecDepth 3000 in
private theorem hp_53 : Nat.Prime 53 := by decide
set_option maxRecDepth 3000 in
private theorem hp_61 : Nat.Prime 61 := by decide
set_option maxRecDepth 3000 in
private theorem hp_73 : Nat.Prime 73 := by decide
set_option maxRecDepth 3000 in
private theorem hp_89 : Nat.Prime 89 := by decide
set_option maxRecDepth 3000 in
private theorem hp_97 : Nat.Prime 97 := by decide
set_option maxRecDepth 3000 in
private theorem hp_101 : Nat.Prime 101 := by decide
set_option maxRecDepth 3000 in
private theorem hp_109 : Nat.Prime 109 := by decide
set_option maxRecDepth 3000 in
private theorem hp_113 : Nat.Prime 113 := by decide
set_option maxRecDepth 3000 in
private theorem hp_137 : Nat.Prime 137 := by decide
set_option maxRecDepth 3000 in
private theorem hp_149 : Nat.Prime 149 := by decide
set_option maxRecDepth 3000 in
private theorem hp_157 : Nat.Prime 157 := by decide
set_option maxRecDepth 3000 in
private theorem hp_173 : Nat.Prime 173 := by decide
set_option maxRecDepth 3000 in
private theorem hp_181 : Nat.Prime 181 := by decide
set_option maxRecDepth 3000 in
private theorem hp_193 : Nat.Prime 193 := by decide
set_option maxRecDepth 3000 in
private theorem hp_197 : Nat.Prime 197 := by decide

theorem no_magic_square_center_1525 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (1525 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_61 checkCenterCandidate_1525
theorem no_magic_square_center_1625 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (1625 : ℤ) ^ 2 :=
  by simpa using no_magic_square_four_prime_center_of_check_false hp_5 hp_5 hp_5 hp_13
      checkCenterCandidate_125 checkCenterCandidate_325 checkCenterCandidate_325
      checkCenterCandidate_325 checkCenterCandidate_1625
theorem no_magic_square_center_1825 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (1825 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_73 checkCenterCandidate_1825
theorem no_magic_square_center_2125 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2125 : ℤ) ^ 2 :=
  by simpa using no_magic_square_four_prime_center_of_check_false hp_5 hp_5 hp_5 hp_17
      checkCenterCandidate_125 checkCenterCandidate_425 checkCenterCandidate_425
      checkCenterCandidate_425 checkCenterCandidate_2125
theorem no_magic_square_center_2225 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2225 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_89 checkCenterCandidate_2225
theorem no_magic_square_center_2405 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2405 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_13 hp_37 checkCenterCandidate_2405
theorem no_magic_square_center_2425 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2425 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_97 checkCenterCandidate_2425
theorem no_magic_square_center_2525 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2525 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_101 checkCenterCandidate_2525
theorem no_magic_square_center_2665 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2665 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_13 hp_41 checkCenterCandidate_2665
theorem no_magic_square_center_2725 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2725 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_109 checkCenterCandidate_2725
theorem no_magic_square_center_2825 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2825 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_113 checkCenterCandidate_2825
theorem no_magic_square_center_2873 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (2873 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_13 hp_13 hp_17 checkCenterCandidate_2873
theorem no_magic_square_center_3145 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3145 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_17 hp_37 checkCenterCandidate_3145
theorem no_magic_square_center_3425 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3425 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_137 checkCenterCandidate_3425
theorem no_magic_square_center_3445 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3445 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_13 hp_53 checkCenterCandidate_3445
theorem no_magic_square_center_3485 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3485 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_17 hp_41 checkCenterCandidate_3485
theorem no_magic_square_center_3625 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3625 : ℤ) ^ 2 :=
  by simpa using no_magic_square_four_prime_center_of_check_false hp_5 hp_5 hp_5 hp_29
      checkCenterCandidate_125 checkCenterCandidate_725 checkCenterCandidate_725
      checkCenterCandidate_725 checkCenterCandidate_3625
theorem no_magic_square_center_3725 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3725 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_149 checkCenterCandidate_3725
theorem no_magic_square_center_3757 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3757 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_13 hp_17 hp_17 checkCenterCandidate_3757
theorem no_magic_square_center_3925 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3925 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_157 checkCenterCandidate_3925
theorem no_magic_square_center_3965 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (3965 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_13 hp_61 checkCenterCandidate_3965
theorem no_magic_square_center_4205 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4205 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_29 hp_29 checkCenterCandidate_4205
theorem no_magic_square_center_4225 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4225 : ℤ) ^ 2 :=
  by simpa using no_magic_square_four_prime_center_of_check_false hp_5 hp_5 hp_13 hp_13
      checkCenterCandidate_325 checkCenterCandidate_325 checkCenterCandidate_845
      checkCenterCandidate_845 checkCenterCandidate_4225
theorem no_magic_square_center_4325 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4325 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_173 checkCenterCandidate_4325
theorem no_magic_square_center_4505 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4505 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_17 hp_53 checkCenterCandidate_4505
theorem no_magic_square_center_4525 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4525 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_181 checkCenterCandidate_4525
theorem no_magic_square_center_4625 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4625 : ℤ) ^ 2 :=
  by simpa using no_magic_square_four_prime_center_of_check_false hp_5 hp_5 hp_5 hp_37
      checkCenterCandidate_125 checkCenterCandidate_925 checkCenterCandidate_925
      checkCenterCandidate_925 checkCenterCandidate_4625
theorem no_magic_square_center_4745 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4745 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_13 hp_73 checkCenterCandidate_4745
theorem no_magic_square_center_4825 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4825 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_193 checkCenterCandidate_4825
theorem no_magic_square_center_4901 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4901 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_13 hp_13 hp_29 checkCenterCandidate_4901
theorem no_magic_square_center_4925 : ∀ S, IsMagicSquareOfSquares S → S.a11 ≠ (4925 : ℤ) ^ 2 :=
  by simpa using no_magic_square_three_prime_center_of_check_false hp_5 hp_5 hp_197 checkCenterCandidate_4925

theorem no_magic_square_center_of_mem_1525_5124 {r : ℕ} (hr : r ∈ splitCandidates1525To5124) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (r : ℤ) ^ 2 := by
  rcases List.mem_append.mp hr with hlo | hhi
  · simp only [splitCandidates1525To3144, List.mem_cons, List.not_mem_nil, or_false] at hlo
    rcases hlo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_magic_square_center_1525
    · exact no_magic_square_center_1625
    · exact no_magic_square_center_1825
    · exact no_magic_square_center_1885
    · exact no_magic_square_center_2125
    · exact no_magic_square_center_2225
    · exact no_magic_square_center_2405
    · exact no_magic_square_center_2425
    · exact no_magic_square_center_2465
    · exact no_magic_square_center_2525
    · exact no_magic_square_center_2665
    · exact no_magic_square_center_2725
    · exact no_magic_square_center_2825
    · exact no_magic_square_center_2873
  · simp only [splitCandidates3145To5124, List.mem_cons, List.not_mem_nil, or_false] at hhi
    rcases hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_magic_square_center_3145
    · exact no_magic_square_center_3425
    · exact no_magic_square_center_3445
    · exact no_magic_square_center_3485
    · exact no_magic_square_center_3625
    · exact no_magic_square_center_3725
    · exact no_magic_square_center_3757
    · exact no_magic_square_center_3925
    · exact no_magic_square_center_3965
    · exact no_magic_square_center_4205
    · exact no_magic_square_center_4225
    · exact no_magic_square_center_4325
    · exact no_magic_square_center_4505
    · exact no_magic_square_center_4525
    · exact no_magic_square_center_4625
    · exact no_magic_square_center_4745
    · exact no_magic_square_center_4825
    · exact no_magic_square_center_4901
    · exact no_magic_square_center_4925

end MagicSquared.Gaussian.SmallP2QPureExclusions

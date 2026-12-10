import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.AffineInvariance
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Ultrametric
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.Center325Impossibility
import MagicSquared.Gaussian.Center1105Impossibility
import MagicSquared.Gaussian.UniversalPureLowerBound1000
import MagicSquared.Descent.FermatDiffFourth
import MagicSquared.Literature.MorgensternBremnerParam
import MagicSquared.Geometry.MissingCornerAndEdgeOrbits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Edge-Missing 8-of-9 Magic Square Obstructions, Scaling Descent, and Pure Lower Bounds

For any **Edge-Missing 8-of-9** magic square `S` (`IsEightOfNineMissingAt S p` with `p ∈ edgeOrbit`,
canonically `p = (2, 1)` where `a21 = C - u - v` is the sole non-square entry and `S.a11 = c ^ 2`):

1. **Transpose & Shear Duality with Boyer's Magic Hourglass (`Section 1`)**:
   - Even weakening to **Opposite-Edge-Missing 7-of-9** (`IsOppEdgeMissingSevenSquares S`, requiring
     only `[a00, a02, a10, a11, a12, a20, a22]` to be positive squares), `S.transpose` satisfies
     `IsHourglassSevenSquares S.transpose` (`oppEdgeMissing_iff_transpose_hourglass`), and the step
     shear `lucasSquare C (u - v) v` also satisfies `IsHourglassSevenSquares`.
   - Consequently, the three square lines of steps `u`, `v`, `u - v` yield three pairwise distinct
     Pythagorean pairs on `c` with `p₃ * q₃ = p₁ * q₁ + p₂ * q₂` (`HasThreePythagoreanSum c`).
2. **Inert & Even `r ^ 2` Scaling Descent (`Section 2`)**:
   - Every prime `r` with `r = 2` or `r % 4 = 3` dividing `c` divides the roots of the four corners,
     hence `r ^ 2` divides `C`, `u`, `v`, and **all 9 entries** of `S` (including `a21 = 2 * C - a01`),
     descending `S` to center `(c / r) ^ 2` while preserving `IsEightOfNineMissingAt`!
   - On `HasThreePythagoreanSum c`, stripping all `r = 2` and `r % 4 = 3` factors produces `c₀ ∣ c`
     whose prime divisors are all `≡ 1 (mod 4)` (`strip_inert_three_pythagorean_sum`).
3. **Prime-Power, Semiprime (`FermatDiffFourth`), and Pure `1524 < c` Bounds (`Sections 3–4`)**:
   - **Prime powers (`c ∣ k * p ^ m`, `c = 2 ^ a * m * p ^ k`)**: impossible via `Ultrametric` +
     `prime_mod_four_eq_one_pythagorean_unique_of_vp`.
   - **Semiprimes (`c ∣ k * (p * q)`, `c = 2 ^ a * m * p * q`)**: impossible via `twoPrimeAreas`
     linear-factor cancellation, coprime lowest-terms matching, and `FermatDiffFourth.not_fermat_diff_42`.
   - **Bremner's `c = 425` & Pure-Kernel `1524 < c` (`S.a11 ≥ 2,325,625`, `M ≥ 6,976,875`)**:
     all 9 multi-factor `1 (mod 4)`-only centers `≤ 1524` (plus `1885, 2465`) have sum-free
     `pythagoreanAreas`, ruling out every `c ≤ 1524` (zero `native_decide`) for Edge-Missing 8-of-9,
     Opposite-Edge-Missing 7-of-9, and Boyer's Hourglass 7-of-9 magic squares simultaneously!
-/

namespace MagicSquared.Descent.EdgeMissingEightOfNineObstructions

open MagicSquared.Ultrametric
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Descent.FermatDiffFourth
open MagicSquared.Literature.MorgensternBremnerParam
open MagicSquared.Geometry.MissingCornerAndEdgeOrbits

/-! ### Section 1: Edge-Missing 8-of-9, Opp-Edge-Missing 7-of-9, and Three-Triangle Sum Duality -/

/-- Opposite-edge-missing `7-of-9` predicate: all 7 entries outside `{a01, a21}` are positive squares. -/
def IsOppEdgeMissingSevenSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧ IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧
  IsPosSquare S.a12 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a22

/-- Canonical `(2, 1)`-edge-missing `8-of-9` square predicate: all 8 entries except `a21` are positive squares. -/
def IsEdgeMissingEightSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧ IsPosSquare S.a10 ∧
  IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a22

/-- Three-triangle Pythagorean area-sum predicate on hypotenuse `c`. -/
def HasThreePythagoreanSum (c : ℕ) : Prop :=
  ∃ p₁ q₁ p₂ q₂ p₃ q₃ : ℕ,
    (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
    (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
    (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
    p₁ * q₁ ≠ p₂ * q₂ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂

theorem isOppEdgeMissing_of_isEdgeMissing {S : Square3x3} (h : IsEdgeMissingEightSquares S) :
    IsOppEdgeMissingSevenSquares S :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Exact transpose duality between `IsOppEdgeMissingSevenSquares S` and Boyer's
`IsHourglassSevenSquares S.transpose`. -/
theorem oppEdgeMissing_iff_transpose_hourglass (S : Square3x3) :
    IsOppEdgeMissingSevenSquares S ↔ IsHourglassSevenSquares S.transpose := by
  unfold IsOppEdgeMissingSevenSquares IsHourglassSevenSquares Square3x3.transpose
  dsimp only; tauto

/-- Step-shear duality: for any `IsOppEdgeMissingSevenSquares (lucasSquare C u v)`, the sheared
Lucas square `lucasSquare C (u - v) v` satisfies `IsHourglassSevenSquares` with the same center `C`. -/
theorem edgeMissing_shear_to_hourglass (C u v : ℤ)
    (h : IsOppEdgeMissingSevenSquares (lucasSquare C u v)) :
    IsHourglassSevenSquares (lucasSquare C (u - v) v) := by
  rcases h with ⟨h00, h02, h10, h11, h12, h20, h22⟩
  unfold IsHourglassSevenSquares
  dsimp only [lucasSquare] at *
  refine ⟨?_, ?_, h02, h11, h20, ?_, ?_⟩
  · convert h12 using 1; ring
  · convert h22 using 1; ring
  · convert h00 using 1; ring
  · convert h10 using 1; ring

/-- Every `IsOppEdgeMissingSevenSquares` magic square with `AllDistinct` and center `c ^ 2` (`0 < c`)
yields `HasThreePythagoreanSum c`. -/
theorem oppEdgeMissing_gives_three_pythagorean_sum (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hopp : IsOppEdgeMissingSevenSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    HasThreePythagoreanSum c := by
  rcases hM with ⟨M, hmagic⟩
  have hMt : ∃ M : ℤ, IsMagicSum S.transpose M := ⟨M, transpose_preserves_magicSum S M hmagic⟩
  have hdt : AllDistinct S.transpose := (transpose_toList_perm S).nodup_iff.mpr hd
  have hhgt : IsHourglassSevenSquares S.transpose := (oppEdgeMissing_iff_transpose_hourglass S).mp hopp
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, h1, h2, h3, ⟨hne12, _, _⟩, hsum⟩ :=
    hourglass_gives_three_pythagorean_sum S.transpose hMt hdt hhgt c hc hcen
  exact ⟨p₁, q₁, p₂, q₂, p₃, q₃, h1, h2, h3, hne12, hsum⟩

/-- Every `IsEightOfNineMissingAt S (2, 1)` satisfies `IsEdgeMissingEightSquares S`. -/
theorem isEdgeMissing_of_eightOfNine_21 {S : Square3x3} (h : IsEightOfNineMissingAt S (2, 1)) :
    (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ IsEdgeMissingEightSquares S := by
  rcases h with ⟨hM, hd, hsq, _⟩
  exact ⟨hM, hd, hsq (0, 0) (by decide), hsq (0, 1) (by decide), hsq (0, 2) (by decide),
    hsq (1, 0) (by decide), hsq (1, 1) (by decide), hsq (1, 2) (by decide),
    hsq (2, 0) (by decide), hsq (2, 2) (by decide)⟩

private theorem edgeOrbit_props (p : CellPos) (hp : p ∈ edgeOrbit) :
    (1, 1) ≠ p ∧ ∃ g : D4Sym, g.actPos p = (2, 1) := by
  have h : (1, 1) ≠ p ∧ ∃ g ∈ allD4, g.actPos p = (2, 1) := by revert p hp; decide
  exact ⟨h.1, by rcases h.2 with ⟨g, _, hg⟩; exact ⟨g, hg⟩⟩

/-- `D₄` reduction of any edge-orbit 8-of-9 magic square (`p ∈ edgeOrbit`) to `(2, 1)` preserving `a11`. -/
theorem eightOfNine_edgeOrbit_to_21 {S : Square3x3} {p : CellPos}
    (hp : p ∈ edgeOrbit) (hS : IsEightOfNineMissingAt S p) :
    ∃ T : Square3x3, T.a11 = S.a11 ∧ IsEightOfNineMissingAt T (2, 1) := by
  obtain ⟨_, g, hg⟩ := edgeOrbit_props p hp
  have hmem : g.actSquare S ∈ d4Orbit S := (mem_d4Orbit_iff_exists_d4Sym S _).mpr ⟨g, rfl⟩
  have himg := actSquare_isMagicMissingSquaresAt g ((isEightOfNineMissingAt_iff S p).mp hS)
  rw [Finset.image_singleton, hg, ← isEightOfNineMissingAt_iff] at himg
  exact ⟨g.actSquare S, d4Orbit_a11_eq hmem, himg⟩

/-- Every Edge-Missing 8-of-9 magic square (`p ∈ edgeOrbit`) with `S.a11 = c ^ 2` (`0 < c`) yields
`HasThreePythagoreanSum c`. -/
theorem eightOfNine_edgeOrbit_gives_three_pythagorean_sum {S : Square3x3} {p : CellPos}
    (hp : p ∈ edgeOrbit) (hS : IsEightOfNineMissingAt S p)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    HasThreePythagoreanSum c := by
  obtain ⟨T, hTa11, hT⟩ := eightOfNine_edgeOrbit_to_21 hp hS
  obtain ⟨hM, hd, hedge⟩ := isEdgeMissing_of_eightOfNine_21 hT
  exact oppEdgeMissing_gives_three_pythagorean_sum T hM hd
    (isOppEdgeMissing_of_isEdgeMissing hedge) c hc (hTa11.trans hcen)

/-! ### Section 2: Inert & Even Prime `r ^ 2` Entry Divisibility and Scaling Descent -/

private theorem inert_or_two_dvd_ap_squares {r : ℕ} (hr : Nat.Prime r) (hi : r = 2 ∨ r % 4 = 3)
    {a b : ℤ} {c : ℕ} (ha : IsPosSquare a) (hb : IsPosSquare b)
    (hap : a + b = 2 * (c : ℤ) ^ 2) (hrc : r ∣ c) :
    (r : ℤ) ^ 2 ∣ a ∧ (r : ℤ) ^ 2 ∣ b := by
  rcases ha with ⟨_, x, rfl⟩
  rcases hb with ⟨_, z, rfl⟩
  have hrcZ : (r : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr hrc
  have hlegs : (r : ℤ) ∣ x ∧ (r : ℤ) ∣ z := by
    rcases hi with rfl | hr3
    · exact even_center_dvd_legs x c z hap (by simpa using hrcZ)
    · exact prime_three_mod_four_dvd_three_ap_legs hr hr3 x c z hap hrcZ
  exact ⟨pow_dvd_pow_of_dvd hlegs.1 2, pow_dvd_pow_of_dvd hlegs.2 2⟩

/-- **Inert/even `r ^ 2` entry divisibility & scaling descent**: In any magic square `S` with
`S.a11 = c ^ 2` whose four corners `a00, a02, a20, a22` are positive squares, every prime `r`
(`r = 2` or `r % 4 = 3`) dividing `c` has `r ^ 2` dividing **all 9 entries** of `S` (including
`a21` and `a01`), descending `S` to `S'` (`S = S'.scale (r ^ 2)`) with center `(c / r) ^ 2` and
identical entry-wise squareness. -/
theorem corner_squares_inert_prime_sq_descent {S : Square3x3} {c r : ℕ}
    (hM : ∃ M : ℤ, IsMagicSum S M) (hcen : S.a11 = (c : ℤ) ^ 2)
    (hcorners : IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a22)
    (hr : Nat.Prime r) (hi : r = 2 ∨ r % 4 = 3) (hrc : r ∣ c) :
    (∀ x ∈ S.toList, ((r : ℤ) ^ 2) ∣ x) ∧
    ∃ S' : Square3x3,
      S = S'.scale ((r : ℤ) ^ 2) ∧ (∃ M' : ℤ, IsMagicSum S' M') ∧
      (AllDistinct S → AllDistinct S') ∧ S'.a11 = ((c / r : ℕ) : ℤ) ^ 2 ∧
      (∀ i j : Fin 3, IsPosSquare (S'.entry i j) ↔ IsPosSquare (S.entry i j)) := by
  rcases hM with ⟨M, hmagic⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hmagic).2
  set C := S.a11; set u := S.a22 - S.a11; set v := S.a20 - S.a11
  have hap1 : S.a00 + S.a22 = 2 * (c : ℤ) ^ 2 := by
    have := (lucas_arithmetic_progressions C u v).1; rw [← hS] at this; linarith
  have hap2 : S.a02 + S.a20 = 2 * (c : ℤ) ^ 2 := by
    have := (lucas_arithmetic_progressions C u v).2.1; rw [← hS] at this; linarith
  obtain ⟨_, d22⟩ := inert_or_two_dvd_ap_squares hr hi hcorners.1 hcorners.2.2.2 hap1 hrc
  obtain ⟨_, d20⟩ := inert_or_two_dvd_ap_squares hr hi hcorners.2.1 hcorners.2.2.1 hap2 hrc
  have dC : ((r : ℤ) ^ 2) ∣ C := by
    rw [hcen]; exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hrc) 2
  have du : ((r : ℤ) ^ 2) ∣ u := by
    have hd : ((r : ℤ) ^ 2) ∣ C + u := by
      have : S.a22 = C + u := by rw [hS]; rfl
      rwa [← this]
    exact (dvd_add_right dC).mp hd
  have dv : ((r : ℤ) ^ 2) ∣ v := by
    have hd : ((r : ℤ) ^ 2) ∣ C + v := by
      have : S.a20 = C + v := by rw [hS]; rfl
      rwa [← this]
    exact (dvd_add_right dC).mp hd
  obtain ⟨u', hu'⟩ := du; obtain ⟨v', hv'⟩ := dv
  let C' : ℤ := ((c / r : ℕ) : ℤ) ^ 2
  have hC' : C = ((r : ℤ) ^ 2) * C' := by
    dsimp [C']; have hmul : r * (c / r) = c := Nat.mul_div_cancel' hrc
    calc C = (c : ℤ) ^ 2 := hcen
      _ = ((r * (c / r) : ℕ) : ℤ) ^ 2 := by rw [hmul]
      _ = ((r : ℤ) ^ 2) * ((c / r : ℕ) : ℤ) ^ 2 := by push_cast; ring
  let S' := lucasSquare C' u' v'
  have hscale : S = S'.scale ((r : ℤ) ^ 2) := by
    rw [hS, hu', hv', hC', ← scale_lucasSquare]
  have hall : ∀ x ∈ S.toList, ((r : ℤ) ^ 2) ∣ x := by
    rw [hscale, Square3x3.scale_toList]
    rintro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact dvd_mul_right _ y
  refine ⟨hall, S', hscale, ⟨3 * C', lucasSquare_isMagicSum C' u' v'⟩,
    fun hd => Square3x3.allDistinct_of_scale _ S' (hscale ▸ hd), rfl, ?_⟩
  intro i j
  have hentry : S.entry i j = ((r : ℤ) ^ 2) * S'.entry i j := by
    rw [hscale]
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> try omega
    all_goals (rcases j with ⟨_ | _ | _ | _, hj⟩ <;> first | rfl | omega)
  rw [hentry]
  have hr_ne : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hr2_pos : (0 : ℤ) < (r : ℤ) ^ 2 := sq_pos_of_ne_zero hr_ne
  constructor
  · exact fun hx => isPosSquare_mul_sq hr_ne hx
  · rintro ⟨hpos, w, hw⟩
    have hy_pos : 0 < S'.entry i j := pos_of_mul_pos_right hpos hr2_pos.le
    have hrw2 : (r : ℤ) ∣ w ^ 2 :=
      ⟨(r : ℤ) * S'.entry i j, by linarith only [hw, show (r : ℤ) ^ 2 * S'.entry i j = (r : ℤ) * ((r : ℤ) * S'.entry i j) by ring]⟩
    obtain ⟨t, rfl⟩ := (Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow hrw2
    exact ⟨hy_pos, t, mul_left_cancel₀ hr2_pos.ne'
      (by linarith only [hw, show ((r : ℤ) * t) ^ 2 = (r : ℤ) ^ 2 * t ^ 2 by ring])⟩

private theorem inert_or_two_dvd_pythagorean_legs {r p q c : ℕ}
    (hr : Nat.Prime r) (hi : r = 2 ∨ r % 4 = 3)
    (hpy : p ^ 2 + q ^ 2 = c ^ 2) (hrc : r ∣ c) : r ∣ p ∧ r ∣ q := by
  rcases hi with rfl | hr3
  · rcases hrc with ⟨k, rfl⟩
    have hp_eq : p = 2 * (p / 2) + p % 2 := (Nat.div_add_mod p 2).symm
    have hq_eq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
    set kp := p / 2; set kq := q / 2
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hp0 | hp1 <;>
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
    · exact ⟨Nat.dvd_of_mod_eq_zero hp0, Nat.dvd_of_mod_eq_zero hq0⟩
    · exfalso; have hp' : p = 2 * kp := by omega
      have hq' : q = 2 * kq + 1 := by omega
      have : 4 * (kp ^ 2 + kq ^ 2 + kq) + 1 = 4 * k ^ 2 := by rw [hp', hq'] at hpy; linarith
      omega
    · exfalso; have hp' : p = 2 * kp + 1 := by omega
      have hq' : q = 2 * kq := by omega
      have : 4 * (kp ^ 2 + kp + kq ^ 2) + 1 = 4 * k ^ 2 := by rw [hp', hq'] at hpy; linarith
      omega
    · exfalso; have hp' : p = 2 * kp + 1 := by omega
      have hq' : q = 2 * kq + 1 := by omega
      have : 4 * (kp ^ 2 + kp + kq ^ 2 + kq) + 2 = 4 * k ^ 2 := by rw [hp', hq'] at hpy; linarith
      omega
  · have hZ : (r : ℤ) ∣ (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by
      have hcZ : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpy
      rw [hcZ]; exact dvd_pow (Int.ofNat_dvd.mpr hrc) two_ne_zero
    obtain ⟨hpZ, hqZ⟩ := sum_sq_eq_zero_mod_prime_three_mod_four hr hr3 p q hZ
    exact ⟨Int.ofNat_dvd.mp hpZ, Int.ofNat_dvd.mp hqZ⟩

private theorem scale_down_three_pythagorean_sum {r c : ℕ}
    (hr : Nat.Prime r) (hi : r = 2 ∨ r % 4 = 3) (hrc : r ∣ c)
    (h : HasThreePythagoreanSum c) : HasThreePythagoreanSum (c / r) := by
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, hne, hsum⟩ := h
  obtain ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩⟩ := inert_or_two_dvd_pythagorean_legs hr hi h1c hrc
  obtain ⟨⟨a₂, rfl⟩, ⟨b₂, rfl⟩⟩ := inert_or_two_dvd_pythagorean_legs hr hi h2c hrc
  obtain ⟨⟨a₃, rfl⟩, ⟨b₃, rfl⟩⟩ := inert_or_two_dvd_pythagorean_legs hr hi h3c hrc
  have hcr : r * (c / r) = c := Nat.mul_div_cancel' hrc
  have hr_pos : 0 < r := hr.pos
  have hr2_pos : 0 < r ^ 2 := pow_pos hr_pos 2
  have sq_of : ∀ {x y : ℕ}, (r * x) ^ 2 + (r * y) ^ 2 = c ^ 2 → x ^ 2 + y ^ 2 = (c / r) ^ 2 := by
    intro x y hxy
    apply Nat.eq_of_mul_eq_mul_left hr2_pos
    calc r ^ 2 * (x ^ 2 + y ^ 2) = (r * x) ^ 2 + (r * y) ^ 2 := by ring
      _ = c ^ 2 := hxy
      _ = (r * (c / r)) ^ 2 := by rw [hcr]
      _ = r ^ 2 * (c / r) ^ 2 := by ring
  refine ⟨a₁, b₁, a₂, b₂, a₃, b₃,
    ⟨Nat.pos_of_mul_pos_left h1p, (Nat.mul_lt_mul_left hr_pos).mp h1q, sq_of h1c⟩,
    ⟨Nat.pos_of_mul_pos_left h2p, (Nat.mul_lt_mul_left hr_pos).mp h2q, sq_of h2c⟩,
    ⟨Nat.pos_of_mul_pos_left h3p, (Nat.mul_lt_mul_left hr_pos).mp h3q, sq_of h3c⟩, ?_, ?_⟩
  · intro heq; exact hne (by calc r * a₁ * (r * b₁) = r ^ 2 * (a₁ * b₁) := by ring
      _ = r ^ 2 * (a₂ * b₂) := by rw [heq]
      _ = r * a₂ * (r * b₂) := by ring)
  · apply Nat.eq_of_mul_eq_mul_left hr2_pos
    calc r ^ 2 * (a₃ * b₃) = r * a₃ * (r * b₃) := by ring
      _ = r * a₁ * (r * b₁) + r * a₂ * (r * b₂) := hsum
      _ = r ^ 2 * (a₁ * b₁ + a₂ * b₂) := by ring

/-- Stripping all `r = 2` and `r ≡ 3 (mod 4)` prime factors from `c` yields `c₀ ∣ c` (`1 ≤ c₀`)
whose prime divisors are all `≡ 1 (mod 4)` still satisfying `HasThreePythagoreanSum c₀`. -/
theorem strip_inert_three_pythagorean_sum :
    ∀ c : ℕ, HasThreePythagoreanSum c →
      ∃ c₀ : ℕ, 1 ≤ c₀ ∧ c₀ ∣ c ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ c₀ → p % 4 = 1) ∧ HasThreePythagoreanSum c₀
  | c, h => by
    have hc_pos : 0 < c := by
      rcases h with ⟨p₁, q₁, _, _, _, _, ⟨hp₁, _, hpy₁⟩, _⟩
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · exfalso; have : 0 < p₁ ^ 2 + q₁ ^ 2 := by positivity
        omega
      · exact hc
    by_cases hall : ∀ p : ℕ, Nat.Prime p → p ∣ c → p % 4 = 1
    · exact ⟨c, hc_pos, dvd_rfl, hall, h⟩
    · push_neg at hall
      rcases hall with ⟨r, hr, hrc, hrmod⟩
      have hi : r = 2 ∨ r % 4 = 3 := by
        rcases hr.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      have _hlt : c / r < c := Nat.div_lt_self hc_pos hr.one_lt
      obtain ⟨c₀, hc₀_pos, hc₀_dvd, hc₀_all, hc₀_sum⟩ :=
        strip_inert_three_pythagorean_sum (c / r) (scale_down_three_pythagorean_sum hr hi hrc h)
      exact ⟨c₀, hc₀_pos, dvd_trans hc₀_dvd (Nat.div_dvd_of_dvd hrc), hc₀_all, hc₀_sum⟩
termination_by c => c

/-! ### Section 3: Prime-Power, Semiprime, and Sum-Free Area Impossibility for 3-Triangle Sums -/

/-- **Prime-power impossibility for `HasThreePythagoreanSum`**: No prime power `p ^ k` admits three
ordered Pythagorean pairs with `p₁ * q₁ ≠ p₂ * q₂` and `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`. -/
theorem no_three_pythagorean_sum_prime_power (p k : ℕ) (hp : Nat.Prime p) :
    ¬ HasThreePythagoreanSum (p ^ k) := by
  intro h
  obtain ⟨c₀, _, hc₀_dvd, hc₀_all, hc₀_sum⟩ := strip_inert_three_pythagorean_sum (p ^ k) h
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc₀_dvd
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rcases hc₀_sum with ⟨p₁, q₁, _, _, _, _, ⟨hp₁, hpq₁, hpy⟩, _⟩
    have : 2 ≤ q₁ := by omega
    nlinarith
  · have hp1 : p % 4 = 1 := hc₀_all p hp (dvd_pow_self p hj_pos.ne')
    obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, hne, hsum⟩ :=
      hc₀_sum
    set u : ℤ := ((2 * p₁ * q₁ : ℕ) : ℤ)
    set v : ℤ := ((2 * p₂ * q₂ : ℕ) : ℤ)
    have huv : u + v = ((2 * p₃ * q₃ : ℕ) : ℤ) := by
      dsimp [u, v]; push_cast
      have hZ : ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) := congrArg Nat.cast hsum
      push_cast at hZ; linarith only [hZ]
    have hu_pos : 0 < u := by dsimp [u]; have : 0 < q₁ := lt_trans h1p h1q; positivity
    have hv_pos : 0 < v := by dsimp [v]; have : 0 < q₂ := lt_trans h2p h2q; positivity
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    have hvp1 : vp p u = padicValNat p (2 * p₁ * q₁) := rfl
    have hvp2 : vp p v = padicValNat p (2 * p₂ * q₂) := rfl
    have hvp3 : vp p (u + v) = padicValNat p (2 * p₃ * q₃) := by rw [vp, huv]; rfl
    have vne12 : vp p u ≠ vp p v := by
      rw [hvp1, hvp2]; intro hvpeq
      obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
        hp hp1 h1p h1q h1c h2p h2q h2c hvpeq
      exact hne rfl
    have vne13 : vp p u ≠ vp p (u + v) := by
      rw [hvp1, hvp3]; intro hvpeq
      obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
        hp hp1 h1p h1q h1c h3p h3q h3c hvpeq
      linarith only [huv, hv_pos]
    have vne23 : vp p v ≠ vp p (u + v) := by
      rw [hvp2, hvp3]; intro hvpeq
      obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
        hp hp1 h2p h2q h2c h3p h3q h3c hvpeq
      linarith only [huv, hu_pos]
    have hmin := vp_add_eq_min_of_ne hp hu_pos.ne' hv_pos.ne' huv_pos.ne' vne12
    omega

private theorem coprime_of_pos_sq_sum_prime_sq {p A B : ℕ}
    (hp : Nat.Prime p) (hA : 0 < A) (hB : 0 < B) (hsq : A ^ 2 + B ^ 2 = p ^ 2) :
    Nat.Coprime A B ∧ ¬ (p ∣ A) ∧ ¬ (p ∣ B) := by
  have hnpA : ¬ (p ∣ A) := by
    intro hpA
    have hle : p ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd hA hpA) 2
    have hB2 : 0 < B ^ 2 := pow_pos hB 2
    omega
  have hnpB : ¬ (p ∣ B) := by
    intro hpB
    have hle : p ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd hB hpB) 2
    have hA2 : 0 < A ^ 2 := pow_pos hA 2
    omega
  refine ⟨Nat.coprime_of_dvd fun r hr hrA hrB => ?_, hnpA, hnpB⟩
  have hrp2 : r ∣ p ^ 2 := hsq ▸ dvd_add (dvd_pow hrA two_ne_zero) (dvd_pow hrB two_ne_zero)
  have hr_eq : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrp2)).resolve_left hr.ne_one
  exact hnpA (hr_eq ▸ hrA)

private theorem not_sq_eq_three_mul_sq {A B : ℕ} (hcop : Nat.Coprime A B) :
    A ^ 2 ≠ 3 * B ^ 2 := by
  intro heq
  have hp3 : Nat.Prime 3 := by decide
  have h3A : 3 ∣ A := hp3.dvd_of_dvd_pow ⟨B ^ 2, heq⟩
  rcases h3A with ⟨k, rfl⟩
  have hB2 : 3 ∣ B ^ 2 := ⟨k ^ 2, by nlinarith only [heq]⟩
  have h3B : 3 ∣ B := hp3.dvd_of_dvd_pow hB2
  exact hp3.not_dvd_one (hcop ▸ Nat.dvd_gcd ⟨k, rfl⟩ h3B)

private theorem not_two_legs_mul_sq_diff_eq_prime_sq_legs {p q A₁ B₁ M N : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp1 : p % 4 = 1)
    (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (hsq₁ : A₁ ^ 2 + B₁ ^ 2 = p ^ 2)
    (hM : 0 < M) (hN : 0 < N) (hNM : N < M) (hsq₂ : M ^ 2 + N ^ 2 = q ^ 2) :
    (2 * A₁ * B₁) * (M ^ 2 - N ^ 2) ≠ p ^ 2 * (M * N) := by
  intro heq
  obtain ⟨_, hnpA₁, hnpB₁⟩ := coprime_of_pos_sq_sum_prime_sq hp hA₁ hB₁ hsq₁
  obtain ⟨hcopMN, _, _⟩ := coprime_of_pos_sq_sum_prime_sq hq hM hN hsq₂
  have hnp2 : ¬ p ∣ 2 := fun hd => by have := hp.two_le; have := Nat.le_of_dvd two_pos hd; omega
  have hp_cop : Nat.Coprime p (2 * A₁ * B₁) :=
    ((hp.coprime_iff_not_dvd.mpr hnp2).mul_right
      (hp.coprime_iff_not_dvd.mpr hnpA₁)).mul_right (hp.coprime_iff_not_dvd.mpr hnpB₁)
  have hcop_p2 : Nat.Coprime (p ^ 2) (2 * A₁ * B₁) := hp_cop.pow_left 2
  have hMN_add : (M ^ 2 - N ^ 2) + N ^ 2 = M ^ 2 :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left hNM.le 2)
  have hcop_diff : Nat.Coprime (M ^ 2 - N ^ 2) (M * N) := by
    refine Nat.coprime_of_dvd fun r hr hd1 hd2 => ?_
    rcases hr.dvd_mul.mp hd2 with hrM | hrN
    · have hrN2 : r ∣ N ^ 2 := (Nat.dvd_add_right hd1).mp (hMN_add.symm ▸ dvd_pow hrM two_ne_zero)
      exact hr.not_dvd_one (hcopMN ▸ Nat.dvd_gcd hrM (hr.dvd_of_dvd_pow hrN2))
    · have hrM2 : r ∣ M ^ 2 := hMN_add ▸ dvd_add hd1 (dvd_pow hrN two_ne_zero)
      exact hr.not_dvd_one (hcopMN ▸ Nat.dvd_gcd (hr.dvd_of_dvd_pow hrM2) hrN)
  have hp2_dvd : p ^ 2 ∣ M ^ 2 - N ^ 2 :=
    hcop_p2.dvd_of_dvd_mul_left ⟨M * N, heq⟩
  have hdiff_dvd : M ^ 2 - N ^ 2 ∣ p ^ 2 :=
    hcop_diff.dvd_of_dvd_mul_right ⟨2 * A₁ * B₁, heq.symm.trans (mul_comm _ _)⟩
  have hdiff_eq : M ^ 2 - N ^ 2 = p ^ 2 := Nat.dvd_antisymm hdiff_dvd hp2_dvd
  have hsubZ : (M : ℤ) ^ 2 - (N : ℤ) ^ 2 = (p : ℤ) ^ 2 := by
    have hN' : p ^ 2 + N ^ 2 = M ^ 2 := by rw [← hdiff_eq, hMN_add]
    have hZ : (p : ℤ) ^ 2 + (N : ℤ) ^ 2 = (M : ℤ) ^ 2 := by exact_mod_cast hN'
    linarith only [hZ]
  have haddZ : (M : ℤ) ^ 2 + (N : ℤ) ^ 2 = (q : ℤ) ^ 2 := by exact_mod_cast hsq₂
  have hf : (M : ℤ) ^ 4 - (N : ℤ) ^ 4 = ((p : ℤ) * (q : ℤ)) ^ 2 := by
    calc (M : ℤ) ^ 4 - (N : ℤ) ^ 4 = ((M : ℤ) ^ 2 - (N : ℤ) ^ 2) * ((M : ℤ) ^ 2 + (N : ℤ) ^ 2) := by ring
      _ = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by rw [hsubZ, haddZ]
      _ = ((p : ℤ) * (q : ℤ)) ^ 2 := by ring
  exact not_fermat_diff_42 (M : ℤ) (N : ℤ) ((p : ℤ) * (q : ℤ))
    (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hN.ne')
    (by have := hp.pos; have := hq.pos; positivity) hf

private theorem not_area_combo_eq_scaled {p q : ℕ} {a₁ b₁ a₂ b₂ : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp1 : p % 4 = 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p : ℤ) ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (q : ℤ) ^ 2) :
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ ≠
      P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂ ∧
    -(P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) ≠
      P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂ ∧
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ ≠
      P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂ ∧
    -(P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) ≠
      P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂ := by
  obtain ⟨A₁, pA₁, rfl⟩ : ∃ A : ℕ, 0 < A ∧ a₁ = (A : ℤ) :=
    ⟨a₁.toNat, by omega, (Int.toNat_of_nonneg ha₁.le).symm⟩
  obtain ⟨B₁, pB₁, rfl⟩ : ∃ B : ℕ, 0 < B ∧ b₁ = (B : ℤ) :=
    ⟨b₁.toNat, by omega, (Int.toNat_of_nonneg hb₁.le).symm⟩
  obtain ⟨A₂, pA₂, rfl⟩ : ∃ A : ℕ, 0 < A ∧ a₂ = (A : ℤ) :=
    ⟨a₂.toNat, by omega, (Int.toNat_of_nonneg ha₂.le).symm⟩
  obtain ⟨B₂, pB₂, rfl⟩ : ∃ B : ℕ, 0 < B ∧ b₂ = (B : ℤ) :=
    ⟨b₂.toNat, by omega, (Int.toNat_of_nonneg hb₂.le).symm⟩
  have hsq₁ : A₁ ^ 2 + B₁ ^ 2 = p ^ 2 := Nat.cast_injective (R := ℤ) (by push_cast; exact h₁)
  have hsq₂ : A₂ ^ 2 + B₂ ^ 2 = q ^ 2 := Nat.cast_injective (R := ℤ) (by push_cast; exact h₂)
  obtain ⟨hcop₁, _, _⟩ := coprime_of_pos_sq_sum_prime_sq hp pA₁ pB₁ hsq₁
  have hab₂ : 0 < (A₂ : ℤ) * (B₂ : ℤ) := mul_pos ha₂ hb₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [area_P₃_Q₃_add_P₄_Q₄, area_P₁_Q₁, ← h₁] at h
    have h3 : (A₁ : ℤ) ^ 2 = 3 * (B₁ : ℤ) ^ 2 := by nlinarith only [h, hab₂]
    exact not_sq_eq_three_mul_sq hcop₁ (Nat.cast_injective (R := ℤ) (by push_cast; exact h3))
  · intro h; rw [area_P₃_Q₃_add_P₄_Q₄, area_P₁_Q₁, ← h₁] at h
    have h3 : (B₁ : ℤ) ^ 2 = 3 * (A₁ : ℤ) ^ 2 := by nlinarith only [h, hab₂]
    exact not_sq_eq_three_mul_sq hcop₁.symm (Nat.cast_injective (R := ℤ) (by push_cast; exact h3))
  · intro h; rw [area_P₃_Q₃_sub_P₄_Q₄, area_P₁_Q₁] at h
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 * (A₂ : ℤ) * (B₂ : ℤ) := by have := hp.pos; positivity
    have hdiff_pos : 0 < (A₂ : ℤ) ^ 2 - (B₂ : ℤ) ^ 2 := by nlinarith only [h, hp_pos, mul_pos ha₁ hb₁]
    have hlt : B₂ < A₂ := by
      by_contra hge
      have hle : (A₂ : ℤ) ^ 2 ≤ (B₂ : ℤ) ^ 2 :=
        by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
      linarith only [hdiff_pos, hle]
    have hsub_cast : ((A₂ ^ 2 - B₂ ^ 2 : ℕ) : ℤ) = (A₂ : ℤ) ^ 2 - (B₂ : ℤ) ^ 2 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hlt.le 2), Nat.cast_pow, Nat.cast_pow]
    have hN : (2 * A₁ * B₁) * (A₂ ^ 2 - B₂ ^ 2) = p ^ 2 * (A₂ * B₂) := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_mul, hsub_cast]; push_cast; linarith only [h]
    exact not_two_legs_mul_sq_diff_eq_prime_sq_legs hp hq hp1 pA₁ pB₁ hsq₁ pA₂ pB₂ hlt hsq₂ hN
  · intro h; rw [area_P₃_Q₃_sub_P₄_Q₄, area_P₁_Q₁] at h
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 * (A₂ : ℤ) * (B₂ : ℤ) := by have := hp.pos; positivity
    have hdiff_pos : 0 < (B₂ : ℤ) ^ 2 - (A₂ : ℤ) ^ 2 := by nlinarith only [h, hp_pos, mul_pos ha₁ hb₁]
    have hlt : A₂ < B₂ := by
      by_contra hge
      have hle : (B₂ : ℤ) ^ 2 ≤ (A₂ : ℤ) ^ 2 :=
        by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
      linarith only [hdiff_pos, hle]
    have hsub_cast : ((B₂ ^ 2 - A₂ ^ 2 : ℕ) : ℤ) = (B₂ : ℤ) ^ 2 - (A₂ : ℤ) ^ 2 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hlt.le 2), Nat.cast_pow, Nat.cast_pow]
    have hN : (2 * A₁ * B₁) * (B₂ ^ 2 - A₂ ^ 2) = p ^ 2 * (B₂ * A₂) := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_mul, hsub_cast]; push_cast; linarith only [h]
    exact not_two_legs_mul_sq_diff_eq_prime_sq_legs hp hq hp1 pA₁ pB₁ hsq₁ pB₂ pA₂ hlt
      (by rw [add_comm]; exact hsq₂) hN

private theorem no_three_sum_of_four_laws {x1 x2 x3 x4 d1 d2 d3 : ℤ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hne12 : d1 ≠ d2) (hsum : d3 = d1 + d2)
    (hlt3 : x3 < x1 + x2) (hlt4 : x4 < x1 + x2)
    (hd3 : 0 < x3 → x1 - x2 ≠ x3 ∧ x2 - x1 ≠ x3)
    (hd4 : 0 < x4 → x1 - x2 ≠ x4 ∧ x2 - x1 ≠ x4)
    (hs1 : x3 + x4 ≠ x1 ∧ x3 - x4 ≠ x1 ∧ x4 - x3 ≠ x1)
    (hs2 : x3 + x4 ≠ x2 ∧ x3 - x4 ≠ x2 ∧ x4 - x3 ≠ x2)
    (m1 : d1 = x1 ∨ d1 = x2 ∨ d1 = x3 ∨ d1 = x4)
    (m2 : d2 = x1 ∨ d2 = x2 ∨ d2 = x3 ∨ d2 = x4)
    (m3 : d3 = x1 ∨ d3 = x2 ∨ d3 = x3 ∨ d3 = x4) : False := by
  rcases m1 with rfl | rfl | rfl | rfl <;>
  rcases m2 with rfl | rfl | rfl | rfl <;>
  rcases m3 with rfl | rfl | rfl | rfl <;> omega

/-- **Two-prime three-area sum obstruction**: No three positive integers `d₁, d₂, d₃` (`d₁ ≠ d₂`)
in `twoPrimeAreas a₁ b₁ p a₂ b₂ q` (`p, q` split primes) satisfy `d₃ = d₁ + d₂`. -/
theorem two_prime_areas_no_three_sum {p q : ℕ} {a₁ b₁ a₂ b₂ d₁ d₂ d₃ : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp1 : p % 4 = 1) (hq1 : q % 4 = 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p : ℤ) ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (q : ℤ) ^ 2)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne12 : d₁ ≠ d₂) (hsum : d₃ = d₁ + d₂)
    (hm1 : d₁ ∈ twoPrimeAreas a₁ b₁ (p : ℤ) a₂ b₂ (q : ℤ))
    (hm2 : d₂ ∈ twoPrimeAreas a₁ b₁ (p : ℤ) a₂ b₂ (q : ℤ))
    (hm3 : d₃ ∈ twoPrimeAreas a₁ b₁ (p : ℤ) a₂ b₂ (q : ℤ)) : False := by
  let X₁ := P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂
  let X₂ := P₂ (q : ℤ) a₁ * Q₂ (q : ℤ) b₁
  let S₃ := P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂
  let S₄ := P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; rw [area_P₁_Q₁]; have := hp.pos; positivity
  have hX₂_pos : 0 < X₂ := by dsimp only [X₂]; rw [area_P₂_Q₂]; have := hq.pos; positivity
  have hlt3 : |S₃| < X₁ + X₂ := by
    dsimp only [S₃, X₁, X₂]; rw [area_P₃_Q₃, area_P₁_Q₁, area_P₂_Q₂, ← h₁, ← h₂, abs_lt]
    constructor <;> nlinarith [mul_pos ha₁ hb₁, mul_pos ha₂ hb₂,
      sq_pos_of_pos ha₁, sq_pos_of_pos hb₁, sq_pos_of_pos ha₂, sq_pos_of_pos hb₂]
  have hlt4 : |S₄| < X₁ + X₂ := by
    dsimp only [S₄, X₁, X₂]; rw [area_P₄_Q₄, area_P₁_Q₁, area_P₂_Q₂, ← h₁, ← h₂, abs_lt]
    constructor <;> nlinarith [mul_pos ha₁ hb₁, mul_pos ha₂ hb₂,
      sq_pos_of_pos ha₁, sq_pos_of_pos hb₁, sq_pos_of_pos ha₂, sq_pos_of_pos hb₂]
  have hd3 : 0 < |S₃| → X₁ - X₂ ≠ |S₃| ∧ X₂ - X₁ ≠ |S₃| := by
    intro hS3_pos
    have hP3 : P₃ a₁ b₁ a₂ b₂ ≠ 0 := fun h0 => by
      have : S₃ = 0 := by dsimp only [S₃]; rw [h0, zero_mul]
      rw [this, abs_zero] at hS3_pos; exact lt_irrefl 0 hS3_pos
    have f1 : X₁ - X₂ - S₃ = -2 * b₁ * a₂ * P₃ a₁ b₁ a₂ b₂ := by
      dsimp only [X₁, X₂, S₃]; rw [area_P₁_Q₁, area_P₂_Q₂, ← h₁, ← h₂]; simp only [P₃, Q₃]; ring
    have f2 : X₁ - X₂ + S₃ = 2 * a₁ * b₂ * P₃ a₁ b₁ a₂ b₂ := by
      dsimp only [X₁, X₂, S₃]; rw [area_P₁_Q₁, area_P₂_Q₂, ← h₁, ← h₂]; simp only [P₃, Q₃]; ring
    have ne1 : X₁ - X₂ - S₃ ≠ 0 := by
      rw [f1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hb₁.ne') ha₂.ne') hP3
    have ne2 : X₁ - X₂ + S₃ ≠ 0 := by
      rw [f2]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha₁.ne') hb₂.ne') hP3
    rcases abs_cases S₃ with ⟨hab, _⟩ | ⟨hab, _⟩ <;> rw [hab]
    · exact ⟨fun h => ne1 (by linarith only [h]), fun h => ne2 (by linarith only [h])⟩
    · exact ⟨fun h => ne2 (by linarith only [h]), fun h => ne1 (by linarith only [h])⟩
  have hd4 : 0 < |S₄| → X₁ - X₂ ≠ |S₄| ∧ X₂ - X₁ ≠ |S₄| := by
    intro hS4_pos
    have hQ4 : Q₄ a₁ b₁ a₂ b₂ ≠ 0 := fun h0 => by
      have : S₄ = 0 := by dsimp only [S₄]; rw [h0, mul_zero]
      rw [this, abs_zero] at hS4_pos; exact lt_irrefl 0 hS4_pos
    have f1 : X₁ - X₂ - S₄ = -2 * b₁ * b₂ * Q₄ a₁ b₁ a₂ b₂ := by
      dsimp only [X₁, X₂, S₄]; rw [area_P₁_Q₁, area_P₂_Q₂, ← h₁, ← h₂]; simp only [P₄, Q₄]; ring
    have f2 : X₁ - X₂ + S₄ = 2 * a₁ * a₂ * Q₄ a₁ b₁ a₂ b₂ := by
      dsimp only [X₁, X₂, S₄]; rw [area_P₁_Q₁, area_P₂_Q₂, ← h₁, ← h₂]; simp only [P₄, Q₄]; ring
    have ne1 : X₁ - X₂ - S₄ ≠ 0 := by
      rw [f1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hb₁.ne') hb₂.ne') hQ4
    have ne2 : X₁ - X₂ + S₄ ≠ 0 := by
      rw [f2]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha₁.ne') ha₂.ne') hQ4
    rcases abs_cases S₄ with ⟨hab, _⟩ | ⟨hab, _⟩ <;> rw [hab]
    · exact ⟨fun h => ne1 (by linarith only [h]), fun h => ne2 (by linarith only [h])⟩
    · exact ⟨fun h => ne2 (by linarith only [h]), fun h => ne1 (by linarith only [h])⟩
  obtain ⟨c1, c2, c3, c4⟩ := not_area_combo_eq_scaled hp hq hp1 ha₁ hb₁ ha₂ hb₂ h₁ h₂
  obtain ⟨d1, d2, d3, d4⟩ := not_area_combo_eq_scaled hq hp hq1 ha₂ hb₂ ha₁ hb₁ h₂ h₁
  change S₃ + S₄ ≠ X₁ at c1; change -(S₃ + S₄) ≠ X₁ at c2
  change S₃ - S₄ ≠ X₁ at c3; change -(S₃ - S₄) ≠ X₁ at c4
  have swap3 : P₃ a₂ b₂ a₁ b₁ * Q₃ a₂ b₂ a₁ b₁ = S₃ := by dsimp only [S₃, P₃, Q₃]; ring
  have swap4 : P₄ a₂ b₂ a₁ b₁ * Q₄ a₂ b₂ a₁ b₁ = -S₄ := by dsimp only [S₄, P₄, Q₄]; ring
  have swapX : P₁ (q : ℤ) a₁ * Q₁ (q : ℤ) b₁ = X₂ := rfl
  rw [swap3, swap4, swapX] at d1 d2 d3 d4
  have hs1 : |S₃| + |S₄| ≠ X₁ ∧ |S₃| - |S₄| ≠ X₁ ∧ |S₄| - |S₃| ≠ X₁ := by
    rcases abs_cases S₃ with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rcases abs_cases S₄ with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
      rw [e3, e4]
    · exact ⟨fun h => c1 (by linarith only [h]), fun h => c3 (by linarith only [h]), fun h => c4 (by linarith only [h])⟩
    · exact ⟨fun h => c3 (by linarith only [h]), fun h => c1 (by linarith only [h]), fun h => c2 (by linarith only [h])⟩
    · exact ⟨fun h => c4 (by linarith only [h]), fun h => c2 (by linarith only [h]), fun h => c1 (by linarith only [h])⟩
    · exact ⟨fun h => c2 (by linarith only [h]), fun h => c4 (by linarith only [h]), fun h => c3 (by linarith only [h])⟩
  have hs2 : |S₃| + |S₄| ≠ X₂ ∧ |S₃| - |S₄| ≠ X₂ ∧ |S₄| - |S₃| ≠ X₂ := by
    rcases abs_cases S₃ with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rcases abs_cases S₄ with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
      rw [e3, e4]
    · exact ⟨fun h => d3 (by linarith only [h]), fun h => d1 (by linarith only [h]), fun h => d2 (by linarith only [h])⟩
    · exact ⟨fun h => d1 (by linarith only [h]), fun h => d3 (by linarith only [h]), fun h => d4 (by linarith only [h])⟩
    · exact ⟨fun h => d2 (by linarith only [h]), fun h => d4 (by linarith only [h]), fun h => d3 (by linarith only [h])⟩
    · exact ⟨fun h => d4 (by linarith only [h]), fun h => d2 (by linarith only [h]), fun h => d1 (by linarith only [h])⟩
  change d₁ ∈ [|X₁|, |X₂|, |S₃|, |S₄|] at hm1
  change d₂ ∈ [|X₁|, |X₂|, |S₃|, |S₄|] at hm2
  change d₃ ∈ [|X₁|, |X₂|, |S₃|, |S₄|] at hm3
  simp only [abs_of_pos hX₁_pos, abs_of_pos hX₂_pos,
    List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hm3
  exact no_three_sum_of_four_laws hd₁ hd₂ hne12 hsum hlt3 hlt4 hd3 hd4 hs1 hs2 hm1 hm2 hm3

/-- **Semiprime impossibility for `HasThreePythagoreanSum`**: For *any* two primes `p, q : ℕ`
(equal or distinct, split, inert, or `2`), `¬ HasThreePythagoreanSum (p * q)`. -/
theorem no_three_pythagorean_sum_semiprime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    ¬ HasThreePythagoreanSum (p * q) := by
  intro h
  obtain ⟨c₀, _, hc₀_dvd, hc₀_all, hc₀_sum⟩ := strip_inert_three_pythagorean_sum (p * q) h
  have hcases : c₀ = 1 ∨ c₀ = p ∨ c₀ = q ∨ c₀ = p * q := by
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd c₀ p) (Nat.gcd_dvd_right c₀ p) with hg1 | hgp
    · have hcop : Nat.Coprime c₀ p := hg1
      rcases hq.eq_one_or_self_of_dvd c₀ (hcop.dvd_of_dvd_mul_left hc₀_dvd) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨d', rfl⟩ : p ∣ c₀ := hgp ▸ Nat.gcd_dvd_left c₀ p
      rcases hq.eq_one_or_self_of_dvd d' ((mul_dvd_mul_iff_left hp.ne_zero).mp hc₀_dvd) with rfl | rfl
      · exact Or.inr (Or.inl (mul_one p))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hcases with h1 | hp_eq | hq_eq | hfull
  · exact no_three_pythagorean_sum_prime_power 2 0 Nat.prime_two (by rw [pow_zero, ← h1]; exact hc₀_sum)
  · exact no_three_pythagorean_sum_prime_power p 1 hp (by rw [pow_one, ← hp_eq]; exact hc₀_sum)
  · exact no_three_pythagorean_sum_prime_power q 1 hq (by rw [pow_one, ← hq_eq]; exact hc₀_sum)
  · by_cases hpq : p = q
    · subst hpq
      exact no_three_pythagorean_sum_prime_power p 2 hp (by rw [sq, ← hfull]; exact hc₀_sum)
    · rw [hfull] at hc₀_all hc₀_sum
      have hp1 : p % 4 = 1 := hc₀_all p hp (dvd_mul_right p q)
      have hq1 : q % 4 = 1 := hc₀_all q hq (dvd_mul_left q p)
      obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, h₁, h₂, hareas⟩ :=
        semiprime_pythagorean_areas_mem_twoPrimeAreas hp hq hpq hp1 hq1
      obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, hne, hsum⟩ :=
        hc₀_sum
      have d1_pos : (0 : ℤ) < ((p₁ * q₁ : ℕ) : ℤ) :=
        by exact_mod_cast Nat.mul_pos h1p (lt_trans h1p h1q)
      have d2_pos : (0 : ℤ) < ((p₂ * q₂ : ℕ) : ℤ) :=
        by exact_mod_cast Nat.mul_pos h2p (lt_trans h2p h2q)
      have d12_ne : ((p₁ * q₁ : ℕ) : ℤ) ≠ ((p₂ * q₂ : ℕ) : ℤ) := fun heq =>
        hne (Nat.cast_inj.mp heq)
      have hsumZ : ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) + ((p₂ * q₂ : ℕ) : ℤ) :=
        by exact_mod_cast hsum
      exact two_prime_areas_no_three_sum hp hq hp1 hq1 ha₁ hb₁ ha₂ hb₂ h₁ h₂
        d1_pos d2_pos d12_ne hsumZ
        (hareas p₁ q₁ h1p h1q h1c) (hareas p₂ q₂ h2p h2q h2c) (hareas p₃ q₃ h3p h3q h3c)

/-- Sum-free `pythagoreanAreas c` directly obstructs `HasThreePythagoreanSum c`. -/
theorem no_three_pythagorean_sum_of_sumFree {c : ℕ} {areas : List ℕ}
    (hareas : MagicSquared.Certificates.pythagoreanAreas c = areas)
    (hsf : MagicSquared.Gaussian.Center325Impossibility.isSumFreeAreas areas = true) :
    ¬ HasThreePythagoreanSum c := by
  rintro ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, _, hsum⟩
  have ha1 : p₁ * q₁ ∈ areas := hareas ▸ MagicSquared.Certificates.mem_pythagoreanAreas_of_legs h1p h1q h1c
  have ha2 : p₂ * q₂ ∈ areas := hareas ▸ MagicSquared.Certificates.mem_pythagoreanAreas_of_legs h2p h2q h2c
  have ha3 : p₃ * q₃ ∈ areas := hareas ▸ MagicSquared.Certificates.mem_pythagoreanAreas_of_legs h3p h3q h3c
  rw [hsum] at ha3
  unfold MagicSquared.Gaussian.Center325Impossibility.isSumFreeAreas at hsf
  simp only [List.all_eq_true, decide_eq_true_eq] at hsf
  exact hsf (p₁ * q₁) ha1 (p₂ * q₂) ha2 ha3

/-- Pure-kernel sum-freeness exclusion across all 9 `nineSplitCandidates` `≤ 1524` plus `1885, 2465`. -/
theorem no_three_pythagorean_sum_small_candidates :
    (∀ c ∈ MagicSquared.Gaussian.UniversalPureLowerBound1000.nineSplitCandidates,
      ¬ HasThreePythagoreanSum c) ∧
    ¬ HasThreePythagoreanSum 425 ∧
    ¬ HasThreePythagoreanSum 1105 ∧
    ¬ HasThreePythagoreanSum 1885 ∧
    ¬ HasThreePythagoreanSum 2465 := by
  have h325 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_325 (by decide)
  have h425 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_425 (by decide)
  have h725 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_725 (by decide)
  have h845 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_845 (by decide)
  have h925 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_925 (by decide)
  have h1025 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_1025 (by decide)
  have h1105 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center1105Impossibility.pythagoreanAreas_1105 (by decide)
  have h1325 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_1325 (by decide)
  have h1445 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center325Impossibility.pythagoreanAreas_1445 (by decide)
  have h1885 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center1105Impossibility.pythagoreanAreas_1885 (by decide)
  have h2465 := no_three_pythagorean_sum_of_sumFree
    MagicSquared.Gaussian.Center1105Impossibility.pythagoreanAreas_2465 (by decide)
  refine ⟨?_, h425, h1105, h1885, h2465⟩
  intro c hc
  simp only [MagicSquared.Gaussian.UniversalPureLowerBound1000.nineSplitCandidates,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h325, h425, h725, h845, h925, h1025, h1105, h1325, h1445]

/-- **Pure-kernel universal lower bound `1524 < c` on `HasThreePythagoreanSum`**:
No positive integer `c ≤ 1524` (primitive or scaled!) satisfies `HasThreePythagoreanSum c`. -/
theorem no_three_pythagorean_sum_le_1524 {c : ℕ} (hc : c ≤ 1524) :
    ¬ HasThreePythagoreanSum c := by
  intro h
  obtain ⟨c₀, hc₀_pos, hc₀_dvd, hc₀_all, hc₀_sum⟩ := strip_inert_three_pythagorean_sum c h
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hp
    · rcases h with ⟨p₁, q₁, _, _, _, _, ⟨hp₁, _, hpy₁⟩, _⟩
      have : 0 < p₁ ^ 2 + q₁ ^ 2 := by positivity
      omega
    · exact hp
  have hc₀_le : c₀ ≤ 1524 := le_trans (Nat.le_of_dvd hc_pos hc₀_dvd) hc
  rcases MagicSquared.Gaussian.UniversalPureLowerBound1000.split_composite_classification_le_1524
      c₀ hc₀_pos hc₀_le hc₀_all with
    ⟨p, k, hp, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | hmem
  · exact no_three_pythagorean_sum_prime_power p k hp hc₀_sum
  · exact no_three_pythagorean_sum_semiprime p q hp hq hc₀_sum
  · exact no_three_pythagorean_sum_small_candidates.1 c₀ hmem hc₀_sum

/-! ### Section 4: Unconditional Impossibility & Bounds for Edge-Missing 8-of-9 Magic Squares -/

/-- Divisor-closed inert-scaled prime-power impossibility for `HasThreePythagoreanSum`. -/
theorem no_three_pythagorean_sum_dvd_inert_mul_prime_pow {c k p m : ℕ}
    (hk : ∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hdvd : c ∣ k * p ^ m) : ¬ HasThreePythagoreanSum c := by
  intro h
  obtain ⟨c₀, _, hc₀_dvd, hc₀_all, hc₀_sum⟩ := strip_inert_three_pythagorean_sum c h
  have hcop : Nat.Coprime c₀ k :=
    Nat.coprime_of_dvd fun r hr hr0 hrk => hk r hr hrk (hc₀_all r hr hr0)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hcop.dvd_of_dvd_mul_left (dvd_trans hc₀_dvd hdvd))
  exact no_three_pythagorean_sum_prime_power p j hp hc₀_sum

/-- Divisor-closed inert-scaled semiprime impossibility for `HasThreePythagoreanSum`. -/
theorem no_three_pythagorean_sum_dvd_inert_mul_semiprime {c k p q : ℕ}
    (hk : ∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hdvd : c ∣ k * (p * q)) : ¬ HasThreePythagoreanSum c := by
  intro h
  obtain ⟨c₀, _, hc₀_dvd, hc₀_all, hc₀_sum⟩ := strip_inert_three_pythagorean_sum c h
  have hcop : Nat.Coprime c₀ k :=
    Nat.coprime_of_dvd fun r hr hr0 hrk => hk r hr hrk (hc₀_all r hr hr0)
  have hdvd_pq : c₀ ∣ p * q := hcop.dvd_of_dvd_mul_left (dvd_trans hc₀_dvd hdvd)
  have hcases : c₀ = 1 ∨ c₀ = p ∨ c₀ = q ∨ c₀ = p * q := by
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd c₀ p) (Nat.gcd_dvd_right c₀ p) with hg1 | hgp
    · have hcop_p : Nat.Coprime c₀ p := hg1
      rcases hq.eq_one_or_self_of_dvd c₀ (hcop_p.dvd_of_dvd_mul_left hdvd_pq) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨d', rfl⟩ : p ∣ c₀ := hgp ▸ Nat.gcd_dvd_left c₀ p
      rcases hq.eq_one_or_self_of_dvd d' ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd_pq) with rfl | rfl
      · exact Or.inr (Or.inl (mul_one p))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hcases with h1 | hp_eq | hq_eq | hfull
  · exact no_three_pythagorean_sum_prime_power 2 0 Nat.prime_two (by rw [pow_zero, ← h1]; exact hc₀_sum)
  · exact no_three_pythagorean_sum_prime_power p 1 hp (by rw [pow_one, ← hp_eq]; exact hc₀_sum)
  · exact no_three_pythagorean_sum_prime_power q 1 hq (by rw [pow_one, ← hq_eq]; exact hc₀_sum)
  · exact no_three_pythagorean_sum_semiprime p q hp hq (by rw [← hfull]; exact hc₀_sum)

private theorem two_pow_inert_not_one_mod_four (a m : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) :
    ∀ r : ℕ, Nat.Prime r → r ∣ 2 ^ a * m → r % 4 ≠ 1 := by
  intro r hr hrdvd
  rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
  · have hr_eq : r = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
    subst hr_eq; decide
  · have := hm r hr hrm; omega

/-- **Unconditional `2 ^ a * m * p ^ k` impossibility for Edge-Missing 8-of-9 (`p₀ ∈ edgeOrbit`)**. -/
theorem no_edgeMissing_two_pow_inert_prime_power_center (a m p k : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) (hp : Nat.Prime p)
    {S : Square3x3} {p₀ : CellPos} (hp₀ : p₀ ∈ edgeOrbit)
    (hS : IsEightOfNineMissingAt S p₀) :
    S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2 := by
  intro hcen
  have ha11_pos : 0 < S.a11 := (hS.2.2.1 (1, 1) (edgeOrbit_props p₀ hp₀).1).1
  rcases Nat.eq_zero_or_pos (2 ^ a * m * p ^ k) with h0 | hc_pos
  · rw [h0] at hcen; norm_num at hcen; omega
  · exact no_three_pythagorean_sum_dvd_inert_mul_prime_pow
      (two_pow_inert_not_one_mod_four a m hm) hp dvd_rfl
      (eightOfNine_edgeOrbit_gives_three_pythagorean_sum hp₀ hS _ hc_pos hcen)

/-- **Unconditional `2 ^ a * m * p * q` impossibility for Edge-Missing 8-of-9 (`p₀ ∈ edgeOrbit`)**. -/
theorem no_edgeMissing_two_pow_inert_semiprime_center (a m p q : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) (hp : Nat.Prime p) (hq : Nat.Prime q)
    {S : Square3x3} {p₀ : CellPos} (hp₀ : p₀ ∈ edgeOrbit)
    (hS : IsEightOfNineMissingAt S p₀) :
    S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 := by
  intro hcen
  have ha11_pos : 0 < S.a11 := (hS.2.2.1 (1, 1) (edgeOrbit_props p₀ hp₀).1).1
  rcases Nat.eq_zero_or_pos (2 ^ a * m * p * q) with h0 | hc_pos
  · rw [h0] at hcen; norm_num at hcen; omega
  · exact no_three_pythagorean_sum_dvd_inert_mul_semiprime
      (two_pow_inert_not_one_mod_four a m hm) hp hq (by rw [mul_assoc])
      (eightOfNine_edgeOrbit_gives_three_pythagorean_sum hp₀ hS _ hc_pos hcen)

/-- **Direct prime-power and semiprime exclusions + Bremner `c = 425` exclusion** for Edge-Missing 8-of-9. -/
theorem no_edgeMissing_prime_power_semiprime_and_425
    {S : Square3x3} {p₀ : CellPos} (hp₀ : p₀ ∈ edgeOrbit)
    (hS : IsEightOfNineMissingAt S p₀) :
    (∀ p k : ℕ, Nat.Prime p → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2) ∧
    S.a11 ≠ (425 : ℤ) ^ 2 ∧
    ¬ IsMagicSum S 541875 := by
  refine ⟨fun p k hp => ?_, fun p q hp hq => ?_, ?_, ?_⟩
  · simpa using no_edgeMissing_two_pow_inert_prime_power_center 0 1 p k
      (fun _ hr h1 => absurd h1 hr.not_dvd_one) hp hp₀ hS
  · simpa using no_edgeMissing_two_pow_inert_semiprime_center 0 1 p q
      (fun _ hr h1 => absurd h1 hr.not_dvd_one) hp hq hp₀ hS
  · intro hcen
    exact no_three_pythagorean_sum_small_candidates.2.1
      (eightOfNine_edgeOrbit_gives_three_pythagorean_sum hp₀ hS 425 (by decide) hcen)
  · intro hM
    have h3 : (541875 : ℤ) = 3 * S.a11 := magic_sum_eq_three_center S 541875 hM
    exact no_three_pythagorean_sum_small_candidates.2.1
      (eightOfNine_edgeOrbit_gives_three_pythagorean_sum hp₀ hS 425 (by decide) (by omega))

/-- **Pure-kernel universal lower bound `1524 < c` (`S.a11 ≥ 2,325,625`, `M ≥ 6,976,875`)** for
every Edge-Missing 8-of-9 magic square (`p₀ ∈ edgeOrbit`)! -/
theorem pure_edgeMissing_center_root_gt_1524
    {S : Square3x3} {p₀ : CellPos} (hp₀ : p₀ ∈ edgeOrbit)
    (hS : IsEightOfNineMissingAt S p₀) :
    (∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c) ∧
    2325625 ≤ S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 6976875 ≤ M) := by
  have ha11_sq : IsPosSquare S.a11 := hS.2.2.1 (1, 1) (edgeOrbit_props p₀ hp₀).1
  have hgt : ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c := by
    intro c hcen
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · have := ha11_sq.1; norm_num at hcen; omega
    · by_contra hle
      exact no_three_pythagorean_sum_le_1524 (Nat.le_of_not_lt hle)
        (eightOfNine_edgeOrbit_gives_three_pythagorean_sum hp₀ hS c hc_pos hcen)
  rcases (isPosSquare_iff_exists_pos_root S.a11).mp ha11_sq with ⟨r, hr_pos, hr_eq⟩
  have hcen_nat : S.a11 = (r.toNat : ℤ) ^ 2 := by rw [Int.toNat_of_nonneg hr_pos.le, hr_eq]
  have hr_ge : 1525 ≤ r.toNat := hgt r.toNat hcen_nat
  have ha11_ge : (2325625 : ℤ) ≤ S.a11 := by
    rw [hcen_nat]
    have hZ : (1525 : ℤ) ≤ (r.toNat : ℤ) := by exact_mod_cast hr_ge
    nlinarith only [hZ]
  exact ⟨hgt, ha11_ge, fun M hM => by have := magic_sum_eq_three_center S M hM; omega⟩

/-- Same universal obstructions and `1524 < c` bound on `IsOppEdgeMissingSevenSquares`. -/
theorem oppEdgeMissing_seven_squares_obstructions (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hopp : IsOppEdgeMissingSevenSquares S) :
    (∀ a m p k : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p →
      S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2) ∧
    (∀ a m p q : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p → Nat.Prime q →
      S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2) ∧
    (∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c) ∧
    2325625 ≤ S.a11 := by
  have ha11_sq : IsPosSquare S.a11 := hopp.2.2.2.1
  have to_sum : ∀ {c : ℕ}, S.a11 = (c : ℤ) ^ 2 → HasThreePythagoreanSum c := by
    intro c hcen
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · exfalso; have := ha11_sq.1; norm_num at hcen; omega
    · exact oppEdgeMissing_gives_three_pythagorean_sum S hM hd hopp c hc_pos hcen
  have hgt : ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c := fun c hcen => by
    by_contra hle
    exact no_three_pythagorean_sum_le_1524 (Nat.le_of_not_lt hle) (to_sum hcen)
  rcases (isPosSquare_iff_exists_pos_root S.a11).mp ha11_sq with ⟨r, hr_pos, hr_eq⟩
  have hcen_nat : S.a11 = (r.toNat : ℤ) ^ 2 := by rw [Int.toNat_of_nonneg hr_pos.le, hr_eq]
  have hr_ge : 1525 ≤ r.toNat := hgt r.toNat hcen_nat
  refine ⟨fun a m p k hm hp hcen =>
      no_three_pythagorean_sum_dvd_inert_mul_prime_pow
        (two_pow_inert_not_one_mod_four a m hm) hp dvd_rfl (to_sum hcen),
    fun a m p q hm hp hq hcen =>
      no_three_pythagorean_sum_dvd_inert_mul_semiprime
        (two_pow_inert_not_one_mod_four a m hm) hp hq (by rw [mul_assoc]) (to_sum hcen),
    hgt, ?_⟩
  rw [hcen_nat]
  have hZ : (1525 : ℤ) ≤ (r.toNat : ℤ) := by exact_mod_cast hr_ge
  nlinarith only [hZ]

end MagicSquared.Descent.EdgeMissingEightOfNineObstructions

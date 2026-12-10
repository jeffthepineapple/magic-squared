import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Descent.PellCornerAndEdgeEquations
import MagicSquared.Descent.PythagoreanLegGapBounds
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Antipodal GCD Rigidity and Top-Exponent Exclusion for `c = p ^ a * q ^ b` and `c = p ^ 2 * q`

Combining `PellCornerAndEdgeEquations`, `PythagoreanLegGapBounds`, `TwoPrimeAreaIdentities`, and
`TwoPrimeGeneralStructure`, this module establishes the exact antipodal-root GCD structure of
primitive magic squares of squares with two-prime-power center root `R.r11 = p ^ a * q ^ b`
(`p ≠ q` primes, `1 ≤ a`, `1 ≤ b`), culminating in complete rigidity on `R.r11 = p ^ 2 * q`:

1. **Antipodal-Root ↔ Pythagorean-Leg GCD Bridge**: Whenever `A ^ 2 + B ^ 2 = c ^ 2` (`0 < A < B`)
   with odd hypotenuse `c % 2 = 1` and antipodal roots `{x, z} = {B - A, B + A}`,
   `Nat.gcd z x = Nat.gcd A B` (`= Nat.gcd c x = Nat.gcd c z`). On any normalized primitive `R`,
   the 4 antipodal root GCDs coincide line-by-line with `Nat.gcd (legPᵢ R) (legQᵢ R)`.
2. **Top-Exponent Exclusion on `c = p ^ a * q ^ b`**: Instantiating `TwoPrimeAreaIdentities` at
   `P = p ^ a` and `Q = q ^ b` proves that the 4 antipodal root GCDs `G = antipodalGCDList R`
   cannot simultaneously contain `p ^ a` and `q ^ b` (`¬ (p ^ a ∈ G ∧ q ^ b ∈ G)`).
3. **Exponent Drop on `c = p ^ a * q` (`b = 1`)**: Since `b = 1` forces `q ∈ G`, no element of `G`
   is divisible by `p ^ a` (`∀ g ∈ G, ¬ p ^ a ∣ g`).
4. **Exact `[1, 1, p, q]` Multiset Law on `c = p ^ 2 * q`**: On any primitive `R` with
   `R.r11 = p ^ 2 * q`, both `p ^ 2` and `p * q` are algebraically excluded from `G`, forcing
   `G.Perm [1, 1, p, q]`, exact product `g00 * g02 * g01 * g10 = p * q`, and exact sum `p + q + 2`.
-/

namespace MagicSquared.Descent.P2QAntipodalGCDRigidity

open MagicSquared.Core.CenterParityAndSign
open MagicSquared.Descent.PellCornerAndEdgeEquations
open MagicSquared.Descent.PythagoreanLegGapBounds
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.TwoPrimeGeneralStructure

/-! ### Section 1: Universal Antipodal-Root ↔ Pythagorean-Leg GCD Bridge -/

/-- For `A ≤ B` with `(A + B) % 2 = 1`, `Nat.gcd (B + A) (B - A) = Nat.gcd A B`. -/
theorem gcd_add_sub_eq_gcd_of_odd_sum {A B : ℕ} (hAB : A ≤ B) (hodd : (A + B) % 2 = 1) :
    Nat.gcd (B + A) (B - A) = Nat.gcd A B := by
  apply Nat.dvd_antisymm
  · set g := Nat.gcd (B + A) (B - A)
    have hg1 : g ∣ B + A := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ B - A := Nat.gcd_dvd_right _ _
    have hnot2 : ¬ 2 ∣ g := by
      rintro ⟨k, hk⟩; obtain ⟨m, hm⟩ := hg1
      have : B + A = 2 * (k * m) := by rw [hm, hk]; ring
      omega
    have hg_cop : Nat.Coprime g 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    have h2B : g ∣ 2 * B := (show (B + A) + (B - A) = 2 * B by omega) ▸ dvd_add hg1 hg2
    have h2A : g ∣ 2 * A :=
      (Nat.dvd_add_right hg2).mp ((show (B - A) + 2 * A = B + A by omega).symm ▸ hg1)
    exact Nat.dvd_gcd (hg_cop.dvd_of_dvd_mul_left h2A) (hg_cop.dvd_of_dvd_mul_left h2B)
  · set h := Nat.gcd A B
    have hdA : h ∣ A := Nat.gcd_dvd_left A B
    have hdB : h ∣ B := Nat.gcd_dvd_right A B
    obtain ⟨kA, hkA⟩ := hdA
    obtain ⟨kB, hkB⟩ := hdB
    refine Nat.dvd_gcd (dvd_add ⟨kB, hkB⟩ ⟨kA, hkA⟩) ⟨kB - kA, ?_⟩
    rw [hkA, hkB, ← Nat.mul_sub_left_distrib]

/-- Unnormalized line-level bridge: if `0 < A < B`, `A ^ 2 + B ^ 2 = c ^ 2` with `c % 2 = 1`, and
`x, z : ℕ` satisfy `x ^ 2 = c ^ 2 - d`, `z ^ 2 = c ^ 2 + d`, and `2 * A * B = |d|`, then
`Nat.gcd z x = Nat.gcd A B`. -/
theorem antipodal_gcd_eq_pythagorean_leg_gcd {A B c x z : ℕ} {d : ℤ}
    (hA : 0 < A) (hAB : A < B) (hpy : A ^ 2 + B ^ 2 = c ^ 2) (hc_odd : c % 2 = 1)
    (hx : (x : ℤ) ^ 2 = (c : ℤ) ^ 2 - d) (hz : (z : ℤ) ^ 2 = (c : ℤ) ^ 2 + d)
    (hd : 2 * (A : ℤ) * (B : ℤ) = |d|) :
    Nat.gcd z x = Nat.gcd A B := by
  have hodd : (A + B) % 2 = 1 := (pythagorean_legs_opposite_parity_of_odd_hyp hpy hc_odd).2.1
  rcases le_or_lt 0 d with hd_nn | hd_neg
  · obtain ⟨hx_eq, hz_eq, _, _, _, _⟩ :=
      antipodal_roots_of_pythagorean_step x z hA hAB hpy hx hz (by rwa [abs_of_nonneg hd_nn] at hd)
    rw [← hx_eq, ← hz_eq]; exact gcd_add_sub_eq_gcd_of_odd_sum hAB.le hodd
  · obtain ⟨hz_eq, hx_eq, _, _, _, _⟩ :=
      antipodal_roots_of_pythagorean_step z x (d := -d) hA hAB hpy (by linarith) (by linarith)
        (by rwa [abs_of_neg hd_neg] at hd)
    rw [Nat.gcd_comm, ← hz_eq, ← hx_eq]; exact gcd_add_sub_eq_gcd_of_odd_sum hAB.le hodd

/-- On any normalized primitive `R` (`0 < v < u`), the 4 antipodal root GCDs equal the 4 canonical
Pythagorean leg GCDs line-by-line. -/
theorem primitive_normalized_antipodal_gcds_eq_leg_gcds (R : RootSquare3x3) {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hv : 0 < v) (hvu : v < u) :
    Nat.gcd R.r22 R.r00 = Nat.gcd (legP1 R) (legQ1 R) ∧
    Nat.gcd R.r20 R.r02 = Nat.gcd (legP2 R) (legQ2 R) ∧
    Nat.gcd R.r01 R.r21 = Nat.gcd (legP3 R) (legQ3 R) ∧
    Nat.gcd R.r10 R.r12 = Nat.gcd (legP4 R) (legQ4 R) := by
  have hc_odd : R.r11 % 2 = 1 := primitive_center_mod_two R hpos hprim hmag
  obtain ⟨h1, h2, h3, h4, _, _, _, _, r1, r2, r3, r4, _, _, _⟩ :=
    normalized_canonical_legs_link_roots R C u v hpos hluc hv hvu
  exact ⟨r1.1 ▸ r1.2 ▸ gcd_add_sub_eq_gcd_of_odd_sum h1.2.1.le
      (pythagorean_legs_opposite_parity_of_odd_hyp h1.2.2 hc_odd).2.1,
    r2.1 ▸ r2.2 ▸ gcd_add_sub_eq_gcd_of_odd_sum h2.2.1.le
      (pythagorean_legs_opposite_parity_of_odd_hyp h2.2.2 hc_odd).2.1,
    r3.1 ▸ r3.2 ▸ gcd_add_sub_eq_gcd_of_odd_sum h3.2.1.le
      (pythagorean_legs_opposite_parity_of_odd_hyp h3.2.2 hc_odd).2.1,
    r4.1 ▸ r4.2 ▸ gcd_add_sub_eq_gcd_of_odd_sum h4.2.1.le
      (pythagorean_legs_opposite_parity_of_odd_hyp h4.2.2 hc_odd).2.1⟩

/-! ### Section 2: Top-Exponent Exclusion on `c = p ^ a * q ^ b` -/

/-- The list of 4 antipodal root GCDs `(r22,r00), (r20,r02), (r01,r21), (r10,r12)` of `R`. -/
def antipodalGCDList (R : RootSquare3x3) : List ℕ :=
  [Nat.gcd R.r22 R.r00, Nat.gcd R.r20 R.r02, Nat.gcd R.r01 R.r21, Nat.gcd R.r10 R.r12]

private theorem mem_twoPrimeAreas_1 (a₁ b₁ p a₂ b₂ q : ℤ) :
    |P₁ p a₂ * Q₁ p b₂| ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q := List.Mem.head _

private theorem mem_twoPrimeAreas_2 (a₁ b₁ p a₂ b₂ q : ℤ) :
    |P₂ q a₁ * Q₂ q b₁| ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q := List.Mem.tail _ (List.Mem.head _)

private theorem mem_twoPrimeAreas_3 (a₁ b₁ p a₂ b₂ q : ℤ) :
    |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

private theorem mem_twoPrimeAreas_4 (a₁ b₁ p a₂ b₂ q : ℤ) :
    |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem eq_or_eq_neg_of_abs_eq_abs {x y : ℤ} (h : |x| = |y|) : x = y ∨ x = -y := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩
  · left; omega
  · right; omega
  · right; omega
  · left; omega

private theorem eq_prime_pow_of_dvd_mul_pow {p q a b g : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hdvd : g ∣ p ^ a * q ^ b)
    (hpg : p ∣ g) (hnqg : ¬ q ∣ g) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ a ∧ g = p ^ k := by
  have hcop : Nat.Coprime g (q ^ b) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp
    · exact (Nat.coprime_pow_right_iff hb_pos g q).mpr (hq.coprime_iff_not_dvd.mpr hnqg).symm
  obtain ⟨k, hka, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hcop.dvd_of_dvd_mul_right hdvd)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact absurd hpg hp.not_dvd_one
  · exact ⟨k, hk_pos, hka, rfl⟩

private theorem abs_P₃_ne_abs_P₄ {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| ≠ |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| := by
  intro habs_eq
  rcases eq_or_eq_neg_of_abs_eq_abs habs_eq with hpos_eq | hneg_eq
  · have hsub := area_P₃_Q₃_sub_P₄_Q₄ a₁ b₁ a₂ b₂
    have hlt0 : a₂ ^ 2 - b₂ ^ 2 < 0 := by nlinarith
    have hmul_neg : 2 * a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlt0
    linarith
  · have hadd := area_P₃_Q₃_add_P₄_Q₄ a₁ b₁ a₂ b₂
    have hlt0 : a₁ ^ 2 - b₁ ^ 2 < 0 := by nlinarith
    have hmul_neg : 2 * a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlt0
    linarith

private theorem exists_min_max_pair {p q a b : ℕ} {X Y : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {a₁ a₂ : ℕ} (hnp₁ : ¬ p ∣ a₁) (hnq₂ : ¬ q ∣ a₂)
    (hsq : X ^ 2 + Y ^ 2 = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2)
    (hlin_p : ∀ r : ℕ, (r : ℤ) ∣ X → (r : ℤ) ∣ Y → (r : ℤ) ∣ (a₁ : ℤ) * ((q ^ b : ℕ) : ℤ) ^ 2)
    (hlin_q : ∀ r : ℕ, (r : ℤ) ∣ X → (r : ℤ) ∣ Y → (r : ℤ) ∣ (a₂ : ℤ) * ((p ^ a : ℕ) : ℤ) ^ 2) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 ∧
      Nat.Coprime A B ∧ ((A * B : ℕ) : ℤ) = |X * Y| := by
  refine ⟨min X.natAbs Y.natAbs, max X.natAbs Y.natAbs, ?_⟩
  have hsq_nat : X.natAbs ^ 2 + Y.natAbs ^ 2 = (p ^ a * q ^ b) ^ 2 := by
    have hZ : ((X.natAbs ^ 2 + Y.natAbs ^ 2 : ℕ) : ℤ) = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsq]
    exact Nat.cast_inj.mp hZ
  have hpy : (min X.natAbs Y.natAbs) ^ 2 + (max X.natAbs Y.natAbs) ^ 2 = (p ^ a * q ^ b) ^ 2 := by
    rcases le_total X.natAbs Y.natAbs with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hsq_nat
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; linarith
  have hgcd_eq : Nat.gcd (min X.natAbs Y.natAbs) (max X.natAbs Y.natAbs) =
      Nat.gcd X.natAbs Y.natAbs := by
    rcases le_total X.natAbs Y.natAbs with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle, Nat.gcd_comm]
  have hnp_g : ¬ p ∣ Nat.gcd X.natAbs Y.natAbs := by
    intro hpg
    have hpX : (p : ℤ) ∣ X := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
    have hpY : (p : ℤ) ∣ Y := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_right _ _))
    have hmul : p ∣ a₁ * (q ^ b) ^ 2 :=
      Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul, Nat.cast_pow] using hlin_p p hpX hpY)
    have hcop_pq : Nat.Coprime p ((q ^ b) ^ 2) :=
      (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
        ((Nat.coprime_pow_right_iff (by omega : 0 < b) _ _).mpr
          (hp.coprime_iff_not_dvd.mpr fun hd => hpq ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)))
    exact hnp₁ (hcop_pq.dvd_of_dvd_mul_right hmul)
  have hnq_g : ¬ q ∣ Nat.gcd X.natAbs Y.natAbs := by
    intro hqg
    have hqX : (q : ℤ) ∣ X := Int.natCast_dvd.mpr (hqg.trans (Nat.gcd_dvd_left _ _))
    have hqY : (q : ℤ) ∣ Y := Int.natCast_dvd.mpr (hqg.trans (Nat.gcd_dvd_right _ _))
    have hmul : q ∣ a₂ * (p ^ a) ^ 2 :=
      Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul, Nat.cast_pow] using hlin_q q hqX hqY)
    have hcop_qp : Nat.Coprime q ((p ^ a) ^ 2) :=
      (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
        ((Nat.coprime_pow_right_iff (by omega : 0 < a) _ _).mpr
          (hq.coprime_iff_not_dvd.mpr fun hd => hpq.symm ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)))
    exact hnq₂ (hcop_qp.dvd_of_dvd_mul_right hmul)
  have hcop : Nat.Coprime (min X.natAbs Y.natAbs) (max X.natAbs Y.natAbs) :=
    (two_prime_power_coprime_iff hp hq ha hb hpy).1.mpr (hgcd_eq ▸ ⟨hnp_g, hnq_g⟩)
  have hA_pos : 0 < min X.natAbs Y.natAbs :=
    Nat.pos_of_ne_zero fun h0 =>
      ((two_prime_power_coprime_iff hp hq ha hb hpy).2.mp hcop).1 (h0 ▸ dvd_zero p)
  have hne : min X.natAbs Y.natAbs ≠ max X.natAbs Y.natAbs := by
    intro heq; rw [heq] at hpy
    have h2sq : 2 ∣ (p ^ a * q ^ b) ^ 2 := ⟨(max X.natAbs Y.natAbs) ^ 2, by linarith⟩
    have h2 : 2 ∣ p ^ a * q ^ b := Nat.prime_two.dvd_of_dvd_pow h2sq
    rcases Nat.prime_two.dvd_mul.mp h2 with h2p | h2q
    · have := (hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2p)).resolve_left (by decide); omega
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2q)).resolve_left (by decide); omega
  have hprod : ((min X.natAbs Y.natAbs * max X.natAbs Y.natAbs : ℕ) : ℤ) = |X * Y| := by
    have hmn : min X.natAbs Y.natAbs * max X.natAbs Y.natAbs = (X * Y).natAbs := by
      rw [Int.natAbs_mul]
      rcases le_total X.natAbs Y.natAbs with hle | hle
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
      · rw [Nat.min_eq_right hle, Nat.max_eq_left hle, mul_comm]
    rw [hmn, Int.natCast_natAbs]
  exact ⟨hA_pos, lt_of_le_of_ne ((min_le_left _ _).trans (le_max_left _ _)) hne, hpy, hcop, hprod⟩

private theorem primitive_and_top_scaled_areas_mem {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      0 < a₁ ∧ 0 < b₁ ∧ 0 < a₂ ∧ 0 < b₂ ∧
      a₁ ^ 2 + b₁ ^ 2 = ((p ^ a : ℕ) : ℤ) ^ 2 ∧
      a₂ ^ 2 + b₂ ^ 2 = ((q ^ b : ℕ) : ℤ) ^ 2 ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
        ((A * B : ℕ) : ℤ) ∈ twoPrimeAreas a₁ b₁ (p ^ a : ℕ) a₂ b₂ (q ^ b : ℕ)) ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 →
        p ^ a ∣ Nat.gcd A B → ¬ q ∣ Nat.gcd A B →
        ((A * B : ℕ) : ℤ) ∈ twoPrimeAreas a₁ b₁ (p ^ a : ℕ) a₂ b₂ (q ^ b : ℕ)) ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 →
        q ^ b ∣ Nat.gcd A B → ¬ p ∣ Nat.gcd A B →
        ((A * B : ℕ) : ℤ) ∈ twoPrimeAreas a₁ b₁ (p ^ a : ℕ) a₂ b₂ (q ^ b : ℕ)) := by
  obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hab₁, hpy₁, hnp₁⟩, huniq₁⟩ :=
    existsUnique_prime_power_primitive_pair hp hp1 ha
  obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hab₂, hpy₂, hnq₂⟩, huniq₂⟩ :=
    existsUnique_prime_power_primitive_pair hq hq1 hb
  dsimp only at ha₁ hab₁ hpy₁ hnp₁ ha₂ hab₂ hpy₂ hnq₂
  have hpy₁Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = ((p ^ a : ℕ) : ℤ) ^ 2 := by exact_mod_cast hpy₁
  have hpy₂Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = ((q ^ b : ℕ) : ℤ) ^ 2 := by exact_mod_cast hpy₂
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  have hb₂ : 0 < b₂ := lt_trans ha₂ hab₂
  refine ⟨a₁, b₁, a₂, b₂, by exact_mod_cast ha₁, by exact_mod_cast hb₁,
    by exact_mod_cast ha₂, by exact_mod_cast hb₂, hpy₁Z, hpy₂Z, ?_, ?_, ?_⟩
  · have hcast_pq : (((p ^ a : ℕ) : ℤ) * ((q ^ b : ℕ) : ℤ)) ^ 2 =
        ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 := by push_cast; ring
    obtain ⟨A₃, B₃, h3A, h3AB, h3py, h3cop, h3area⟩ := exists_min_max_pair hp hq hpq hp1 hq1 ha hb hnp₁ hnq₂
      ((sq_sum_P₃_Q₃ hpy₁Z hpy₂Z).trans hcast_pq)
      (fun r hX hY => by
        have hcomb : (r : ℤ) ∣ P₃ (a₁ : ℤ) b₁ a₂ b₂ * a₂ + Q₃ (a₁ : ℤ) b₁ a₂ b₂ * b₂ :=
          dvd_add (dvd_mul_of_dvd_left hX _) (dvd_mul_of_dvd_left hY _)
        have hid : P₃ (a₁ : ℤ) b₁ a₂ b₂ * a₂ + Q₃ (a₁ : ℤ) b₁ a₂ b₂ * b₂ =
            (a₁ : ℤ) * ((a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2) := by simp [P₃, Q₃]; ring
        rwa [hid, hpy₂Z] at hcomb)
      (fun r hX hY => by
        have hcomb : (r : ℤ) ∣ P₃ (a₁ : ℤ) b₁ a₂ b₂ * a₁ + Q₃ (a₁ : ℤ) b₁ a₂ b₂ * b₁ :=
          dvd_add (dvd_mul_of_dvd_left hX _) (dvd_mul_of_dvd_left hY _)
        have hid : P₃ (a₁ : ℤ) b₁ a₂ b₂ * a₁ + Q₃ (a₁ : ℤ) b₁ a₂ b₂ * b₁ =
            (a₂ : ℤ) * ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) := by simp [P₃, Q₃]; ring
        rwa [hid, hpy₁Z] at hcomb)
    obtain ⟨A₄, B₄, h4A, h4AB, h4py, h4cop, h4area⟩ := exists_min_max_pair hp hq hpq hp1 hq1 ha hb hnp₁ hnq₂
      ((sq_sum_P₄_Q₄ hpy₁Z hpy₂Z).trans hcast_pq)
      (fun r hX hY => by
        have hcomb : (r : ℤ) ∣ P₄ (a₁ : ℤ) b₁ a₂ b₂ * a₂ + Q₄ (a₁ : ℤ) b₁ a₂ b₂ * b₂ :=
          dvd_add (dvd_mul_of_dvd_left hX _) (dvd_mul_of_dvd_left hY _)
        have hid : P₄ (a₁ : ℤ) b₁ a₂ b₂ * a₂ + Q₄ (a₁ : ℤ) b₁ a₂ b₂ * b₂ =
            (a₁ : ℤ) * ((a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2) := by simp [P₄, Q₄]; ring
        rwa [hid, hpy₂Z] at hcomb)
      (fun r hX hY => by
        have hcomb : (r : ℤ) ∣ P₄ (a₁ : ℤ) b₁ a₂ b₂ * a₁ - Q₄ (a₁ : ℤ) b₁ a₂ b₂ * b₁ :=
          dvd_sub (dvd_mul_of_dvd_left hX _) (dvd_mul_of_dvd_left hY _)
        have hid : P₄ (a₁ : ℤ) b₁ a₂ b₂ * a₁ - Q₄ (a₁ : ℤ) b₁ a₂ b₂ * b₁ =
            (a₂ : ℤ) * ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) := by simp [P₄, Q₄]; ring
        rwa [hid, hpy₁Z] at hcomb)
    have hne34 : (A₃, B₃) ≠ (A₄, B₄) := by
      intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact abs_P₃_ne_abs_P₄ (by exact_mod_cast ha₁) (by exact_mod_cast hb₁)
        (by exact_mod_cast ha₂) (by exact_mod_cast hb₂)
        (by exact_mod_cast hab₁) (by exact_mod_cast hab₂) (h3area.symm.trans h4area)
    intro A B hA hAB hpy hcop
    rcases completely_primitive_at_most_two hp hq hpq hp1 hq1 ha hb
        hA hAB hpy hcop h3A h3AB h3py h3cop h4A h4AB h4py h4cop with
      e3 | e4 | e34
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
      rw [h3area]; exact mem_twoPrimeAreas_3 _ _ _ _ _ _
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
      rw [h4area]; exact mem_twoPrimeAreas_4 _ _ _ _ _ _
    · exact absurd e34 hne34
  · intro A B hA hAB hpy hd_pa hnq_g
    have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
    have hdA := hd_pa.trans (Nat.gcd_dvd_left A B)
    have hdB := hd_pa.trans (Nat.gcd_dvd_right A B)
    obtain ⟨A', rfl⟩ := hdA
    obtain ⟨B', rfl⟩ := hdB
    have hA' : 0 < A' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hA
    have hAB' : A' < B' := lt_of_mul_lt_mul_left hAB (Nat.zero_le _)
    have hpy' : A' ^ 2 + B' ^ 2 = (q ^ b) ^ 2 := by
      apply Nat.mul_left_cancel (Nat.pow_pos hpa_pos (n := 2))
      calc (p ^ a) ^ 2 * (A' ^ 2 + B' ^ 2) = (p ^ a * A') ^ 2 + (p ^ a * B') ^ 2 := by ring
        _ = (p ^ a * q ^ b) ^ 2 := hpy
        _ = (p ^ a) ^ 2 * (q ^ b) ^ 2 := by ring
    have hnqA' : ¬ q ∣ A' := fun hqA' => by
      have hqg' := (prime_dvd_left_iff_dvd_gcd hq (dvd_pow_self q (by omega)) hpy').mp hqA'
      exact hnq_g (Nat.dvd_gcd (dvd_mul_of_dvd_right hqA' _)
        (dvd_mul_of_dvd_right (hqg'.trans (Nat.gcd_dvd_right _ _)) _))
    obtain ⟨eA', eB'⟩ := Prod.mk.inj (huniq₂ (A', B') ⟨hA', hAB', hpy', hnqA'⟩)
    rw [eA', eB']
    have harea : ((p ^ a * a₂ * (p ^ a * b₂) : ℕ) : ℤ) =
        |P₁ (p ^ a : ℕ) a₂ * Q₁ (p ^ a : ℕ) b₂| := by
      have hp_posZ : (0 : ℤ) < ((p ^ a : ℕ) : ℤ) ^ 2 * (a₂ : ℤ) * (b₂ : ℤ) := by
        have : 0 < p ^ a := hpa_pos
        positivity
      rw [area_P₁_Q₁, abs_of_pos hp_posZ]; push_cast; ring
    rw [harea]; exact mem_twoPrimeAreas_1 _ _ _ _ _ _
  · intro A B hA hAB hpy hd_qb hnp_g
    have hqb_pos : 0 < q ^ b := pow_pos hq.pos b
    have hdA := hd_qb.trans (Nat.gcd_dvd_left A B)
    have hdB := hd_qb.trans (Nat.gcd_dvd_right A B)
    obtain ⟨A', rfl⟩ := hdA
    obtain ⟨B', rfl⟩ := hdB
    have hA' : 0 < A' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hA
    have hAB' : A' < B' := lt_of_mul_lt_mul_left hAB (Nat.zero_le _)
    have hpy' : A' ^ 2 + B' ^ 2 = (p ^ a) ^ 2 := by
      apply Nat.mul_left_cancel (Nat.pow_pos hqb_pos (n := 2))
      calc (q ^ b) ^ 2 * (A' ^ 2 + B' ^ 2) = (q ^ b * A') ^ 2 + (q ^ b * B') ^ 2 := by ring
        _ = (p ^ a * q ^ b) ^ 2 := hpy
        _ = (q ^ b) ^ 2 * (p ^ a) ^ 2 := by ring
    have hnpA' : ¬ p ∣ A' := fun hpA' => by
      have hpg' := (prime_dvd_left_iff_dvd_gcd hp (dvd_pow_self p (by omega)) hpy').mp hpA'
      exact hnp_g (Nat.dvd_gcd (dvd_mul_of_dvd_right hpA' _)
        (dvd_mul_of_dvd_right (hpg'.trans (Nat.gcd_dvd_right _ _)) _))
    obtain ⟨eA', eB'⟩ := Prod.mk.inj (huniq₁ (A', B') ⟨hA', hAB', hpy', hnpA'⟩)
    rw [eA', eB']
    have harea : ((q ^ b * a₁ * (q ^ b * b₁) : ℕ) : ℤ) =
        |P₂ (q ^ b : ℕ) a₁ * Q₂ (q ^ b : ℕ) b₁| := by
      have hq_posZ : (0 : ℤ) < ((q ^ b : ℕ) : ℤ) ^ 2 * (a₁ : ℤ) * (b₁ : ℤ) := by
        have : 0 < q ^ b := hqb_pos
        positivity
      rw [area_P₂_Q₂, abs_of_pos hq_posZ]; push_cast; ring
    rw [harea]; exact mem_twoPrimeAreas_2 _ _ _ _ _ _

private theorem step_areas_mem_twoPrimeAreas_false {a₁ b₁ P a₂ b₂ Q u v d₁ d₂ d₃ d₄ : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = P ^ 2) (hsq₂ : a₂ ^ 2 + b₂ ^ 2 = Q ^ 2)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hd₄ : 0 < d₄)
    (hnd : [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup)
    (s1 : 2 * d₁ = |u|) (s2 : 2 * d₂ = |v|) (s3 : 2 * d₃ = |u + v|) (s4 : 2 * d₄ = |u - v|)
    (m1 : d₁ ∈ twoPrimeAreas a₁ b₁ P a₂ b₂ Q) (m2 : d₂ ∈ twoPrimeAreas a₁ b₁ P a₂ b₂ Q)
    (m3 : d₃ ∈ twoPrimeAreas a₁ b₁ P a₂ b₂ Q) (m4 : d₄ ∈ twoPrimeAreas a₁ b₁ P a₂ b₂ Q) :
    False := by
  have ne_d : ∀ {x y w₁ w₂ : ℤ}, w₁.natAbs ≠ w₂.natAbs → 2 * x = |w₁| → 2 * y = |w₂| → x ≠ y := by
    intro x y w₁ w₂ hne e1 e2 heq
    apply hne
    have hZ : ((w₁.natAbs : ℕ) : ℤ) = ((w₂.natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← e1, ← e2, heq]
    exact Nat.cast_inj.mp hZ
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, _⟩ := hnd
  have d12 := ne_d n12 s1 s2; have d13 := ne_d n13 s1 s3
  have d14 := ne_d n14 s1 s4; have d23 := ne_d n23 s2 s3; have d24 := ne_d n24 s2 s4
  have combo : (d₃ = d₁ + d₂ ∧ (d₄ = d₁ - d₂ ∨ d₄ = d₂ - d₁)) ∨
      (d₄ = d₁ + d₂ ∧ (d₃ = d₁ - d₂ ∨ d₃ = d₂ - d₁)) := by
    clear m1 m2 m3 m4 hsq₁ hsq₂ d12 d13 d14 d23 d24 n12 n13 n14 n23 n24
    rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases v with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u + v) with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases (u - v) with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inl ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inl ⟨by linarith, Or.inr (by linarith)⟩
    · linarith
    · linarith
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · linarith
    · exact Or.inr ⟨by linarith, Or.inr (by linarith)⟩
    · linarith
    · linarith
    · exact Or.inr ⟨by linarith, Or.inr (by linarith)⟩
    · linarith
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · linarith
    · linarith
    · exact Or.inl ⟨by linarith, Or.inr (by linarith)⟩
    · exact Or.inl ⟨by linarith, Or.inl (by linarith)⟩
  rcases combo with ⟨hsum, hdiff⟩ | ⟨hsum, hdiff⟩
  · exact two_prime_areas_no_four_sum_diff ha₁ hb₁ ha₂ hb₂ hsq₁ hsq₂
      hd₁ hd₂ hd₃ hd₄ d12 d14 d24 hsum hdiff m1 m2 m3 m4
  · exact two_prime_areas_no_four_sum_diff ha₁ hb₁ ha₂ hb₂ hsq₁ hsq₂
      hd₁ hd₂ hd₄ hd₃ d12 d13 d23 hsum hdiff m1 m2 m4 m3

/-- **Structure & Top-Exponent Exclusion Theorem for `antipodalGCDList R` (`c = p ^ a * q ^ b`)**:
In any primitive `R` with `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes, `1 ≤ a`, `1 ≤ b`),
`G = antipodalGCDList R` has exact `2` entries equal to `1`, exact `1` pure `p`-power `p ^ k`
(`1 ≤ k ≤ a`), exact `1` pure `q`-power `q ^ m` (`1 ≤ m ≤ b`), and **never** contains both `p ^ a`
and `q ^ b` simultaneously (`¬ (p ^ a ∈ G ∧ q ^ b ∈ G)`). -/
theorem primitive_two_prime_power_antipodal_gcd_structure {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    let G := antipodalGCDList R
    G.count 1 = 2 ∧
    (∃ g ∈ G, ∃ k : ℕ, 1 ≤ k ∧ k ≤ a ∧ g = p ^ k) ∧
    (∃ g ∈ G, ∃ m : ℕ, 1 ≤ m ∧ m ≤ b ∧ g = q ^ m) ∧
    (∀ g ∈ G, g = 1 ∨ (p ∣ g ∧ ¬ q ∣ g ∧ g ∣ p ^ a) ∨ (q ∣ g ∧ ¬ p ∣ g ∧ g ∣ q ^ b)) ∧
    ¬ (p ^ a ∈ G ∧ q ^ b ∈ G) := by
  dsimp only
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hp1 : p % 4 = 1 := hmod p hp (hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
  have hq1 : q % 4 = 1 := hmod q hq (hcen ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
  have hc_odd : R.r11 % 2 = 1 := primitive_center_mod_two R hpos hprim hmag
  obtain ⟨⟨M, hM⟩, hdist, _⟩ := id hmag
  set C := R.toSquare.a11
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  obtain ⟨hnd_s, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct C u v (hluc ▸ hdist)
  have mk_tri : ∀ (x y : ℕ) (d : ℤ), 0 < x → 0 < y → (x : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 - d →
      (y : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 + d → d ≠ 0 →
      ∃ A B : ℕ, 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = R.r11 ^ 2 ∧
        2 * (A : ℤ) * B = |d| ∧ Nat.gcd y x = Nat.gcd A B := by
    intro x y d hx0 hy0 hx hy hd0
    have hxp : IsPosSquare ((x : ℤ) ^ 2) := ⟨by positivity, x, rfl⟩
    have hyp : IsPosSquare ((y : ℤ) ^ 2) := ⟨by positivity, y, rfl⟩
    obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair R.r11 hpos.2.2.2.2.1
      ((x : ℤ) ^ 2) ((y : ℤ) ^ 2) (by linarith) hxp hyp (by omega)
    have hs' : 2 * (A : ℤ) * B = |d| := by
      rw [hs, show (x : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 = -d by linarith, abs_neg]
    exact ⟨A, B, hA, hAB, hpy, hs', antipodal_gcd_eq_pythagorean_leg_gcd hA hAB hpy hc_odd hx hy hs'⟩
  obtain ⟨h00, h01, h02, h10, _, h12, h20, h21, h22⟩ := id hpos
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s, hg1⟩ := mk_tri R.r00 R.r22 u h00 h22
    (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc)
    (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a22 hluc) hu0
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s, hg2⟩ := mk_tri R.r02 R.r20 v h02 h20
    (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc)
    (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a20 hluc) hv0
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s, hg3⟩ := mk_tri R.r21 R.r01 (u + v) h21 h01
    (by have := congrArg Square3x3.a21 hluc; dsimp [C, RootSquare3x3.toSquare, lucasSquare] at this; linarith)
    (by have := congrArg Square3x3.a01 hluc; dsimp [C, RootSquare3x3.toSquare, lucasSquare] at this; linarith) hadd0
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s, hg4⟩ := mk_tri R.r12 R.r10 (u - v) h12 h10
    (by have := congrArg Square3x3.a12 hluc; dsimp [C, RootSquare3x3.toSquare, lucasSquare] at this; linarith)
    (by have := congrArg Square3x3.a10 hluc; dsimp [C, RootSquare3x3.toSquare, lucasSquare] at this; linarith) hsub0
  have hmain := primitive_two_prime_power_lucas_triangles hp hq hpq ha hb R hpos hprim hmag hcen
    hluc h1p h1q h1c h2p h2q h2c h3p h3q h3c h4p h4q h4c h1s h2s h3s h4s
  dsimp only at hmain
  obtain ⟨_hnd, hcnt_cop, _hmem, _hcnt_p, ⟨xp, ⟨hxp_mem, hxp_p, hxp_nq⟩, hxp_uniq⟩,
    _hcnt_q, ⟨xq, ⟨hxq_mem, hxq_q, hxq_np⟩, hxq_uniq⟩, hno_pq⟩ := hmain
  have hG_eq : antipodalGCDList R =
      [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄] := by
    simp [antipodalGCDList, hg1, hg2, hg3, hg4]
  have hdvd_c : ∀ g ∈ antipodalGCDList R, g ∣ p ^ a * q ^ b := by
    obtain ⟨l01, l22, l20, l10⟩ := four_antipodal_gcd_laws R hpos hmag
    intro g hg; rw [← hcen]
    simp only [antipodalGCDList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact l22.1 ▸ Nat.gcd_dvd_left _ _
    · exact l20.1 ▸ Nat.gcd_dvd_left _ _
    · exact l01.1 ▸ Nat.gcd_dvd_left _ _
    · exact l10.1 ▸ Nat.gcd_dvd_left _ _
  have hcount1 : (antipodalGCDList R).count 1 = 2 := by
    rw [hG_eq]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, List.countP_cons, List.countP_nil,
      Nat.Coprime, decide_eq_true_eq] at hcnt_cop ⊢
    split_ifs at hcnt_cop ⊢ <;> omega
  have map_mem : ∀ x ∈ [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)],
      Nat.gcd x.1 x.2 ∈ antipodalGCDList R := by
    intro x hx; rw [hG_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hex_p : ∃ g ∈ antipodalGCDList R, ∃ k : ℕ, 1 ≤ k ∧ k ≤ a ∧ g = p ^ k :=
    ⟨Nat.gcd xp.1 xp.2, map_mem xp hxp_mem,
      eq_prime_pow_of_dvd_mul_pow hp hq (hdvd_c _ (map_mem xp hxp_mem)) hxp_p hxp_nq⟩
  have hex_q : ∃ g ∈ antipodalGCDList R, ∃ m : ℕ, 1 ≤ m ∧ m ≤ b ∧ g = q ^ m := by
    have hdq : Nat.gcd xq.1 xq.2 ∣ q ^ b * p ^ a := by rw [mul_comm]; exact hdvd_c _ (map_mem xq hxq_mem)
    exact ⟨Nat.gcd xq.1 xq.2, map_mem xq hxq_mem,
      eq_prime_pow_of_dvd_mul_pow hq hp hdq hxq_q hxq_np⟩
  have htri : ∀ g ∈ antipodalGCDList R,
      g = 1 ∨ (p ∣ g ∧ ¬ q ∣ g ∧ g ∣ p ^ a) ∨ (q ∣ g ∧ ¬ p ∣ g ∧ g ∣ q ^ b) := by
    intro g hg
    have hno : ¬ (p ∣ g ∧ q ∣ g) := by
      rw [hG_eq] at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact hno_pq (p₁, q₁) (List.Mem.head _)
      · exact hno_pq (p₂, q₂) (List.Mem.tail _ (List.Mem.head _))
      · exact hno_pq (p₃, q₃) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      · exact hno_pq (p₄, q₄) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    by_cases hpg : p ∣ g
    · have hnqg : ¬ q ∣ g := fun hqg => hno ⟨hpg, hqg⟩
      obtain ⟨k, _, hka, rfl⟩ := eq_prime_pow_of_dvd_mul_pow hp hq (hdvd_c g hg) hpg hnqg
      exact Or.inr (Or.inl ⟨hpg, hnqg, Nat.pow_dvd_pow p hka⟩)
    · by_cases hqg : q ∣ g
      · have hdq : g ∣ q ^ b * p ^ a := by rw [mul_comm]; exact hdvd_c g hg
        obtain ⟨m, _, hmb, rfl⟩ := eq_prime_pow_of_dvd_mul_pow hq hp hdq hqg hpg
        exact Or.inr (Or.inr ⟨hqg, hpg, Nat.pow_dvd_pow q hmb⟩)
      · left
        rw [Nat.eq_one_iff_not_exists_prime_dvd]
        intro r hr hrd
        rcases hr.dvd_mul.mp (hrd.trans (hdvd_c g hg)) with hrp | hrq
        · have req := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrp)).resolve_left hr.ne_one
          exact hpg (req ▸ hrd)
        · have req := (hq.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrq)).resolve_left hr.ne_one
          exact hqg (req ▸ hrd)
  refine ⟨hcount1, hex_p, hex_q, htri, ?_⟩
  rintro ⟨hpa_mem, hqb_mem⟩
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hsq₁, hsq₂, hm_cop, hm_pa, hm_qb⟩ :=
    primitive_and_top_scaled_areas_mem hp hq hpq hp1 hq1 ha hb
  have hT_areas : ∀ x ∈ [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)],
      ((x.1 * x.2 : ℕ) : ℤ) ∈ twoPrimeAreas a₁ b₁ (p ^ a : ℕ) a₂ b₂ (q ^ b : ℕ) := by
    intro x hx
    have hx_props : 0 < x.1 ∧ x.1 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = (p ^ a * q ^ b) ^ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨h1p, h1q, hcen ▸ h1c⟩
      · exact ⟨h2p, h2q, hcen ▸ h2c⟩
      · exact ⟨h3p, h3q, hcen ▸ h3c⟩
      · exact ⟨h4p, h4q, hcen ▸ h4c⟩
    rcases htri (Nat.gcd x.1 x.2) (map_mem x hx) with hg_one | ⟨hpg, hnqg, _⟩ | ⟨hqg, hnpg, _⟩
    · exact hm_cop x.1 x.2 hx_props.1 hx_props.2.1 hx_props.2.2 hg_one
    · have hpa_eq : Nat.gcd x.1 x.2 = p ^ a := by
        rw [hG_eq] at hpa_mem
        have hpa_p : p ∣ p ^ a ∧ ¬ q ∣ p ^ a :=
          ⟨dvd_pow_self p (by omega), fun hqp => hpq.symm ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqp)).resolve_left hq.ne_one)⟩
        have hx_xp : x = xp := hxp_uniq x ⟨hx, hpg, hnqg⟩
        have hpa_xp : p ^ a = Nat.gcd xp.1 xp.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa_mem
          rcases hpa_mem with h | h | h | h
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxp_uniq (p₁, q₁) ⟨by simp, h ▸ hpa_p.1, h ▸ hpa_p.2⟩))
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxp_uniq (p₂, q₂) ⟨by simp, h ▸ hpa_p.1, h ▸ hpa_p.2⟩))
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxp_uniq (p₃, q₃) ⟨by simp, h ▸ hpa_p.1, h ▸ hpa_p.2⟩))
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxp_uniq (p₄, q₄) ⟨by simp, h ▸ hpa_p.1, h ▸ hpa_p.2⟩))
        rw [hx_xp, hpa_xp]
      exact hm_pa x.1 x.2 hx_props.1 hx_props.2.1 hx_props.2.2 (hpa_eq ▸ dvd_rfl) hnqg
    · have hqb_eq : Nat.gcd x.1 x.2 = q ^ b := by
        rw [hG_eq] at hqb_mem
        have hqb_q : q ∣ q ^ b ∧ ¬ p ∣ q ^ b :=
          ⟨dvd_pow_self q (by omega), fun hpq' => hpq ((hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpq')).resolve_left hp.ne_one)⟩
        have hx_xq : x = xq := hxq_uniq x ⟨hx, hqg, hnpg⟩
        have hqb_xq : q ^ b = Nat.gcd xq.1 xq.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb_mem
          rcases hqb_mem with h | h | h | h
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxq_uniq (p₁, q₁) ⟨by simp, h ▸ hqb_q.1, h ▸ hqb_q.2⟩))
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxq_uniq (p₂, q₂) ⟨by simp, h ▸ hqb_q.1, h ▸ hqb_q.2⟩))
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxq_uniq (p₃, q₃) ⟨by simp, h ▸ hqb_q.1, h ▸ hqb_q.2⟩))
          · exact h.trans (congrArg (fun z => Nat.gcd z.1 z.2) (hxq_uniq (p₄, q₄) ⟨by simp, h ▸ hqb_q.1, h ▸ hqb_q.2⟩))
        rw [hx_xq, hqb_xq]
      exact hm_qb x.1 x.2 hx_props.1 hx_props.2.1 hx_props.2.2 (hqb_eq ▸ dvd_rfl) hnpg
  have a_pos : ∀ {A B : ℕ}, 0 < A → A < B → (0 : ℤ) < ((A * B : ℕ) : ℤ) :=
    fun hA hAB => by exact_mod_cast Nat.mul_pos hA (lt_trans hA hAB)
  have step_z : ∀ {A B : ℕ} {d : ℤ}, 2 * (A : ℤ) * B = |d| → 2 * ((A * B : ℕ) : ℤ) = |d| :=
    fun hs => by push_cast; linarith
  exact step_areas_mem_twoPrimeAreas_false ha₁ hb₁ ha₂ hb₂ hsq₁ hsq₂
    (a_pos h1p h1q) (a_pos h2p h2q) (a_pos h3p h3q) (a_pos h4p h4q) hnd_s
    (step_z h1s) (step_z h2s) (step_z h3s) (step_z h4s)
    (hT_areas (p₁, q₁) (List.Mem.head _))
    (hT_areas (p₂, q₂) (List.Mem.tail _ (List.Mem.head _)))
    (hT_areas (p₃, q₃) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    (hT_areas (p₄, q₄) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

/-! ### Section 3: Exponent Drop on `c = p ^ a * q` and Exact `[1, 1, p, q]` Law on `c = p ^ 2 * q` -/

/-- **Exponent Drop on `c = p ^ a * q`**: In any primitive `R` with `R.r11 = p ^ a * q` (`p ≠ q`
primes, `1 ≤ a`), `q ∈ antipodalGCDList R` and **no** antipodal GCD is divisible by `p ^ a`. -/
theorem p_pow_q_no_top_p_pow_antipodal_gcd {p q a : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q) :
    q ∈ antipodalGCDList R ∧
    (antipodalGCDList R).count 1 = 2 ∧
    p ^ a ∉ antipodalGCDList R ∧
    (∀ g ∈ antipodalGCDList R, ¬ p ^ a ∣ g) := by
  have hcen1 : R.r11 = p ^ a * q ^ 1 := by simpa using hcen
  obtain ⟨hc1, _hex_p, ⟨gq, hgq_mem, m, hm1, hmb, hgq_eq⟩, htri, hnot_both⟩ :=
    primitive_two_prime_power_antipodal_gcd_structure hp hq hpq ha (le_refl 1)
      R hpos hprim hmag hcen1
  have hm_eq : m = 1 := le_antisymm hmb hm1
  have hq_mem : q ∈ antipodalGCDList R := by rw [hgq_eq, hm_eq, pow_one] at hgq_mem; exact hgq_mem
  have hnpa_mem : p ^ a ∉ antipodalGCDList R := fun hpa => hnot_both ⟨hpa, by simpa using hq_mem⟩
  refine ⟨hq_mem, hc1, hnpa_mem, ?_⟩
  intro g hg hdvd
  rcases htri g hg with rfl | ⟨_, _, hg_pa⟩ | ⟨_, hnpg, _⟩
  · exact hp.not_dvd_one ((dvd_pow_self p (by omega)).trans hdvd)
  · exact hnpa_mem (Nat.dvd_antisymm hg_pa hdvd ▸ hg)
  · exact hnpg ((dvd_pow_self p (by omega)).trans hdvd)

private theorem perm_four_one_one_p_q {g₁ g₂ g₃ g₄ p q : ℕ}
    (hp1 : p ≠ 1) (hq1 : q ≠ 1) (hpq : p ≠ q)
    (hc1 : [g₁, g₂, g₃, g₄].count 1 = 2)
    (hpm : p ∈ [g₁, g₂, g₃, g₄]) (hqm : q ∈ [g₁, g₂, g₃, g₄])
    (htri : ∀ g ∈ [g₁, g₂, g₃, g₄], g = 1 ∨ g = p ∨ g = q) :
    [g₁, g₂, g₃, g₄].Perm [1, 1, p, q] := by
  have m1 := htri g₁ (by simp); have m2 := htri g₂ (by simp)
  have m3 := htri g₃ (by simp); have m4 := htri g₄ (by simp)
  rw [List.perm_iff_count]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hc1 hpm hqm
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
  rcases m3 with rfl | rfl | rfl <;> rcases m4 with rfl | rfl | rfl <;>
  simp only [hp1, hq1, hpq, hp1.symm, hq1.symm, hpq.symm, ite_true, ite_false,
    or_true, or_false, false_or] at hc1 hpm hqm <;>
  first
  | omega
  | (intro x; simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega)

/-- **Exact `[1, 1, p, q]` Antipodal GCD Multiset & Product Theorem for `c = p ^ 2 * q`**:
In any primitive magic square of squares `R` with `R.r11 = p ^ 2 * q` (`p ≠ q` primes),
`antipodalGCDList R` is a permutation of `[1, 1, p, q]`, so `p ^ 2` and `p * q` divide none of the
4 antipodal GCDs, their product equals `p * q`, and their sum equals `p + q + 2`. -/
theorem p_sq_q_antipodal_gcds_perm_and_prod {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q) :
    (antipodalGCDList R).Perm [1, 1, p, q] ∧
    Nat.gcd R.r22 R.r00 * Nat.gcd R.r20 R.r02 * Nat.gcd R.r01 R.r21 * Nat.gcd R.r10 R.r12 = p * q ∧
    Nat.gcd R.r22 R.r00 + Nat.gcd R.r20 R.r02 + Nat.gcd R.r01 R.r21 + Nat.gcd R.r10 R.r12 = p + q + 2 ∧
    (∀ g ∈ antipodalGCDList R, ¬ p ^ 2 ∣ g ∧ ¬ p * q ∣ g) := by
  have hcen1 : R.r11 = p ^ 2 * q ^ 1 := by simpa using hcen
  obtain ⟨hc1, ⟨gp, hgp_mem, k, hk1, hk2, hgp_eq⟩, _hex_q, htri, _⟩ :=
    primitive_two_prime_power_antipodal_gcd_structure hp hq hpq (by decide) (le_refl 1)
      R hpos hprim hmag hcen1
  obtain ⟨hq_mem, _, hnpa_mem, hnpa_dvd⟩ :=
    p_pow_q_no_top_p_pow_antipodal_gcd hp hq hpq (by decide) R hpos hprim hmag hcen
  have hk_eq : k = 1 := by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rfl
    · rw [hgp_eq] at hgp_mem; exact absurd hgp_mem hnpa_mem
  have hp_mem : p ∈ antipodalGCDList R := by rw [hgp_eq, hk_eq, pow_one] at hgp_mem; exact hgp_mem
  have hmem_three : ∀ g ∈ antipodalGCDList R, g = 1 ∨ g = p ∨ g = q := by
    intro g hg
    rcases htri g hg with rfl | ⟨hpg, _, hg_pa⟩ | ⟨hqg, _, hg_qb⟩
    · exact Or.inl rfl
    · obtain ⟨j, hj2, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg_pa
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact absurd hpg hp.not_dvd_one
      · exact Or.inr (Or.inl (pow_one p))
      · exact absurd hg hnpa_mem
    · simp only [pow_one] at hg_qb
      exact Or.inr (Or.inr ((hq.eq_one_or_self_of_dvd g hg_qb).resolve_left
        fun h1 => hq.not_dvd_one (h1 ▸ hqg)))
  have hperm : (antipodalGCDList R).Perm [1, 1, p, q] :=
    perm_four_one_one_p_q hp.ne_one hq.ne_one hpq hc1 hp_mem hq_mem hmem_three
  have hprod : Nat.gcd R.r22 R.r00 * Nat.gcd R.r20 R.r02 * Nat.gcd R.r01 R.r21 *
      Nat.gcd R.r10 R.r12 = p * q := by
    have hp_eq := hperm.prod_eq
    simp only [antipodalGCDList, List.prod_cons, List.prod_nil] at hp_eq
    linarith
  have hsum : Nat.gcd R.r22 R.r00 + Nat.gcd R.r20 R.r02 + Nat.gcd R.r01 R.r21 +
      Nat.gcd R.r10 R.r12 = p + q + 2 := by
    have hs_eq := hperm.sum_eq
    simp only [antipodalGCDList, List.sum_cons, List.sum_nil] at hs_eq
    omega
  refine ⟨hperm, hprod, hsum, fun g hg => ⟨hnpa_dvd g hg, fun hpq_dvd => ?_⟩⟩
  rcases hmem_three g hg with hg_eq | hg_eq | hg_eq <;> rw [hg_eq] at hpq_dvd
  · exact hp.not_dvd_one ((dvd_mul_right p q).trans hpq_dvd)
  · exact hpq.symm ((hp.eq_one_or_self_of_dvd q ((dvd_mul_left q p).trans hpq_dvd)).resolve_left hq.ne_one)
  · exact hpq ((hq.eq_one_or_self_of_dvd p ((dvd_mul_right p q).trans hpq_dvd)).resolve_left hp.ne_one)

end MagicSquared.Descent.P2QAntipodalGCDRigidity

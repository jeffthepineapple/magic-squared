import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Mod 24 and Coprime-6 Obstructions for 3×3 Magic Squares of Squares

This file proves the classical mod-2, mod-3, and mod-24 arithmetic obstructions for primitive
3×3 magic squares of squares:

1. `even_center_dvd_legs`: in any 3-term arithmetic progression of squares `x² + z² = 2 c²`,
   `2 ∣ c` forces `2 ∣ x` and `2 ∣ z`.
2. `three_dvd_center_dvd_legs`: in `x² + z² = 2 c²`, `3 ∣ c` forces `3 ∣ x` and `3 ∣ z`.
3. `primitive_all_roots_coprime_six`: in any primitive 3×3 magic square of squares, none of
   the 9 roots is divisible by `2` or `3`.
4. `twenty_four_dvd_steps`: consequently every root square satisfies `r² ≡ 1 (mod 24)`, so the
   four Lucas steps `u`, `v`, `u + v`, and `u - v` are all divisible by `24`.
-/

/-- If `x² + z² = 2 c²` and `2 ∣ c`, then `2 ∣ x` and `2 ∣ z`. -/
theorem even_center_dvd_legs (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc : (2 : ℤ) ∣ c) :
    (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ z := by
  rcases hc with ⟨k, rfl⟩
  have hx_eq : x = 2 * (x / 2) + x % 2 := (Int.ediv_add_emod x 2).symm
  have hz_eq : z = 2 * (z / 2) + z % 2 := (Int.ediv_add_emod z 2).symm
  have hrx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hrz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  set qx := x / 2
  set qz := z / 2
  rcases hrx with hrx0 | hrx1 <;> rcases hrz with hrz0 | hrz1
  · exact ⟨⟨qx, by omega⟩, ⟨qz, by omega⟩⟩
  · have hlin : 4 * (qx ^ 2 + qz ^ 2 + qz - 2 * k ^ 2) + 1 = 0 := by
      have hx' : x = 2 * qx := by omega
      have hz' : z = 2 * qz + 1 := by omega
      rw [hx', hz'] at h
      linarith
    omega
  · have hlin : 4 * (qx ^ 2 + qx + qz ^ 2 - 2 * k ^ 2) + 1 = 0 := by
      have hx' : x = 2 * qx + 1 := by omega
      have hz' : z = 2 * qz := by omega
      rw [hx', hz'] at h
      linarith
    omega
  · have hlin : 4 * (qx ^ 2 + qx + qz ^ 2 + qz - 2 * k ^ 2) + 2 = 0 := by
      have hx' : x = 2 * qx + 1 := by omega
      have hz' : z = 2 * qz + 1 := by omega
      rw [hx', hz'] at h
      linarith
    omega

/-- If `x² + z² = 2 c²` and `3 ∣ c`, then `3 ∣ x` and `3 ∣ z`. -/
theorem three_dvd_center_dvd_legs (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc : (3 : ℤ) ∣ c) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ z := by
  rcases hc with ⟨k, rfl⟩
  have hx_eq : x = 3 * (x / 3) + x % 3 := (Int.ediv_add_emod x 3).symm
  have hz_eq : z = 3 * (z / 3) + z % 3 := (Int.ediv_add_emod z 3).symm
  have hrx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hrz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  set qx := x / 3
  set qz := z / 3
  rcases hrx with hrx0 | hrx1 | hrx2 <;> rcases hrz with hrz0 | hrz1 | hrz2
  · exact ⟨⟨qx, by omega⟩, ⟨qz, by omega⟩⟩
  · have : 3 * (3 * qx ^ 2 + 3 * qz ^ 2 + 2 * qz - 6 * k ^ 2) + 1 = 0 := by
      have hx' : x = 3 * qx := by omega
      have hz' : z = 3 * qz + 1 := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 3 * qz ^ 2 + 4 * qz + 1 - 6 * k ^ 2) + 1 = 0 := by
      have hx' : x = 3 * qx := by omega
      have hz' : z = 3 * qz + 2 := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 2 * qx + 3 * qz ^ 2 - 6 * k ^ 2) + 1 = 0 := by
      have hx' : x = 3 * qx + 1 := by omega
      have hz' : z = 3 * qz := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 2 * qx + 3 * qz ^ 2 + 2 * qz - 6 * k ^ 2) + 2 = 0 := by
      have hx' : x = 3 * qx + 1 := by omega
      have hz' : z = 3 * qz + 1 := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 2 * qx + 3 * qz ^ 2 + 4 * qz + 1 - 6 * k ^ 2) + 2 = 0 := by
      have hx' : x = 3 * qx + 1 := by omega
      have hz' : z = 3 * qz + 2 := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 4 * qx + 1 + 3 * qz ^ 2 - 6 * k ^ 2) + 1 = 0 := by
      have hx' : x = 3 * qx + 2 := by omega
      have hz' : z = 3 * qz := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 4 * qx + 1 + 3 * qz ^ 2 + 2 * qz - 6 * k ^ 2) + 2 = 0 := by
      have hx' : x = 3 * qx + 2 := by omega
      have hz' : z = 3 * qz + 1 := by omega
      rw [hx', hz'] at h; linarith
    omega
  · have : 3 * (3 * qx ^ 2 + 4 * qx + 1 + 3 * qz ^ 2 + 4 * qz + 1 - 6 * k ^ 2) + 2 = 0 := by
      have hx' : x = 3 * qx + 2 := by omega
      have hz' : z = 3 * qz + 2 := by omega
      rw [hx', hz'] at h; linarith
    omega

/-- If `x² + z² = 2 c²` and `2 ∤ c`, then `2 ∤ x` and `2 ∤ z`. -/
theorem odd_center_odd_legs (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc : ¬ (2 : ℤ) ∣ c) :
    ¬ (2 : ℤ) ∣ x ∧ ¬ (2 : ℤ) ∣ z := by
  have hc_eq : c = 2 * (c / 2) + 1 := by
    have h1 : c = 2 * (c / 2) + c % 2 := (Int.ediv_add_emod c 2).symm
    have h2 : c % 2 ≠ 0 := fun hm => hc ⟨c / 2, by omega⟩
    omega
  set qc := c / 2
  constructor
  · rintro ⟨kx, rfl⟩
    have hz_eq : z = 2 * (z / 2) + z % 2 := (Int.ediv_add_emod z 2).symm
    have hrz : z % 2 = 0 ∨ z % 2 = 1 := by omega
    set qz := z / 2
    rcases hrz with hrz0 | hrz1
    · have : 4 * (kx ^ 2 + qz ^ 2 - 2 * qc ^ 2 - 2 * qc) = 2 := by
        have hz' : z = 2 * qz := by omega
        rw [hz', hc_eq] at h; linarith
      omega
    · have : 4 * (kx ^ 2 + qz ^ 2 + qz - 2 * qc ^ 2 - 2 * qc) = 1 := by
        have hz' : z = 2 * qz + 1 := by omega
        rw [hz', hc_eq] at h; linarith
      omega
  · rintro ⟨kz, rfl⟩
    have hx_eq : x = 2 * (x / 2) + x % 2 := (Int.ediv_add_emod x 2).symm
    have hrx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    set qx := x / 2
    rcases hrx with hrx0 | hrx1
    · have : 4 * (qx ^ 2 + kz ^ 2 - 2 * qc ^ 2 - 2 * qc) = 2 := by
        have hx' : x = 2 * qx := by omega
        rw [hx', hc_eq] at h; linarith
      omega
    · have : 4 * (qx ^ 2 + qx + kz ^ 2 - 2 * qc ^ 2 - 2 * qc) = 1 := by
        have hx' : x = 2 * qx + 1 := by omega
        rw [hx', hc_eq] at h; linarith
      omega

/-- If `x² + z² = 2 c²` and `3 ∤ c`, then `3 ∤ x` and `3 ∤ z`. -/
theorem not_three_dvd_center_legs (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2)
    (hc : ¬ (3 : ℤ) ∣ c) : ¬ (3 : ℤ) ∣ x ∧ ¬ (3 : ℤ) ∣ z := by
  have hc_mod : ∃ m : ℤ, c ^ 2 = 3 * m + 1 := by
    have hc_eq : c = 3 * (c / 3) + c % 3 := (Int.ediv_add_emod c 3).symm
    have hrc : c % 3 = 1 ∨ c % 3 = 2 := by
      have h0 : c % 3 ≠ 0 := fun hm => hc ⟨c / 3, by omega⟩
      omega
    set qc := c / 3
    rcases hrc with h1 | h2
    · refine ⟨3 * qc ^ 2 + 2 * qc, ?_⟩
      have hc' : c = 3 * qc + 1 := by omega
      rw [hc']; ring
    · refine ⟨3 * qc ^ 2 + 4 * qc + 1, ?_⟩
      have hc' : c = 3 * qc + 2 := by omega
      rw [hc']; ring
  rcases hc_mod with ⟨m, hm⟩
  have hsq : ∀ y : ℤ, ∃ t : ℤ, y ^ 2 = 3 * t ∨ y ^ 2 = 3 * t + 1 := by
    intro y
    have hy_eq : y = 3 * (y / 3) + y % 3 := (Int.ediv_add_emod y 3).symm
    have hry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    set qy := y / 3
    rcases hry with h0 | h1 | h2
    · refine ⟨3 * qy ^ 2, Or.inl ?_⟩
      have hy' : y = 3 * qy := by omega
      rw [hy']; ring
    · refine ⟨3 * qy ^ 2 + 2 * qy, Or.inr ?_⟩
      have hy' : y = 3 * qy + 1 := by omega
      rw [hy']; ring
    · refine ⟨3 * qy ^ 2 + 4 * qy + 1, Or.inr ?_⟩
      have hy' : y = 3 * qy + 2 := by omega
      rw [hy']; ring
  constructor
  · rintro ⟨kx, rfl⟩
    rcases hsq z with ⟨tz, hz0 | hz1⟩
    · have : 3 * (3 * kx ^ 2 + tz - 2 * m) = 2 := by linarith
      omega
    · have : 3 * (3 * kx ^ 2 + tz - 2 * m) = 1 := by linarith
      omega
  · rintro ⟨kz, rfl⟩
    rcases hsq x with ⟨tx, hx0 | hx1⟩
    · have : 3 * (tx + 3 * kz ^ 2 - 2 * m) = 2 := by linarith
      omega
    · have : 3 * (tx + 3 * kz ^ 2 - 2 * m) = 1 := by linarith
      omega

private theorem rootSquare_center_aps (R : RootSquare3x3) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ((R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2) ∧
    ((R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2) ∧
    ((R.r21 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2) ∧
    ((R.r12 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2) := by
  rcases hmag.1 with ⟨M, hM⟩
  have hM3 := magic_sum_eq_three_center R.toSquare M hM
  rcases hM with ⟨_hr0, hr1, _hr2, _hc0, hc1, _hc2, hd0, hd1⟩
  dsimp [RootSquare3x3.toSquare] at hM3 hr1 hc1 hd0 hd1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In any primitive 3×3 magic square of squares, none of the 9 roots is divisible by `2` or `3`. -/
theorem primitive_all_roots_coprime_six (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (¬ 2 ∣ R.r00 ∧ ¬ 3 ∣ R.r00) ∧
    (¬ 2 ∣ R.r01 ∧ ¬ 3 ∣ R.r01) ∧
    (¬ 2 ∣ R.r02 ∧ ¬ 3 ∣ R.r02) ∧
    (¬ 2 ∣ R.r10 ∧ ¬ 3 ∣ R.r10) ∧
    (¬ 2 ∣ R.r11 ∧ ¬ 3 ∣ R.r11) ∧
    (¬ 2 ∣ R.r12 ∧ ¬ 3 ∣ R.r12) ∧
    (¬ 2 ∣ R.r20 ∧ ¬ 3 ∣ R.r20) ∧
    (¬ 2 ∣ R.r21 ∧ ¬ 3 ∣ R.r21) ∧
    (¬ 2 ∣ R.r22 ∧ ¬ 3 ∣ R.r22) := by
  have _ := hpos
  obtain ⟨hap1, hap2, hap3, hap4⟩ := rootSquare_center_aps R hmag
  have h2_c : ¬ (2 : ℤ) ∣ (R.r11 : ℤ) := by
    intro hc2
    obtain ⟨h00, h22⟩ := even_center_dvd_legs _ _ _ hap1 hc2
    obtain ⟨h02, h20⟩ := even_center_dvd_legs _ _ _ hap2 hc2
    obtain ⟨h21, h01⟩ := even_center_dvd_legs _ _ _ hap3 hc2
    obtain ⟨h12, h10⟩ := even_center_dvd_legs _ _ _ hap4 hc2
    exact hprim 2 Nat.prime_two
      ⟨Int.ofNat_dvd.mp h00, Int.ofNat_dvd.mp h01, Int.ofNat_dvd.mp h02,
       Int.ofNat_dvd.mp h10, Int.ofNat_dvd.mp hc2, Int.ofNat_dvd.mp h12,
       Int.ofNat_dvd.mp h20, Int.ofNat_dvd.mp h21, Int.ofNat_dvd.mp h22⟩
  have h3_c : ¬ (3 : ℤ) ∣ (R.r11 : ℤ) := by
    intro hc3
    obtain ⟨h00, h22⟩ := three_dvd_center_dvd_legs _ _ _ hap1 hc3
    obtain ⟨h02, h20⟩ := three_dvd_center_dvd_legs _ _ _ hap2 hc3
    obtain ⟨h21, h01⟩ := three_dvd_center_dvd_legs _ _ _ hap3 hc3
    obtain ⟨h12, h10⟩ := three_dvd_center_dvd_legs _ _ _ hap4 hc3
    exact hprim 3 Nat.prime_three
      ⟨Int.ofNat_dvd.mp h00, Int.ofNat_dvd.mp h01, Int.ofNat_dvd.mp h02,
       Int.ofNat_dvd.mp h10, Int.ofNat_dvd.mp hc3, Int.ofNat_dvd.mp h12,
       Int.ofNat_dvd.mp h20, Int.ofNat_dvd.mp h21, Int.ofNat_dvd.mp h22⟩
  obtain ⟨h2_00, h2_22⟩ := odd_center_odd_legs _ _ _ hap1 h2_c
  obtain ⟨h2_02, h2_20⟩ := odd_center_odd_legs _ _ _ hap2 h2_c
  obtain ⟨h2_21, h2_01⟩ := odd_center_odd_legs _ _ _ hap3 h2_c
  obtain ⟨h2_12, h2_10⟩ := odd_center_odd_legs _ _ _ hap4 h2_c
  obtain ⟨h3_00, h3_22⟩ := not_three_dvd_center_legs _ _ _ hap1 h3_c
  obtain ⟨h3_02, h3_20⟩ := not_three_dvd_center_legs _ _ _ hap2 h3_c
  obtain ⟨h3_21, h3_01⟩ := not_three_dvd_center_legs _ _ _ hap3 h3_c
  obtain ⟨h3_12, h3_10⟩ := not_three_dvd_center_legs _ _ _ hap4 h3_c
  have lift2 : ∀ n : ℕ, ¬ (2 : ℤ) ∣ (n : ℤ) → ¬ 2 ∣ n :=
    fun n h hn => h (Int.ofNat_dvd.mpr hn)
  have lift3 : ∀ n : ℕ, ¬ (3 : ℤ) ∣ (n : ℤ) → ¬ 3 ∣ n :=
    fun n h hn => h (Int.ofNat_dvd.mpr hn)
  exact ⟨⟨lift2 _ h2_00, lift3 _ h3_00⟩,
         ⟨lift2 _ h2_01, lift3 _ h3_01⟩,
         ⟨lift2 _ h2_02, lift3 _ h3_02⟩,
         ⟨lift2 _ h2_10, lift3 _ h3_10⟩,
         ⟨lift2 _ h2_c,  lift3 _ h3_c⟩,
         ⟨lift2 _ h2_12, lift3 _ h3_12⟩,
         ⟨lift2 _ h2_20, lift3 _ h3_20⟩,
         ⟨lift2 _ h2_21, lift3 _ h3_21⟩,
         ⟨lift2 _ h2_22, lift3 _ h3_22⟩⟩

/-- Any integer coprime to `6` (not divisible by `2` or `3`) satisfies `24 ∣ (r² - 1)`. -/
theorem twenty_four_dvd_sq_sub_one (r : ℤ) (h2 : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    (24 : ℤ) ∣ (r ^ 2 - 1) := by
  have h8 : (8 : ℤ) ∣ (r ^ 2 - 1) := by
    have hq : r = 2 * (r / 2) + 1 := by
      have h1 : r = 2 * (r / 2) + r % 2 := (Int.ediv_add_emod r 2).symm
      have h0 : r % 2 ≠ 0 := fun hm => h2 ⟨r / 2, by omega⟩
      omega
    set q := r / 2
    have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    have hq_eq : q = 2 * (q / 2) + q % 2 := (Int.ediv_add_emod q 2).symm
    set t := q / 2
    rcases hq_mod with hq0 | hq1
    · refine ⟨2 * t ^ 2 + t, ?_⟩
      have hr' : r = 4 * t + 1 := by omega
      rw [hr']; ring
    · refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
      have hr' : r = 4 * t + 3 := by omega
      rw [hr']; ring
  have h3d : (3 : ℤ) ∣ (r ^ 2 - 1) := by
    have h1 : r = 3 * (r / 3) + r % 3 := (Int.ediv_add_emod r 3).symm
    have h0 : r % 3 ≠ 0 := fun hm => h3 ⟨r / 3, by omega⟩
    have hr_mod : r % 3 = 1 ∨ r % 3 = 2 := by omega
    set q := r / 3
    rcases hr_mod with hr1 | hr2
    · refine ⟨3 * q ^ 2 + 2 * q, ?_⟩
      have hr' : r = 3 * q + 1 := by omega
      rw [hr']; ring
    · refine ⟨3 * q ^ 2 + 4 * q + 1, ?_⟩
      have hr' : r = 3 * q + 2 := by omega
      rw [hr']; ring
  rcases h8 with ⟨a, ha⟩
  rcases h3d with ⟨b, hb⟩
  refine ⟨3 * a - b, ?_⟩
  linarith

/-- Equivalent `ZMod 24` statement: if `2 ∤ r` and `3 ∤ r`, then `(r : ZMod 24) ^ 2 = 1`. -/
theorem zmod24_sq_eq_one_of_coprime_six (r : ℤ) (h2 : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    ((r : ZMod 24) ^ 2) = 1 := by
  have h24 : ((r ^ 2 - 1 : ℤ) : ZMod 24) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 - 1) 24).mpr (twenty_four_dvd_sq_sub_one r h2 h3)
  have hsub : ((r : ZMod 24) ^ 2) - 1 = 0 := by
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_one] using h24
  exact sub_eq_zero.mp hsub

/-- Difference of two squares of integers coprime to `6` is divisible by `24`. -/
theorem twenty_four_dvd_sq_sub_sq (a b : ℤ)
    (ha2 : ¬ (2 : ℤ) ∣ a) (ha3 : ¬ (3 : ℤ) ∣ a)
    (hb2 : ¬ (2 : ℤ) ∣ b) (hb3 : ¬ (3 : ℤ) ∣ b) :
    (24 : ℤ) ∣ (a ^ 2 - b ^ 2) := by
  rcases twenty_four_dvd_sq_sub_one a ha2 ha3 with ⟨ka, hka⟩
  rcases twenty_four_dvd_sq_sub_one b hb2 hb3 with ⟨kb, hkb⟩
  refine ⟨ka - kb, ?_⟩
  linarith

/-- In any primitive 3×3 magic square of squares in Lucas form `lucasSquare C u v`,
all four Lucas steps `u`, `v`, `u + v`, and `u - v` are divisible by `24`. -/
theorem twenty_four_dvd_steps (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v) := by
  have hcop := primitive_all_roots_coprime_six R hpos hprim hmag
  rcases hcop with ⟨_, _, _, _, ⟨h2_11, h3_11⟩, _, ⟨h2_20, h3_20⟩, _, ⟨h2_22, h3_22⟩⟩
  have hC : (R.r11 : ℤ) ^ 2 = C := by
    have := congrArg Square3x3.a11 hluc
    simpa [RootSquare3x3.toSquare, lucasSquare] using this
  have hCu : (R.r22 : ℤ) ^ 2 = C + u := by
    have := congrArg Square3x3.a22 hluc
    simpa [RootSquare3x3.toSquare, lucasSquare] using this
  have hCv : (R.r20 : ℤ) ^ 2 = C + v := by
    have := congrArg Square3x3.a20 hluc
    simpa [RootSquare3x3.toSquare, lucasSquare] using this
  have hu_eq : u = (R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 := by linarith
  have hv_eq : v = (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 := by linarith
  have toZ2 : ∀ n : ℕ, ¬ 2 ∣ n → ¬ (2 : ℤ) ∣ (n : ℤ) :=
    fun n h hn => h (Int.ofNat_dvd.mp hn)
  have toZ3 : ∀ n : ℕ, ¬ 3 ∣ n → ¬ (3 : ℤ) ∣ (n : ℤ) :=
    fun n h hn => h (Int.ofNat_dvd.mp hn)
  have hu24 : (24 : ℤ) ∣ u := by
    rw [hu_eq]
    exact twenty_four_dvd_sq_sub_sq _ _ (toZ2 _ h2_22) (toZ3 _ h3_22) (toZ2 _ h2_11) (toZ3 _ h3_11)
  have hv24 : (24 : ℤ) ∣ v := by
    rw [hv_eq]
    exact twenty_four_dvd_sq_sub_sq _ _ (toZ2 _ h2_20) (toZ3 _ h3_20) (toZ2 _ h2_11) (toZ3 _ h3_11)
  exact ⟨hu24, hv24, dvd_add hu24 hv24, dvd_sub hu24 hv24⟩

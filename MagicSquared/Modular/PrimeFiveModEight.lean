import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-!
# Primes `p ≡ 5 (mod 8)` and perimeter coupling

Since `2` is a quadratic non-residue modulo a prime `p ≡ 5 (mod 8)` (the `p ≡ 5 (mod 8)` case of
Mathlib's `ZMod.exists_sq_eq_two_iff`), the relation `x ^ 2 + z ^ 2 = 2 * c ^ 2` with `p ∣ x` forces
`p ∣ c` and `p ∣ z`.

In a Lucas square `lucasSquare C u v` with `C = c ^ 2`, opposite perimeter entries `C - w` and
`C + w` (for `w ∈ {u, v, u + v, u - v}`) sum to `2 * C`. Hence if a prime `p ≡ 5 (mod 8)`
divides one perimeter root, it divides the center root, the opposite perimeter root, and
`p ^ 2 ∣ w`.
-/

/-- `2 ≠ 0` in `ZMod p` for an odd prime `p`. -/
theorem two_ne_zero_zmod_of_odd {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have := hp.two_le
  omega

/-- `2` is not a square modulo a prime `p ≡ 5 (mod 8)`.

This is the `p % 8 = 5` case of `ZMod.exists_sq_eq_two_iff`. To keep the import footprint small
(`Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` exceeds the checker's memory cap),
we prove it directly: `-1 = i ^ 2` since `p ≡ 1 (mod 4)`, and if `2 = s ^ 2` then
`t = (1 + i) / s` satisfies `t ^ 2 = i`, so `t ^ 4 = -1`; but then
`1 = t ^ (p - 1) = (t ^ 4) ^ (2k + 1) = -1`, a contradiction. -/
theorem not_isSquare_two_of_mod_eight_eq_five {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5) :
    ¬ IsSquare (2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd hp hp2
  rintro ⟨s, hs⟩
  obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h2 (by simpa using hs)
  have ht2 : ((1 + i) / s) ^ 2 = i := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0), pow_two s, ← hs]
    linear_combination -hi
  have ht4 : ((1 + i) / s) ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht2, pow_two, hi]
  have ht0 : (1 + i) / s ≠ 0 := by
    intro h0
    rw [h0] at ht4
    have : (2 : ZMod p) = 0 := by linear_combination 2 * ht4
    exact h2 this
  have hferm := ZMod.pow_card_sub_one_eq_one ht0
  have hexp : p - 1 = 4 * (2 * (p / 8) + 1) := by omega
  rw [hexp, pow_mul, ht4, pow_succ, pow_mul] at hferm
  norm_num at hferm
  exact h2 (by linear_combination -hferm)

/-- Core lemma: `2` is a non-residue mod `p ≡ 5 (mod 8)`, so `p ∣ x` and
`x ^ 2 + z ^ 2 = 2 c ^ 2` force `p ∣ c` and `p ∣ z`. -/
theorem prime_five_mod_eight_dvd_leg_imp_center_and_opp {p : ℕ} (hp : Nat.Prime p)
    (hp8 : p % 8 = 5) (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hx : (p : ℤ) ∣ x) :
    (p : ℤ) ∣ c ∧ (p : ℤ) ∣ z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hx0 : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx
  have hZ : ((x : ZMod p)) ^ 2 + (z : ZMod p) ^ 2 = 2 * (c : ZMod p) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ZMod p)) h
    push_cast at this
    exact this
  rw [hx0] at hZ
  have hz2 : (z : ZMod p) ^ 2 = 2 * (c : ZMod p) ^ 2 := by simpa using hZ
  have hc0 : (c : ZMod p) = 0 := by
    by_contra hc
    have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨(z : ZMod p) / (c : ZMod p), ?_⟩
      field_simp
      linear_combination -hz2
    exact not_isSquare_two_of_mod_eight_eq_five hp hp8 hsq
  have hz0 : (z : ZMod p) = 0 := by
    rw [hc0] at hz2
    simpa using hz2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz0⟩

/-- If `p` is odd and `p ∣ a`, `p ∣ b`, and `b ^ 2 - a ^ 2 = 2 * w`, then `p ^ 2 ∣ w`. -/
theorem sq_dvd_step_of_dvd_roots {p : ℕ} (hpodd : p % 2 = 1) (a b w : ℤ)
    (hw : b ^ 2 - a ^ 2 = 2 * w) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    (p : ℤ) ^ 2 ∣ w := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hp2 : ((p : ℤ)) ^ 2 = 2 * (2 * (k : ℤ) ^ 2 + 2 * k) + 1 := by
    rw [hk]; push_cast; ring
  -- `w = p^2 * w - m * (2 * w)` with `p ^ 2 = 2 m + 1`.
  refine ⟨w - (2 * (k : ℤ) ^ 2 + 2 * k) * (b' ^ 2 - a' ^ 2), ?_⟩
  have h2w : 2 * w = (p : ℤ) ^ 2 * (b' ^ 2 - a' ^ 2) := by rw [← hw]; ring
  have : (p : ℤ) ^ 2 * (w - (2 * (k : ℤ) ^ 2 + 2 * k) * (b' ^ 2 - a' ^ 2))
      = (p : ℤ) ^ 2 * w - (2 * (k : ℤ) ^ 2 + 2 * k) * (2 * w) := by
    rw [h2w]; ring
  rw [this, hp2]; ring

/-- Opposite-pair coupling: if `C = c ^ 2`, `C - w = a ^ 2`, `C + w = b ^ 2`, and a prime
`p ≡ 5 (mod 8)` divides either perimeter root `a` or `b`, then `p` divides the center root `c`,
both perimeter roots, and `p ^ 2 ∣ w`. -/
theorem prime_five_mod_eight_opposite_pair {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5)
    (C w c a b : ℤ) (hc : C = c ^ 2) (ha : C - w = a ^ 2) (hb : C + w = b ^ 2)
    (hdiv : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b) :
    (p : ℤ) ∣ c ∧ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ^ 2 ∣ w := by
  have hsum : a ^ 2 + b ^ 2 = 2 * c ^ 2 := by rw [← ha, ← hb, ← hc]; ring
  have hdiff : b ^ 2 - a ^ 2 = 2 * w := by rw [← ha, ← hb]; ring
  have hpodd : p % 2 = 1 := by omega
  rcases hdiv with hpa | hpb
  · obtain ⟨hpc, hpb⟩ :=
      prime_five_mod_eight_dvd_leg_imp_center_and_opp hp hp8 a c b hsum hpa
    exact ⟨hpc, hpa, hpb, sq_dvd_step_of_dvd_roots hpodd a b w hdiff hpa hpb⟩
  · have hsum' : b ^ 2 + a ^ 2 = 2 * c ^ 2 := by rw [← hsum]; ring
    obtain ⟨hpc, hpa⟩ :=
      prime_five_mod_eight_dvd_leg_imp_center_and_opp hp hp8 b c a hsum' hpb
    exact ⟨hpc, hpa, hpb, sq_dvd_step_of_dvd_roots hpodd a b w hdiff hpa hpb⟩

/-- Perimeter coupling for a Lucas square with square roots
`c` (center) and `r00, r01, r02, r10, r12, r20, r21, r22` (perimeter).
Whenever a prime `p ≡ 5 (mod 8)` divides a perimeter root, it divides the center root and the
opposite perimeter root, and `p ^ 2` divides the corresponding step `u`, `v`, `u + v`, `u - v`. -/
theorem prime_five_mod_eight_lucas_perimeter {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5)
    (C u v c r00 r01 r02 r10 r12 r20 r21 r22 : ℤ)
    (hc : (lucasSquare C u v).a11 = c ^ 2)
    (h00 : (lucasSquare C u v).a00 = r00 ^ 2) (h01 : (lucasSquare C u v).a01 = r01 ^ 2)
    (h02 : (lucasSquare C u v).a02 = r02 ^ 2) (h10 : (lucasSquare C u v).a10 = r10 ^ 2)
    (h12 : (lucasSquare C u v).a12 = r12 ^ 2) (h20 : (lucasSquare C u v).a20 = r20 ^ 2)
    (h21 : (lucasSquare C u v).a21 = r21 ^ 2) (h22 : (lucasSquare C u v).a22 = r22 ^ 2) :
    ((p : ℤ) ∣ r00 ∨ (p : ℤ) ∣ r22 →
        (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r00 ∧ (p : ℤ) ∣ r22 ∧ (p : ℤ) ^ 2 ∣ u) ∧
    ((p : ℤ) ∣ r02 ∨ (p : ℤ) ∣ r20 →
        (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r02 ∧ (p : ℤ) ∣ r20 ∧ (p : ℤ) ^ 2 ∣ v) ∧
    ((p : ℤ) ∣ r21 ∨ (p : ℤ) ∣ r01 →
        (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r21 ∧ (p : ℤ) ∣ r01 ∧ (p : ℤ) ^ 2 ∣ (u + v)) ∧
    ((p : ℤ) ∣ r12 ∨ (p : ℤ) ∣ r10 →
        (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r12 ∧ (p : ℤ) ∣ r10 ∧ (p : ℤ) ^ 2 ∣ (u - v)) := by
  simp only [lucasSquare] at hc h00 h01 h02 h10 h12 h20 h21 h22
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · exact prime_five_mod_eight_opposite_pair hp hp8 C u c r00 r22 hc h00 h22 hd
  · exact prime_five_mod_eight_opposite_pair hp hp8 C v c r02 r20 hc h02 h20 hd
  · exact prime_five_mod_eight_opposite_pair hp hp8 C (u + v) c r21 r01 hc
      (by rw [← h21]; ring) (by rw [← h01]; ring) hd
  · exact prime_five_mod_eight_opposite_pair hp hp8 C (u - v) c r12 r10 hc
      (by rw [← h12]; ring) (by rw [← h10]; ring) hd

/-- In any Lucas magic square of squares, every perimeter entry and the center have
square roots, and a prime `p ≡ 5 (mod 8)` dividing the root of the entry `C - u` (resp.
`C - v`, `C - u - v`, `C - u + v`) divides the center root and the opposite root, with
`p ^ 2` dividing `u` (resp. `v`, `u + v`, `u - v`). -/
theorem prime_five_mod_eight_magic_lucas {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5)
    (C u v : ℤ) (hM : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∃ c r00 r01 r02 r10 r12 r20 r21 r22 : ℤ,
      C = c ^ 2 ∧ C - u = r00 ^ 2 ∧ C + u + v = r01 ^ 2 ∧ C - v = r02 ^ 2 ∧
      C + u - v = r10 ^ 2 ∧ C - u + v = r12 ^ 2 ∧ C + v = r20 ^ 2 ∧
      C - u - v = r21 ^ 2 ∧ C + u = r22 ^ 2 ∧
      ((p : ℤ) ∣ r00 ∨ (p : ℤ) ∣ r22 →
          (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r00 ∧ (p : ℤ) ∣ r22 ∧ (p : ℤ) ^ 2 ∣ u) ∧
      ((p : ℤ) ∣ r02 ∨ (p : ℤ) ∣ r20 →
          (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r02 ∧ (p : ℤ) ∣ r20 ∧ (p : ℤ) ^ 2 ∣ v) ∧
      ((p : ℤ) ∣ r21 ∨ (p : ℤ) ∣ r01 →
          (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r21 ∧ (p : ℤ) ∣ r01 ∧ (p : ℤ) ^ 2 ∣ (u + v)) ∧
      ((p : ℤ) ∣ r12 ∨ (p : ℤ) ∣ r10 →
          (p : ℤ) ∣ c ∧ (p : ℤ) ∣ r12 ∧ (p : ℤ) ∣ r10 ∧ (p : ℤ) ^ 2 ∣ (u - v)) := by
  have hpos := hM.2.2
  have get : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, x = r ^ 2 :=
    fun x hx => (hpos x hx).2
  obtain ⟨r00, h00⟩ := get (lucasSquare C u v).a00 (by simp [Square3x3.toList])
  obtain ⟨r01, h01⟩ := get (lucasSquare C u v).a01 (by simp [Square3x3.toList])
  obtain ⟨r02, h02⟩ := get (lucasSquare C u v).a02 (by simp [Square3x3.toList])
  obtain ⟨r10, h10⟩ := get (lucasSquare C u v).a10 (by simp [Square3x3.toList])
  obtain ⟨c, hc⟩ := get (lucasSquare C u v).a11 (by simp [Square3x3.toList])
  obtain ⟨r12, h12⟩ := get (lucasSquare C u v).a12 (by simp [Square3x3.toList])
  obtain ⟨r20, h20⟩ := get (lucasSquare C u v).a20 (by simp [Square3x3.toList])
  obtain ⟨r21, h21⟩ := get (lucasSquare C u v).a21 (by simp [Square3x3.toList])
  obtain ⟨r22, h22⟩ := get (lucasSquare C u v).a22 (by simp [Square3x3.toList])
  have key := prime_five_mod_eight_lucas_perimeter hp hp8 C u v c r00 r01 r02 r10 r12 r20 r21
    r22 hc h00 h01 h02 h10 h12 h20 h21 h22
  simp only [lucasSquare] at hc h00 h01 h02 h10 h12 h20 h21 h22
  exact ⟨c, r00, r01, r02, r10, r12, r20, r21, r22, hc, h00, h01, h02, h10, h12, h20, h21, h22,
    key⟩

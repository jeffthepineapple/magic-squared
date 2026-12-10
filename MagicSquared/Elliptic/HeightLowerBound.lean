import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.EntryBounds
import MagicSquared.Modular.Mod7
import MagicSquared.Modular.Mod11
import MagicSquared.Modular.Mod13
import MagicSquared.Modular.Mod16
import MagicSquared.Modular.Mod17
import MagicSquared.Modular.Mod19
import MagicSquared.Modular.Mod23
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.Mod27
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.TwoAdicValuations
import MagicSquared.Gaussian.Center65Impossibility
import MagicSquared.Gaussian.PrimeCenterDirect
import MagicSquared.Elliptic.CongruentCurve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Abscissa Height and Ordinate Lower Bounds on the Four Congruent Curves (Card 4I)

For any `IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)` (`0 < c`),
`magic_square_to_four_congruent_curves` yields non-2-torsion integral points `(X, Y_k)` sharing
`X = (c : ℤ) ^ 2` across `E_u, E_v, E_{u + v}, E_{u - v}` (`E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`).
Combining pairwise coprime modular step-product divisors (`370084300185600 ∣ u*v*(u+v)*(u-v)`)
with `108 * (u*v*(u+v)*(u-v)) ^ 2 ≤ (u + v) ^ 8 < C ^ 8`, `PrimeMod4`, and
`no_magic_square_prime_center` proves `125 ≤ c` (`65 ≤ c`, `65 < c`), `4225 ≤ X` (`15625 ≤ X`),
and explicit lower bounds on `X ^ 3 - d_k ^ 2 * X = Y_k ^ 2 > 0`.
-/

namespace MagicSquared.Elliptic.HeightLowerBound

open MagicSquared.Elliptic.CongruentCurve

/-! ### 1. Exact modular step-product divisibility and center-root bounds -/

private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩; rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc
    n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * n + y * k * n := by ring
    _ = x * m * (k * b) + y * k * (m * a) :=
      congrArg₂ (· + ·) (congrArg (x * m * ·) hb) (congrArg (y * k * ·) ha)
    _ = m * k * (x * b + y * a) := by ring

private theorem allSquaresInt_of_posSquares {C u v : ℤ}
    (hpos : AllPositiveSquares (lucasSquare C u v)) :
    ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x :=
  fun x hx => (hpos x hx).2

/-- In every `IsMagicSquareOfSquares (lucasSquare C u v)`, the four-step product
`u * v * (u + v) * (u - v)` is divisible by `370,084,300,185,600`. -/
theorem step_prod_divisible_by_370084300185600 {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (370084300185600 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  set P : ℤ := u * v * (u + v) * (u - v)
  have hpos : AllPositiveSquares (lucasSquare C u v) := h.2.2
  have hsq := allSquaresInt_of_posSquares hpos
  obtain ⟨hu8, hv8⟩ := MagicSquared.Modular.Mod16.lucas_eight_dvd_params hsq
  have d2 := TwoAdicValuations.two_pow_thirteen_dvd_step_prod_of_eight_dvd u v hu8 hv8
  have d3 := MagicSquared.Modular.Mod27.lucas_squares_243_dvd_prod C u v hpos
  have d5 := MagicSquared.Modular.Mod25.lucas_twentyfive_dvd_four_steps_prod hsq
  have d7 := MagicSquared.Mod7.seven_dvd_four_steps_prod hpos
  have d11 : (11 : ℤ) ∣ P := by
    rcases MagicSquared.Modular.Mod11.dvd_mul_uv_of_allSquaresInt C u v hsq with ⟨k, hk⟩
    exact ⟨k * (u + v) * (u - v), by dsimp [P]; rw [hk]; ring⟩
  have d13 := lucas_thirteen_dvd_step_prod C u v hpos
  have d17 : (17 : ℤ) ∣ P := by
    rcases MagicSquared.Modular.Mod17.lucas_mod17_dvd_prod_steps C u v hpos with ⟨k, hk⟩
    exact ⟨k, by dsimp [P]; linarith⟩
  have d19 : (19 : ℤ) ∣ P := by
    rcases MagicSquared.Modular.Mod19.mod19_lucas_dvd_u_or_v C u v hpos with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * v * (19 * k + v) * (19 * k - v), by dsimp [P]; ring⟩
    · exact ⟨u * k * (u + 19 * k) * (u - 19 * k), by dsimp [P]; ring⟩
  have d23 : (23 : ℤ) ∣ P := by
    rcases MagicSquared.Modular.Mod23.magicSquare_mod23_step_dvd C u v h with
      ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * v * (u + v) * (u - v), by dsimp [P]; rw [hk]; ring⟩
    · exact ⟨u * k * (u + v) * (u - v), by dsimp [P]; rw [hk]; ring⟩
    · exact ⟨u * v * k * (u - v), by dsimp [P]; rw [hk]; ring⟩
    · exact ⟨u * v * (u + v) * k, by dsimp [P]; rw [hk]; ring⟩
  have a1 := mul_dvd_of_bezout (x := 59) (y := -1989) rfl d2 d3
  have a2 := mul_dvd_of_bezout (x := -4) (y := 318505) rfl a1 d5
  have a3 := mul_dvd_of_bezout (x := 3) (y := -21328457) rfl a2 d7
  have a4 := mul_dvd_of_bezout (x := 4) (y := -126678109) rfl a3 d11
  have a5 := mul_dvd_of_bezout (x := -5) (y := 1473851077) rfl a4 d13
  have a6 := mul_dvd_of_bezout (x := 5) (y := -14651813647) rfl a5 d17
  have a7 := mul_dvd_of_bezout (x := 2) (y := -89144718821) rfl a6 d19
  exact mul_dvd_of_bezout (x := 4) (y := -2798368999513) rfl a7 d23

/-- Exact degree-8 polynomial identity bounding `u * v * (u + v) * (u - v)` by `(u + v) ^ 8`. -/
theorem step_prod_pow8_envelope_identity (u v : ℤ) :
    4 * (u + v) ^ 8 - 432 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (4 * (u + v) ^ 2 - 3 * (u - v) ^ 2) *
        ((u + v) ^ 2 - 3 * (u - v) ^ 2) ^ 2 := by ring

/-- For `0 < v < u`, `108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8`. -/
theorem step_prod_sq_le_sum_pow8 {u v : ℤ} (hv : 0 < v) (hvu : v < u) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8 := by
  have h2 : 0 ≤ 4 * (u + v) ^ 2 - 3 * (u - v) ^ 2 := by
    have hdiff : 4 * (u + v) ^ 2 - 3 * (u - v) ^ 2 = (u + v) ^ 2 + 12 * u * v := by ring
    nlinarith
  have hprod : 0 ≤ (u + v) ^ 2 * (4 * (u + v) ^ 2 - 3 * (u - v) ^ 2) *
      ((u + v) ^ 2 - 3 * (u - v) ^ 2) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) h2) (sq_nonneg _)
  have hid := step_prod_pow8_envelope_identity u v
  linarith

/-- Every `3 × 3` magic square of squares has center entry `7876 ≤ S.a11`. -/
theorem center_entry_ge_7876 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    7876 ≤ S.a11 := by
  obtain ⟨C, u, v, hv, hvu, _hu2v, hluc, hcen⟩ := exists_normalized_lucas_of_magic S hS
  have huv_lt : u + v < C := lucas_u_add_v_lt_center C u v hluc.2.2
  have hP_pos : 0 < u * v * (u + v) * (u - v) :=
    mul_pos (mul_pos (mul_pos (by linarith) hv) (by linarith)) (by linarith)
  rcases step_prod_divisible_by_370084300185600 hluc with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hle0 : u * v * (u + v) * (u - v) ≤ 0 := by
      rw [hk]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by omega)
    linarith
  have hP_ge : (370084300185600 : ℤ) ≤ u * v * (u + v) * (u - v) := by rw [hk]; nlinarith
  have hP_sq : (370084300185600 : ℤ) ^ 2 ≤ (u * v * (u + v) * (u - v)) ^ 2 := by nlinarith
  have henv := step_prod_sq_le_sum_pow8 hv hvu
  have hpow8_lt : (u + v) ^ 8 < C ^ 8 := pow_lt_pow_left₀ huv_lt (by linarith) (by decide)
  have hC8 : (7875 : ℤ) ^ 8 < C ^ 8 := by
    have hnum : (7875 : ℤ) ^ 8 < 108 * (370084300185600 : ℤ) ^ 2 := by norm_num
    linarith
  by_contra hlt
  have hCle : C ≤ 7875 := by dsimp [lucasSquare] at hcen; omega
  have hle8 : C ^ 8 ≤ (7875 : ℤ) ^ 8 := pow_le_pow_left₀ (by linarith) hCle 8
  linarith

/-- Every `3 × 3` magic square of squares with `S.a11 = (c : ℤ) ^ 2` satisfies `89 ≤ c`. -/
theorem center_root_ge_89 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 89 ≤ c := by
  have hge := center_entry_ge_7876 S hS
  rw [hcen] at hge
  by_contra hlt
  have hsq : (c : ℤ) ^ 2 ≤ 88 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg c) (by omega) 2
  norm_num at hsq; linarith

/-- Every primitive magic square of squares `R` satisfies `125 ≤ R.r11`. -/
theorem primitive_center_root_ge_125 (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    125 ≤ R.r11 := by
  have h89 : 89 ≤ R.r11 := center_root_ge_89 R.toSquare hmag R.r11 rfl
  obtain ⟨hprimes, hmod4⟩ := primitive_center_primes_one_mod_four R hpos hprim hmag
  have hnot_prime : ¬ Nat.Prime R.r11 := fun hp =>
    MagicSquared.Gaussian.PrimeCenterDirect.no_magic_square_prime_center R.r11 hp R.toSquare hmag rfl
  by_contra hlt
  have hm :
      R.r11 = 89 ∨ R.r11 = 93 ∨ R.r11 = 97 ∨ R.r11 = 101 ∨ R.r11 = 105 ∨
      R.r11 = 109 ∨ R.r11 = 113 ∨ R.r11 = 117 ∨ R.r11 = 121 := by omega
  rcases hm with h | h | h | h | h | h | h | h | h
  · exact hnot_prime (h ▸ by decide)
  · exact absurd (hprimes 3 (by decide) (h ▸ by decide)) (by decide)
  · exact hnot_prime (h ▸ by decide)
  · exact hnot_prime (h ▸ by decide)
  · exact absurd (hprimes 3 (by decide) (h ▸ by decide)) (by decide)
  · exact hnot_prime (h ▸ by decide)
  · exact hnot_prime (h ▸ by decide)
  · exact absurd (hprimes 3 (by decide) (h ▸ by decide)) (by decide)
  · exact absurd (hprimes 11 (by decide) (h ▸ by decide)) (by decide)

/-- Every `3 × 3` magic square of squares with `S.a11 = (c : ℤ) ^ 2` satisfies `125 ≤ c`. -/
theorem center_root_ge_125 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 125 ≤ c := by
  obtain ⟨R, hpos, hprim, hmagR, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have h125 : 125 ≤ R.r11 := primitive_center_root_ge_125 R hpos hprim hmagR
  have hsq : (g * R.r11 : ℕ) ^ 2 = c ^ 2 := by
    have hZ : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
      push_cast
      calc
        ((g : ℤ) * (R.r11 : ℤ)) ^ 2 = (g : ℤ) ^ 2 * R.toSquare.a11 := by
          dsimp [RootSquare3x3.toSquare]; ring
        _ = S.a11 := hscale
        _ = (c : ℤ) ^ 2 := hcen
    exact_mod_cast hZ
  have hgc : g * R.r11 = c := by
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hsq (Nat.pow_lt_pow_left hgt (by decide)).ne'
  nlinarith

/-- Card 4I baseline center-root bound `65 ≤ c` for any `IsMagicSquareOfSquares S`. -/
theorem center_root_ge_65 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (_hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) : 65 ≤ c :=
  le_trans (by decide : 65 ≤ 125) (center_root_ge_125 S hS c hcen)

/-- Strict inequality `65 < c` (with `c ≠ 65` also certified by `no_magic_square_center_65`). -/
theorem center_root_gt_65 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 65 < c := by
  have h125 := center_root_ge_125 S hS c hcen
  have _h65ne := MagicSquared.Gaussian.Center65Impossibility.no_magic_square_center_65 S hS
  omega

/-- Every `3 × 3` magic square of squares has center entry `15625 ≤ S.a11` (`4225 ≤ S.a11`). -/
theorem center_entry_ge_15625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    15625 ≤ S.a11 ∧ 4225 ≤ S.a11 ∧ 4225 < S.a11 := by
  obtain ⟨R, _hpos, heq, _⟩ := exists_roots_of_magic S hS
  have hcen : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← heq]; rfl
  have h125 : (125 : ℤ) ≤ (R.r11 : ℤ) := by exact_mod_cast center_root_ge_125 S hS R.r11 hcen
  have hsq : (125 : ℤ) ^ 2 ≤ (R.r11 : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h125 2
  rw [← hcen] at hsq
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. Parametric margin lower bounds on `X ^ 3 - d ^ 2 * X = Y ^ 2` -/

/-- Exact margin factorization of the congruent-curve cubic right-hand side. -/
theorem cubic_margin_identity (X d m : ℤ) :
    (X ^ 3 - d ^ 2 * X) - m * X * (2 * X - m) = X * ((X - m - d) * (X - m + d)) := by ring

/-- Unit-margin specialization (`m = 1`). -/
theorem cubic_unit_margin_identity (X d : ℤ) :
    (X ^ 3 - d ^ 2 * X) - X * (2 * X - 1) = X * ((X - 1 - d) * (X - 1 + d)) := by ring

/-- General parametric lower bound: if `0 < X`, `m ≤ X - d`, and `m ≤ X + d`, then
`m * X * (2 * X - m) ≤ X ^ 3 - d ^ 2 * X`. -/
theorem cubic_ge_margin {X d m : ℤ} (hX : 0 < X) (hsub : m ≤ X - d) (hadd : m ≤ X + d) :
    m * X * (2 * X - m) ≤ X ^ 3 - d ^ 2 * X := by
  have hprod : 0 ≤ X * ((X - m - d) * (X - m + d)) :=
    mul_nonneg (le_of_lt hX) (mul_nonneg (by linarith) (by linarith))
  have hid := cubic_margin_identity X d m
  linarith

/-- Whenever `0 < X`, `0 < X - d`, and `0 < X + d` over `ℤ`,
`X * (2 * X - 1) ≤ X ^ 3 - d ^ 2 * X` and `0 < X ^ 3 - d ^ 2 * X`. -/
theorem cubic_ge_unit_margin {X d : ℤ} (hX : 0 < X) (hsub : 0 < X - d) (hadd : 0 < X + d) :
    X * (2 * X - 1) ≤ X ^ 3 - d ^ 2 * X ∧ 0 < X ^ 3 - d ^ 2 * X := by
  have hge : X * (2 * X - 1) ≤ X ^ 3 - d ^ 2 * X := by
    simpa [one_mul] using cubic_ge_margin hX (by omega : 1 ≤ X - d) (by omega : 1 ≤ X + d)
  exact ⟨hge, lt_of_lt_of_le (mul_pos hX (by omega)) hge⟩

/-- Monotonicity of `m * X * (2 * X - m)` in `X` for `0 < m ≤ X₀ ≤ X`. -/
theorem margin_bound_mono_X {X₀ X m : ℤ} (hm : 0 < m) (hmX₀ : m ≤ X₀) (hXX : X₀ ≤ X) :
    m * X₀ * (2 * X₀ - m) ≤ m * X * (2 * X - m) := by
  have hdiff : m * X * (2 * X - m) - m * X₀ * (2 * X₀ - m) =
      m * (X - X₀) * (2 * X + 2 * X₀ - m) := by ring
  have hpos : 0 ≤ m * (X - X₀) * (2 * X + 2 * X₀ - m) :=
    mul_nonneg (mul_nonneg (le_of_lt hm) (by linarith)) (by linarith)
  linarith

private theorem abs_ge_of_sq_gt {Y B : ℤ} (h : B ^ 2 < Y ^ 2) : B + 1 ≤ |Y| := by
  rw [← sq_abs Y] at h
  by_contra hlt
  have hsq : |Y| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg Y) (by omega) 2
  linarith

/-! ### 3. Main height and ordinate lower bounds on the four congruent curves -/

/-- **Card 4I Main Theorem (`four_congruent_curves_height_lower_bound`)**:
For any `IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)` (`0 < c`), the shared square
abscissa `X = (c : ℤ) ^ 2` across `E_u, E_v, E_{u + v}, E_{u - v}` satisfies `4225 ≤ X`
(`65 ^ 2 = 4225`) and `15625 ≤ X` (`125 ^ 2`), and the non-2-torsion integral points `(X, Y_k)`
satisfy `X * (2 * X - 1) ≤ X ^ 3 - d_k ^ 2 * X = Y_k ^ 2`, `35697025 ≤ Y_k ^ 2` (`5975 ≤ |Y_k|`),
and `488265625 ≤ Y_k ^ 2` (`22097 ≤ |Y_k|`). -/
theorem four_congruent_curves_height_lower_bound (c : ℕ) (hc : 0 < c) (u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    let X : ℤ := (c : ℤ) ^ 2
    65 ≤ c ∧ 125 ≤ c ∧ 4225 ≤ X ∧ 4225 < X ∧ 15625 ≤ X ∧
    ∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u X Y₁ ∧ IsNonTwoTorsionPoint v X Y₂ ∧
      IsNonTwoTorsionPoint (u + v) X Y₃ ∧ IsNonTwoTorsionPoint (u - v) X Y₄ ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
      (X ^ 3 - u ^ 2 * X = Y₁ ^ 2 ∧ 0 < Y₁ ^ 2 ∧ X * (2 * X - 1) ≤ X ^ 3 - u ^ 2 * X ∧
        35697025 ≤ X ^ 3 - u ^ 2 * X ∧ 488265625 ≤ X ^ 3 - u ^ 2 * X ∧
        5975 ≤ |Y₁| ∧ 22097 ≤ |Y₁|) ∧
      (X ^ 3 - v ^ 2 * X = Y₂ ^ 2 ∧ 0 < Y₂ ^ 2 ∧ X * (2 * X - 1) ≤ X ^ 3 - v ^ 2 * X ∧
        35697025 ≤ X ^ 3 - v ^ 2 * X ∧ 488265625 ≤ X ^ 3 - v ^ 2 * X ∧
        5975 ≤ |Y₂| ∧ 22097 ≤ |Y₂|) ∧
      (X ^ 3 - (u + v) ^ 2 * X = Y₃ ^ 2 ∧ 0 < Y₃ ^ 2 ∧
        X * (2 * X - 1) ≤ X ^ 3 - (u + v) ^ 2 * X ∧
        35697025 ≤ X ^ 3 - (u + v) ^ 2 * X ∧ 488265625 ≤ X ^ 3 - (u + v) ^ 2 * X ∧
        5975 ≤ |Y₃| ∧ 22097 ≤ |Y₃|) ∧
      (X ^ 3 - (u - v) ^ 2 * X = Y₄ ^ 2 ∧ 0 < Y₄ ^ 2 ∧
        X * (2 * X - 1) ≤ X ^ 3 - (u - v) ^ 2 * X ∧
        35697025 ≤ X ^ 3 - (u - v) ^ 2 * X ∧ 488265625 ≤ X ^ 3 - (u - v) ^ 2 * X ∧
        5975 ≤ |Y₄| ∧ 22097 ≤ |Y₄|) := by
  dsimp only
  set X : ℤ := (c : ℤ) ^ 2
  have hc65 : 65 ≤ c := center_root_ge_65 (lucasSquare X u v) h c hc rfl
  have hc125 : 125 ≤ c := center_root_ge_125 (lucasSquare X u v) h c rfl
  have hX15625 : 15625 ≤ X := (center_entry_ge_15625 (lucasSquare X u v) h).1
  have hX4225 : 4225 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  obtain ⟨Y₁, Y₂, Y₃, Y₄, hY₁, hY₂, hY₃, hY₄, hnodup, _⟩ :=
    magic_square_to_four_congruent_curves c hc u v h
  have hpos := h.2.2
  have hp00 : 0 < X - u := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have hp22 : 0 < X + u := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have hp02 : 0 < X - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have hp20 : 0 < X + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have hp21 : 0 < X - (u + v) := by
    have h1 : 0 < X - u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1; linarith
  have hp01 : 0 < X + (u + v) := by
    have h1 : 0 < X + u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1; linarith
  have hp12 : 0 < X - (u - v) := by
    have h1 : 0 < X - u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1; linarith
  have hp10 : 0 < X + (u - v) := by
    have h1 : 0 < X + u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1; linarith
  have hbase4225 : 35697025 ≤ X * (2 * X - 1) := by
    have hm := margin_bound_mono_X (X₀ := 4225) (X := X) (m := 1) (by norm_num) (by norm_num) hX4225
    linarith
  have hbase15625 : 488265625 ≤ X * (2 * X - 1) := by
    have hm := margin_bound_mono_X (X₀ := 15625) (X := X) (m := 1) (by norm_num) (by norm_num) hX15625
    linarith
  have mk_curve : ∀ {d Y : ℤ}, IsNonTwoTorsionPoint d X Y → 0 < X - d → 0 < X + d →
      X ^ 3 - d ^ 2 * X = Y ^ 2 ∧ 0 < Y ^ 2 ∧ X * (2 * X - 1) ≤ X ^ 3 - d ^ 2 * X ∧
      35697025 ≤ X ^ 3 - d ^ 2 * X ∧ 488265625 ≤ X ^ 3 - d ^ 2 * X ∧
      5975 ≤ |Y| ∧ 22097 ≤ |Y| := by
    intro d Y hpt hsub hadd
    have heq : X ^ 3 - d ^ 2 * X = Y ^ 2 := hpt.1.symm
    obtain ⟨hge, hcub_pos⟩ := cubic_ge_unit_margin hX_pos hsub hadd
    have h35 : 35697025 ≤ X ^ 3 - d ^ 2 * X := le_trans hbase4225 hge
    have h48 : 488265625 ≤ X ^ 3 - d ^ 2 * X := le_trans hbase15625 hge
    exact ⟨heq, heq ▸ hcub_pos, hge, h35, h48,
      abs_ge_of_sq_gt (by rw [← heq]; linarith : (5974 : ℤ) ^ 2 < Y ^ 2),
      abs_ge_of_sq_gt (by rw [← heq]; linarith : (22096 : ℤ) ^ 2 < Y ^ 2)⟩
  exact ⟨hc65, hc125, hX4225, by linarith, hX15625, Y₁, Y₂, Y₃, Y₄,
    hY₁, hY₂, hY₃, hY₄, hnodup,
    mk_curve hY₁ hp00 hp22, mk_curve hY₂ hp02 hp20, mk_curve hY₃ hp21 hp01, mk_curve hY₄ hp12 hp10⟩

/-- **Differentiated Normalized-Lucas Curve Lower Bounds**:
From any `IsMagicSquareOfSquares S`, normalized Lucas reduction (`0 < v < u`, `u ≠ 2 * v`)
with `(8 : ℤ) ∣ u, v` yields `X * (2 * X - 1) ≤ Y₃ ^ 2`, `9 * X * (2 * X - 9) ≤ Y₁ ^ 2`,
`17 * X * (2 * X - 17) ≤ Y₂ ^ 2`, and `17 * X * (2 * X - 17) ≤ Y₄ ^ 2`. -/
theorem exists_normalized_curves_with_height_bounds (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) :
    ∃ (c : ℕ) (u v Y₁ Y₂ Y₃ Y₄ : ℤ),
      let X : ℤ := (c : ℤ) ^ 2
      65 ≤ c ∧ 125 ≤ c ∧ 4225 ≤ X ∧ 15625 ≤ X ∧
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧ (8 : ℤ) ∣ u ∧ (8 : ℤ) ∣ v ∧
      IsNonTwoTorsionPoint u X Y₁ ∧ IsNonTwoTorsionPoint v X Y₂ ∧
      IsNonTwoTorsionPoint (u + v) X Y₃ ∧ IsNonTwoTorsionPoint (u - v) X Y₄ ∧
      X * (2 * X - 1) ≤ Y₃ ^ 2 ∧ 9 * X * (2 * X - 9) ≤ Y₁ ^ 2 ∧
      17 * X * (2 * X - 17) ≤ Y₂ ^ 2 ∧ 17 * X * (2 * X - 17) ≤ Y₄ ^ 2 := by
  obtain ⟨R, hRpos, _, hRmag⟩ := exists_roots_of_magic S hS
  obtain ⟨C, u, v, hv, hvu, hu2v, hluc, hcen⟩ := exists_normalized_lucas_of_magic R.toSquare hRmag
  rw [show C = (R.r11 : ℤ) ^ 2 from hcen] at hluc
  have hc : 0 < R.r11 := hRpos.2.2.2.2.1
  obtain ⟨hc65, hc125, hX4225, _, hX15625, Y₁, Y₂, Y₃, Y₄, hY₁, hY₂, hY₃, hY₄, _,
      ⟨heq1, _, _, _, _, _, _⟩, ⟨heq2, _, _, _, _, _, _⟩,
      ⟨heq3, _, hge3, _, _, _, _⟩, ⟨heq4, _, _, _, _, _, _⟩⟩ :=
    four_congruent_curves_height_lower_bound R.r11 hc u v hluc
  obtain ⟨hu8, hv8⟩ :=
    MagicSquared.Modular.Mod16.lucas_eight_dvd_params (allSquaresInt_of_posSquares hluc.2.2)
  have hv_ge8 : 8 ≤ v := by rcases hv8 with ⟨k, rfl⟩; omega
  have huv_diff_ge8 : 8 ≤ u - v := by rcases hu8 with ⟨ku, rfl⟩; rcases hv8 with ⟨kv, rfl⟩; omega
  have hp21 : 1 ≤ (R.r11 : ℤ) ^ 2 - u - v := by
    have h1 : 0 < (R.r11 : ℤ) ^ 2 - u - v :=
      (hluc.2.2 _ (by simp [Square3x3.toList, lucasSquare])).1
    omega
  exact ⟨R.r11, u, v, Y₁, Y₂, Y₃, Y₄, hc65, hc125, hX4225, hX15625, hv, hvu, hu2v, hu8, hv8,
    hY₁, hY₂, hY₃, hY₄, heq3 ▸ hge3,
    heq1 ▸ cubic_ge_margin (by linarith) (by linarith) (by linarith),
    heq2 ▸ cubic_ge_margin (by linarith) (by linarith) (by linarith),
    heq4 ▸ cubic_ge_margin (by linarith) (by linarith) (by linarith)⟩

/-- Rational Weierstrass height formulation: the cast rational points `((c : ℚ)^2, Y_k)` on `E_d(ℚ)`
have naive multiplicative abscissa height `max ((X : ℚ).num.natAbs) (X : ℚ).den = c ^ 2 ≥ 4225`
(and `≥ 15625`). -/
theorem rational_abscissa_naive_height_ge_4225 (c : ℕ) (hc : 0 < c) (u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    let X : ℤ := (c : ℤ) ^ 2
    max ((X : ℚ).num.natAbs) (X : ℚ).den = c ^ 2 ∧
    4225 ≤ max ((X : ℚ).num.natAbs) (X : ℚ).den ∧
    15625 ≤ max ((X : ℚ).num.natAbs) (X : ℚ).den ∧
    ∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPointRat (u : ℚ) (X : ℚ) (Y₁ : ℚ) ∧
      IsNonTwoTorsionPointRat (v : ℚ) (X : ℚ) (Y₂ : ℚ) ∧
      IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) (X : ℚ) (Y₃ : ℚ) ∧
      IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) (X : ℚ) (Y₄ : ℚ) := by
  dsimp only
  set X : ℤ := (c : ℤ) ^ 2
  obtain ⟨_hc65, hc125, _hX4225, _, _hX15625, Y₁, Y₂, Y₃, Y₄, hY₁, hY₂, hY₃, hY₄, _⟩ :=
    four_congruent_curves_height_lower_bound c hc u v h
  have hnatAbs : X.natAbs = c ^ 2 := by dsimp [X]; rw [Int.natAbs_pow]; rfl
  have hmax : max ((X : ℚ).num.natAbs) (X : ℚ).den = c ^ 2 := by
    rw [Rat.num_intCast X, Rat.den_intCast X, hnatAbs]
    exact Nat.max_eq_left (Nat.pow_le_pow_left hc 2)
  have h15625_nat : 15625 ≤ c ^ 2 := by have := Nat.pow_le_pow_left hc125 2; omega
  refine ⟨hmax, by omega, by omega, Y₁, Y₂, Y₃, Y₄,
    isNonTwoTorsionPointRat_of_int hY₁, isNonTwoTorsionPointRat_of_int hY₂,
    isNonTwoTorsionPointRat_of_int hY₃, isNonTwoTorsionPointRat_of_int hY₄⟩

end MagicSquared.Elliptic.HeightLowerBound

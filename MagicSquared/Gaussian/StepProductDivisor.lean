import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.Mod5
import MagicSquared.Modular.TwoAdicValuations
import Mathlib.Tactic.Ring

/-!
# Step Product Divisibility by `3,317,760`

For any `3 × 3` magic square of distinct positive squares in Lucas form
`lucasSquare C u v`, let `P = u * v * (u + v) * (u - v)` denote the product of its
four arithmetic-progression step sizes. When the square arises from a primitive
root grid `R : RootSquare3x3`:

1. `twenty_four_dvd_steps` (`MagicSquared.Modular.Mod24`) shows `24 ∣ u, v, u + v, u - v`,
   so `3 ∣ u, v, u + v, u - v`, yielding `3 ^ 4 = 81 ∣ P` (`eighty_one_dvd_step_prod`).
2. `TwoAdicValuations.eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas`
   (`MagicSquared.Modular.TwoAdicValuations`) sharpens the `2`-adic factor to
   `2 ^ 13 = 8192 ∣ P`.
3. `five_dvd_step_prod` (`MagicSquared.Modular.Mod5`) yields `5 ∣ P`.

Since `8192`, `81`, and `5` are pairwise coprime with product
`2 ^ 13 * 3 ^ 4 * 5 = 8192 * 81 * 5 = 3317760`, Bezout combination proves
`step_prod_divisible_by_3317760`: `(3317760 : ℤ) ∣ u * v * (u + v) * (u - v)`.
By homogeneous degree-8 scaling of `P` under `Square3x3.scale (g ^ 2)`, the same
divisibility holds unconditionally for every `IsMagicSquareOfSquares (lucasSquare C u v)`
(`step_prod_divisible_by_3317760_of_magic`).
-/

namespace MagicSquared.Gaussian.StepProductDivisor

/-- Exact prime-power factorization `2 ^ 13 * 3 ^ 4 * 5 = 8192 * 81 * 5 = 3317760`. -/
theorem step_prod_divisor_factorization :
    (2 : ℤ) ^ 13 * 3 ^ 4 * 5 = 3317760 ∧ (8192 : ℤ) * 81 * 5 = 3317760 :=
  ⟨rfl, rfl⟩

/-- `8192 = 2 ^ 13` and `81 = 3 ^ 4` are coprime. -/
theorem coprime_8192_81 : Nat.Coprime 8192 81 := by decide

/-- `8192 * 81 = 663552` and `5` are coprime. -/
theorem coprime_663552_5 : Nat.Coprime (8192 * 81) 5 := by decide

private theorem three_dvd_of_twenty_four_dvd {n : ℤ} (h : (24 : ℤ) ∣ n) : (3 : ℤ) ∣ n := by
  rcases h with ⟨k, rfl⟩
  exact ⟨8 * k, by ring⟩

/-- General Bezout combination of coprime integer divisors: if `x * m + y * k = 1`,
`m ∣ n`, and `k ∣ n`, then `(m * k) ∣ n`. -/
private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩
  rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc
    n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * n + y * k * n := by ring
    _ = x * m * (k * b) + y * k * (m * a) :=
      congrArg₂ (· + ·) (congrArg (x * m * ·) hb) (congrArg (y * k * ·) ha)
    _ = m * k * (x * b + y * a) := by ring

/-- Combining `8192 ∣ n`, `81 ∣ n`, and `5 ∣ n` yields `3317760 ∣ n`. -/
theorem dvd_3317760_of_components {n : ℤ}
    (h2 : (8192 : ℤ) ∣ n) (h3 : (81 : ℤ) ∣ n) (h5 : (5 : ℤ) ∣ n) :
    (3317760 : ℤ) ∣ n := by
  have h663552 : (663552 : ℤ) ∣ n := by
    have h := mul_dvd_of_bezout (x := -22) (y := 2225) (by rfl) h2 h3
    simpa using h
  have h3317760 : (663552 * 5 : ℤ) ∣ n :=
    mul_dvd_of_bezout (x := 3) (y := -398131) (by rfl) h663552 h5
  simpa using h3317760

/-- In any primitive `3 × 3` magic square of squares `R.toSquare = lucasSquare C u v`,
all four Lucas steps `u`, `v`, `u + v`, and `u - v` are divisible by `3`. -/
theorem three_dvd_steps (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ (u + v) ∧ (3 : ℤ) ∣ (u - v) := by
  obtain ⟨hu, hv, huv, hsub⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  exact ⟨three_dvd_of_twenty_four_dvd hu, three_dvd_of_twenty_four_dvd hv,
    three_dvd_of_twenty_four_dvd huv, three_dvd_of_twenty_four_dvd hsub⟩

/-- In any primitive `3 × 3` magic square of squares `R.toSquare = lucasSquare C u v`,
the step product `u * v * (u + v) * (u - v)` is divisible by `3 ^ 4 = 81`. -/
theorem eighty_one_dvd_step_prod (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (81 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨⟨ku, hku⟩, ⟨kv, hkv⟩, _, _⟩ :=
    three_dvd_steps R C u v hpos hprim hmag hluc
  refine ⟨ku * kv * (ku + kv) * (ku - kv), ?_⟩
  rw [hku, hkv]
  ring

/-- **Main Theorem (`3,317,760` step-product divisor)**:
In every primitive `3 × 3` magic square of distinct positive squares `R`
(`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) written in Lucas
form `R.toSquare = lucasSquare C u v`, the product of the four step sizes is divisible
by `2 ^ 13 * 3 ^ 4 * 5 = 3,317,760`:
`(3317760 : ℤ) ∣ u * v * (u + v) * (u - v)`. -/
theorem step_prod_divisible_by_3317760 (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have h8192 : (8192 : ℤ) ∣ u * v * (u + v) * (u - v) :=
    TwoAdicValuations.eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas
      R hprim hmag C u v hluc.symm
  have h81 : (81 : ℤ) ∣ u * v * (u + v) * (u - v) :=
    eighty_one_dvd_step_prod R C u v hpos hprim hmag hluc
  have h5 : (5 : ℤ) ∣ u * v * (u + v) * (u - v) :=
    five_dvd_step_prod R.toSquare C u v hmag hluc
  exact dvd_3317760_of_components h8192 h81 h5

/-- `ℕ`-divisibility corollary on `natAbs`:
`3317760 ∣ (u * v * (u + v) * (u - v)).natAbs` for any primitive `R`. -/
theorem nat_dvd_step_prod_natAbs (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    3317760 ∣ (u * v * (u + v) * (u - v)).natAbs := by
  rcases step_prod_divisible_by_3317760 R C u v hpos hprim hmag hluc with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  rw [hk, Int.natAbs_mul]
  rfl

/-- Unconditional extension to arbitrary (not necessarily primitive) `3 × 3` magic squares
of squares: if `IsMagicSquareOfSquares S` and `S = lucasSquare C u v`, then
`(3317760 : ℤ) ∣ u * v * (u + v) * (u - v)`. -/
theorem step_prod_divisible_by_3317760_of_magic (S : Square3x3) (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares S)
    (hluc : S = lucasSquare C u v) :
    (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagR, _, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S hmag
  rcases hmagR.1 with ⟨M', hM'⟩
  have hRluc : R.toSquare =
      lucasSquare R.toSquare.a11 (R.toSquare.a22 - R.toSquare.a11)
        (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M').mp hM').2
  set C' := R.toSquare.a11
  set u' := R.toSquare.a22 - R.toSquare.a11
  set v' := R.toSquare.a20 - R.toSquare.a11
  rcases step_prod_divisible_by_3317760 R C' u' v' hpos hprim hmagR hRluc with ⟨k, hk⟩
  have hseq : lucasSquare C u v = R.toSquare.scale ((g : ℤ) ^ 2) :=
    hluc.symm.trans hscale
  have e11 : C = (g : ℤ) ^ 2 * R.toSquare.a11 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a11 hseq
  have e22 : C + u = (g : ℤ) ^ 2 * R.toSquare.a22 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a22 hseq
  have e20 : C + v = (g : ℤ) ^ 2 * R.toSquare.a20 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a20 hseq
  have hu_eq : u = (g : ℤ) ^ 2 * u' := by
    have hsub : (C + u) - C = (g : ℤ) ^ 2 * R.toSquare.a22 - (g : ℤ) ^ 2 * R.toSquare.a11 :=
      congrArg₂ (· - ·) e22 e11
    dsimp [u']
    calc
      u = (C + u) - C := by ring
      _ = (g : ℤ) ^ 2 * R.toSquare.a22 - (g : ℤ) ^ 2 * R.toSquare.a11 := hsub
      _ = (g : ℤ) ^ 2 * (R.toSquare.a22 - R.toSquare.a11) := by ring
  have hv_eq : v = (g : ℤ) ^ 2 * v' := by
    have hsub : (C + v) - C = (g : ℤ) ^ 2 * R.toSquare.a20 - (g : ℤ) ^ 2 * R.toSquare.a11 :=
      congrArg₂ (· - ·) e20 e11
    dsimp [v']
    calc
      v = (C + v) - C := by ring
      _ = (g : ℤ) ^ 2 * R.toSquare.a20 - (g : ℤ) ^ 2 * R.toSquare.a11 := hsub
      _ = (g : ℤ) ^ 2 * (R.toSquare.a20 - R.toSquare.a11) := by ring
  refine ⟨(g : ℤ) ^ 8 * k, ?_⟩
  calc
    u * v * (u + v) * (u - v)
      = ((g : ℤ) ^ 2 * u') * ((g : ℤ) ^ 2 * v') *
          ((g : ℤ) ^ 2 * u' + (g : ℤ) ^ 2 * v') *
          ((g : ℤ) ^ 2 * u' - (g : ℤ) ^ 2 * v') := by rw [hu_eq, hv_eq]
    _ = (g : ℤ) ^ 8 * (u' * v' * (u' + v') * (u' - v')) := by ring
    _ = (g : ℤ) ^ 8 * (3317760 * k) := by rw [hk]
    _ = 3317760 * ((g : ℤ) ^ 8 * k) := by ring

end MagicSquared.Gaussian.StepProductDivisor

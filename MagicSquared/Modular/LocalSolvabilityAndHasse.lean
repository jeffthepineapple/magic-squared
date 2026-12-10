import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Universal Local Solvability, Sharp `p`-adic Thresholds, and Absence of Congruence Obstructions

This module proves that the `3 × 3` magic square of distinct positive squares problem has **zero
local obstructions** over `ℝ` and across all finite rings `ZMod N` / `p`-adic towers `ZMod (p ^ k)`:

1. **Modular `3 × 3` magic squares (`Square3x3Mod n`, `isMagicSumMod_iff_lucasMod`)**:
   Over `ZMod n` for **every** `n : ℕ` (including `2 ∣ n` and `3 ∣ n`), any `3 × 3` magic square
   has magic sum `3 * a11` and equals `lucasSquareMod n a11 (a22 - a11) (a20 - a11)`.
2. **Elementary Hensel quadratic lifting (`hensel_odd_unit_sq_lift`, `hensel_two_pow_unit_sq_lift`)**:
   Pure `ring` induction (no `Padics` imports) proves that `1 + t * n` lifts to an invertible
   square modulo `n ^ k` for every odd integer `n = 2 * m + 1` and every `k : ℕ`, and `1 + 8 * t`
   lifts to an odd invertible square modulo `2 ^ k` for every `k : ℕ`.
3. **Sharp `2`-adic (`2 ^ 7 = 128`) and `3`-adic (`3 ^ 3 = 27`) tower thresholds**:
   - `(∃ T, IsMagicSquareOfSquaresMod (2 ^ k) T) ↔ 7 ≤ k` (realized by `(1, 8, 24)` in unit squares).
   - `(∃ T, IsMagicSquareOfSquaresMod (3 ^ k) T) ↔ 3 ≤ k` (realized by `(1, 3, 9)` in unit squares).
   - For **every odd prime `p`** and **every `k ≥ 3`**, `lucasSquareMod (p ^ k) 1 p (3 * p)` is a
     magic square of 9 pairwise distinct unit squares in `ZMod (p ^ k)`.
4. **Simultaneous Archimedean + CRT Local-to-Global Theorem (`no_local_congruence_obstruction`)**:
   For **every `N ≥ 1`**, letting `M = 128 * N ^ 3` (`N ∣ M`), there exists an explicit strictly
   positive integer magic square `S : Square3x3` (`AllDistinct S`, `∀ x ∈ S.toList, 0 < x`) whose
   mod-`M` reduction is a magic square of **9 pairwise distinct unit squares in `ZMod M`** and whose
   mod-`N` reduction consists of **9 unit squares in `ZMod N`**. Hence no congruence modulus `ZMod N`
   can ever rule out `IsMagicSquareOfSquares`.
-/

namespace MagicSquared.Modular.LocalSolvabilityAndHasse

/-! ### Part 1: Modular `3 × 3` Grids and Universal Lucas Parametrization over `ZMod n` -/

/-- A `3 × 3` grid with entries in `ZMod n`. -/
structure Square3x3Mod (n : ℕ) where
  a00 : ZMod n
  a01 : ZMod n
  a02 : ZMod n
  a10 : ZMod n
  a11 : ZMod n
  a12 : ZMod n
  a20 : ZMod n
  a21 : ZMod n
  a22 : ZMod n
  deriving DecidableEq

namespace Square3x3Mod

/-- Row-major list of the 9 entries in `ZMod n`. -/
def toList {n : ℕ} (T : Square3x3Mod n) : List (ZMod n) :=
  [T.a00, T.a01, T.a02, T.a10, T.a11, T.a12, T.a20, T.a21, T.a22]

/-- Entrywise reduction of an integer `Square3x3` modulo `n`. -/
def ofInt (n : ℕ) (S : Square3x3) : Square3x3Mod n :=
  ⟨S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22⟩

theorem ofInt_toList (n : ℕ) (S : Square3x3) :
    (ofInt n S).toList = S.toList.map (fun x : ℤ => (x : ZMod n)) := rfl

end Square3x3Mod

/-- All 8 lines (3 rows, 3 columns, 2 diagonals) sum to `M` in `ZMod n`. -/
def IsMagicSumMod (n : ℕ) (T : Square3x3Mod n) (M : ZMod n) : Prop :=
  T.a00 + T.a01 + T.a02 = M ∧ T.a10 + T.a11 + T.a12 = M ∧ T.a20 + T.a21 + T.a22 = M ∧
  T.a00 + T.a10 + T.a20 = M ∧ T.a01 + T.a11 + T.a21 = M ∧ T.a02 + T.a12 + T.a22 = M ∧
  T.a00 + T.a11 + T.a22 = M ∧ T.a02 + T.a11 + T.a20 = M

/-- All 9 entries are pairwise distinct in `ZMod n`. -/
def AllDistinctMod (n : ℕ) (T : Square3x3Mod n) : Prop :=
  T.toList.Nodup

/-- Every entry is a square (`∃ r, x = r ^ 2`) in `ZMod n`. -/
def AllSquaresMod (n : ℕ) (T : Square3x3Mod n) : Prop :=
  ∀ x ∈ T.toList, ∃ r : ZMod n, x = r ^ 2

/-- Every entry is the square of a unit (`∃ r, IsUnit r ∧ x = r ^ 2`) in `ZMod n`. -/
def AllUnitSquaresMod (n : ℕ) (T : Square3x3Mod n) : Prop :=
  ∀ x ∈ T.toList, ∃ r : ZMod n, IsUnit r ∧ x = r ^ 2

/-- A `3 × 3` magic square of 9 pairwise distinct squares in `ZMod n`. -/
def IsMagicSquareOfSquaresMod (n : ℕ) (T : Square3x3Mod n) : Prop :=
  (∃ M : ZMod n, IsMagicSumMod n T M) ∧ AllDistinctMod n T ∧ AllSquaresMod n T

/-- A `3 × 3` magic square of 9 pairwise distinct unit squares in `ZMod n`. -/
def IsMagicSquareOfUnitSquaresMod (n : ℕ) (T : Square3x3Mod n) : Prop :=
  (∃ M : ZMod n, IsMagicSumMod n T M) ∧ AllDistinctMod n T ∧ AllUnitSquaresMod n T

theorem isMagicSquareOfSquaresMod_of_unit {n : ℕ} {T : Square3x3Mod n}
    (h : IsMagicSquareOfUnitSquaresMod n T) : IsMagicSquareOfSquaresMod n T :=
  ⟨h.1, h.2.1, fun x hx => let ⟨r, _, hr⟩ := h.2.2 x hx; ⟨r, hr⟩⟩

/-- Lucas square over `ZMod n`. -/
def lucasSquareMod (n : ℕ) (C u v : ZMod n) : Square3x3Mod n :=
  ⟨C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u⟩

theorem lucasSquareMod_eq_ofInt (n : ℕ) (C u v : ℤ) :
    lucasSquareMod n C u v = Square3x3Mod.ofInt n (lucasSquare C u v) := by
  simp only [lucasSquareMod, Square3x3Mod.ofInt, lucasSquare]
  congr 1 <;> push_cast <;> ring

theorem lucasSquareMod_isMagicSumMod (n : ℕ) (C u v : ZMod n) :
    IsMagicSumMod n (lucasSquareMod n C u v) (3 * C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [lucasSquareMod] <;> ring

/-- Division-free Lucas characterization over `ZMod n` for **every** `n : ℕ` (even `2 ∣ n` or `3 ∣ n`). -/
theorem isMagicSumMod_iff_lucasMod (n : ℕ) (T : Square3x3Mod n) (M : ZMod n) :
    IsMagicSumMod n T M ↔
      M = 3 * T.a11 ∧ T = lucasSquareMod n T.a11 (T.a22 - T.a11) (T.a20 - T.a11) := by
  constructor
  · rintro ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
    rcases T with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at *
    have hM : M = 3 * a11 := by
      have hsum : 3 * a11 = (a10 + a11 + a12) + (a01 + a11 + a21) +
          (a00 + a11 + a22) + (a02 + a11 + a20) -
          ((a00 + a01 + a02) + (a10 + a11 + a12) + (a20 + a21 + a22)) := by ring
      rw [hr0, hr1, hr2, hc1, hd0, hd1] at hsum
      calc M = M + M + M + M - (M + M + M) := by ring
        _ = 3 * a11 := hsum.symm
    refine ⟨hM, ?_⟩
    subst hM
    dsimp [lucasSquareMod]
    have e00 : a00 = a11 - (a22 - a11) := by
      calc a00 = (a00 + a11 + a22) - a11 - a22 := by ring
        _ = 3 * a11 - a11 - a22 := by rw [hd0]
        _ = a11 - (a22 - a11) := by ring
    have e02 : a02 = a11 - (a20 - a11) := by
      calc a02 = (a02 + a11 + a20) - a11 - a20 := by ring
        _ = 3 * a11 - a11 - a20 := by rw [hd1]
        _ = a11 - (a20 - a11) := by ring
    have e01 : a01 = a11 + (a22 - a11) + (a20 - a11) := by
      calc a01 = (a00 + a01 + a02) - a00 - a02 := by ring
        _ = 3 * a11 - (a11 - (a22 - a11)) - (a11 - (a20 - a11)) := by rw [hr0, e00, e02]
        _ = a11 + (a22 - a11) + (a20 - a11) := by ring
    have e10 : a10 = a11 + (a22 - a11) - (a20 - a11) := by
      calc a10 = (a00 + a10 + a20) - a00 - a20 := by ring
        _ = 3 * a11 - (a11 - (a22 - a11)) - a20 := by rw [hc0, e00]
        _ = a11 + (a22 - a11) - (a20 - a11) := by ring
    have e12 : a12 = a11 - (a22 - a11) + (a20 - a11) := by
      calc a12 = (a02 + a12 + a22) - a02 - a22 := by ring
        _ = 3 * a11 - (a11 - (a20 - a11)) - a22 := by rw [hc2, e02]
        _ = a11 - (a22 - a11) + (a20 - a11) := by ring
    have e20 : a20 = a11 + (a20 - a11) := by ring
    have e21 : a21 = a11 - (a22 - a11) - (a20 - a11) := by
      calc a21 = (a20 + a21 + a22) - a20 - a22 := by ring
        _ = 3 * a11 - a20 - a22 := by rw [hr2]
        _ = a11 - (a22 - a11) - (a20 - a11) := by ring
    have e22 : a22 = a11 + (a22 - a11) := by ring
    have hmk : ∀ x00 x01 x02 x10 x11 x12 x20 x21 x22 y00 y01 y02 y10 y11 y12 y20 y21 y22 : ZMod n,
        x00 = y00 → x01 = y01 → x02 = y02 → x10 = y10 → x11 = y11 → x12 = y12 →
        x20 = y20 → x21 = y21 → x22 = y22 →
        Square3x3Mod.mk x00 x01 x02 x10 x11 x12 x20 x21 x22 =
          Square3x3Mod.mk y00 y01 y02 y10 y11 y12 y20 y21 y22 := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl; rfl
    exact hmk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e00 e01 e02 e10 rfl e12 e20 e21 e22
  · rintro ⟨rfl, hT⟩
    rw [hT]
    exact lucasSquareMod_isMagicSumMod n T.a11 (T.a22 - T.a11) (T.a20 - T.a11)

/-- Reduction homomorphism: any global `IsMagicSquareOfSquares S` reduces to magic squares of
squares in `ZMod n` for every `n : ℕ`. -/
theorem ofInt_magic_and_squares_of_global (n : ℕ) (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) :
    (∃ M : ZMod n, IsMagicSumMod n (Square3x3Mod.ofInt n S) M) ∧
      AllSquaresMod n (Square3x3Mod.ofInt n S) := by
  rcases hS with ⟨⟨M, h1, h2, h3, h4, h5, h6, h7, h8⟩, _, hpos⟩
  refine ⟨⟨(M : ZMod n), ?_⟩, ?_⟩
  · dsimp [IsMagicSumMod, Square3x3Mod.ofInt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Int.cast_add, ← Int.cast_add, h1]
    · rw [← Int.cast_add, ← Int.cast_add, h2]
    · rw [← Int.cast_add, ← Int.cast_add, h3]
    · rw [← Int.cast_add, ← Int.cast_add, h4]
    · rw [← Int.cast_add, ← Int.cast_add, h5]
    · rw [← Int.cast_add, ← Int.cast_add, h6]
    · rw [← Int.cast_add, ← Int.cast_add, h7]
    · rw [← Int.cast_add, ← Int.cast_add, h8]
  · intro x hx
    rw [Square3x3Mod.ofInt_toList, List.mem_map] at hx
    rcases hx with ⟨z, hz, rfl⟩
    rcases (hpos z hz).2 with ⟨r, rfl⟩
    exact ⟨(r : ZMod n), by push_cast; rfl⟩

/-! ### Part 2: Elementary Bezout & Hensel Quadratic Lifting over `ℤ` -/

private theorem bezout_mul_left {A₁ A₂ B x₁ y₁ x₂ y₂ : ℤ}
    (h1 : x₁ * A₁ + y₁ * B = 1) (h2 : x₂ * A₂ + y₂ * B = 1) :
    (x₁ * x₂) * (A₁ * A₂) + (x₁ * A₁ * y₂ + y₁ * x₂ * A₂ + y₁ * y₂ * B) * B = 1 := by
  calc (x₁ * x₂) * (A₁ * A₂) + (x₁ * A₁ * y₂ + y₁ * x₂ * A₂ + y₁ * y₂ * B) * B
      = (x₁ * A₁ + y₁ * B) * (x₂ * A₂ + y₂ * B) := by ring
    _ = 1 := by rw [h1, h2]; ring

private theorem bezout_pow_both {A B x₀ y₀ : ℤ} (h0 : x₀ * A + y₀ * B = 1) (a b : ℕ) :
    ∃ x y : ℤ, x * A ^ a + y * B ^ b = 1 := by
  have ha : ∃ x y : ℤ, x * A ^ a + y * B = 1 := by
    induction a with
    | zero => exact ⟨1, 0, by ring⟩
    | succ k ih =>
      rcases ih with ⟨x, y, hk⟩
      exact ⟨x * x₀, x * A ^ k * y₀ + y * x₀ * A + y * y₀ * B,
        by rw [pow_succ]; exact bezout_mul_left hk h0⟩
  rcases ha with ⟨x₁, y₁, ha1⟩
  have hswap : y₁ * B + x₁ * A ^ a = 1 := by linarith
  have hb : ∃ y x : ℤ, y * B ^ b + x * A ^ a = 1 := by
    induction b with
    | zero => exact ⟨1, 0, by ring⟩
    | succ k ih =>
      rcases ih with ⟨y, x, hk⟩
      exact ⟨y * y₁, y * B ^ k * x₁ + x * y₁ * B + x * x₁ * A ^ a,
        by rw [pow_succ]; exact bezout_mul_left hk hswap⟩
  rcases hb with ⟨y, x, hb1⟩
  exact ⟨x, y, by linarith⟩

private theorem isUnit_zmod_of_bezout {n : ℕ} {r u y : ℤ} (h : u * r + y * (n : ℤ) = 1) :
    IsUnit (r : ZMod n) := by
  have h1 : (r : ZMod n) * (u : ZMod n) = 1 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod n)) h
    push_cast at hc
    simpa [mul_comm] using hc
  exact isUnit_of_mul_eq_one (r : ZMod n) (u : ZMod n) h1

/-- Elementary Hensel lifting for **every odd integer `n = 2 * m + 1`**: for any `t : ℤ` and `k : ℕ`,
`1 + t * n` is congruent modulo `n ^ k` to `r ^ 2` for some `r ≡ 1 (mod n)` (with explicit Bezout
inverse modulo `n ^ k`). -/
theorem hensel_odd_unit_sq_lift (m t : ℤ) (k : ℕ) :
    let n : ℤ := 2 * m + 1
    ∃ r u y : ℤ, n ^ k ∣ ((1 + t * n) - r ^ 2) ∧ u * r + y * n ^ k = 1 := by
  intro n
  have hcore : ∀ j : ℕ, ∃ r a : ℤ, r = 1 + a * n ∧ n ^ (j + 1) ∣ ((1 + t * n) - r ^ 2) := by
    intro j
    induction j with
    | zero => exact ⟨1, 0, by ring, ⟨t, by ring⟩⟩
    | succ j ih =>
      rcases ih with ⟨r, a, hr, q, hq⟩
      refine ⟨r + (m + 1) * q * n ^ (j + 1), a + (m + 1) * q * n ^ j,
        by rw [hr, pow_succ]; ring,
        ⟨-((1 + a + a * n) * q + (m + 1) ^ 2 * q ^ 2 * n ^ j), ?_⟩⟩
      have h2m : 2 * (m + 1) = n + 1 := by dsimp [n]; ring
      calc (1 + t * n) - (r + (m + 1) * q * n ^ (j + 1)) ^ 2
          = ((1 + t * n) - r ^ 2) - r * (2 * (m + 1)) * q * n ^ (j + 1) -
              (m + 1) ^ 2 * q ^ 2 * (n ^ (j + 1)) ^ 2 := by ring
        _ = n ^ (j + 1) * q - (1 + a * n) * (n + 1) * q * n ^ (j + 1) -
              (m + 1) ^ 2 * q ^ 2 * (n ^ j * n) ^ 2 := by rw [hq, hr, h2m, pow_succ]
        _ = n ^ (j + 1 + 1) * (-((1 + a + a * n) * q + (m + 1) ^ 2 * q ^ 2 * n ^ j)) := by
            simp only [pow_succ]; ring
  cases k with
  | zero => exact ⟨1, 1, 0, ⟨t * n, by ring⟩, by ring⟩
  | succ j =>
    rcases hcore j with ⟨r, a, hr, hdvd⟩
    rcases bezout_pow_both (A := r) (B := n) (x₀ := 1) (y₀ := -a) (by rw [hr]; ring) 1 (j + 1) with
      ⟨u, y, hbez⟩
    exact ⟨r, u, y, hdvd, by simpa using hbez⟩

/-- Elementary 2-adic Hensel lifting: for every `t : ℤ` and `k : ℕ`, `1 + 8 * t` is congruent
modulo `2 ^ k` to `r ^ 2` for an odd integer `r` (with explicit Bezout inverse modulo `2 ^ k`). -/
theorem hensel_two_pow_unit_sq_lift (t : ℤ) (k : ℕ) :
    ∃ r u y : ℤ, (2 : ℤ) ^ k ∣ ((1 + 8 * t) - r ^ 2) ∧ u * r + y * (2 : ℤ) ^ k = 1 := by
  have hcore : ∀ j : ℕ, ∃ r a : ℤ, r = 2 * a + 1 ∧ (2 : ℤ) ^ (j + 3) ∣ ((1 + 8 * t) - r ^ 2) := by
    intro j
    induction j with
    | zero => exact ⟨1, 0, by ring, ⟨t, by ring⟩⟩
    | succ j ih =>
      rcases ih with ⟨r, a, hr, q, hq⟩
      refine ⟨r + q * (2 : ℤ) ^ (j + 2), a + q * (2 : ℤ) ^ (j + 1),
        by rw [hr, pow_succ]; ring, ⟨-(a * q + q ^ 2 * (2 : ℤ) ^ j), ?_⟩⟩
      calc (1 + 8 * t) - (r + q * (2 : ℤ) ^ (j + 2)) ^ 2
          = ((1 + 8 * t) - r ^ 2) - 2 * r * q * (2 : ℤ) ^ (j + 2) -
              q ^ 2 * ((2 : ℤ) ^ (j + 2)) ^ 2 := by ring
        _ = (2 : ℤ) ^ (j + 3) * q - 2 * (2 * a + 1) * q * (2 : ℤ) ^ (j + 2) -
              q ^ 2 * ((2 : ℤ) ^ j * 4) ^ 2 := by
            rw [hq, hr]; congr 3; simp only [pow_add]; ring
        _ = (2 : ℤ) ^ (j + 1 + 3) * (-(a * q + q ^ 2 * (2 : ℤ) ^ j)) := by
            simp only [pow_add]; ring
  by_cases hk : k ≤ 3
  · interval_cases k
    · exact ⟨1, 1, 0, ⟨8 * t, by ring⟩, by ring⟩
    · exact ⟨1, 1, 0, ⟨4 * t, by ring⟩, by ring⟩
    · exact ⟨1, 1, 0, ⟨2 * t, by ring⟩, by ring⟩
    · exact ⟨1, 1, 0, ⟨t, by ring⟩, by ring⟩
  · obtain ⟨r, a, hr, hdvd⟩ := hcore (k - 3)
    have hkeq : k - 3 + 3 = k := by omega
    rw [hkeq] at hdvd
    rcases bezout_pow_both (A := r) (B := 2) (x₀ := 1) (y₀ := -a) (by rw [hr]; ring) 1 k with
      ⟨u, y, hbez⟩
    exact ⟨r, u, y, hdvd, by simpa using hbez⟩

/-! ### Part 3: Sharp `2`-adic (`2 ^ 7 = 128`) and `3`-adic (`3 ^ 3 = 27`) Thresholds -/

private theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] :
    ∀ {L S : List α}, L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, S, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨ha_tl, hnd_tl⟩
    have haS : a ∈ S := hsub a (List.mem_cons_self a tl)
    have hsub' : ∀ y ∈ tl, y ∈ S.erase a := by
      intro y hy
      have hne : y ≠ a := fun h => ha_tl (h ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem a hy))
    have hle := nodup_length_le_of_subset hnd_tl hsub'
    have hlen : (S.erase a).length + 1 = S.length := List.length_erase_add_one haS
    simp only [List.length_cons]
    omega

private def sq64List : List (ZMod 64) :=
  [0, 1, 4, 9, 16, 17, 25, 33, 36, 41, 49, 57]

private theorem sq64_mem : ∀ r : ZMod 64, r ^ 2 ∈ sq64List := by decide

private theorem mod64_ap_step_even_check :
    (sq64List.all fun C => sq64List.all fun a => sq64List.all fun b =>
      !(a + b == 2 * C) || ((C - a).val % 2 == 0)) = true := by decide

private theorem mod64_ap_step_even {C u : ZMod 64}
    (hC : C ∈ sq64List) (h1 : C - u ∈ sq64List) (h2 : C + u ∈ sq64List) :
    u.val % 2 = 0 := by
  have hc1 := (List.all_eq_true.mp mod64_ap_step_even_check) C hC
  have hc2 := (List.all_eq_true.mp hc1) (C - u) h1
  have hc3 := (List.all_eq_true.mp hc2) (C + u) h2
  have hsum : (C - u + (C + u) == 2 * C) = true := by
    rw [beq_iff_eq]; ring
  rw [hsum] at hc3
  have hsub : C - (C - u) = u := by ring
  rw [hsub] at hc3
  exact beq_iff_eq.mp (by simpa using hc3)

private theorem zmod64_add_sub_mod2 (a b : ZMod 64) (hb : b.val % 2 = 0) :
    (a + b).val % 2 = a.val % 2 ∧ (a - b).val % 2 = a.val % 2 := by
  have hadd : (a + b).val = (a.val + b.val) % 64 := ZMod.val_add a b
  have hneg : (-b).val % 2 = 0 := by
    have hlt := ZMod.val_lt b
    have hnv : (-b).val = (64 - b.val) % 64 := ZMod.neg_val' b
    omega
  have hsub : (a - b).val = (a.val + (-b).val) % 64 := by
    rw [sub_eq_add_neg, ZMod.val_add]
  omega

private theorem sq64_even_mem :
    ∀ x : ZMod 64, x ∈ sq64List → x.val % 2 = 0 → x ∈ ([0, 4, 16, 36] : List (ZMod 64)) := by
  decide

private theorem sq64_odd_mem :
    ∀ x : ZMod 64, x ∈ sq64List → x.val % 2 = 1 →
      x ∈ ([1, 9, 17, 25, 33, 41, 49, 57] : List (ZMod 64)) := by decide

/-- No `3 × 3` magic square of 9 pairwise distinct squares exists in `ZMod (2 ^ k)` for `k ≤ 6`. -/
theorem no_magic_square_of_squares_mod_two_pow_le_six {k : ℕ} (hk : k ≤ 6) :
    ¬ ∃ T : Square3x3Mod (2 ^ k), IsMagicSquareOfSquaresMod (2 ^ k) T := by
  rintro ⟨T, ⟨M, hM⟩, hdist, hsq⟩
  have hlenT : T.toList.length = 9 := rfl
  interval_cases k
  · change Square3x3Mod 1 at T
    have heq : T.a00 = T.a01 := Subsingleton.elim _ _
    exact (List.nodup_cons.mp hdist).1 (heq ▸ List.mem_cons_self _ _)
  · have hmem : ∀ r : ZMod 2, r ^ 2 ∈ ([0, 1] : List (ZMod 2)) := by decide
    have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
    exact absurd this (by rw [hlenT]; decide)
  · have hmem : ∀ r : ZMod 4, r ^ 2 ∈ ([0, 1] : List (ZMod 4)) := by decide
    have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
    exact absurd this (by rw [hlenT]; decide)
  · have hmem : ∀ r : ZMod 8, r ^ 2 ∈ ([0, 1, 4] : List (ZMod 8)) := by decide
    have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
    exact absurd this (by rw [hlenT]; decide)
  · have hmem : ∀ r : ZMod 16, r ^ 2 ∈ ([0, 1, 4, 9] : List (ZMod 16)) := by decide
    have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
    exact absurd this (by rw [hlenT]; decide)
  · have hmem : ∀ r : ZMod 32, r ^ 2 ∈ ([0, 1, 4, 9, 16, 17, 25] : List (ZMod 32)) := by decide
    have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
    exact absurd this (by rw [hlenT]; decide)
  · change Square3x3Mod 64 at T; change ZMod 64 at M
    obtain ⟨_, hluc⟩ := (isMagicSumMod_iff_lucasMod 64 T M).mp hM
    set C := T.a11; set u := T.a22 - T.a11; set v := T.a20 - T.a11
    have hsq_m : ∀ x ∈ (lucasSquareMod 64 C u v).toList, x ∈ sq64List := by
      intro x hx; rcases hsq x (hluc ▸ hx) with ⟨r, rfl⟩; exact sq64_mem r
    have hC_sq := hsq_m C (by simp [lucasSquareMod, Square3x3Mod.toList])
    have hu_ev := mod64_ap_step_even hC_sq
      (hsq_m (C - u) (by simp [lucasSquareMod, Square3x3Mod.toList]))
      (hsq_m (C + u) (by simp [lucasSquareMod, Square3x3Mod.toList]))
    have hv_ev := mod64_ap_step_even hC_sq
      (hsq_m (C - v) (by simp [lucasSquareMod, Square3x3Mod.toList]))
      (hsq_m (C + v) (by simp [lucasSquareMod, Square3x3Mod.toList]))
    have huv_ev : (u + v).val % 2 = 0 ∧ (u - v).val % 2 = 0 :=
      ⟨(zmod64_add_sub_mod2 u v hv_ev).1.trans hu_ev, (zmod64_add_sub_mod2 u v hv_ev).2.trans hu_ev⟩
    have hall_par : ∀ x ∈ T.toList, x ∈ sq64List ∧ x.val % 2 = C.val % 2 := by
      intro x hx
      have hxL : x ∈ (lucasSquareMod 64 C u v).toList := hluc ▸ hx
      refine ⟨hsq_m x hxL, ?_⟩
      simp only [lucasSquareMod, Square3x3Mod.toList, List.mem_cons, List.not_mem_nil,
        or_false] at hxL
      rcases hxL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (zmod64_add_sub_mod2 C u hu_ev).2
      · rw [show C + u + v = C + (u + v) by ring]; exact (zmod64_add_sub_mod2 C _ huv_ev.1).1
      · exact (zmod64_add_sub_mod2 C v hv_ev).2
      · rw [show C + u - v = C + (u - v) by ring]; exact (zmod64_add_sub_mod2 C _ huv_ev.2).1
      · rfl
      · rw [show C - u + v = C - (u - v) by ring]; exact (zmod64_add_sub_mod2 C _ huv_ev.2).2
      · exact (zmod64_add_sub_mod2 C v hv_ev).1
      · rw [show C - u - v = C - (u + v) by ring]; exact (zmod64_add_sub_mod2 C _ huv_ev.1).2
      · exact (zmod64_add_sub_mod2 C u hu_ev).1
    by_cases hC0 : C.val % 2 = 0
    · have := nodup_length_le_of_subset hdist (fun x hx =>
        sq64_even_mem x (hall_par x hx).1 ((hall_par x hx).2.trans hC0))
      exact absurd this (by rw [hlenT]; decide)
    · have hC1 : C.val % 2 = 1 := by omega
      have := nodup_length_le_of_subset hdist (fun x hx =>
        sq64_odd_mem x (hall_par x hx).1 ((hall_par x hx).2.trans hC1))
      exact absurd this (by rw [hlenT]; decide)

private theorem nodup_one_step_three_step (n : ℕ) (C s : ℤ)
    (hne : ∀ t₁ t₂ : ℤ, -4 ≤ t₁ → t₁ ≤ 4 → -4 ≤ t₂ → t₂ ≤ 4 → t₁ ≠ t₂ →
      ¬ (n : ℤ) ∣ ((t₁ - t₂) * s)) :
    AllDistinctMod n (lucasSquareMod n (C : ZMod n) (s : ZMod n) ((3 * s : ℤ) : ZMod n)) := by
  have ne_pair : ∀ t₁ t₂ : ℤ, -4 ≤ t₁ → t₁ ≤ 4 → -4 ≤ t₂ → t₂ ≤ 4 → t₁ ≠ t₂ →
      ((C + t₁ * s : ℤ) : ZMod n) ≠ ((C + t₂ * s : ℤ) : ZMod n) := by
    intro t₁ t₂ a1 a2 b1 b2 h12 heq
    have h0 : (((C + t₁ * s) - (C + t₂ * s) : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_sub, heq, sub_self]
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h0
    exact hne t₁ t₂ a1 a2 b1 b2 h12
      (by rwa [show (C + t₁ * s) - (C + t₂ * s) = (t₁ - t₂) * s by ring] at hdvd)
  have hnodup_idx : ([-1, 4, -3, -2, 0, 2, 3, -4, 1] : List ℤ).Nodup := by decide
  have hmem_bounds : ∀ t ∈ ([-1, 4, -3, -2, 0, 2, 3, -4, 1] : List ℤ), -4 ≤ t ∧ t ≤ 4 := by decide
  have hlist : (lucasSquareMod n (C : ZMod n) (s : ZMod n) ((3 * s : ℤ) : ZMod n)).toList =
      ([-1, 4, -3, -2, 0, 2, 3, -4, 1] : List ℤ).map (fun t : ℤ => ((C + t * s : ℤ) : ZMod n)) := by
    dsimp [lucasSquareMod, Square3x3Mod.toList, List.map]
    refine congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) <|
      congrArg₂ List.cons (by push_cast; ring) rfl
  unfold AllDistinctMod
  rw [hlist, List.nodup_map_iff_inj_on hnodup_idx]
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra h12
  exact ne_pair t₁ t₂ (hmem_bounds t₁ ht₁).1 (hmem_bounds t₁ ht₁).2
    (hmem_bounds t₂ ht₂).1 (hmem_bounds t₂ ht₂).2 h12 heq

/-- For every `k ≥ 7`, `lucasSquareMod (2 ^ k) 1 8 24` is a magic square of **9 pairwise distinct
unit squares** in `ZMod (2 ^ k)`. -/
theorem exists_magic_square_of_unit_squares_mod_two_pow {k : ℕ} (hk : 7 ≤ k) :
    IsMagicSquareOfUnitSquaresMod (2 ^ k) (lucasSquareMod (2 ^ k) 1 8 24) := by
  have hmagic : IsMagicSumMod (2 ^ k) (lucasSquareMod (2 ^ k) 1 8 24) 3 := by
    simpa using lucasSquareMod_isMagicSumMod (2 ^ k) 1 8 24
  have hdist : AllDistinctMod (2 ^ k) (lucasSquareMod (2 ^ k) 1 8 24) := by
    have hd := nodup_one_step_three_step (2 ^ k) 1 8 (fun t₁ t₂ a1 a2 b1 b2 h12 hdvd => by
      have h128 : (128 : ℤ) ∣ ((t₁ - t₂) * 8) :=
        dvd_trans (show (128 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) by
          simpa using pow_dvd_pow (2 : ℤ) hk) hdvd
      rcases h128 with ⟨q, hq⟩; omega)
    norm_num at hd
    exact hd
  refine ⟨⟨3, hmagic⟩, hdist, fun x hx => ?_⟩
  have hmem : ∃ t : ℤ, x = ((1 + 8 * t : ℤ) : ZMod (2 ^ k)) := by
    simp only [lucasSquareMod, Square3x3Mod.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨4, by push_cast; ring⟩
    · exact ⟨-3, by push_cast; ring⟩
    · exact ⟨-2, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨2, by push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩
    · exact ⟨-4, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩
  rcases hmem with ⟨t, rfl⟩
  obtain ⟨r, u, y, hdvd, hbez⟩ := hensel_two_pow_unit_sq_lift t k
  have h0 : (((1 + 8 * t) - r ^ 2 : ℤ) : ZMod (2 ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mpr (by simpa using hdvd)
  rw [Int.cast_sub, Int.cast_pow] at h0
  exact ⟨(r : ZMod (2 ^ k)), isUnit_zmod_of_bezout (by simpa using hbez), sub_eq_zero.mp h0⟩

/-- Sharp `2`-adic threshold: a `Nodup` magic square of squares exists in `ZMod (2 ^ k)` iff `7 ≤ k`. -/
theorem magic_square_of_squares_mod_two_pow_iff (k : ℕ) :
    (∃ T : Square3x3Mod (2 ^ k), IsMagicSquareOfSquaresMod (2 ^ k) T) ↔ 7 ≤ k :=
  ⟨fun h => by by_contra hlt; exact no_magic_square_of_squares_mod_two_pow_le_six (by omega) h,
   fun hk => ⟨_, isMagicSquareOfSquaresMod_of_unit (exists_magic_square_of_unit_squares_mod_two_pow hk)⟩⟩

/-- Universal odd-prime-power solvability: for **every odd prime `p`** and **every `k ≥ 3`**,
`lucasSquareMod (p ^ k) 1 p (3 * p)` is a magic square of 9 pairwise distinct unit squares. -/
theorem exists_magic_square_of_unit_squares_mod_odd_prime_pow {p k : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 3 ≤ k) :
    IsMagicSquareOfUnitSquaresMod (p ^ k) (lucasSquareMod (p ^ k) 1 p (3 * p)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  have hdist : AllDistinctMod (p ^ k) (lucasSquareMod (p ^ k) 1 p (3 * p)) := by
    have hd := nodup_one_step_three_step (p ^ k) 1 p (fun t₁ t₂ a1 a2 b1 b2 h12 hdvd => by
      have hp_cubed : (p : ℤ) ^ 3 ∣ ((t₁ - t₂) * (p : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hk) (by simpa using hdvd)
      rcases hp_cubed with ⟨q, hq⟩
      have hp2_dvd : p ^ 2 ∣ (t₁ - t₂).natAbs := by
        have hcancel : (t₁ - t₂) = (p : ℤ) ^ 2 * q := by
          apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by positivity)
          linarith [show (p : ℤ) ^ 3 * q = ((p : ℤ) ^ 2 * q) * (p : ℤ) by ring]
        exact Int.natAbs_dvd_natAbs.mpr ⟨q, hcancel⟩
      have h9 : 9 ≤ p ^ 2 := by nlinarith
      have hle : p ^ 2 ≤ (t₁ - t₂).natAbs := Nat.le_of_dvd (by omega) hp2_dvd
      omega)
    simpa using hd
  refine ⟨⟨3, by simpa using lucasSquareMod_isMagicSumMod (p ^ k) 1 p (3 * p)⟩, hdist, fun x hx => ?_⟩
  have hmem : ∃ t : ℤ, x = ((1 + t * (p : ℤ) : ℤ) : ZMod (p ^ k)) := by
    simp only [lucasSquareMod, Square3x3Mod.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨4, by push_cast; ring⟩
    · exact ⟨-3, by push_cast; ring⟩
    · exact ⟨-2, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨2, by push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩
    · exact ⟨-4, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩
  rcases hmem with ⟨t, rfl⟩
  obtain ⟨r, u, y, hdvd, hbez⟩ := hensel_odd_unit_sq_lift (p / 2 : ℕ) t k
  rw [← hp_odd] at hdvd hbez
  have h0 : (((1 + t * (p : ℤ)) - r ^ 2 : ℤ) : ZMod (p ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr (by simpa using hdvd)
  rw [Int.cast_sub, Int.cast_pow] at h0
  exact ⟨(r : ZMod (p ^ k)), isUnit_zmod_of_bezout (by simpa using hbez), sub_eq_zero.mp h0⟩

/-- Sharp `3`-adic threshold: a `Nodup` magic square of squares exists in `ZMod (3 ^ k)` iff `3 ≤ k`. -/
theorem magic_square_of_squares_mod_three_pow_iff (k : ℕ) :
    (∃ T : Square3x3Mod (3 ^ k), IsMagicSquareOfSquaresMod (3 ^ k) T) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨T, _, hdist, hsq⟩
    by_contra hlt
    have hlenT : T.toList.length = 9 := rfl
    interval_cases k
    · change Square3x3Mod 1 at T
      exact (List.nodup_cons.mp hdist).1 (Subsingleton.elim T.a00 T.a01 ▸ List.mem_cons_self _ _)
    · have hmem : ∀ r : ZMod 3, r ^ 2 ∈ ([0, 1] : List (ZMod 3)) := by decide
      have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
      exact absurd this (by rw [hlenT]; decide)
    · have hmem : ∀ r : ZMod 9, r ^ 2 ∈ ([0, 1, 4, 7] : List (ZMod 9)) := by decide
      have := nodup_length_le_of_subset hdist (fun x hx => let ⟨r, hr⟩ := hsq x hx; hr ▸ hmem r)
      exact absurd this (by rw [hlenT]; decide)
  · intro hk
    exact ⟨_, isMagicSquareOfSquaresMod_of_unit
      (exists_magic_square_of_unit_squares_mod_odd_prime_pow Nat.prime_three (by decide) hk)⟩

/-! ### Part 4: Simultaneous Archimedean + CRT Local-to-Global Theorem (`∀ N ≥ 1`) -/

private theorem two_pow_odd_decomp :
    ∀ N : ℕ, 1 ≤ N → ∃ e m : ℕ, N = 2 ^ e * (2 * m + 1) := by
  intro N
  induction' N using Nat.strong_induction_on with n ih
  intro hn
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨e, m, hk⟩ := ih k (by omega) (by omega)
    exact ⟨e + 1, m, by rw [hk, pow_succ]; ring⟩
  · exact ⟨0, m, by ring⟩

/-- Explicit real / positive-integer archimedean witness (`lucasSquare 6 3 1`). -/
theorem exists_positive_distinct_archimedean_magic_square :
    IsMagicSum (lucasSquare 6 3 1) 18 ∧ AllDistinct (lucasSquare 6 3 1) ∧
      ∀ x ∈ (lucasSquare 6 3 1).toList, 0 < x := by
  refine ⟨by simpa using lucasSquare_isMagicSum 6 3 1,
    (distinct_lucas_iff 6 3 1).mpr (by omega), ?_⟩
  intro x hx
  simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Absence of Local Congruence Obstructions**: for **every modulus `N ≥ 1`**, setting
`M = 128 * N ^ 3` (`N ∣ M`), there exists an explicit strictly positive integer magic square
`S : Square3x3` (`IsMagicSum S (3 * S.a11)`, `AllDistinct S`, `∀ x ∈ S.toList, 0 < x`) such that:
1. `Square3x3Mod.ofInt M S` is a magic square of **9 pairwise distinct unit squares in `ZMod M`**,
2. `Square3x3Mod.ofInt N S` is a magic square of **9 unit squares in `ZMod N`**. -/
theorem no_local_congruence_obstruction (N : ℕ) (hN : 1 ≤ N) :
    let M : ℕ := 128 * N ^ 3
    N ∣ M ∧
    ∃ S : Square3x3,
      IsMagicSum S (3 * S.a11) ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      IsMagicSquareOfUnitSquaresMod M (Square3x3Mod.ofInt M S) ∧
      (∃ M_N : ZMod N, IsMagicSumMod N (Square3x3Mod.ofInt N S) M_N) ∧
      AllUnitSquaresMod N (Square3x3Mod.ofInt N S) := by
  intro M
  have hNM : N ∣ M := ⟨128 * N ^ 2, by dsimp [M]; ring⟩
  obtain ⟨e, m, hNeq⟩ := two_pow_odd_decomp N hN
  set d : ℤ := 2 * (m : ℤ) + 1
  set A : ℕ := 2 ^ (7 + 3 * e)
  set B : ℕ := (2 * m + 1) ^ 3
  have hM_AB : (M : ℤ) = (A : ℤ) * (B : ℤ) := by
    dsimp [M, A, B]
    rw [hNeq]
    push_cast
    simp only [pow_add, mul_pow]
    ring
  obtain ⟨x, y, hbezAB⟩ := bezout_pow_both (A := 2) (B := d) (x₀ := -(m : ℤ)) (y₀ := 1)
    (by dsimp [d]; ring) (7 + 3 * e) 3
  have hbez : x * (A : ℤ) + y * (B : ℤ) = 1 := by simpa [A, B, d] using hbezAB
  set u₀ : ℤ := 8 * (y * (B : ℤ)) + d * (x * (A : ℤ))
  set C₀ : ℤ := 1 + ((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (M : ℤ)
  set S : Square3x3 := lucasSquare C₀ u₀ (3 * u₀)
  have h128A : (128 : ℤ) ∣ (A : ℤ) := by
    dsimp [A]; simpa using pow_dvd_pow (2 : ℤ) (show 7 ≤ 7 + 3 * e by omega)
  have hu₀_modA : (A : ℤ) ∣ (u₀ - 8) := ⟨(d - 8) * x, by
    have : y * (B : ℤ) = 1 - x * (A : ℤ) := by linarith
    dsimp [u₀]; rw [this]; ring⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hd : (128 : ℤ) ∣ (0 - 8) := h0 ▸ dvd_trans h128A hu₀_modA
    rcases hd with ⟨q, hq⟩; omega
  have hpos : ∀ z ∈ S.toList, 0 < z := by
    have hM1 : 1 ≤ (M : ℤ) := by
      have hpow : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN
      have hm_pos : 1 ≤ M := by dsimp [M]; omega
      exact_mod_cast hm_pos
    have hmul_ge : ((4 * u₀.natAbs + 1 : ℕ) : ℤ) * 1 ≤ ((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) :=
      mul_le_mul_of_nonneg_left hM1 (by positivity)
    have hbound : 4 * |u₀| < C₀ := by
      have habs : |u₀| = (u₀.natAbs : ℤ) := Int.abs_eq_natAbs u₀
      dsimp [C₀]; omega
    have hlu : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
    intro z hz
    simp only [S, lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hunit_entry : ∀ t : ℤ,
      ∃ r u y_inv : ℤ, (M : ℤ) ∣ ((C₀ + t * u₀) - r ^ 2) ∧ u * r + y_inv * (M : ℤ) = 1 := by
    intro t
    obtain ⟨rA, uA, yA, ⟨qA, hqA⟩, hbezA⟩ := hensel_two_pow_unit_sq_lift t (7 + 3 * e)
    obtain ⟨rB, uB, yB, ⟨qB, hqB⟩, hbezB⟩ := hensel_odd_unit_sq_lift (m : ℤ) t 3
    have hqA' : (1 + 8 * t) - rA ^ 2 = (A : ℤ) * qA := by simpa [A] using hqA
    have hqB' : (1 + t * d) - rB ^ 2 = (B : ℤ) * qB := by simpa [B, d] using hqB
    have hbezA' : uA * rA + yA * (A : ℤ) = 1 := by simpa [A] using hbezA
    have hbezB' : uB * rB + yB * (B : ℤ) = 1 := by simpa [B, d] using hbezB
    have hZA : C₀ + t * u₀ = (1 + 8 * t) + (A : ℤ) *
        (((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (B : ℤ) + t * (d - 8) * x) := by
      have hyB : y * (B : ℤ) = 1 - x * (A : ℤ) := by linarith
      dsimp [C₀, u₀]; rw [hM_AB, hyB]; ring
    have hZB : C₀ + t * u₀ = (1 + t * d) + (B : ℤ) *
        (((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (A : ℤ) + t * (8 - d) * y) := by
      have hxA : x * (A : ℤ) = 1 - y * (B : ℤ) := by linarith
      dsimp [C₀, u₀]; rw [hM_AB, hxA]; ring
    set kA := qA + (((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (B : ℤ) + t * (d - 8) * x)
    set kB := qB + (((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (A : ℤ) + t * (8 - d) * y)
    have heA : (C₀ + t * u₀) - rA ^ 2 = (A : ℤ) * kA := by
      calc (C₀ + t * u₀) - rA ^ 2
          = ((1 + 8 * t) - rA ^ 2) + (A : ℤ) *
              (((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (B : ℤ) + t * (d - 8) * x) := by rw [hZA]; ring
        _ = (A : ℤ) * kA := by rw [hqA']; dsimp [kA]; ring
    have heB : (C₀ + t * u₀) - rB ^ 2 = (B : ℤ) * kB := by
      calc (C₀ + t * u₀) - rB ^ 2
          = ((1 + t * d) - rB ^ 2) + (B : ℤ) *
              (((4 * u₀.natAbs + 1 : ℕ) : ℤ) * (A : ℤ) + t * (8 - d) * y) := by rw [hZB]; ring
        _ = (B : ℤ) * kB := by rw [hqB']; dsimp [kB]; ring
    set R : ℤ := rA * (y * (B : ℤ)) + rB * (x * (A : ℤ))
    set U : ℤ := uA * (y * (B : ℤ)) + uB * (x * (A : ℤ))
    have hdvdM : (M : ℤ) ∣ ((C₀ + t * u₀) - R ^ 2) := by
      rw [hM_AB]
      refine ⟨kA * y ^ 2 * (B : ℤ) + kB * x ^ 2 * (A : ℤ) +
          (2 * (C₀ + t * u₀) - 2 * rA * rB) * x * y, ?_⟩
      calc (C₀ + t * u₀) - (rA * (y * (B : ℤ)) + rB * (x * (A : ℤ))) ^ 2
          = ((C₀ + t * u₀) - rA ^ 2) * (y * (B : ℤ)) ^ 2 +
            ((C₀ + t * u₀) - rB ^ 2) * (x * (A : ℤ)) ^ 2 +
            (C₀ + t * u₀) * (1 - (x * (A : ℤ) + y * (B : ℤ)) ^ 2 +
              2 * x * y * ((A : ℤ) * (B : ℤ))) -
            2 * rA * rB * x * y * ((A : ℤ) * (B : ℤ)) := by ring
        _ = (A : ℤ) * (B : ℤ) * (kA * y ^ 2 * (B : ℤ) + kB * x ^ 2 * (A : ℤ) +
              (2 * (C₀ + t * u₀) - 2 * rA * rB) * x * y) := by
            rw [heA, heB, hbez]; ring
    have hinvM : U * R + (2 * x * y + yA * y ^ 2 * (B : ℤ) + yB * x ^ 2 * (A : ℤ) -
        (uA * rB + uB * rA) * x * y) * (M : ℤ) = 1 := by
      have hpA : uA * rA = 1 - yA * (A : ℤ) := by linarith
      have hpB : uB * rB = 1 - yB * (B : ℤ) := by linarith
      rw [hM_AB]
      calc (uA * (y * (B : ℤ)) + uB * (x * (A : ℤ))) *
              (rA * (y * (B : ℤ)) + rB * (x * (A : ℤ))) +
            (2 * x * y + yA * y ^ 2 * (B : ℤ) + yB * x ^ 2 * (A : ℤ) -
              (uA * rB + uB * rA) * x * y) * ((A : ℤ) * (B : ℤ))
          = (uA * rA) * (y * (B : ℤ)) ^ 2 + (uB * rB) * (x * (A : ℤ)) ^ 2 +
            (2 * x * y + yA * y ^ 2 * (B : ℤ) + yB * x ^ 2 * (A : ℤ)) *
              ((A : ℤ) * (B : ℤ)) := by ring
        _ = (x * (A : ℤ) + y * (B : ℤ)) ^ 2 := by rw [hpA, hpB]; ring
        _ = 1 := by rw [hbez]; ring
    exact ⟨R, U, _, hdvdM, hinvM⟩
  have hdistM : AllDistinctMod M (Square3x3Mod.ofInt M S) := by
    dsimp [S]
    rw [← lucasSquareMod_eq_ofInt]
    exact nodup_one_step_three_step M C₀ u₀ (fun t₁ t₂ a1 a2 b1 b2 h12 hdvdM => by
      have hAM : (A : ℤ) ∣ (M : ℤ) := ⟨B, hM_AB⟩
      have h128_prod : (128 : ℤ) ∣ ((t₁ - t₂) * u₀) :=
        dvd_trans h128A (dvd_trans hAM hdvdM)
      rcases hu₀_modA with ⟨q0, hq0⟩
      have h128_8 : (128 : ℤ) ∣ ((t₁ - t₂) * 8) := by
        have hd1 : (128 : ℤ) ∣ ((t₁ - t₂) * (u₀ - 8)) :=
          dvd_mul_of_dvd_right (dvd_trans h128A ⟨q0, hq0⟩) (t₁ - t₂)
        have hsub := dvd_sub h128_prod hd1
        rwa [show (t₁ - t₂) * u₀ - (t₁ - t₂) * (u₀ - 8) = (t₁ - t₂) * 8 by ring] at hsub
      rcases h128_8 with ⟨q, hq⟩; omega)
  have hall_t : ∀ z ∈ S.toList, ∃ t : ℤ, z = C₀ + t * u₀ := by
    intro z hz
    simp only [S, lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨-1, by ring⟩
    · exact ⟨4, by ring⟩
    · exact ⟨-3, by ring⟩
    · exact ⟨-2, by ring⟩
    · exact ⟨0, by ring⟩
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
    · exact ⟨-4, by ring⟩
    · exact ⟨1, by ring⟩
  have hunitMod : ∀ K : ℕ, (K : ℤ) ∣ (M : ℤ) → AllUnitSquaresMod K (Square3x3Mod.ofInt K S) := by
    intro K hKM w hw
    rw [Square3x3Mod.ofInt_toList, List.mem_map] at hw
    rcases hw with ⟨z, hz, rfl⟩
    rcases hall_t z hz with ⟨t, rfl⟩
    obtain ⟨r, u, y_inv, hdvdM, hinvM⟩ := hunit_entry t
    rcases hKM with ⟨qK, hqK⟩
    have h0 : (((C₀ + t * u₀) - r ^ 2 : ℤ) : ZMod K) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mpr (dvd_trans ⟨qK, hqK⟩ hdvdM)
    rw [Int.cast_sub, Int.cast_pow] at h0
    have hbezK : u * r + (y_inv * qK) * (K : ℤ) = 1 := by
      calc u * r + (y_inv * qK) * (K : ℤ) = u * r + y_inv * ((K : ℤ) * qK) := by ring
        _ = 1 := by rw [← hqK]; exact hinvM
    exact ⟨(r : ZMod K), isUnit_zmod_of_bezout hbezK, sub_eq_zero.mp h0⟩
  have hmagS : IsMagicSum S (3 * S.a11) := by
    simpa [S, lucasSquare] using lucasSquare_isMagicSum C₀ u₀ (3 * u₀)
  have hmagMod : ∀ K : ℕ, IsMagicSumMod K (Square3x3Mod.ofInt K S) (3 * (C₀ : ZMod K)) := by
    intro K
    dsimp [S]
    rw [← lucasSquareMod_eq_ofInt]
    exact lucasSquareMod_isMagicSumMod K C₀ u₀ ((3 * u₀ : ℤ) : ZMod K)
  exact ⟨hNM, S, hmagS,
    (distinct_lucas_iff C₀ u₀ (3 * u₀)).mpr (by omega),
    hpos,
    ⟨⟨_, hmagMod M⟩, hdistM, hunitMod M dvd_rfl⟩,
    ⟨_, hmagMod N⟩,
    hunitMod N (Int.natCast_dvd_natCast.mpr hNM)⟩

end MagicSquared.Modular.LocalSolvabilityAndHasse

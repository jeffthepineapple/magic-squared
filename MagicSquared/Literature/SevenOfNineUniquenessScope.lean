import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Literature.BremnerSevenSquares
import MagicSquared.Literature.LabrunieSevenOfNine
import MagicSquared.Literature.NearMissTaxonomicTable
import MagicSquared.Gaussian.Center325Impossibility
import MagicSquared.Modular.PrimeMod4
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scope-Separated `7`-of-`9` Theory, Non-Square-Center Obstructions, and Attribution Honesty

Every `7`-of-`9` magic square of distinct positive integers splits into two disjoint scopes:
1. **Square-Center Scope (`IsPosSquare S.a11`)**: Realized by Bremner's (1999) `D₄` orbit
   (`S.a11 = 425²`, `M = 541,875`), using `2` antipodal pairs + `2` singletons (`2+2+1+1+1 = 7`).
   Uniqueness of Bremner's orbit holds within `IsPosSquare S.a11` across verified computations
   (`c ≤ 50,000` all centers, `c = p²q ≤ 10⁸`, and Morgenstern 2007 / MagicNumbers searches).
2. **Non-Square-Center Scope (`¬ IsSquareInt S.a11`)**: Eliminates Bremner's `(2, 2, 1, 1)`
   mechanism and forces `≥ 7` of `8` perimeter squares (`3` two-square pairs `aᵢ² + bᵢ² = C`
   obeying a 4-branch linear syzygy). We prove `k²` entry-primitive descent, `C₀ ≡ 1 (mod 24)` /
   `24 ∣ u₀, v₀` and `1 (mod 4)` prime support, unconditional exclusions of all `m · pᵏ` and
   `m · p · q` centers, and `1105 ≤ S.a11` (`telemetry/nonsquare_center_nearmiss.json` verifies
   `0` non-square-center `≥ 7`-of-`9` grids up to `C ≤ 5 × 10⁹`).
-/

namespace MagicSquared.Literature.SevenOfNineUniquenessScope

open MagicSquared.Literature.BremnerSevenSquares MagicSquared.Literature.LabrunieSevenOfNine
open MagicSquared.Literature.NearMissTaxonomicTable MagicSquared.Gaussian.Center325Impossibility

/-! ## 1. Scope-Separated `7`-of-`9` Predicates and Exact Center Dichotomy -/

def AllEntriesPos (S : Square3x3) : Prop := ∀ x ∈ S.toList, 0 < x
def IsSevenOfNineMagic (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllEntriesPos S ∧ countSquareEntries S = 7
def IsGeSevenOfNineMagic (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllEntriesPos S ∧ 7 ≤ countSquareEntries S
def IsSquareCenterSevenOfNine (S : Square3x3) : Prop := IsSevenOfNineMagic S ∧ IsPosSquare S.a11
def IsNonSquareCenterSevenOfNine (S : Square3x3) : Prop := IsSevenOfNineMagic S ∧ ¬ IsSquareInt S.a11
def IsSquareCenterGeSevenOfNine (S : Square3x3) : Prop := IsGeSevenOfNineMagic S ∧ IsPosSquare S.a11
def IsNonSquareCenterGeSevenOfNine (S : Square3x3) : Prop :=
  IsGeSevenOfNineMagic S ∧ ¬ IsSquareInt S.a11

theorem isSevenOfNine_imp_geSeven {S : Square3x3} (h : IsSevenOfNineMagic S) :
    IsGeSevenOfNineMagic S := ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩

theorem isNonSquareCenterSeven_imp_geSeven {S : Square3x3} (h : IsNonSquareCenterSevenOfNine S) :
    IsNonSquareCenterGeSevenOfNine S := ⟨isSevenOfNine_imp_geSeven h.1, h.2⟩

theorem sevenOfNine_center_dichotomy (S : Square3x3) :
    IsSevenOfNineMagic S ↔ (IsSquareCenterSevenOfNine S ∨ IsNonSquareCenterSevenOfNine S) ∧
      ¬(IsSquareCenterSevenOfNine S ∧ IsNonSquareCenterSevenOfNine S) := by
  refine ⟨fun h => ⟨?_, fun ⟨hs, hns⟩ => hns.2 hs.2.2⟩, fun ⟨hor, _⟩ => hor.elim And.left And.left⟩
  have hpos : 0 < S.a11 := h.2.2.1 S.a11 (by simp [Square3x3.toList])
  exact (Classical.em (IsSquareInt S.a11)).elim
    (fun hs => Or.inl ⟨h, hpos, hs⟩) (fun hns => Or.inr ⟨h, hns⟩)

theorem geSevenOfNine_center_dichotomy (S : Square3x3) :
    IsGeSevenOfNineMagic S ↔ (IsSquareCenterGeSevenOfNine S ∨ IsNonSquareCenterGeSevenOfNine S) ∧
      ¬(IsSquareCenterGeSevenOfNine S ∧ IsNonSquareCenterGeSevenOfNine S) := by
  refine ⟨fun h => ⟨?_, fun ⟨hs, hns⟩ => hns.2 hs.2.2⟩, fun ⟨hor, _⟩ => hor.elim And.left And.left⟩
  have hpos : 0 < S.a11 := h.2.2.1 S.a11 (by simp [Square3x3.toList])
  exact (Classical.em (IsSquareInt S.a11)).elim
    (fun hs => Or.inl ⟨h, hpos, hs⟩) (fun hns => Or.inr ⟨h, hns⟩)

/-! ## 2. Universal Antipodal Bijection and `7`-of-`8` Perimeter Pigeonhole -/

theorem antipodal_pos_squares_iff_two_square_sum (C d : ℕ) (hd : 0 < d) :
    (IsPosSquare ((C : ℤ) - d) ∧ IsPosSquare ((C : ℤ) + d)) ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a ^ 2 + b ^ 2 = C ∧ d = 2 * a * b := by
  refine ⟨fun ⟨hm, hp⟩ => ?_, fun ⟨a, b, _, hab, hc, hd'⟩ => ?_⟩
  · obtain ⟨r, hr, hmr⟩ := (isPosSquare_iff_exists_pos_root _).mp hm
    obtain ⟨s, hs, hps⟩ := (isPosSquare_iff_exists_pos_root _).mp hp
    have hd_pos : (0 : ℤ) < d := by omega
    have hrs : r < s := by nlinarith
    obtain ⟨a, b, ha, hab, hC, hd'⟩ :=
      antipodal_squares_sum_two_squares hr hrs hmr.symm hps.symm
    exact ⟨a, b, ha, hab, Int.ofNat.inj (by push_cast; linarith),
      Int.ofNat.inj (by push_cast; linarith)⟩
  · subst hc hd'
    exact ⟨(isPosSquare_iff_exists_pos_root _).mpr ⟨(b : ℤ) - a, by omega, by push_cast; ring⟩,
      (isPosSquare_iff_exists_pos_root _).mpr ⟨(b : ℤ) + a, by omega, by push_cast; ring⟩⟩

private theorem perm_preserves_gcdEntries {S S' : Square3x3} (hp : S'.toList.Perm S.toList) :
    gcdEntries S' = gcdEntries S :=
  Nat.dvd_antisymm
    ((dvd_gcdEntries_iff _ _).mpr fun x hx => (dvd_gcdEntries_iff _ _).mp dvd_rfl x (hp.symm.subset hx))
    ((dvd_gcdEntries_iff _ _).mpr fun x hx => (dvd_gcdEntries_iff _ _).mp dvd_rfl x (hp.subset hx))

private theorem sym_nonSqGeSeven {S S' : Square3x3} (hp : S'.toList.Perm S.toList)
    (hm : ∀ M, IsMagicSum S M → IsMagicSum S' M) (ha : S'.a11 = S.a11)
    (h : IsNonSquareCenterGeSevenOfNine S) :
    gcdEntries S' = gcdEntries S ∧ IsNonSquareCenterGeSevenOfNine S' := by
  rcases h with ⟨⟨⟨M, hM⟩, hd, hpos, hc⟩, hns⟩
  exact ⟨perm_preserves_gcdEntries hp, ⟨⟨M, hm M hM⟩, hp.nodup_iff.mpr hd,
    fun x hx => hpos x (hp.subset hx), by unfold countSquareEntries; rw [hp.countP_eq]; exact hc⟩,
    ha ▸ hns⟩

private theorem nonSq_flip_u {C u v : ℤ} (h : IsNonSquareCenterGeSevenOfNine (lucasSquare C u v)) :
    gcdEntries (lucasSquare C (-u) v) = gcdEntries (lucasSquare C u v) ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C (-u) v) := by
  rw [← negate_u_lucasSquare]
  obtain ⟨g1, s1⟩ := sym_nonSqGeSeven (reflectH_toList_perm _) (reflectH_preserves_magicSum _) rfl h
  obtain ⟨g2, s2⟩ := sym_nonSqGeSeven (transpose_toList_perm _) (transpose_preserves_magicSum _) rfl s1
  obtain ⟨g3, s3⟩ := sym_nonSqGeSeven (reflectH_toList_perm _) (reflectH_preserves_magicSum _) rfl s2
  exact ⟨g3.trans (g2.trans g1), s3⟩

private theorem nonSq_flip_v {C u v : ℤ} (h : IsNonSquareCenterGeSevenOfNine (lucasSquare C u v)) :
    gcdEntries (lucasSquare C u (-v)) = gcdEntries (lucasSquare C u v) ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C u (-v)) := by
  rw [← transpose_lucasSquare]
  exact sym_nonSqGeSeven (transpose_toList_perm _) (transpose_preserves_magicSum _) rfl h

private theorem nonSq_swap_uv {C u v : ℤ} (h : IsNonSquareCenterGeSevenOfNine (lucasSquare C u v)) :
    gcdEntries (lucasSquare C v u) = gcdEntries (lucasSquare C u v) ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C v u) := by
  rw [← reflectH_lucasSquare]
  exact sym_nonSqGeSeven (reflectH_toList_perm _) (reflectH_preserves_magicSum _) rfl h

private theorem bool_ite_le_one (b : Bool) : (if b = true then 1 else 0) ≤ 1 := by
  cases b <;> simp

private theorem bool_eight_ge_seven (m1 p1 m2 p2 m3 p3 m4 p4 : Bool)
    (h : (if m1 = true then 1 else 0) + (if p1 = true then 1 else 0) +
         (if m2 = true then 1 else 0) + (if p2 = true then 1 else 0) +
         (if m3 = true then 1 else 0) + (if p3 = true then 1 else 0) +
         (if m4 = true then 1 else 0) + (if p4 = true then 1 else 0) ≥ 7) :
    ((m1 = true ∨ p1 = true) ∧ (m2 = true ∨ p2 = true) ∧
     (m3 = true ∨ p3 = true) ∧ (m4 = true ∨ p4 = true)) ∧
    ((m1 = true ∧ p1 = true ∧ m2 = true ∧ p2 = true ∧ m3 = true ∧ p3 = true) ∨
     (m1 = true ∧ p1 = true ∧ m2 = true ∧ p2 = true ∧ m4 = true ∧ p4 = true) ∨
     (m1 = true ∧ p1 = true ∧ m3 = true ∧ p3 = true ∧ m4 = true ∧ p4 = true) ∨
     (m2 = true ∧ p2 = true ∧ m3 = true ∧ p3 = true ∧ m4 = true ∧ p4 = true)) := by
  have b1 := bool_ite_le_one m1; have b2 := bool_ite_le_one p1
  have b3 := bool_ite_le_one m2; have b4 := bool_ite_le_one p2
  have b5 := bool_ite_le_one m3; have b6 := bool_ite_le_one p3
  have b7 := bool_ite_le_one m4; have b8 := bool_ite_le_one p4
  have pair_iff : ∀ a b : Bool,
      (a = true ∧ b = true) ↔ (if a = true then 1 else 0) + (if b = true then 1 else 0) = 2 := by
    intro a b; cases a <;> cases b <;> simp
  have or_iff : ∀ a b : Bool,
      (a = true ∨ b = true) ↔ 1 ≤ (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
    intro a b; cases a <;> cases b <;> simp
  simp only [or_iff, pair_iff]
  omega

/-- `7`-of-`8` perimeter pigeonhole reduction to `3` two-square sums satisfying a 4-branch syzygy. -/
theorem nonSquareCenter_geSeven_pigeonhole_reduction {S : Square3x3}
    (h : IsNonSquareCenterGeSevenOfNine S) :
    ∃ C u v : ℕ, 0 < v ∧ v < u ∧ u ≠ 2 * v ∧ u + v < C ∧ (C : ℤ) = S.a11 ∧
      gcdEntries (lucasSquare C u v) = gcdEntries S ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C u v) ∧
      (∀ d ∈ ([u, v, u + v, u - v] : List ℕ),
        IsPosSquare ((C : ℤ) - d) ∨ IsPosSquare ((C : ℤ) + d)) ∧
      ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
        0 < a₁ ∧ a₁ < b₁ ∧ a₁ ^ 2 + b₁ ^ 2 = C ∧ 0 < a₂ ∧ a₂ < b₂ ∧ a₂ ^ 2 + b₂ ^ 2 = C ∧
        0 < a₃ ∧ a₃ < b₃ ∧ a₃ ^ 2 + b₃ ^ 2 = C ∧ a₁ * b₁ < a₂ * b₂ ∧ a₂ * b₂ < a₃ * b₃ ∧
        (2 * a₁ * b₁ ∈ ([u, v, u + v, u - v] : List ℕ) ∧
         2 * a₂ * b₂ ∈ ([u, v, u + v, u - v] : List ℕ) ∧
         2 * a₃ * b₃ ∈ ([u, v, u + v, u - v] : List ℕ)) ∧
        (a₃ * b₃ = a₁ * b₁ + a₂ * b₂ ∨ a₁ * b₁ + a₃ * b₃ = 2 * (a₂ * b₂) ∨
         a₃ * b₃ = a₁ * b₁ + 2 * (a₂ * b₂) ∨ a₃ * b₃ = 2 * (a₁ * b₁) + a₂ * b₂) := by
  obtain ⟨M, hM⟩ := h.1.1
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have hCp : 0 < S.a11 := h.1.2.2.1 S.a11 (by simp [Square3x3.toList])
  set C : ℕ := S.a11.toNat; have hC : (C : ℤ) = S.a11 := Int.toNat_of_nonneg (by omega)
  have h0 : gcdEntries (lucasSquare C (S.a22 - S.a11) (S.a20 - S.a11)) = gcdEntries S ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C (S.a22 - S.a11) (S.a20 - S.a11)) := by
    rw [hC, ← hS]; exact ⟨rfl, h⟩
  obtain ⟨u1, hu1, hg1, h1s⟩ : ∃ u1 : ℤ, 0 < u1 ∧
      gcdEntries (lucasSquare C u1 (S.a20 - S.a11)) = gcdEntries S ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C u1 (S.a20 - S.a11)) := by
    have hne := ((distinct_lucas_iff C _ _).mp h0.2.1.2.1).1
    by_cases hp : 0 < S.a22 - S.a11
    · exact ⟨_, hp, h0⟩
    · obtain ⟨g', s'⟩ := nonSq_flip_u h0.2
      exact ⟨-(S.a22 - S.a11), by omega, g'.trans h0.1, s'⟩
  obtain ⟨v1, hv1, hg2, h2s⟩ : ∃ v1 : ℤ, 0 < v1 ∧ gcdEntries (lucasSquare C u1 v1) = gcdEntries S ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C u1 v1) := by
    have hne := ((distinct_lucas_iff C u1 _).mp h1s.1.2.1).2.1
    by_cases hp : 0 < S.a20 - S.a11
    · exact ⟨_, hp, hg1, h1s⟩
    · obtain ⟨g', s'⟩ := nonSq_flip_v h1s
      exact ⟨_, by omega, g'.trans hg1, s'⟩
  obtain ⟨u2, v2, hv2, hlt, hg3, h3s⟩ : ∃ u2 v2 : ℤ, 0 < v2 ∧ v2 < u2 ∧
      gcdEntries (lucasSquare C u2 v2) = gcdEntries S ∧
      IsNonSquareCenterGeSevenOfNine (lucasSquare C u2 v2) := by
    have huv := ((distinct_lucas_iff C u1 v1).mp h2s.1.2.1).2.2.1
    by_cases hl : v1 < u1
    · exact ⟨u1, v1, hv1, hl, hg2, h2s⟩
    · obtain ⟨g', s'⟩ := nonSq_swap_uv h2s
      exact ⟨v1, u1, hu1, by omega, g'.trans hg2, s'⟩
  set u := u2.toNat; set v := v2.toNat
  have huc : (u : ℤ) = u2 := Int.toNat_of_nonneg (by omega)
  have hvc : (v : ℤ) = v2 := Int.toNat_of_nonneg (by omega)
  rw [← huc, ← hvc] at hg3 h3s
  have hu2v : u ≠ 2 * v := by have := ((distinct_lucas_iff C u v).mp h3s.1.2.1).2.2.2.2.1; omega
  have ha21 : 0 < (lucasSquare (C : ℤ) u v).a21 := h3s.1.2.2.1 _ (by simp [Square3x3.toList])
  dsimp [lucasSquare] at ha21
  have hc0 : isPosSquareBool (C : ℤ) = false :=
    Bool.eq_false_iff.mpr fun ht => h3s.2 ((isPosSquareBool_eq_true_iff _).mp ht).2
  have h7 := h3s.1.2.2.2
  unfold countSquareEntries Square3x3.toList lucasSquare at h7
  simp only [List.countP_cons, List.countP_nil, hc0, Bool.false_eq_true, ↓reduceIte] at h7
  rw [show (C : ℤ) - u - v = C - (u + v : ℕ) by push_cast; ring,
      show (C : ℤ) + u + v = C + (u + v : ℕ) by push_cast; ring,
      show (C : ℤ) - u + v = C - (u - v : ℕ) by omega,
      show (C : ℤ) + u - v = C + (u - v : ℕ) by omega] at h7
  have hpig := bool_eight_ge_seven
    (isPosSquareBool ((C : ℤ) - u)) (isPosSquareBool ((C : ℤ) + u))
    (isPosSquareBool ((C : ℤ) - v)) (isPosSquareBool ((C : ℤ) + v))
    (isPosSquareBool ((C : ℤ) - (u + v : ℕ))) (isPosSquareBool ((C : ℤ) + (u + v : ℕ)))
    (isPosSquareBool ((C : ℤ) - (u - v : ℕ))) (isPosSquareBool ((C : ℤ) + (u - v : ℕ))) (by omega)
  simp only [isPosSquareBool_eq_true_iff] at hpig
  refine ⟨C, u, v, by omega, by omega, hu2v, by omega, hC, hg3, h3s, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl)
    exacts [hpig.1.1, hpig.1.2.1, hpig.1.2.2.1, hpig.1.2.2.2]
  · have mkT : ∀ d₁ d₂ d₃ : ℕ, 0 < d₁ → d₁ < d₂ → d₂ < d₃ →
        d₁ ∈ ([u, v, u + v, u - v] : List ℕ) → d₂ ∈ ([u, v, u + v, u - v] : List ℕ) →
        d₃ ∈ ([u, v, u + v, u - v] : List ℕ) →
        (IsPosSquare ((C : ℤ) - d₁) ∧ IsPosSquare ((C : ℤ) + d₁)) →
        (IsPosSquare ((C : ℤ) - d₂) ∧ IsPosSquare ((C : ℤ) + d₂)) →
        (IsPosSquare ((C : ℤ) - d₃) ∧ IsPosSquare ((C : ℤ) + d₃)) →
        (d₃ = d₁ + d₂ ∨ d₁ + d₃ = 2 * d₂ ∨ d₃ = d₁ + 2 * d₂ ∨ d₃ = 2 * d₁ + d₂) →
        ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
          0 < a₁ ∧ a₁ < b₁ ∧ a₁ ^ 2 + b₁ ^ 2 = C ∧ 0 < a₂ ∧ a₂ < b₂ ∧ a₂ ^ 2 + b₂ ^ 2 = C ∧
          0 < a₃ ∧ a₃ < b₃ ∧ a₃ ^ 2 + b₃ ^ 2 = C ∧ a₁ * b₁ < a₂ * b₂ ∧ a₂ * b₂ < a₃ * b₃ ∧
          (2 * a₁ * b₁ ∈ ([u, v, u + v, u - v] : List ℕ) ∧
           2 * a₂ * b₂ ∈ ([u, v, u + v, u - v] : List ℕ) ∧
           2 * a₃ * b₃ ∈ ([u, v, u + v, u - v] : List ℕ)) ∧
          (a₃ * b₃ = a₁ * b₁ + a₂ * b₂ ∨ a₁ * b₁ + a₃ * b₃ = 2 * (a₂ * b₂) ∨
           a₃ * b₃ = a₁ * b₁ + 2 * (a₂ * b₂) ∨ a₃ * b₃ = 2 * (a₁ * b₁) + a₂ * b₂) := by
      intro d₁ d₂ d₃ hd1 hd12 hd23 m1 m2 m3 p1 p2 p3 hsyz
      obtain ⟨a₁, b₁, ha1, hb1, c1, e1⟩ := (antipodal_pos_squares_iff_two_square_sum C d₁ hd1).mp p1
      obtain ⟨a₂, b₂, ha2, hb2, c2, e2⟩ :=
        (antipodal_pos_squares_iff_two_square_sum C d₂ (by omega)).mp p2
      obtain ⟨a₃, b₃, ha3, hb3, c3, e3⟩ :=
        (antipodal_pos_squares_iff_two_square_sum C d₃ (by omega)).mp p3
      exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha1, hb1, c1, ha2, hb2, c2, ha3, hb3, c3,
        by omega, by omega, ⟨e1 ▸ m1, e2 ▸ m2, e3 ▸ m3⟩, by omega⟩
    rcases hpig.2 with ⟨mu, pu, mv, pv, ms, ps⟩ | ⟨mu, pu, mv, pv, md, pd⟩ |
        ⟨mu, pu, ms, ps, md, pd⟩ | ⟨mv, pv, ms, ps, md, pd⟩
    · exact mkT v u (u + v) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
        ⟨mv, pv⟩ ⟨mu, pu⟩ ⟨ms, ps⟩ (Or.inl (by omega))
    · by_cases h2 : u < 2 * v
      · exact mkT (u - v) v u (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          ⟨md, pd⟩ ⟨mv, pv⟩ ⟨mu, pu⟩ (Or.inl (by omega))
      · exact mkT v (u - v) u (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          ⟨mv, pv⟩ ⟨md, pd⟩ ⟨mu, pu⟩ (Or.inl (by omega))
    · exact mkT (u - v) u (u + v) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
        ⟨md, pd⟩ ⟨mu, pu⟩ ⟨ms, ps⟩ (Or.inr (Or.inl (by omega)))
    · by_cases h2 : u < 2 * v
      · exact mkT (u - v) v (u + v) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          ⟨md, pd⟩ ⟨mv, pv⟩ ⟨ms, ps⟩ (Or.inr (Or.inr (Or.inl (by omega))))
      · exact mkT v (u - v) (u + v) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          ⟨mv, pv⟩ ⟨md, pd⟩ ⟨ms, ps⟩ (Or.inr (Or.inr (Or.inr (by omega))))

/-! ## 3. Mod-`24` Law, `k²` Entry-Primitive Descent, and `1 (mod 4)` Support -/

private def sqRes4 (r : ℕ) : Bool := r % 4 == 0 || r % 4 == 1
private def sqRes8 (r : ℕ) : Bool := r % 8 == 0 || r % 8 == 1 || r % 8 == 4
private def sqRes3 (r : ℕ) : Bool := r % 3 == 0 || r % 3 == 1

private def perimModCount (m : ℕ) (f : ℕ → Bool) (c u v : ℕ) : ℕ :=
  (if f ((c + m - u) % m) = true then 1 else 0) +
  (if f ((c + u + v) % m) = true then 1 else 0) +
  (if f ((c + m - v) % m) = true then 1 else 0) +
  (if f ((c + u + m - v) % m) = true then 1 else 0) +
  (if f ((c + m - u + v) % m) = true then 1 else 0) +
  (if f ((c + v) % m) = true then 1 else 0) +
  (if f ((c + 2 * m - u - v) % m) = true then 1 else 0) +
  (if f ((c + u) % m) = true then 1 else 0)

private def checkMod4 : Bool :=
  (List.range 4).all fun c => (List.range 4).all fun u => (List.range 4).all fun v =>
    !(decide (7 ≤ perimModCount 4 sqRes4 c u v)) || ((c == 0 || c == 1) && u == 0 && v == 0)

private def checkMod8 : Bool :=
  ([1, 3, 5, 7] : List ℕ).all fun c => (List.range 8).all fun u => (List.range 8).all fun v =>
    !(decide (7 ≤ perimModCount 8 sqRes8 c u v)) || (c == 1 && u == 0 && v == 0)

private def checkMod3 : Bool :=
  (List.range 3).all fun c => (List.range 3).all fun u => (List.range 3).all fun v =>
    (c == 0 && u == 0 && v == 0) || !(decide (7 ≤ perimModCount 3 sqRes3 c u v)) ||
      (c == 1 && u == 0 && v == 0)

private theorem checkMod4_true : checkMod4 = true := rfl
private theorem checkMod8_true : checkMod8 = true := rfl
private theorem checkMod3_true : checkMod3 = true := rfl

private theorem mod4_table {c u v : ℕ} (hc : c < 4) (hu : u < 4) (hv : v < 4)
    (h7 : 7 ≤ perimModCount 4 sqRes4 c u v) : (c = 0 ∨ c = 1) ∧ u = 0 ∧ v = 0 := by
  have h := checkMod4_true; unfold checkMod4 at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, beq_iff_eq] at h
  rcases h c hc u hu v hv with hnot | ⟨⟨hc01, rfl⟩, rfl⟩
  · exact absurd h7 hnot
  · exact ⟨hc01, rfl, rfl⟩

private theorem mod8_table {c u v : ℕ} (hc : c ∈ ([1, 3, 5, 7] : List ℕ)) (hu : u < 8) (hv : v < 8)
    (h7 : 7 ≤ perimModCount 8 sqRes8 c u v) : c = 1 ∧ u = 0 ∧ v = 0 := by
  have h := checkMod8_true; unfold checkMod8 at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, beq_iff_eq] at h
  rcases h c hc u hu v hv with hnot | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact absurd h7 hnot
  · exact ⟨rfl, rfl, rfl⟩

private theorem mod3_table {c u v : ℕ} (hc : c < 3) (hu : u < 3) (hv : v < 3)
    (hnz : ¬(c = 0 ∧ u = 0 ∧ v = 0)) (h7 : 7 ≤ perimModCount 3 sqRes3 c u v) :
    c = 1 ∧ u = 0 ∧ v = 0 := by
  have h := checkMod3_true; unfold checkMod3 at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, beq_iff_eq] at h
  rcases h c hc u hu v hv with (⟨⟨rfl, rfl⟩, rfl⟩ | hnot) | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ hnz
  · exact absurd h7 hnot
  · exact ⟨rfl, rfl, rfl⟩

private theorem sq_nat_res (k : ℕ) :
    sqRes4 (k ^ 2 % 4) = true ∧ sqRes8 (k ^ 2 % 8) = true ∧ sqRes3 (k ^ 2 % 3) = true := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sqRes4; simp only [Bool.or_eq_true, beq_iff_eq]
    have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> (rw [hk, h]; ring_nf; omega)
  · unfold sqRes8; simp only [Bool.or_eq_true, beq_iff_eq]
    have hk : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
    have hr : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;> (rw [hk, h]; ring_nf; omega)
  · unfold sqRes3; simp only [Bool.or_eq_true, beq_iff_eq]
    have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with h | h | h <;> (rw [hk, h]; ring_nf; omega)

private theorem perimModCount_ge_seven {C u v m : ℕ} {f : ℕ → Bool}
    (hm : 0 < m) (hvu : v < u) (huvC : u + v < C)
    (hf : ∀ k : ℕ, f (k ^ 2 % m) = true)
    (h : IsNonSquareCenterGeSevenOfNine (lucasSquare C u v)) :
    7 ≤ perimModCount m f (C % m) (u % m) (v % m) := by
  have hc0 : isPosSquareBool (C : ℤ) = false :=
    Bool.eq_false_iff.mpr fun ht => h.2 ((isPosSquareBool_eq_true_iff _).mp ht).2
  have h7 := h.1.2.2.2
  unfold countSquareEntries Square3x3.toList lucasSquare at h7
  simp only [List.countP_cons, List.countP_nil, hc0, Bool.false_eq_true, ↓reduceIte] at h7
  have leN : ∀ (z : ℤ) (n r : ℕ), z = (n : ℤ) → n % m = r →
      (if isPosSquareBool z = true then 1 else 0) ≤ (if f r = true then 1 else 0) := by
    intro z n r hzn hnr
    cases hb : isPosSquareBool z
    · simp
    · rcases (isPosSquareBool_eq_true_iff z).mp hb with ⟨_, s, hs⟩
      have hns : n = s.natAbs ^ 2 := Int.ofNat.inj (by push_cast; rw [Int.natAbs_sq, ← hs, hzn])
      rw [← hnr, hns, hf s.natAbs]; simp
  have l1 := leN ((C : ℤ) - u) (C - u) ((C % m + m - u % m) % m) (by omega) (by omega)
  have l2 := leN ((C : ℤ) + u + v) (C + u + v) ((C % m + u % m + v % m) % m) (by omega) (by omega)
  have l3 := leN ((C : ℤ) - v) (C - v) ((C % m + m - v % m) % m) (by omega) (by omega)
  have l4 := leN ((C : ℤ) + u - v) (C + u - v) ((C % m + u % m + m - v % m) % m) (by omega) (by omega)
  have l5 := leN ((C : ℤ) - u + v) (C - u + v) ((C % m + m - u % m + v % m) % m) (by omega) (by omega)
  have l6 := leN ((C : ℤ) + v) (C + v) ((C % m + v % m) % m) (by omega) (by omega)
  have l7 := leN ((C : ℤ) - u - v) (C - u - v) ((C % m + 2 * m - u % m - v % m) % m) (by omega) (by omega)
  have l8 := leN ((C : ℤ) + u) (C + u) ((C % m + u % m) % m) (by omega) (by omega)
  unfold perimModCount; omega

private theorem dvd_uv_of_three_steps {d u v x₁ x₂ x₃ : ℕ} (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hm1 : x₁ ∈ ([u, v, u + v, u - v] : List ℕ)) (hm2 : x₂ ∈ ([u, v, u + v, u - v] : List ℕ))
    (hm3 : x₃ ∈ ([u, v, u + v, u - v] : List ℕ))
    (hd1 : d ∣ x₁) (hd2 : d ∣ x₂) (hd3 : d ∣ x₃) : d ∣ u ∧ d ∣ v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hm3
  rcases hm1 with rfl | rfl | rfl | rfl <;> rcases hm2 with h2 | h2 | h2 | h2 <;>
    rcases hm3 with h3 | h3 | h3 | h3 <;> try omega
  all_goals
    first
    | exact ⟨hd1, h2 ▸ hd2⟩ | exact ⟨h2 ▸ hd2, hd1⟩ | exact ⟨hd1, h3 ▸ hd3⟩ | exact ⟨h3 ▸ hd3, hd1⟩
    | exact ⟨h2 ▸ hd2, h3 ▸ hd3⟩ | exact ⟨h3 ▸ hd3, h2 ▸ hd2⟩
    | (have hu : d ∣ u := h2 ▸ hd2
       exact ⟨hu, by rw [show v = x₃ - u by omega]; exact Nat.dvd_sub' hd3 hu⟩)
    | (have hv : d ∣ v := h2 ▸ hd2
       exact ⟨by rw [show u = x₃ - v by omega]; exact Nat.dvd_sub' hd3 hv, hv⟩)
    | exact ⟨by rw [show u = x₃ - x₁ by omega]; exact Nat.dvd_sub' hd3 hd1, hd1⟩

private theorem dvd_lucas_gcd {d C u v : ℕ} (hC : d ∣ C) (hu : d ∣ u) (hv : d ∣ v) :
    d ∣ gcdEntries (lucasSquare C u v) := by
  rw [dvd_gcdEntries_iff]; unfold Square3x3.toList lucasSquare
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have zC := Int.ofNat_dvd.mpr hC; have zu := Int.ofNat_dvd.mpr hu; have zv := Int.ofNat_dvd.mpr hv
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [dvd_sub zC zu, dvd_add (dvd_add zC zu) zv, dvd_sub zC zv, dvd_sub (dvd_add zC zu) zv, zC,
    dvd_add (dvd_sub zC zu) zv, dvd_add zC zv, dvd_sub (dvd_sub zC zu) zv, dvd_add zC zu]

private theorem even_center_forces_four_dvd_gcd {C u v : ℕ}
    (hvu : v < u) (huvC : u + v < C) (h2 : 2 ∣ C)
    (hT : IsNonSquareCenterGeSevenOfNine (lucasSquare C u v)) :
    4 ∣ gcdEntries (lucasSquare C u v) := by
  have htab := mod4_table (Nat.mod_lt C (by decide)) (Nat.mod_lt u (by decide))
    (Nat.mod_lt v (by decide))
    (perimModCount_ge_seven (by decide) hvu huvC (fun k => (sq_nat_res k).1) hT)
  exact dvd_lucas_gcd (by omega) (by omega) (by omega)

private theorem prime_sq_dvd_gcdEntries {S : Square3x3} {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ gcdEntries S) (h : IsNonSquareCenterGeSevenOfNine S) :
    p ^ 2 ∣ gcdEntries S := by
  obtain ⟨C, u, v, _, hvu, _, huvC, _, hgcd, hT, _, a₁, b₁, a₂, b₂, a₃, b₃,
    _, _, hc1, _, _, hc2, _, _, hc3, h12, h23, ⟨hm1, hm2, hm3⟩, _⟩ :=
    nonSquareCenter_geSeven_pigeonhole_reduction h
  rw [← hgcd] at hdvd ⊢
  have hall := (dvd_gcdEntries_iff (lucasSquare C u v) p).mp hdvd
  have hpC : p ∣ C := Int.ofNat_dvd.mp (hall _ (by simp [Square3x3.toList, lucasSquare]))
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact even_center_forces_four_dvd_gcd hvu huvC hpC hT
  · have hpu : p ∣ u := Int.ofNat_dvd.mp ((dvd_add_right (Int.ofNat_dvd.mpr hpC)).mp
      (hall _ (by simp [Square3x3.toList, lucasSquare] :
        (C : ℤ) + u ∈ (lucasSquare (C : ℤ) u v).toList)))
    have hpv : p ∣ v := Int.ofNat_dvd.mp ((dvd_add_right (Int.ofNat_dvd.mpr hpC)).mp
      (hall _ (by simp [Square3x3.toList, lucasSquare] :
        (C : ℤ) + v ∈ (lucasSquare (C : ℤ) u v).toList)))
    have hstep_p : ∀ x ∈ ([u, v, u + v, u - v] : List ℕ), p ∣ x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl)
      exacts [hpu, hpv, dvd_add hpu hpv, Nat.dvd_sub' hpu hpv]
    have hp2_ab : ∀ {a b : ℕ}, a ^ 2 + b ^ 2 = C → p ∣ 2 * a * b → p ^ 2 ∣ C ∧ p ^ 2 ∣ 2 * a * b := by
      intro a b hsc h2ab
      have hpab : p ∣ a * b := (hp.coprime_iff_not_dvd.mpr (by omega)).dvd_of_dvd_mul_left
        (by simpa [mul_assoc] using h2ab)
      have hpa_b : p ∣ a ∧ p ∣ b := by
        rcases hp.dvd_mul.mp hpab with ha | hb
        · exact ⟨ha, hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow ha (by decide))).mp (hsc ▸ hpC))⟩
        · exact ⟨hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hb (by decide))).mp (hsc ▸ hpC)), hb⟩
      rcases hpa_b with ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
      exact ⟨hsc ▸ ⟨ka ^ 2 + kb ^ 2, by ring⟩, ⟨2 * ka * kb, by ring⟩⟩
    obtain ⟨hp2C, hd1⟩ := hp2_ab hc1 (hstep_p _ hm1)
    obtain ⟨_, hd2⟩ := hp2_ab hc2 (hstep_p _ hm2)
    obtain ⟨_, hd3⟩ := hp2_ab hc3 (hstep_p _ hm3)
    obtain ⟨hu2, hv2⟩ := dvd_uv_of_three_steps (by omega) (by omega) hm1 hm2 hm3 hd1 hd2 hd3
    exact dvd_lucas_gcd hp2C hu2 hv2

private def divSq3x3 (d : ℤ) (S : Square3x3) : Square3x3 :=
  ⟨S.a00 / d, S.a01 / d, S.a02 / d, S.a10 / d, S.a11 / d, S.a12 / d, S.a20 / d, S.a21 / d, S.a22 / d⟩

/-- Every non-square-center `≥ 7`-of-`9` magic square scales by `k²` from an entry-primitive one. -/
theorem exists_entryPrimitive_scale_of_nonSquareCenter_geSeven {S : Square3x3}
    (h : IsNonSquareCenterGeSevenOfNine S) :
    ∃ S₀ : Square3x3, ∃ k : ℕ, 0 < k ∧ IsEntryPrimitive S₀ ∧
      IsNonSquareCenterGeSevenOfNine S₀ ∧ countSquareEntries S₀ = countSquareEntries S ∧
      S = S₀.scale ((k : ℤ) ^ 2) := by
  suffices key : ∀ n : ℕ, ∀ T : Square3x3, T.a11.toNat = n → IsNonSquareCenterGeSevenOfNine T →
      ∃ S₀ : Square3x3, ∃ k : ℕ, 0 < k ∧ IsEntryPrimitive S₀ ∧
        IsNonSquareCenterGeSevenOfNine S₀ ∧ countSquareEntries S₀ = countSquareEntries T ∧
        T = S₀.scale ((k : ℤ) ^ 2) from key S.a11.toNat S rfl h
  intro n
  refine Nat.strong_induction_on n fun n ih T hn hT => ?_
  by_cases hprim : gcdEntries T = 1
  · refine ⟨T, 1, by decide, hprim, hT, rfl, ?_⟩
    cases T; dsimp [Square3x3.scale]; congr 1 <;> ring
  · have hg0 : gcdEntries T ≠ 0 := fun h0 => by
      have : (0 : ℤ) ∣ T.a11 := (dvd_gcdEntries_iff T 0).mp (h0 ▸ dvd_rfl) _ (by simp [Square3x3.toList])
      have := hT.1.2.2.1 T.a11 (by simp [Square3x3.toList]); simp at this; omega
    set p := (gcdEntries T).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hprim
    have hp2 : p ^ 2 ∣ gcdEntries T := prime_sq_dvd_gcdEntries hp (Nat.minFac_dvd _) hT
    set T₁ := divSq3x3 ((p : ℤ) ^ 2) T
    have hsc : T₁.scale ((p : ℤ) ^ 2) = T := by
      have hd := (dvd_gcdEntries_iff T (p ^ 2)).mp hp2
      have hz : ∀ x ∈ T.toList, ((p : ℤ) ^ 2) ∣ x := fun x hx => by simpa using hd x hx
      dsimp [T₁, divSq3x3, Square3x3.scale]
      congr 1 <;> exact Int.mul_ediv_cancel' (hz _ (by simp [Square3x3.toList]))
    have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.two_le; nlinarith
    have hcnt : countSquareEntries T₁ = countSquareEntries T := by
      rw [← hsc]; unfold countSquareEntries; rw [Square3x3.scale_toList, List.countP_map]
      congr 1; funext x; simp only [Function.comp_apply, Bool.eq_iff_iff, isPosSquareBool_eq_true_iff]
      refine ⟨fun ⟨hxp, r, hr⟩ => ⟨by nlinarith, p * r, by rw [hr]; ring⟩, fun ⟨hpx, s, hs⟩ => ?_⟩
      have hxpos : 0 < x := by nlinarith
      have hps : (p : ℤ) ∣ s ^ 2 := ⟨p * x, by linarith [hs, show (p : ℤ) ^ 2 * x = p * (p * x) by ring]⟩
      obtain ⟨t, rfl⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hps
      exact ⟨hxpos, t, by nlinarith [hs, show ((p : ℤ) * t) ^ 2 = (p : ℤ) ^ 2 * t ^ 2 by ring]⟩
    have hT₁ : IsNonSquareCenterGeSevenOfNine T₁ := by
      obtain ⟨M, hM⟩ := hT.1.1
      refine ⟨⟨⟨3 * T₁.a11, Square3x3.isMagicSum_of_scale (by omega) T₁ M (hsc.symm ▸ hM)⟩,
        Square3x3.allDistinct_of_scale _ T₁ (hsc.symm ▸ hT.1.2.1), fun x hx => ?_,
        hcnt.symm ▸ hT.1.2.2.2⟩, fun ⟨r, hr⟩ => hT.2 ⟨p * r, ?_⟩⟩
      · have hmem : (p : ℤ) ^ 2 * x ∈ T.toList := by
          rw [← hsc, Square3x3.scale_toList]; exact List.mem_map_of_mem _ hx
        have := hT.1.2.2.1 _ hmem; nlinarith
      · have : T.a11 = (p : ℤ) ^ 2 * T₁.a11 := by rw [← hsc]; rfl
        rw [this, hr]; ring
    have ha11_pos : 0 < T₁.a11 := hT₁.1.2.2.1 _ (by simp [Square3x3.toList])
    have hlt : T₁.a11.toNat < n := by
      have ha : T.a11 = (p : ℤ) ^ 2 * T₁.a11 := by rw [← hsc]; rfl
      have h4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by have := hp.two_le; nlinarith
      subst hn; omega
    obtain ⟨S₀, k₁, hk₁, hpr₀, hS₀, hc₀, hsc₀⟩ := ih T₁.a11.toNat hlt T₁ rfl hT₁
    refine ⟨S₀, p * k₁, Nat.mul_pos hp.pos hk₁, hpr₀, hS₀, hc₀.trans hcnt, ?_⟩
    rw [← hsc, hsc₀]; dsimp [Square3x3.scale]; congr 1 <;> push_cast <;> ring

/-- **Mod-`24` and `1 (mod 4)` Prime-Support Theorem**: On any entry-primitive non-square-center
`≥ 7`-of-`9` magic square, `C₀ ≡ 1 (mod 24)`, `24 ∣ u₀, v₀`, and all prime divisors of `C₀` are
`≡ 1 (mod 4)`. -/
theorem entryPrimitive_nonSquareCenter_mod24_and_primes_one_mod_four {S : Square3x3}
    (hprim : IsEntryPrimitive S) (h : IsNonSquareCenterGeSevenOfNine S) :
    S.a11.toNat % 24 = 1 ∧ (∀ q : ℕ, Nat.Prime q → q ∣ S.a11.toNat → q % 4 = 1) ∧
      ∃ u v : ℕ, 0 < v ∧ v < u ∧ 24 ∣ u ∧ 24 ∣ v ∧
        IsNonSquareCenterGeSevenOfNine (lucasSquare S.a11.toNat u v) := by
  obtain ⟨C, u, v, hv, hvu, _, huvC, hC, hgcd, hT, _, a₁, b₁, a₂, b₂, a₃, b₃,
    _, _, hc1, _, _, hc2, _, _, hc3, h12, h23, ⟨hm1, hm2, hm3⟩, _⟩ :=
    nonSquareCenter_geSeven_pigeonhole_reduction h
  have hCe : C = S.a11.toNat := by rw [← hC, Int.toNat_natCast]
  subst hCe
  set C := S.a11.toNat
  have hg1 : gcdEntries (lucasSquare C u v) = 1 := hgcd.trans hprim
  have hnot2 : ¬ (2 ∣ C) := fun h2 =>
    absurd (hg1 ▸ even_center_forces_four_dvd_gcd hvu huvC h2 hT) (by decide)
  have hmod8 : C % 8 = 1 ∧ u % 8 = 0 ∧ v % 8 = 0 :=
    mod8_table (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (Nat.mod_lt u (by decide)) (Nat.mod_lt v (by decide))
      (perimModCount_ge_seven (by decide) hvu huvC (fun k => (sq_nat_res k).2.1) hT)
  have hmod3 : C % 3 = 1 ∧ u % 3 = 0 ∧ v % 3 = 0 := by
    have hnz : ¬(C % 3 = 0 ∧ u % 3 = 0 ∧ v % 3 = 0) := fun ⟨c0, u0, v0⟩ =>
      absurd (hg1 ▸ dvd_lucas_gcd (by omega) (by omega) (by omega)) (by decide)
    exact mod3_table (Nat.mod_lt C (by decide)) (Nat.mod_lt u (by decide))
      (Nat.mod_lt v (by decide)) hnz
      (perimModCount_ge_seven (by decide) hvu huvC (fun k => (sq_nat_res k).2.2) hT)
  refine ⟨by omega, fun q hq hqC => ?_, u, v, hv, hvu, by omega, by omega, hT⟩
  rcases hq.eq_two_or_odd with rfl | hqodd
  · exact absurd hqC hnot2
  · by_contra hne1
    have hq3 : q % 4 = 3 := by omega
    have hq_ab : ∀ {a b : ℕ}, a ^ 2 + b ^ 2 = C → q ∣ 2 * a * b := fun {a b} hsc => by
      obtain ⟨ha, _⟩ := sum_sq_eq_zero_mod_prime_three_mod_four hq hq3 a b
        (by exact_mod_cast hsc ▸ hqC)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd.mp ha) 2) b
    obtain ⟨hqu, hqv⟩ := dvd_uv_of_three_steps (by omega) (by omega) hm1 hm2 hm3
      (hq_ab hc1) (hq_ab hc2) (hq_ab hc3)
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hg1 ▸ dvd_lucas_gcd hqC hqu hqv))

/-! ## 4. Unconditional Prime-Power & Semiprime Exclusions and `1105 ≤ S.a11` Bound -/

/-- Coprime ordered two-square decomposition of an odd prime power `pⁿ` is unique. -/
theorem coprime_sum_sq_prime_pow_unique {p n a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hpodd : p ≠ 2)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hcop₁ : Nat.Coprime a₁ b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ n)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hcop₂ : Nat.Coprime a₂ b₂) (h₂ : a₂ ^ 2 + b₂ ^ 2 = p ^ n) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  set dm : ℤ := (a₁ : ℤ) * b₂ - (b₁ : ℤ) * a₂
  set dp : ℕ := a₁ * b₂ + b₁ * a₂
  have hdp_sq : (dp : ℤ) ^ 2 + ((b₁ : ℤ) * b₂ - (a₁ : ℤ) * a₂) ^ 2 = ((p ^ n : ℕ) : ℤ) ^ 2 := by
    calc (dp : ℤ) ^ 2 + ((b₁ : ℤ) * b₂ - (a₁ : ℤ) * a₂) ^ 2
        = ((a₁ ^ 2 + b₁ ^ 2 : ℕ) : ℤ) * ((a₂ ^ 2 + b₂ ^ 2 : ℕ) : ℤ) := by push_cast [dp]; ring
      _ = ((p ^ n : ℕ) : ℤ) ^ 2 := by rw [h₁, h₂]; ring
  have hlt_ab : (a₁ : ℤ) * a₂ < (b₁ : ℤ) * b₂ := by exact_mod_cast Nat.mul_lt_mul'' hab₁ hab₂
  have hdp_lt : dp < p ^ n := by
    have : (dp : ℤ) ^ 2 < ((p ^ n : ℕ) : ℤ) ^ 2 := by nlinarith
    have : (dp : ℤ) < (p ^ n : ℕ) := by nlinarith
    exact_mod_cast this
  have hprod_dvd : p ^ n ∣ dm.natAbs * dp := by
    have hz : ((p ^ n : ℕ) : ℤ) ∣ dm * (dp : ℤ) := by
      refine ⟨(b₂ : ℤ) ^ 2 - (b₁ : ℤ) ^ 2, ?_⟩
      calc dm * (dp : ℤ) = ((a₁ ^ 2 + b₁ ^ 2 : ℕ) : ℤ) * b₂ ^ 2 -
            b₁ ^ 2 * ((a₂ ^ 2 + b₂ ^ 2 : ℕ) : ℤ) := by push_cast [dm, dp]; ring
        _ = ((p ^ n : ℕ) : ℤ) * ((b₂ : ℤ) ^ 2 - (b₁ : ℤ) ^ 2) := by rw [h₁, h₂]; ring
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hz
  have hn0 : n ≠ 0 := by rintro rfl; nlinarith
  have hnot_both : ¬(p ∣ dm.natAbs ∧ p ∣ dp) := by
    rintro ⟨hdm, hdp⟩
    have hz : (p : ℤ) ∣ dm + (dp : ℤ) :=
      dvd_add (Int.ofNat_dvd_left.mpr hdm) (Int.ofNat_dvd.mpr hdp)
    have h2ab : p ∣ 2 * (a₁ * b₂) := Int.ofNat_dvd.mp (by
      simpa [dm, dp, show (a₁ : ℤ) * b₂ - b₁ * a₂ + (a₁ * b₂ + b₁ * a₂) =
        ((2 * (a₁ * b₂) : ℕ) : ℤ) by push_cast; ring] using hz)
    have hab : p ∣ a₁ * b₂ :=
      (hp.coprime_iff_not_dvd.mpr (by omega)).dvd_of_dvd_mul_left h2ab
    have hpn : p ∣ p ^ n := dvd_pow_self p hn0
    rcases hp.dvd_mul.mp hab with ha | hb
    · have hb : p ∣ b₁ := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow ha (by decide))).mp (h₁ ▸ hpn))
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop₁ ▸ Nat.dvd_gcd ha hb))
    · have ha : p ∣ a₂ := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hb (by decide))).mp (h₂ ▸ hpn))
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop₂ ▸ Nat.dvd_gcd ha hb))
  have hnot_p_dp : ¬(p ∣ dp) := fun hdp => by
    have hndm : ¬(p ∣ dm.natAbs) := fun hdm => hnot_both ⟨hdm, hdp⟩
    have hcop : Nat.Coprime (p ^ n) dm.natAbs := (hp.coprime_iff_not_dvd.mpr hndm).pow_left n
    exact Nat.not_dvd_of_pos_of_lt (by nlinarith) hdp_lt (hcop.dvd_of_dvd_mul_left hprod_dvd)
  have hpn_dm : p ^ n ∣ dm.natAbs :=
    ((hp.coprime_iff_not_dvd.mpr hnot_p_dp).pow_left n).dvd_of_dvd_mul_right hprod_dvd
  have hdm_lt : dm.natAbs < p ^ n := by
    have : -(dp : ℤ) < dm ∧ dm < dp := by dsimp [dm, dp]; constructor <;> nlinarith
    omega
  have hdm0 : dm = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hpn_dm hdm_lt)
  have heq : a₁ * b₂ = a₂ * b₁ := Int.ofNat.inj (by push_cast; dsimp [dm] at hdm0; linarith)
  have ha12 : a₁ = a₂ := Nat.dvd_antisymm
    (hcop₁.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₂))
    (hcop₂.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₁))
  exact ⟨ha12, Nat.mul_left_cancel ha₁ (by linarith)⟩

private theorem no_entryPrimitive_prime_pow {S : Square3x3} {p m : ℕ}
    (hprim : IsEntryPrimitive S) (h : IsNonSquareCenterGeSevenOfNine S)
    (hp : Nat.Prime p) (hpm : S.a11.toNat = p ^ m) : False := by
  obtain ⟨_, hq1, _⟩ := entryPrimitive_nonSquareCenter_mod24_and_primes_one_mod_four hprim h
  obtain ⟨C, _, _, _, _, _, _, hC, _, _, _, a₁, b₁, a₂, b₂, a₃, b₃,
    ha1, hb1, hc1, ha2, hb2, hc2, ha3, hb3, hc3, h12, h23, _, hsyz⟩ :=
    nonSquareCenter_geSeven_pigeonhole_reduction h
  have hCe : C = p ^ m := by rw [← hpm, ← hC, Int.toNat_natCast]
  rw [hCe] at hc1 hc2 hc3
  have hm0 : m ≠ 0 := by rintro rfl; nlinarith
  have hp4 : p % 4 = 1 := hq1 p hp (hpm ▸ dvd_pow_self p hm0)
  have hp2 : p ≠ 2 := by omega
  have decomp : ∀ {a b : ℕ}, 0 < a → a < b → a ^ 2 + b ^ 2 = p ^ m →
      ∃ e α β : ℕ, 2 * e < m ∧ 0 < α ∧ α < β ∧ Nat.Coprime α β ∧
        α ^ 2 + β ^ 2 = p ^ (m - 2 * e) ∧ a = p ^ e * α ∧ b = p ^ e * β ∧ ¬ p ∣ α * β := by
    intro a b ha hab hsc
    set g := Nat.gcd a b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
    set α := a / g; set β := b / g
    have hcop : Nat.Coprime α β := Nat.coprime_div_gcd_div_gcd hg
    have ha' : a = g * α := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have hb' : b = g * β := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have hg_sq : g ^ 2 * (α ^ 2 + β ^ 2) = p ^ m := by
      calc g ^ 2 * (α ^ 2 + β ^ 2) = (g * α) ^ 2 + (g * β) ^ 2 := by ring
        _ = p ^ m := by rw [← ha', ← hb', hsc]
    have hg_dvd : g ∣ p ^ m := ⟨g * (α ^ 2 + β ^ 2), by linarith [hg_sq,
      show g ^ 2 * (α ^ 2 + β ^ 2) = g * (g * (α ^ 2 + β ^ 2)) by ring]⟩
    obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    have hα0 : 0 < α := by nlinarith
    have hαβ : α < β := by nlinarith
    have h2e_eq : p ^ (2 * e) * (α ^ 2 + β ^ 2) = p ^ m := by
      calc p ^ (2 * e) * (α ^ 2 + β ^ 2) = (p ^ e) ^ 2 * (α ^ 2 + β ^ 2) := by rw [← pow_mul]; ring_nf
        _ = p ^ m := hg_sq
    have h2e : 2 * e < m := by
      by_contra hge
      have hle : p ^ m ≤ p ^ (2 * e) := Nat.pow_le_pow_right hp.pos (by omega)
      have h5 : 5 ≤ α ^ 2 + β ^ 2 := by nlinarith
      nlinarith [pow_pos hp.pos (2 * e)]
    have hsub : α ^ 2 + β ^ 2 = p ^ (m - 2 * e) := Nat.mul_left_cancel (pow_pos hp.pos (2 * e)) <| by
      rw [h2e_eq, ← pow_add, show 2 * e + (m - 2 * e) = m by omega]
    refine ⟨e, α, β, h2e, hα0, hαβ, hcop, hsub, ha', hb', fun hpab => ?_⟩
    have hpm' : p ∣ α ^ 2 + β ^ 2 := hsub ▸ dvd_pow_self p (by omega)
    rcases hp.dvd_mul.mp hpab with hα | hβ
    · exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hα
        (hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hα (by decide))).mp hpm'))))
    · exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd
        (hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hβ (by decide))).mp hpm')) hβ))
  obtain ⟨e₁, α₁, β₁, _, hα1, hβ1, c1, s1, ha1', hb1', hnd1⟩ := decomp ha1 hb1 hc1
  obtain ⟨e₂, α₂, β₂, _, hα2, hβ2, c2, s2, ha2', hb2', hnd2⟩ := decomp ha2 hb2 hc2
  obtain ⟨e₃, α₃, β₃, _, hα3, hβ3, c3, s3, ha3', hb3', hnd3⟩ := decomp ha3 hb3 hc3
  have hne12 : e₁ ≠ e₂ := fun he => by
    subst he
    obtain ⟨rfl, rfl⟩ := coprime_sum_sq_prime_pow_unique hp hp2 hα1 hβ1 c1 s1 hα2 hβ2 c2 s2
    rw [ha1', hb1', ha2', hb2'] at h12; exact lt_irrefl _ h12
  have hne13 : e₁ ≠ e₃ := fun he => by
    subst he
    obtain ⟨rfl, rfl⟩ := coprime_sum_sq_prime_pow_unique hp hp2 hα1 hβ1 c1 s1 hα3 hβ3 c3 s3
    rw [ha1', hb1', ha3', hb3'] at h12 h23; omega
  have hne23 : e₂ ≠ e₃ := fun he => by
    subst he
    obtain ⟨rfl, rfl⟩ := coprime_sum_sq_prime_pow_unique hp hp2 hα2 hβ2 c2 s2 hα3 hβ3 c3 s3
    rw [ha2', hb2', ha3', hb3'] at h23; exact lt_irrefl _ h23
  set e := min e₁ (min e₂ e₃)
  set Z₁ := p ^ (2 * (e₁ - e)) * (α₁ * β₁)
  set Z₂ := p ^ (2 * (e₂ - e)) * (α₂ * β₂)
  set Z₃ := p ^ (2 * (e₃ - e)) * (α₃ * β₃)
  have fac : ∀ {a b ei α β : ℕ}, e ≤ ei → a = p ^ ei * α → b = p ^ ei * β →
      a * b = p ^ (2 * e) * (p ^ (2 * (ei - e)) * (α * β)) := fun {a b ei α β} hle ha' hb' => by
    rw [ha', hb', ← mul_assoc, mul_right_comm (p ^ (2 * e)), ← pow_add,
      show 2 * e + 2 * (ei - e) = ei + ei by omega, pow_add]
    ring
  have f1 := fac (min_le_left _ _) ha1' hb1'
  have f2 := fac (le_trans (min_le_right _ _) (min_le_left _ _)) ha2' hb2'
  have f3 := fac (le_trans (min_le_right _ _) (min_le_right _ _)) ha3' hb3'
  have hp_pos : 0 < p ^ (2 * e) := pow_pos hp.pos _
  have hZ : (Z₃ : ℤ) = Z₁ + Z₂ ∨ (Z₁ : ℤ) + Z₃ = 2 * Z₂ ∨
      (Z₃ : ℤ) = Z₁ + 2 * Z₂ ∨ (Z₃ : ℤ) = 2 * Z₁ + Z₂ := by
    rcases hsyz with hs | hs | hs | hs
    · refine Or.inl (by exact_mod_cast Nat.mul_left_cancel hp_pos
        (by rw [mul_add, ← f1, ← f2, ← f3, hs]))
    · refine Or.inr (Or.inl (by exact_mod_cast Nat.mul_left_cancel hp_pos
        (by rw [mul_add, ← f1, ← f3, show p ^ (2 * e) * (2 * Z₂) = 2 * (p ^ (2 * e) * Z₂) by ring,
          ← f2, hs])))
    · refine Or.inr (Or.inr (Or.inl (by exact_mod_cast Nat.mul_left_cancel hp_pos
        (by rw [mul_add, ← f1, ← f3, show p ^ (2 * e) * (2 * Z₂) = 2 * (p ^ (2 * e) * Z₂) by ring,
          ← f2, hs]))))
    · refine Or.inr (Or.inr (Or.inr (by exact_mod_cast Nat.mul_left_cancel hp_pos
        (by rw [mul_add, ← f2, ← f3, show p ^ (2 * e) * (2 * Z₁) = 2 * (p ^ (2 * e) * Z₁) by ring,
          ← f1, hs]))))
  have pdvd : ∀ {ei α β : ℕ}, e < ei → (p : ℤ) ∣ ((p ^ (2 * (ei - e)) * (α * β) : ℕ) : ℤ) :=
    fun hlt => Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
  have kill2 : ∀ {z : ℕ}, (p : ℤ) ∣ 2 * (z : ℤ) → p ∣ z := fun hz =>
    (hp.coprime_iff_not_dvd.mpr (by omega)).dvd_of_dvd_mul_left (Int.ofNat_dvd.mp (by simpa using hz))
  have hord : (e₁ < e₂ ∧ e₁ < e₃) ∨ (e₂ < e₁ ∧ e₂ < e₃) ∨ (e₃ < e₁ ∧ e₃ < e₂) := by omega
  rcases hord with ⟨l12, l13⟩ | ⟨l21, l23⟩ | ⟨l31, l32⟩
  · have he : e = e₁ := by omega
    have d2 : (p : ℤ) ∣ Z₂ := pdvd (by omega); have d3 : (p : ℤ) ∣ Z₃ := pdvd (by omega)
    have d1 : (p : ℤ) ∣ 2 * (Z₁ : ℤ) := by
      rcases hZ with h' | h' | h' | h'
      · rw [show 2 * (Z₁ : ℤ) = 2 * (Z₃ - Z₂) by linarith]; exact dvd_mul_of_dvd_right (dvd_sub d3 d2) 2
      · rw [show 2 * (Z₁ : ℤ) = 2 * (2 * Z₂ - Z₃) by linarith]
        exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right d2 2) d3) 2
      · rw [show 2 * (Z₁ : ℤ) = 2 * (Z₃ - 2 * Z₂) by linarith]
        exact dvd_mul_of_dvd_right (dvd_sub d3 (dvd_mul_of_dvd_right d2 2)) 2
      · rw [show 2 * (Z₁ : ℤ) = Z₃ - Z₂ by linarith]; exact dvd_sub d3 d2
    have : Z₁ = α₁ * β₁ := by simp [Z₁, he]
    exact hnd1 (this ▸ kill2 d1)
  · have he : e = e₂ := by omega
    have d1 : (p : ℤ) ∣ Z₁ := pdvd (by omega); have d3 : (p : ℤ) ∣ Z₃ := pdvd (by omega)
    have d2 : (p : ℤ) ∣ 2 * (Z₂ : ℤ) := by
      rcases hZ with h' | h' | h' | h'
      · rw [show 2 * (Z₂ : ℤ) = 2 * (Z₃ - Z₁) by linarith]; exact dvd_mul_of_dvd_right (dvd_sub d3 d1) 2
      · rw [show 2 * (Z₂ : ℤ) = Z₁ + Z₃ by linarith]; exact dvd_add d1 d3
      · rw [show 2 * (Z₂ : ℤ) = Z₃ - Z₁ by linarith]; exact dvd_sub d3 d1
      · rw [show 2 * (Z₂ : ℤ) = 2 * (Z₃ - 2 * Z₁) by linarith]
        exact dvd_mul_of_dvd_right (dvd_sub d3 (dvd_mul_of_dvd_right d1 2)) 2
    have : Z₂ = α₂ * β₂ := by simp [Z₂, he]
    exact hnd2 (this ▸ kill2 d2)
  · have he : e = e₃ := by omega
    have d1 : (p : ℤ) ∣ Z₁ := pdvd (by omega); have d2 : (p : ℤ) ∣ Z₂ := pdvd (by omega)
    have d3 : (p : ℤ) ∣ (Z₃ : ℤ) := by
      rcases hZ with h' | h' | h' | h'
      · rw [h']; exact dvd_add d1 d2
      · rw [show (Z₃ : ℤ) = 2 * Z₂ - Z₁ by linarith]; exact dvd_sub (dvd_mul_of_dvd_right d2 2) d1
      · rw [h']; exact dvd_add d1 (dvd_mul_of_dvd_right d2 2)
      · rw [h']; exact dvd_add (dvd_mul_of_dvd_right d1 2) d2
    have : Z₃ = α₃ * β₃ := by simp [Z₃, he]
    exact hnd3 (this ▸ Int.ofNat_dvd.mp d3)

/-- Predicate that every prime divisor of `m` is `2` or `≡ 3 (mod 4)` (`1 (mod 4)`-free cofactor). -/
def IsInertOrTwoCofactor (m : ℕ) : Prop :=
  ∀ r : ℕ, Nat.Prime r → r ∣ m → r = 2 ∨ r % 4 = 3

private theorem coprime_of_inertCofactor {C₀ m : ℕ}
    (hC : ∀ q : ℕ, Nat.Prime q → q ∣ C₀ → q % 4 = 1) (hm : IsInertOrTwoCofactor m) :
    Nat.Coprime C₀ m := by
  by_contra hnc
  set r := (Nat.gcd C₀ m).minFac
  have hr : Nat.Prime r := Nat.minFac_prime hnc
  have h1 := hC r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left C₀ m))
  have h2 := hm r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right C₀ m))
  omega

/-- **Unconditional Inert-Multiplied Prime-Power Exclusion**: No non-square-center `≥ 7`-of-`9`
magic square has center `m · pᵏ` for any prime `p`, exponent `k`, and `1 (mod 4)`-free `m`. -/
theorem no_nonSquareCenter_geSeven_inert_mul_prime_pow {S : Square3x3} {m p k : ℕ}
    (hm : IsInertOrTwoCofactor m) (hp : Nat.Prime p)
    (h : IsNonSquareCenterGeSevenOfNine S) : S.a11 ≠ ((m * p ^ k : ℕ) : ℤ) := by
  intro ha11
  obtain ⟨S₀, g, _, hpr₀, hS₀, _, hsc⟩ := exists_entryPrimitive_scale_of_nonSquareCenter_geSeven h
  obtain ⟨_, hq1, _⟩ := entryPrimitive_nonSquareCenter_mod24_and_primes_one_mod_four hpr₀ hS₀
  have hpos₀ : 0 < S₀.a11 := hS₀.1.2.2.1 _ (by simp [Square3x3.toList])
  have hdvd : S₀.a11.toNat ∣ m * p ^ k := by
    refine ⟨g ^ 2, Int.ofNat.inj ?_⟩
    have : S.a11 = (g : ℤ) ^ 2 * S₀.a11 := by rw [hsc]; rfl
    push_cast; rw [Int.toNat_of_nonneg (by omega), ← ha11, this]; ring
  have hdvd_pk : S₀.a11.toNat ∣ p ^ k :=
    (coprime_of_inertCofactor hq1 hm).dvd_of_dvd_mul_left hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pk
  exact no_entryPrimitive_prime_pow hpr₀ hS₀ hp hj

theorem no_nonSquareCenter_geSeven_prime_pow {S : Square3x3} {p k : ℕ}
    (hp : Nat.Prime p) (h : IsNonSquareCenterGeSevenOfNine S) : S.a11 ≠ ((p ^ k : ℕ) : ℤ) := by
  simpa using no_nonSquareCenter_geSeven_inert_mul_prime_pow (m := 1)
    (fun r hr hd => absurd (Nat.eq_one_of_dvd_one hd) hr.ne_one) hp h

theorem no_nonSquareCenter_geSeven_prime {S : Square3x3} {p : ℕ}
    (hp : Nat.Prime p) (h : IsNonSquareCenterGeSevenOfNine S) : S.a11 ≠ (p : ℤ) := by
  simpa using no_nonSquareCenter_geSeven_prime_pow (k := 1) hp h

/-- At most `2` ordered positive two-square decompositions exist for any odd squarefree `p · q`. -/
theorem semiprime_no_three_two_square_reps {p q a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (ha1 : 0 < a₁) (hb1 : a₁ < b₁) (hc1 : a₁ ^ 2 + b₁ ^ 2 = p * q)
    (ha2 : 0 < a₂) (hb2 : a₂ < b₂) (hc2 : a₂ ^ 2 + b₂ ^ 2 = p * q)
    (ha3 : 0 < a₃) (hb3 : a₃ < b₃) (hc3 : a₃ ^ 2 + b₃ ^ 2 = p * q)
    (h12 : (a₁, b₁) ≠ (a₂, b₂)) (h13 : (a₁, b₁) ≠ (a₃, b₃)) (h23 : (a₂, b₂) ≠ (a₃, b₃)) :
    False := by
  have cop_ab : ∀ {a b : ℕ}, 0 < a → a ^ 2 + b ^ 2 = p * q →
      Nat.Coprime a b ∧ ¬ p ∣ b ∧ ¬ q ∣ b := by
    intro a b ha hsc
    have hc : Nat.Coprime a b := by
      by_contra hnc
      set r := (Nat.gcd a b).minFac
      have hr : Nat.Prime r := Nat.minFac_prime hnc
      obtain ⟨ka, rfl⟩ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a b)
      obtain ⟨kb, rfl⟩ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a b)
      have hr2 : r * r ∣ p * q := ⟨ka ^ 2 + kb ^ 2, by linarith [hsc,
        show (r * ka) ^ 2 + (r * kb) ^ 2 = r * r * (ka ^ 2 + kb ^ 2) by ring]⟩
      rcases hr.dvd_mul.mp (dvd_trans (dvd_mul_left r r) hr2) with hrp | hrq
      · have rfl_p : r = p := (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
        subst rfl_p
        have hpq' : p ∣ q := (hp.coprime_iff_not_dvd.mpr fun hqp =>
          hpq ((hq.eq_one_or_self_of_dvd p hqp).resolve_left hp.ne_one)).dvd_of_dvd_mul_left
          (Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [mul_assoc] using hr2))
        exact hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one)
      · have rfl_q : r = q := (hq.eq_one_or_self_of_dvd r hrq).resolve_left hr.ne_one
        subst rfl_q
        have hqp' : q ∣ p := (hq.coprime_iff_not_dvd.mpr fun hpq' =>
          hpq.symm ((hp.eq_one_or_self_of_dvd q hpq').resolve_left hq.ne_one)).dvd_of_dvd_mul_right
          (Nat.dvd_of_mul_dvd_mul_left hq.pos (by simpa [mul_comm, mul_assoc] using hr2))
        exact hpq.symm ((hp.eq_one_or_self_of_dvd q hqp').resolve_left hq.ne_one)
    refine ⟨hc, fun hpb => ?_, fun hqb => ?_⟩
    · have hpa : p ∣ a := hp.dvd_of_dvd_pow
        ((Nat.dvd_add_left (dvd_pow hpb (by decide))).mp (hsc.symm ▸ dvd_mul_right p q))
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hpa hpb))
    · have hqa : q ∣ a := hq.dvd_of_dvd_pow
        ((Nat.dvd_add_left (dvd_pow hqb (by decide))).mp (hsc.symm ▸ dvd_mul_left q p))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hqa hqb))
  obtain ⟨_, hnpb1, hnqb1⟩ := cop_ab ha1 hc1
  have split : ∀ {x₁ y₁ x₂ y₂ : ℕ}, 0 < x₁ → x₁ < y₁ → x₁ ^ 2 + y₁ ^ 2 = p * q →
      0 < x₂ → x₂ < y₂ → x₂ ^ 2 + y₂ ^ 2 = p * q → (x₁, y₁) ≠ (x₂, y₂) →
      let dm : ℤ := (x₁ : ℤ) * y₂ - (y₁ : ℤ) * x₂
      let dp : ℤ := (x₁ : ℤ) * y₂ + (y₁ : ℤ) * x₂
      ¬((p : ℤ) ∣ dm ∧ (q : ℤ) ∣ dm) ∧ ¬((p : ℤ) ∣ dp ∧ (q : ℤ) ∣ dp) ∧
        (((p : ℤ) ∣ dm ∧ (q : ℤ) ∣ dp) ∨ ((p : ℤ) ∣ dp ∧ (q : ℤ) ∣ dm)) := by
    intro x₁ y₁ x₂ y₂ hx1 hy1 hs1 hx2 hy2 hs2 hne dm dp
    obtain ⟨cx1, _, _⟩ := cop_ab hx1 hs1
    obtain ⟨cx2, _, _⟩ := cop_ab hx2 hs2
    have hdp_sq : dp ^ 2 + ((y₁ : ℤ) * y₂ - (x₁ : ℤ) * x₂) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2 := by
      calc dp ^ 2 + ((y₁ : ℤ) * y₂ - (x₁ : ℤ) * x₂) ^ 2
          = ((x₁ ^ 2 + y₁ ^ 2 : ℕ) : ℤ) * ((x₂ ^ 2 + y₂ ^ 2 : ℕ) : ℤ) := by dsimp [dp]; push_cast; ring
        _ = ((p * q : ℕ) : ℤ) ^ 2 := by rw [hs1, hs2]; ring
    have hxy : (x₁ : ℤ) * x₂ < (y₁ : ℤ) * y₂ := by exact_mod_cast Nat.mul_lt_mul'' hy1 hy2
    have hdp_pos : 0 < dp := by
      dsimp [dp]
      have : (0 : ℤ) < x₁ := by omega
      have : (0 : ℤ) < y₂ := by omega
      have : (0 : ℤ) < y₁ := by omega
      have : (0 : ℤ) < x₂ := by omega
      nlinarith
    have hdp_lt : dp < (p * q : ℕ) := by
      have : dp ^ 2 < ((p * q : ℕ) : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hdm_ne : dm ≠ 0 := fun h0 => hne <| by
      have heq : x₁ * y₂ = x₂ * y₁ := Int.ofNat.inj (by push_cast; dsimp [dm] at h0; linarith)
      have hx : x₁ = x₂ := Nat.dvd_antisymm
        (cx1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x₁ y₂))
        (cx2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right x₂ y₁))
      exact Prod.ext hx (Nat.mul_left_cancel hx1 (by linarith))
    have hdm_abs : 0 < dm.natAbs ∧ dm.natAbs < p * q := by
      have : -dp < dm ∧ dm < dp := by dsimp [dm, dp]; constructor <;> nlinarith
      exact ⟨Int.natAbs_pos.mpr hdm_ne, by omega⟩
    have hcop_pq : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hqp =>
      hpq ((hq.eq_one_or_self_of_dvd p hqp).resolve_left hp.ne_one)
    have no_both : ∀ {w : ℤ}, 0 < w.natAbs → w.natAbs < p * q → ¬((p : ℤ) ∣ w ∧ (q : ℤ) ∣ w) :=
      fun {w} hw0 hwlt ⟨hpw, hqw⟩ => Nat.not_dvd_of_pos_of_lt hw0 hwlt
        (hcop_pq.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp hpw) (Int.ofNat_dvd_left.mp hqw))
    have hnb_dm := no_both hdm_abs.1 hdm_abs.2
    have hnb_dp := no_both (by omega) (by omega : dp.natAbs < p * q)
    have hprod : ((p * q : ℕ) : ℤ) ∣ dm * dp := ⟨(y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2, by
      calc dm * dp = ((x₁ ^ 2 + y₁ ^ 2 : ℕ) : ℤ) * y₂ ^ 2 -
            y₁ ^ 2 * ((x₂ ^ 2 + y₂ ^ 2 : ℕ) : ℤ) := by dsimp [dm, dp]; push_cast; ring
        _ = ((p * q : ℕ) : ℤ) * ((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2) := by rw [hs1, hs2]; ring⟩
    have hp_or := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
      (dvd_trans ⟨q, by push_cast; ring⟩ hprod)
    have hq_or := (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd
      (dvd_trans ⟨p, by push_cast; ring⟩ hprod)
    refine ⟨hnb_dm, hnb_dp, ?_⟩
    tauto
  obtain ⟨_, _, s21⟩ := split ha2 hb2 hc2 ha1 hb1 hc1 h12.symm
  obtain ⟨_, _, s31⟩ := split ha3 hb3 hc3 ha1 hb1 hc1 h13.symm
  obtain ⟨nb_dm23, nb_dp23, _⟩ := split ha2 hb2 hc2 ha3 hb3 hc3 h23
  have cancel_b1 : ∀ {r : ℕ} {w : ℤ}, Nat.Prime r → ¬ r ∣ b₁ → (r : ℤ) ∣ (b₁ : ℤ) * w → (r : ℤ) ∣ w :=
    fun hr hnd hd => ((Nat.prime_iff_prime_int.mp hr).dvd_or_dvd hd).resolve_left
      (fun hrb => hnd (Int.ofNat_dvd.mp hrb))
  set dm23 : ℤ := (a₂ : ℤ) * b₃ - (b₂ : ℤ) * a₃
  set dp23 : ℤ := (a₂ : ℤ) * b₃ + (b₂ : ℤ) * a₃
  have id_mm : (b₁ : ℤ) * dm23 = ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * b₃ -
      b₂ * ((a₃ : ℤ) * b₁ - (b₃ : ℤ) * a₁) := by dsimp [dm23]; ring
  have id_pp : (b₁ : ℤ) * dm23 = ((a₂ : ℤ) * b₁ + (b₂ : ℤ) * a₁) * b₃ -
      b₂ * ((a₃ : ℤ) * b₁ + (b₃ : ℤ) * a₁) := by dsimp [dm23]; ring
  have id_mp : (b₁ : ℤ) * dp23 = ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * b₃ +
      b₂ * ((a₃ : ℤ) * b₁ + (b₃ : ℤ) * a₁) := by dsimp [dp23]; ring
  have id_pm : (b₁ : ℤ) * dp23 = ((a₂ : ℤ) * b₁ + (b₂ : ℤ) * a₁) * b₃ +
      b₂ * ((a₃ : ℤ) * b₁ - (b₃ : ℤ) * a₁) := by dsimp [dp23]; ring
  rcases s21 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;> rcases s31 with ⟨p3, q3⟩ | ⟨p3, q3⟩
  · exact nb_dm23 ⟨cancel_b1 hp hnpb1 (id_mm ▸ dvd_sub (dvd_mul_of_dvd_left p2 _) (dvd_mul_of_dvd_right p3 _)),
      cancel_b1 hq hnqb1 (id_pp ▸ dvd_sub (dvd_mul_of_dvd_left q2 _) (dvd_mul_of_dvd_right q3 _))⟩
  · exact nb_dp23 ⟨cancel_b1 hp hnpb1 (id_mp ▸ dvd_add (dvd_mul_of_dvd_left p2 _) (dvd_mul_of_dvd_right p3 _)),
      cancel_b1 hq hnqb1 (id_pm ▸ dvd_add (dvd_mul_of_dvd_left q2 _) (dvd_mul_of_dvd_right q3 _))⟩
  · exact nb_dp23 ⟨cancel_b1 hp hnpb1 (id_pm ▸ dvd_add (dvd_mul_of_dvd_left p2 _) (dvd_mul_of_dvd_right p3 _)),
      cancel_b1 hq hnqb1 (id_mp ▸ dvd_add (dvd_mul_of_dvd_left q2 _) (dvd_mul_of_dvd_right q3 _))⟩
  · exact nb_dm23 ⟨cancel_b1 hp hnpb1 (id_pp ▸ dvd_sub (dvd_mul_of_dvd_left p2 _) (dvd_mul_of_dvd_right p3 _)),
      cancel_b1 hq hnqb1 (id_mm ▸ dvd_sub (dvd_mul_of_dvd_left q2 _) (dvd_mul_of_dvd_right q3 _))⟩

/-- **Unconditional Inert-Multiplied Semiprime Exclusion**: No non-square-center `≥ 7`-of-`9`
magic square has center `m · p · q` for any primes `p, q` and `1 (mod 4)`-free `m`. -/
theorem no_nonSquareCenter_geSeven_inert_mul_semiprime {S : Square3x3} {m p q : ℕ}
    (hm : IsInertOrTwoCofactor m) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : IsNonSquareCenterGeSevenOfNine S) : S.a11 ≠ ((m * p * q : ℕ) : ℤ) := by
  by_cases hpq : p = q
  · subst hpq
    simpa [sq, mul_assoc] using no_nonSquareCenter_geSeven_inert_mul_prime_pow (k := 2) hm hp h
  · intro ha11
    obtain ⟨S₀, g, _, hpr₀, hS₀, _, hsc⟩ := exists_entryPrimitive_scale_of_nonSquareCenter_geSeven h
    obtain ⟨_, hq1, _⟩ := entryPrimitive_nonSquareCenter_mod24_and_primes_one_mod_four hpr₀ hS₀
    have hpos₀ : 0 < S₀.a11 := hS₀.1.2.2.1 _ (by simp [Square3x3.toList])
    have hdvd : S₀.a11.toNat ∣ m * (p * q) := by
      refine ⟨g ^ 2, Int.ofNat.inj ?_⟩
      have : S.a11 = (g : ℤ) ^ 2 * S₀.a11 := by rw [hsc]; rfl
      push_cast; rw [Int.toNat_of_nonneg (by omega), ← mul_assoc, ← ha11, this]; ring
    have hdvd_pq : S₀.a11.toNat ∣ p * q :=
      (coprime_of_inertCofactor hq1 hm).dvd_of_dvd_mul_left hdvd
    by_cases hdp : p ∣ S₀.a11.toNat
    · obtain ⟨t, ht⟩ := hdp
      have htq : t ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos (ht ▸ hdvd_pq)
      rcases hq.eq_one_or_self_of_dvd t htq with rfl | rfl
      · exact no_entryPrimitive_prime_pow hpr₀ hS₀ hp (by simpa using ht)
      · obtain ⟨C, _, _, _, _, _, _, hC, _, _, _, a₁, b₁, a₂, b₂, a₃, b₃,
          ha1, hb1, hc1, ha2, hb2, hc2, ha3, hb3, hc3, h12, h23, _, _⟩ :=
          nonSquareCenter_geSeven_pigeonhole_reduction hS₀
        have hCe : C = p * q := by rw [← ht, ← hC, Int.toNat_natCast]
        rw [hCe] at hc1 hc2 hc3
        exact semiprime_no_three_two_square_reps hp hq hpq ha1 hb1 hc1 ha2 hb2 hc2 ha3 hb3 hc3
          (fun he => by cases he; exact lt_irrefl _ h12)
          (fun he => by cases he; omega)
          (fun he => by cases he; exact lt_irrefl _ h23)
    · have hdvd_q : S₀.a11.toNat ∣ q :=
        (hp.coprime_iff_not_dvd.mpr hdp).symm.dvd_of_dvd_mul_left hdvd_pq
      rcases hq.eq_one_or_self_of_dvd _ hdvd_q with h1 | hq'
      · exact hS₀.2 ⟨1, by rw [← Int.toNat_of_nonneg (by omega : 0 ≤ S₀.a11), h1]; norm_num⟩
      · exact no_entryPrimitive_prime_pow hpr₀ hS₀ hq (by simpa using hq')

theorem no_nonSquareCenter_geSeven_semiprime {S : Square3x3} {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h : IsNonSquareCenterGeSevenOfNine S) :
    S.a11 ≠ ((p * q : ℕ) : ℤ) := by
  simpa using no_nonSquareCenter_geSeven_inert_mul_semiprime (m := 1)
    (fun r hr hd => absurd (Nat.eq_one_of_dvd_one hd) hr.ne_one) hp hq h

/-- **Zero-Search Pure-Algebraic Lower Bound `1105 ≤ S.a11` (`3315 ≤ M`)**:
Every non-square-center `≥ 7`-of-`9` magic square has center `≥ 1105 = 5 · 13 · 17`. -/
theorem nonSquareCenter_geSeven_center_ge_1105 {S : Square3x3}
    (h : IsNonSquareCenterGeSevenOfNine S) :
    1105 ≤ S.a11 ∧ ∀ M : ℤ, IsMagicSum S M → 3315 ≤ M := by
  obtain ⟨S₀, g, hg, hpr₀, hS₀, _, hsc⟩ := exists_entryPrimitive_scale_of_nonSquareCenter_geSeven h
  obtain ⟨h24, hq1, _⟩ := entryPrimitive_nonSquareCenter_mod24_and_primes_one_mod_four hpr₀ hS₀
  have hpos₀ : 0 < S₀.a11 := hS₀.1.2.2.1 _ (by simp [Square3x3.toList])
  set C₀ := S₀.a11.toNat
  have hC₀_cast : (C₀ : ℤ) = S₀.a11 := Int.toNat_of_nonneg (by omega)
  have hC₀_ge : 1105 ≤ C₀ := by
    by_contra hlt
    have hC1 : C₀ ≠ 1 := fun h1 => hS₀.2 ⟨1, by rw [← hC₀_cast, h1]; norm_num⟩
    set p₁ := C₀.minFac
    have hp1 : Nat.Prime p₁ := Nat.minFac_prime hC1
    obtain ⟨m₁, hm1⟩ := Nat.minFac_dvd C₀
    have hm1_ne1 : m₁ ≠ 1 := fun h1 =>
      no_nonSquareCenter_geSeven_prime hp1 hS₀ (by rw [← hC₀_cast, hm1, h1, mul_one])
    have hm1_ne0 : m₁ ≠ 0 := by omega
    set p₂ := m₁.minFac
    have hp2 : Nat.Prime p₂ := Nat.minFac_prime hm1_ne1
    obtain ⟨m₂, hm2⟩ := Nat.minFac_dvd m₁
    have hm2_ne1 : m₂ ≠ 1 := fun h1 =>
      no_nonSquareCenter_geSeven_semiprime hp1 hp2 hS₀
        (by rw [← hC₀_cast, hm1, hm2, h1, mul_one, ← mul_assoc]; push_cast; ring)
    have hm2_ne0 : m₂ ≠ 0 := by omega
    set p₃ := m₂.minFac
    have hp3 : Nat.Prime p₃ := Nat.minFac_prime hm2_ne1
    obtain ⟨m₃, hm3⟩ := Nat.minFac_dvd m₂
    have hm3_pos : 1 ≤ m₃ := by omega
    have hfac : C₀ = p₁ * p₂ * p₃ * m₃ := by rw [hm1, hm2, hm3]; ring
    have split_p : ∀ {r : ℕ}, Nat.Prime r → r ∣ C₀ → r = 5 ∨ r = 13 ∨ 17 ≤ r := fun {r} hr hd => by
      have h4 := hq1 r hr hd
      have h2 := hr.two_le
      have hnot9 : r ≠ 9 := fun h9 => absurd (h9 ▸ hr) (by norm_num)
      omega
    have s1 := split_p hp1 ⟨p₂ * p₃ * m₃, by linarith⟩
    have s2 := split_p hp2 ⟨p₁ * p₃ * m₃, by linarith⟩
    have s3 := split_p hp3 ⟨p₁ * p₂ * m₃, by linarith⟩
    have two_fives : ∀ n : ℕ, C₀ = 25 * n → 5 ≤ n → False := fun n hn hn5 => by
      have hn25 : n = 25 := by omega
      exact hS₀.2 ⟨25, by rw [← hC₀_cast, hn, hn25]; norm_num⟩
    rcases s1 with rfl | rfl | g1 <;> rcases s2 with rfl | rfl | g2 <;> rcases s3 with rfl | rfl | g3
    · exact two_fives (5 * m₃) (by linarith) (by omega)
    · exact two_fives (13 * m₃) (by linarith) (by omega)
    · exact two_fives (p₃ * m₃) (by linarith) (by omega)
    · exact two_fives (13 * m₃) (by linarith) (by omega)
    · have hm3_1 : m₃ = 1 := by nlinarith
      subst hm3_1; omega
    · nlinarith
    · exact two_fives (p₂ * m₃) (by linarith) (by omega)
    · nlinarith
    · nlinarith
    · exact two_fives (13 * m₃) (by linarith) (by omega)
    · have hm3_1 : m₃ = 1 := by nlinarith
      subst hm3_1; omega
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · exact two_fives (p₁ * m₃) (by linarith) (by omega)
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have ha11_ge : 1105 ≤ S.a11 := by
    have : S.a11 = (g : ℤ) ^ 2 * (C₀ : ℤ) := by rw [hsc, Square3x3.scale, hC₀_cast]
    have hg1 : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
    have hc : (1105 : ℤ) ≤ C₀ := by exact_mod_cast hC₀_ge
    nlinarith
  exact ⟨ha11_ge, fun M hM => by have := magic_sum_eq_three_center S M hM; linarith⟩

/-! ## 5. Complete 3-Family `6`-of-`9` Witnesses & Scope-Honest Bremner Synthesis -/

/-- Minimal non-square-center `6`-of-`9` witness in the 3-AP opposite-corner-missing family
(`C = 25,345`, `u = 13,464`, `v = 10,920`, `M = 76,035`, `(u - v) + (u + v) = 2u`). -/
def centerlessSixAPSquare : Square3x3 := lucasSquare 25345 13464 10920

theorem centerlessSixAPSquare_spec :
    SquareTaxonomySpec centerlessSixAPSquare 76035 (8, 9, 6) ∧
      IsEntryPrimitive centerlessSixAPSquare ∧ ¬ IsSquareInt centerlessSixAPSquare.a11 := by
  refine ⟨⟨rfl, rfl⟩, rfl, fun ⟨r, hr⟩ => ?_⟩
  have hval : centerlessSixAPSquare.a11 = 25345 := rfl
  rw [hval] at hr
  rcases le_or_gt 0 r with h0 | h0
  · rcases le_or_gt r 159 with hl | hg <;> [nlinarith; (have : 160 ≤ r := by omega; nlinarith)]
  · rcases le_or_gt (-r) 159 with hl | hg <;> [nlinarith; (have : 160 ≤ -r := by omega; nlinarith)]

/-- **Master `7`-of-`9` Uniqueness Scope & Attribution Synthesis**:
1. Exact disjoint center dichotomy `IsSquareCenterSevenOfNine ⊔ IsNonSquareCenterSevenOfNine`;
2. Explicit `IsPosSquare S.a11` scoping of Bremner's 8-element `D₄` orbit (`S.a11 = 425²`,
   `M = 541,875`, taxonomy `(8, 9, 7)`, no `9`-of-`9` sibling);
3. Non-square-center `≥ 7`-of-`9` obstructions (`k²` descent, `C₀ ≡ 1 (mod 24)`, `1 (mod 4)`
   primes, `m · pᵏ` and `m · p · q` exclusions, `1105 ≤ S.a11`, `3315 ≤ M`);
4. Inhabitation of all three non-square-center `6`-of-`9` `(8, 9, 6)` families (`C = 1105, 25345,
   157441`). -/
theorem bremner_sevenOfNine_scope_honesty_synthesis :
    (∀ S : Square3x3, IsSevenOfNineMagic S ↔
      (IsSquareCenterSevenOfNine S ∨ IsNonSquareCenterSevenOfNine S) ∧
      ¬(IsSquareCenterSevenOfNine S ∧ IsNonSquareCenterSevenOfNine S)) ∧
    (bremnerD4Orbit.length = 8 ∧ bremnerD4Orbit.Nodup ∧
      (∀ S ∈ bremnerD4Orbit, IsEntryPrimitive S ∧ IsSquareCenterSevenOfNine S ∧
        SquareTaxonomySpec S 541875 (8, 9, 7) ∧ S.a11 = (425 : ℤ) ^ 2) ∧
      (∀ S : Square3x3, IsMagicSquareOfSquares S →
        S.a11 ≠ (425 : ℤ) ^ 2 ∧ ¬ IsMagicSum S 541875)) ∧
    (∀ S : Square3x3, IsNonSquareCenterGeSevenOfNine S →
      1105 ≤ S.a11 ∧ (∀ M : ℤ, IsMagicSum S M → 3315 ≤ M) ∧
      (∀ m p k : ℕ, IsInertOrTwoCofactor m → Nat.Prime p → S.a11 ≠ ((m * p ^ k : ℕ) : ℤ)) ∧
      (∀ m p q : ℕ, IsInertOrTwoCofactor m → Nat.Prime p → Nat.Prime q →
        S.a11 ≠ ((m * p * q : ℕ) : ℤ))) ∧
    (SquareTaxonomySpec centerlessSixPerimeterSquare 3315 (8, 9, 6) ∧
     SquareTaxonomySpec centerlessSixAPSquare 76035 (8, 9, 6) ∧
     SquareTaxonomySpec centerlessSixRowSquare 472323 (8, 9, 6)) := by
  refine ⟨sevenOfNine_center_dichotomy, ⟨rfl, bremnerD4Orbit_length_and_nodup.2, ?_, fun S hS =>
    ⟨no_magic_square_center_425 S hS, no_magic_square_bremner_magic_sum_541875 S hS⟩⟩,
    fun S hS => ⟨(nonSquareCenter_geSeven_center_ge_1105 hS).1,
      (nonSquareCenter_geSeven_center_ge_1105 hS).2,
      fun m p k hm hp => no_nonSquareCenter_geSeven_inert_mul_prime_pow hm hp hS,
      fun m p q hm hp hq => no_nonSquareCenter_geSeven_inert_mul_semiprime hm hp hq hS⟩,
    ⟨⟨rfl, rfl⟩, centerlessSixAPSquare_spec.1, ⟨rfl, rfl⟩⟩⟩
  intro S hS
  obtain ⟨hpos11, e, c, _, _, h7⟩ := (square_vs_nonSquare_center_near_miss_contrast.1.2.2 S hS)
  have hspec : SquareTaxonomySpec S 541875 (8, 9, 7) ∧ S.a11 = (425 : ℤ) ^ 2 := by
    simp only [bremnerD4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨rfl, rfl⟩, rfl⟩
  have hcnt : countSquareEntries S = 7 := by
    have := hspec.1.1; simp only [taxonomyTuple, Prod.mk.injEq] at this; exact this.2.2
  exact ⟨h7.2.2.1, ⟨⟨⟨541875, h7.1⟩, h7.2.1, h7.2.2.2.1, hcnt⟩, hpos11⟩, hspec.1, hspec.2⟩

end MagicSquared.Literature.SevenOfNineUniquenessScope

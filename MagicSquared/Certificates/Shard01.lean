import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Sieve Shard 01 (`1 ≤ c ≤ 5000`)

Evaluates `checkCenterCandidate c` across all `c ∈ [1, 5000]` via `native_decide` and lifts the
boolean range check to the universally quantified certificate `shard_01_no_candidate`.
-/

namespace MagicSquared.Certificates

private def checkRange01 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (1 + k)))

private theorem checkRange01_true : checkRange01 = true := by native_decide

/-- No candidate center root `c` in `[1, 5000]` passes `checkCenterCandidate`. -/
theorem shard_01_no_candidate :
    ∀ c : ℕ, 1 ≤ c → c ≤ 5000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hall : (List.range 5000).all (fun k => !(checkCenterCandidate (1 + k))) = true :=
    checkRange01_true
  rw [List.all_eq_true] at hall
  have hmem : c - 1 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hk := hall (c - 1) hmem
  have heq : 1 + (c - 1) = c := by omega
  rw [heq, Bool.not_eq_true'] at hk
  exact hk

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_01_no_candidate)

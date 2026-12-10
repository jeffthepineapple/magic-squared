import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 09 (`40001 ≤ c ≤ 45000`)

This module computationally certifies via `native_decide` that `checkCenterCandidate c = false`
for every candidate center root `c` in `[40001, 45000]`.
-/

namespace MagicSquared.Certificates

private def checkRange09 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (40001 + k)))

private theorem checkRange09_true : checkRange09 = true := by native_decide

/-- No candidate center root `c` in `[40001, 45000]` passes `checkCenterCandidate`. -/
theorem shard_09_no_candidate :
    ∀ c : ℕ, 40001 ≤ c → c ≤ 45000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hall := List.all_eq_true.mp checkRange09_true
  have hk : c - 40001 ∈ List.range 5000 := List.mem_range.mpr (by omega)
  have hcheck : (!(checkCenterCandidate (40001 + (c - 40001)))) = true := hall (c - 40001) hk
  have heq : 40001 + (c - 40001) = c := by omega
  rw [heq] at hcheck
  cases h : checkCenterCandidate c <;> simp_all

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_09_no_candidate)

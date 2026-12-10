import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 15 (`70001 ≤ c ≤ 75000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[70001, 75000]`.
-/

namespace MagicSquared.Certificates

private def checkRange15 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (70001 + k)))

private theorem checkRange15_true : checkRange15 = true := by native_decide

/-- No candidate center root `c` in `[70001, 75000]` passes `checkCenterCandidate`. -/
theorem shard_15_no_candidate : ∀ c : ℕ, 70001 ≤ c → c ≤ 75000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 70001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange15_true (c - 70001) hk
  have heq : 70001 + (c - 70001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_15_no_candidate)

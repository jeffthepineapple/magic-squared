import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 22 (`105001 ≤ c ≤ 110000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[105001, 110000]`.
-/

namespace MagicSquared.Certificates

private def checkRange22 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (105001 + k)))

private theorem checkRange22_true : checkRange22 = true := by native_decide

/-- No candidate center root `c` in `[105001, 110000]` passes `checkCenterCandidate`. -/
theorem shard_22_no_candidate : ∀ c : ℕ, 105001 ≤ c → c ≤ 110000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 105001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange22_true (c - 105001) hk
  have heq : 105001 + (c - 105001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_22_no_candidate)

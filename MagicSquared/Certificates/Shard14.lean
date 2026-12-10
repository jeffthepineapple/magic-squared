import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 14 (`65001 ≤ c ≤ 70000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[65001, 70000]`.
-/

namespace MagicSquared.Certificates

private def checkRange14 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (65001 + k)))

private theorem checkRange14_true : checkRange14 = true := by native_decide

/-- No candidate center root `c` in `[65001, 70000]` passes `checkCenterCandidate`. -/
theorem shard_14_no_candidate : ∀ c : ℕ, 65001 ≤ c → c ≤ 70000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 65001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange14_true (c - 65001) hk
  have heq : 65001 + (c - 65001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_14_no_candidate)

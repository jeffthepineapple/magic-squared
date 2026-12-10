import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 18 (`85001 ≤ c ≤ 90000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[85001, 90000]`.
-/

namespace MagicSquared.Certificates

private def checkRange18 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (85001 + k)))

private theorem checkRange18_true : checkRange18 = true := by native_decide

/-- No candidate center root `c` in `[85001, 90000]` passes `checkCenterCandidate`. -/
theorem shard_18_no_candidate : ∀ c : ℕ, 85001 ≤ c → c ≤ 90000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 85001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange18_true (c - 85001) hk
  have heq : 85001 + (c - 85001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_18_no_candidate)

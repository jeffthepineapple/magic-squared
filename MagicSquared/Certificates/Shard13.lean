import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 13 (`60001 ≤ c ≤ 65000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[60001, 65000]`.
-/

namespace MagicSquared.Certificates

private def checkRange13 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (60001 + k)))

private theorem checkRange13_true : checkRange13 = true := by native_decide

/-- No candidate center root `c` in `[60001, 65000]` passes `checkCenterCandidate`. -/
theorem shard_13_no_candidate : ∀ c : ℕ, 60001 ≤ c → c ≤ 65000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 60001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange13_true (c - 60001) hk
  have heq : 60001 + (c - 60001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_13_no_candidate)

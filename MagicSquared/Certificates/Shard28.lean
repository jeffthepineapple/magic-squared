import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 28 (`135001 ≤ c ≤ 140000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[135001, 140000]`.
-/

namespace MagicSquared.Certificates

private def checkRange28 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (135001 + k)))

private theorem checkRange28_true : checkRange28 = true := by native_decide

/-- No candidate center root `c` in `[135001, 140000]` passes `checkCenterCandidate`. -/
theorem shard_28_no_candidate : ∀ c : ℕ, 135001 ≤ c → c ≤ 140000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 135001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange28_true (c - 135001) hk
  have heq : 135001 + (c - 135001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_28_no_candidate)

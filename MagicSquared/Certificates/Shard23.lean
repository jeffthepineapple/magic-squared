import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 23 (`110001 ≤ c ≤ 115000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[110001, 115000]`.
-/

namespace MagicSquared.Certificates

private def checkRange23 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (110001 + k)))

private theorem checkRange23_true : checkRange23 = true := by native_decide

/-- No candidate center root `c` in `[110001, 115000]` passes `checkCenterCandidate`. -/
theorem shard_23_no_candidate : ∀ c : ℕ, 110001 ≤ c → c ≤ 115000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 110001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange23_true (c - 110001) hk
  have heq : 110001 + (c - 110001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_23_no_candidate)

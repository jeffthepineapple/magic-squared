import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 30 (`145001 ≤ c ≤ 150000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[145001, 150000]`.
-/

namespace MagicSquared.Certificates

private def checkRange30 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (145001 + k)))

private theorem checkRange30_true : checkRange30 = true := by native_decide

/-- No candidate center root `c` in `[145001, 150000]` passes `checkCenterCandidate`. -/
theorem shard_30_no_candidate : ∀ c : ℕ, 145001 ≤ c → c ≤ 150000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 145001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange30_true (c - 145001) hk
  have heq : 145001 + (c - 145001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_30_no_candidate)

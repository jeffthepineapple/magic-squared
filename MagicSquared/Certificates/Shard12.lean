import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 12 (`55001 ≤ c ≤ 60000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[55001, 60000]`.
-/

namespace MagicSquared.Certificates

private def checkRange12 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (55001 + k)))

private theorem checkRange12_true : checkRange12 = true := by native_decide

/-- No candidate center root `c` in `[55001, 60000]` passes `checkCenterCandidate`. -/
theorem shard_12_no_candidate : ∀ c : ℕ, 55001 ≤ c → c ≤ 60000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 55001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange12_true (c - 55001) hk
  have heq : 55001 + (c - 55001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_12_no_candidate)

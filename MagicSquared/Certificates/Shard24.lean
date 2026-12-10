import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 24 (`115001 ≤ c ≤ 120000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[115001, 120000]`.
-/

namespace MagicSquared.Certificates

private def checkRange24 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (115001 + k)))

private theorem checkRange24_true : checkRange24 = true := by native_decide

/-- No candidate center root `c` in `[115001, 120000]` passes `checkCenterCandidate`. -/
theorem shard_24_no_candidate : ∀ c : ℕ, 115001 ≤ c → c ≤ 120000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 115001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange24_true (c - 115001) hk
  have heq : 115001 + (c - 115001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_24_no_candidate)

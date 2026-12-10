import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 10 (`45001 ≤ c ≤ 50000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[45001, 50000]`.
-/

namespace MagicSquared.Certificates

private def checkRange10 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (45001 + k)))

private theorem checkRange10_true : checkRange10 = true := by native_decide

/-- No candidate center root `c` in `[45001, 50000]` passes `checkCenterCandidate`. -/
theorem shard_10_no_candidate : ∀ c : ℕ, 45001 ≤ c → c ≤ 50000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 45001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange10_true (c - 45001) hk
  have heq : 45001 + (c - 45001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_10_no_candidate)

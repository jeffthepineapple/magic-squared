import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 25 (`120001 ≤ c ≤ 125000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[120001, 125000]`.
-/

namespace MagicSquared.Certificates

private def checkRange25 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (120001 + k)))

private theorem checkRange25_true : checkRange25 = true := by native_decide

/-- No candidate center root `c` in `[120001, 125000]` passes `checkCenterCandidate`. -/
theorem shard_25_no_candidate : ∀ c : ℕ, 120001 ≤ c → c ≤ 125000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 120001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange25_true (c - 120001) hk
  have heq : 120001 + (c - 120001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_25_no_candidate)

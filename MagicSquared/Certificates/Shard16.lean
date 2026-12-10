import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 16 (`75001 ≤ c ≤ 80000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[75001, 80000]`.
-/

namespace MagicSquared.Certificates

private def checkRange16 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (75001 + k)))

private theorem checkRange16_true : checkRange16 = true := by native_decide

/-- No candidate center root `c` in `[75001, 80000]` passes `checkCenterCandidate`. -/
theorem shard_16_no_candidate : ∀ c : ℕ, 75001 ≤ c → c ≤ 80000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 75001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange16_true (c - 75001) hk
  have heq : 75001 + (c - 75001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_16_no_candidate)

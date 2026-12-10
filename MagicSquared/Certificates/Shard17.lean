import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 17 (`80001 ≤ c ≤ 85000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[80001, 85000]`.
-/

namespace MagicSquared.Certificates

private def checkRange17 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (80001 + k)))

private theorem checkRange17_true : checkRange17 = true := by native_decide

/-- No candidate center root `c` in `[80001, 85000]` passes `checkCenterCandidate`. -/
theorem shard_17_no_candidate : ∀ c : ℕ, 80001 ≤ c → c ≤ 85000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 80001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange17_true (c - 80001) hk
  have heq : 80001 + (c - 80001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_17_no_candidate)

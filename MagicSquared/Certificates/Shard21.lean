import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 21 (`100001 ≤ c ≤ 105000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[100001, 105000]`.
-/

namespace MagicSquared.Certificates

private def checkRange21 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (100001 + k)))

private theorem checkRange21_true : checkRange21 = true := by native_decide

/-- No candidate center root `c` in `[100001, 105000]` passes `checkCenterCandidate`. -/
theorem shard_21_no_candidate : ∀ c : ℕ, 100001 ≤ c → c ≤ 105000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 100001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange21_true (c - 100001) hk
  have heq : 100001 + (c - 100001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_21_no_candidate)

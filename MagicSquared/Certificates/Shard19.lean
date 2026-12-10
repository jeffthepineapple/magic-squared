import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 19 (`90001 ≤ c ≤ 95000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[90001, 95000]`.
-/

namespace MagicSquared.Certificates

private def checkRange19 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (90001 + k)))

private theorem checkRange19_true : checkRange19 = true := by native_decide

/-- No candidate center root `c` in `[90001, 95000]` passes `checkCenterCandidate`. -/
theorem shard_19_no_candidate : ∀ c : ℕ, 90001 ≤ c → c ≤ 95000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 90001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange19_true (c - 90001) hk
  have heq : 90001 + (c - 90001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_19_no_candidate)

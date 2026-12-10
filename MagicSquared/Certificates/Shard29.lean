import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 29 (`140001 ≤ c ≤ 145000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[140001, 145000]`.
-/

namespace MagicSquared.Certificates

private def checkRange29 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (140001 + k)))

private theorem checkRange29_true : checkRange29 = true := by native_decide

/-- No candidate center root `c` in `[140001, 145000]` passes `checkCenterCandidate`. -/
theorem shard_29_no_candidate : ∀ c : ℕ, 140001 ≤ c → c ≤ 145000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 140001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange29_true (c - 140001) hk
  have heq : 140001 + (c - 140001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_29_no_candidate)

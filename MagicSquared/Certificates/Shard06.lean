import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Sieve: Shard 06 (`25001 ≤ c ≤ 30000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for every
`c` in the closed interval `[25001, 30000]`.
-/

namespace MagicSquared.Certificates

private def checkRange06 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (25001 + k)))

private theorem checkRange06_true : checkRange06 = true := by native_decide

/-- No integer `c` in `[25001, 30000]` passes `checkCenterCandidate`. -/
theorem shard_06_no_candidate :
    ∀ c : ℕ, 25001 ≤ c → c ≤ 30000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hmem : c - 25001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange06_true (c - 25001) hmem
  have heq : 25001 + (c - 25001) = c := by omega
  rw [heq] at hall
  simpa using hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_06_no_candidate)

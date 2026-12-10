import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Sieve: Shard 07 (`30001 ≤ c ≤ 35000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for every
`c` in the closed interval `[30001, 35000]`.
-/

namespace MagicSquared.Certificates

private def checkRange07 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (30001 + k)))

private theorem checkRange07_true : checkRange07 = true := by native_decide

/-- No integer `c` in `[30001, 35000]` passes `checkCenterCandidate`. -/
theorem shard_07_no_candidate :
    ∀ c : ℕ, 30001 ≤ c → c ≤ 35000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hmem : c - 30001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange07_true (c - 30001) hmem
  have heq : 30001 + (c - 30001) = c := by omega
  rw [heq] at hall
  simpa using hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_07_no_candidate)

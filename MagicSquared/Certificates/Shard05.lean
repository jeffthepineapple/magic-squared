import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Sieve: Shard 05 (`20001 ≤ c ≤ 25000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for every
`c` in the closed interval `[20001, 25000]`.
-/

namespace MagicSquared.Certificates

private def checkRange05 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (20001 + k)))

private theorem checkRange05_true : checkRange05 = true := by native_decide

/-- No integer `c` in `[20001, 25000]` passes `checkCenterCandidate`. -/
theorem shard_05_no_candidate :
    ∀ c : ℕ, 20001 ≤ c → c ≤ 25000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hmem : c - 20001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange05_true (c - 20001) hmem
  have heq : 20001 + (c - 20001) = c := by omega
  rw [heq] at hall
  simpa using hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_05_no_candidate)

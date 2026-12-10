import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Sieve: Shard 08 (`35001 ≤ c ≤ 40000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for every
`c` in the closed interval `[35001, 40000]`.
-/

namespace MagicSquared.Certificates

private def checkRange08 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (35001 + k)))

private theorem checkRange08_true : checkRange08 = true := by native_decide

/-- No integer `c` in `[35001, 40000]` passes `checkCenterCandidate`. -/
theorem shard_08_no_candidate :
    ∀ c : ℕ, 35001 ≤ c → c ≤ 40000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hmem : c - 35001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange08_true (c - 35001) hmem
  have heq : 35001 + (c - 35001) = c := by omega
  rw [heq] at hall
  simpa using hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_08_no_candidate)

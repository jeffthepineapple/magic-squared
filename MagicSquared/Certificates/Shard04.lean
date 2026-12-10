import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Sieve Shard 04 (`15001 ≤ c ≤ 20000`)

Computes and certifies via `native_decide` that `checkCenterCandidate c = false` for every
`c ∈ [15001, 20000]`.
-/

namespace MagicSquared.Certificates

private def checkRange04 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (15001 + k)))

private theorem checkRange04_true : checkRange04 = true := by
  native_decide

/-- No integer `c` in `[15001, 20000]` passes `checkCenterCandidate`. -/
theorem shard_04_no_candidate :
    ∀ c : ℕ, 15001 ≤ c → c ≤ 20000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hmem : c - 15001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange04_true (c - 15001) hmem
  have heq : 15001 + (c - 15001) = c := by omega
  rw [heq] at hall
  simpa using hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_04_no_candidate)

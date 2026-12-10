import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Sieve Shard 02 (`5001 ≤ c ≤ 10000`)

Computational certificate verifying `checkCenterCandidate c = false` for every `c` in the
contiguous interval `[5001, 10000]`.
-/

namespace MagicSquared.Certificates

private def checkRange02 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (5001 + k)))

private theorem checkRange02_true : checkRange02 = true := by native_decide

/-- No integer `c ∈ [5001, 10000]` passes the primitive center-candidate sieve
`checkCenterCandidate`. -/
theorem shard_02_no_candidate :
    ∀ c : ℕ, 5001 ≤ c → c ≤ 10000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk_lt : c - 5001 < 5000 := by omega
  have hk_mem : c - 5001 ∈ List.range 5000 := List.mem_range.mpr hk_lt
  have hall := List.all_eq_true.mp checkRange02_true (c - 5001) hk_mem
  have heq : 5001 + (c - 5001) = c := by omega
  rw [heq] at hall
  simpa using hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_02_no_candidate)

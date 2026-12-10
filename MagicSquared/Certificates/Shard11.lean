import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 11 (`50001 ≤ c ≤ 55000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[50001, 55000]`.
-/

namespace MagicSquared.Certificates

private def checkRange11 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (50001 + k)))

private theorem checkRange11_true : checkRange11 = true := by native_decide

/-- No candidate center root `c` in `[50001, 55000]` passes `checkCenterCandidate`. -/
theorem shard_11_no_candidate : ∀ c : ℕ, 50001 ≤ c → c ≤ 55000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 50001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange11_true (c - 50001) hk
  have heq : 50001 + (c - 50001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_11_no_candidate)

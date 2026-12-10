import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 26 (`125001 ≤ c ≤ 130000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[125001, 130000]`.
-/

namespace MagicSquared.Certificates

private def checkRange26 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (125001 + k)))

private theorem checkRange26_true : checkRange26 = true := by native_decide

/-- No candidate center root `c` in `[125001, 130000]` passes `checkCenterCandidate`. -/
theorem shard_26_no_candidate : ∀ c : ℕ, 125001 ≤ c → c ≤ 130000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 125001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange26_true (c - 125001) hk
  have heq : 125001 + (c - 125001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_26_no_candidate)

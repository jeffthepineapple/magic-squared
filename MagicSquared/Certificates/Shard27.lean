import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 27 (`130001 ≤ c ≤ 135000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[130001, 135000]`.
-/

namespace MagicSquared.Certificates

private def checkRange27 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (130001 + k)))

private theorem checkRange27_true : checkRange27 = true := by native_decide

/-- No candidate center root `c` in `[130001, 135000]` passes `checkCenterCandidate`. -/
theorem shard_27_no_candidate : ∀ c : ℕ, 130001 ≤ c → c ≤ 135000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 130001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange27_true (c - 130001) hk
  have heq : 130001 + (c - 130001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_27_no_candidate)

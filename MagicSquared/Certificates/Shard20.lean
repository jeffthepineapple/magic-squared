import MagicSquared.Certificates.CheckerSoundness

/-!
# Certified Center-Candidate Shard 20 (`95001 ≤ c ≤ 100000`)

Certifies via compiled evaluation (`native_decide`) that `checkCenterCandidate c = false` for all
candidate primitive center roots `c` in `[95001, 100000]`.
-/

namespace MagicSquared.Certificates

private def checkRange20 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (95001 + k)))

private theorem checkRange20_true : checkRange20 = true := by native_decide

/-- No candidate center root `c` in `[95001, 100000]` passes `checkCenterCandidate`. -/
theorem shard_20_no_candidate : ∀ c : ℕ, 95001 ≤ c → c ≤ 100000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hk : c - 95001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp checkRange20_true (c - 95001) hk
  have heq : 95001 + (c - 95001) = c := by omega
  rw [heq] at hall
  exact Bool.not_eq_true' _ |>.mp hall

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_20_no_candidate)

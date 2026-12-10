import MagicSquared.Certificates.CheckerSoundness

/-!
# Computational Certificate Shard 03 (`10001 ≤ c ≤ 15000`)

Certifies via `native_decide` that `checkCenterCandidate c = false` for every integer center root
candidate `c` in `[10001, 15000]`.
-/

namespace MagicSquared.Certificates

private def checkRange03 : Bool :=
  (List.range 5000).all (fun k => !(checkCenterCandidate (10001 + k)))

private theorem checkRange03_true : checkRange03 = true := by
  native_decide

/-- **Certificate Shard 03.** Every candidate center root `c` in `[10001, 15000]` is rejected by
`checkCenterCandidate`. -/
theorem shard_03_no_candidate :
    ∀ c : ℕ, 10001 ≤ c → c ≤ 15000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  have hall : (List.range 5000).all (fun k => !(checkCenterCandidate (10001 + k))) = true :=
    checkRange03_true
  rw [List.all_eq_true] at hall
  have hmem : c - 10001 ∈ List.range 5000 := by
    rw [List.mem_range]
    omega
  have hk := hall (c - 10001) hmem
  have hadd : 10001 + (c - 10001) = c := by omega
  rw [hadd] at hk
  simpa using hk

end MagicSquared.Certificates

export MagicSquared.Certificates (shard_03_no_candidate)

import Mathlib.Tactic.Ring

theorem smoke_test (c u v : ℤ) :
    (c - u) + (c + u + v) + (c - v) = 3 * c := by
  ring

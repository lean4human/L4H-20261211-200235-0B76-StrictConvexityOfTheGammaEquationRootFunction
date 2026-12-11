import Mathlib

def wishpool_target_prop : Prop :=
  ∃ h : ℝ → ℝ,
    (∀ x : ℝ, 0 < x → ∀ y : ℝ,
      (0 < y ∧ 2 * Real.Gamma (x + y) ^ 2 =
        Real.Gamma y * Real.Gamma (2 * x + y)) ↔ y = h x) ∧
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) h

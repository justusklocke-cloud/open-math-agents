import OMAStatements.S_mo_247468
import Mathlib

-- The weight (1 - mu)/s meets the constraint with equality, and any admissible w satisfies w s >= 1 - mu >= 0.
theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  have h1 : (1 - μ) / s * s = 1 - μ := div_mul_cancel₀ _ hs.ne'
  constructor
  · rw [h1]
    have h2 : (1 - μ - 1) = -μ := by ring
    rw [h2, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    have hw' := abs_le.mp hw
    have h2 : 1 - μ ≤ w * s := by linarith [hw'.1]
    have h3 : (1 - μ) / s ≤ w := by
      rw [div_le_iff₀ hs]
      exact h2
    have h4 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg h4]
    exact le_trans h3 (le_abs_self w)

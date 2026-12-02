import OMAStatements.S_mo_450548
import Mathlib

-- exp 0 = 1, exp is its own derivative, and exp t >= 1 > r for t >= 0.
theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r hr0 hr1
  refine ⟨Real.exp_zero, fun t => Real.hasDerivAt_exp t, fun t ht => ?_⟩
  rw [abs_of_pos (Real.exp_pos t)]
  have h : 1 ≤ Real.exp t := Real.one_le_exp ht
  linarith

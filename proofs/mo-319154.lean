import OMAStatements.S_mo_319154
import Mathlib

-- Take e = min 1 (B / (C A + 1)): then C A e^2 <= C A e < B, and multiplying by e^2 > 0 gives the claim.
theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have hD : 0 < C * A + 1 := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (B / (C * A + 1)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min one_pos (div_pos hB hD)
  have he1 : e ≤ 1 := by rw [he]; exact min_le_left _ _
  have he2 : e ≤ B / (C * A + 1) := by rw [he]; exact min_le_right _ _
  have h3 : e * (C * A + 1) ≤ B := (le_div_iff₀ hD).mp he2
  have hsq : e ^ 2 ≤ e := by nlinarith
  have h4 : C * A * e ^ 2 ≤ C * A * e := mul_le_mul_of_nonneg_left hsq hCA
  have key : C * A * e ^ 2 < B := by nlinarith
  refine ⟨e, he0, ?_⟩
  have h5 : C * A * e ^ 4 = C * A * e ^ 2 * e ^ 2 := by ring
  rw [h5]
  exact mul_lt_mul_of_pos_right key (by positivity)

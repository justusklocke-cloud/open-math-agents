import OMAStatements.S_oeis_a029576
import Mathlib

namespace A029576Proof

open OMA.S_oeis_a029576

def E (j : ℕ) : ℚ := 1 - ∑ k ∈ Finset.range (j + 1), (-1 : ℚ) ^ k / (9 ^ k * (k.factorial : ℚ))

lemma a_eq (n : ℕ) : a n = (n.factorial : ℚ) * E (n / 9) := rfl

lemma E_succ (j : ℕ) :
    E (j + 1) = E j - (-1 : ℚ) ^ (j + 1) / (9 ^ (j + 1) * ((j + 1).factorial : ℚ)) := by
  unfold E
  rw [Finset.sum_range_succ]
  ring

lemma S_eq (j : ℕ) : S j = 9 ^ j * (j.factorial : ℚ) * E j := by
  induction j with
  | zero => simp [S, E]
  | succ j ih =>
    rw [S, ih, E_succ]
    have h1 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have h3 : (9 : ℚ) ^ j ≠ 0 := by positivity
    have h4 : ((j : ℚ) + 1) ≠ 0 := by positivity
    rw [h1]
    field_simp
    ring

lemma S_pos (j : ℕ) : 1 ≤ S (j + 1) := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    rw [S]
    have hp : (-1 : ℚ) ^ (j + 1 + 1) ≤ 1 := by
      rcases neg_one_pow_eq_or ℚ (j + 1 + 1) with h | h <;> rw [h] <;> norm_num
    have hj : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    push_cast
    nlinarith [mul_nonneg hj (sub_nonneg.mpr ih)]

end A029576Proof

open OMA.S_oeis_a029576 A029576Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a029576.main := by
  constructor
  · intro n hn hmod
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have i : m + 1 - 1 = m := by omega
    have d : (m + 1) / 9 = m / 9 := by omega
    rw [i, a_eq, a_eq, d, Nat.factorial_succ]
    push_cast
    ring
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have e1 : 9 * (j + 2) = 9 * j + 17 + 1 := by ring
    have e2 : 9 * (j + 2) - 1 = 9 * j + 17 := by omega
    have i1 : j + 2 - 1 = j + 1 := by omega
    have d1 : (9 * j + 17 + 1) / 9 = j + 2 := by omega
    have d2 : (9 * j + 17) / 9 = j + 1 := by omega
    rw [e2, e1, i1, a_eq, a_eq, d1, d2, S_eq (j + 2), S_eq (j + 1), Nat.factorial_succ (9 * j + 17)]
    have hS := S_pos j
    rw [S_eq (j + 1)] at hS
    have hE : E (j + 1) ≠ 0 := by
      intro h
      rw [h] at hS
      norm_num at hS
    have g : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
    have h2 : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
    have h3 : (9 : ℚ) ^ (j + 1) ≠ 0 := by positivity
    rw [g]
    push_cast
    field_simp
    ring

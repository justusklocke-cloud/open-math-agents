import OMAStatements.S_oeis_a116385
import Mathlib

namespace A116385Proof

open OMA.S_oeis_a116385

lemma a_even (j : ℕ) :
    a (2 * j + 4) = ((2 * j + 4).factorial : ℚ) *
      (1 / (((j + 1).factorial : ℚ) * ((j + 3).factorial : ℚ))
        + 1 / ((j.factorial : ℚ) * ((j + 4).factorial : ℚ))) := by
  have he : Even (2 * j + 4) := ⟨j + 2, by ring⟩
  have ho : ¬ Odd (2 * j + 4) := by rw [Nat.not_odd_iff_even]; exact he
  have c2 : Even (2 * j + 4) ∧ 2 ≤ 2 * j + 4 := ⟨he, by omega⟩
  have c3 : ¬ (Odd (2 * j + 4) ∧ 3 ≤ 2 * j + 4) := fun h => ho h.1
  have c4 : Even (2 * j + 4) ∧ 4 ≤ 2 * j + 4 := ⟨he, by omega⟩
  have d1 : (2 * j + 4 - 2) / 2 = j + 1 := by omega
  have d2 : (2 * j + 4 + 2) / 2 = j + 3 := by omega
  have d3 : (2 * j + 4 - 4) / 2 = j := by omega
  have d4 : (2 * j + 4 + 4) / 2 = j + 4 := by omega
  simp only [a, i2, i3, i4, if_pos c2, if_neg c3, if_pos c4, d1, d2, d3, d4]
  ring

lemma a_odd (j : ℕ) :
    a (2 * j + 3) = ((2 * j + 3).factorial : ℚ) *
      (2 / ((j.factorial : ℚ) * ((j + 3).factorial : ℚ))) := by
  have ho : Odd (2 * j + 3) := ⟨j + 1, by ring⟩
  have he : ¬ Even (2 * j + 3) := by rw [Nat.not_even_iff_odd]; exact ho
  have c2 : ¬ (Even (2 * j + 3) ∧ 2 ≤ 2 * j + 3) := fun h => he h.1
  have c3 : Odd (2 * j + 3) ∧ 3 ≤ 2 * j + 3 := ⟨ho, by omega⟩
  have c4 : ¬ (Even (2 * j + 3) ∧ 4 ≤ 2 * j + 3) := fun h => he h.1
  have d1 : (2 * j + 3 - 3) / 2 = j := by omega
  have d2 : (2 * j + 3 + 3) / 2 = j + 3 := by omega
  simp only [a, i2, i3, i4, if_neg c2, if_pos c3, if_neg c4, d1, d2]
  ring

lemma big_even (j : ℕ) :
    (((2 * j + 8 : ℕ) : ℚ) + 4) * a (2 * j + 8) - 2 * a (2 * j + 7)
      + (-7 * ((2 * j + 8 : ℕ) : ℚ) - 8) * a (2 * j + 6) + 6 * a (2 * j + 5)
      + 12 * (((2 * j + 8 : ℕ) : ℚ) - 2) * a (2 * j + 4) = 0 := by
  have e8 : 2 * j + 8 = 2 * (j + 2) + 4 := by ring
  have e7 : 2 * j + 7 = 2 * (j + 2) + 3 := by ring
  have e6 : 2 * j + 6 = 2 * (j + 1) + 4 := by ring
  have e5 : 2 * j + 5 = 2 * (j + 1) + 3 := by ring
  rw [e8, e7, e6, e5, a_even (j + 2), a_odd (j + 2), a_even (j + 1), a_odd (j + 1), a_even j]
  have f0 : (j.factorial : ℚ) ≠ 0 := by positivity
  have F0 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.mul_add, Nat.reduceMul]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma big_odd (j : ℕ) :
    (((2 * j + 9 : ℕ) : ℚ) + 4) * a (2 * j + 9) - 2 * a (2 * j + 8)
      + (-7 * ((2 * j + 9 : ℕ) : ℚ) - 8) * a (2 * j + 7) + 6 * a (2 * j + 6)
      + 12 * (((2 * j + 9 : ℕ) : ℚ) - 2) * a (2 * j + 5) = 0 := by
  have e9 : 2 * j + 9 = 2 * (j + 3) + 3 := by ring
  have e8 : 2 * j + 8 = 2 * (j + 2) + 4 := by ring
  have e7 : 2 * j + 7 = 2 * (j + 2) + 3 := by ring
  have e6 : 2 * j + 6 = 2 * (j + 1) + 4 := by ring
  have e5 : 2 * j + 5 = 2 * (j + 1) + 3 := by ring
  rw [e9, e8, e7, e6, e5, a_odd (j + 3), a_even (j + 2), a_odd (j + 2), a_even (j + 1),
    a_odd (j + 1)]
  have f0 : (j.factorial : ℚ) ≠ 0 := by positivity
  have F0 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.mul_add, Nat.reduceMul]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

end A116385Proof

open OMA.S_oeis_a116385 in
theorem OMA.solution : type_of% @OMA.S_oeis_a116385.main := by
  intro n hn
  rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n) with rfl | rfl | rfl | rfl | h
  · norm_num [a, i2, i3, i4, Nat.factorial, Nat.even_iff, Nat.odd_iff]
  · norm_num [a, i2, i3, i4, Nat.factorial, Nat.even_iff, Nat.odd_iff]
  · norm_num [a, i2, i3, i4, Nat.factorial, Nat.even_iff, Nat.odd_iff]
  · norm_num [a, i2, i3, i4, Nat.factorial, Nat.even_iff, Nat.odd_iff]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have i1 : m + 8 - 1 = m + 7 := by omega
    have i2' : m + 8 - 2 = m + 6 := by omega
    have i3' : m + 8 - 3 = m + 5 := by omega
    have i4' : m + 8 - 4 = m + 4 := by omega
    rw [i1, i2', i3', i4']
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h := A116385Proof.big_even j
      push_cast at h ⊢
      linarith
    · have h := A116385Proof.big_odd j
      have e9 : 2 * j + 1 + 8 = 2 * j + 9 := by ring
      have e8 : 2 * j + 1 + 7 = 2 * j + 8 := by ring
      have e7 : 2 * j + 1 + 6 = 2 * j + 7 := by ring
      have e6 : 2 * j + 1 + 5 = 2 * j + 6 := by ring
      have e5 : 2 * j + 1 + 4 = 2 * j + 5 := by ring
      rw [e9, e8, e7, e6, e5]
      push_cast at h ⊢
      linarith

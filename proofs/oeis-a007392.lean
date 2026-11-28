import OMAStatements.S_oeis_a007392
import Mathlib

namespace A007392Proof

open OMA.S_oeis_a007392

lemma e_rec (n : ℕ) : e (n + 9) = e (n + 7) + e (n + 4) := by
  rw [e]

lemma b_step (n : ℕ) : b (n + 6) = 2 * b (n + 4) - b (n + 2) := by
  simp only [b]
  split_ifs <;> omega

lemma rec13 (m : ℕ) :
    a (m + 13) = 3 * a (m + 11) - 3 * a (m + 9) + a (m + 8) + a (m + 7) - 2 * a (m + 6)
      + a (m + 4) := by
  have r1 := e_rec (m + 4)
  have r2 := e_rec (m + 2)
  have r3 := e_rec m
  have s1 := b_step (m + 7)
  have s2 := b_step (m + 5)
  have s3 := b_step (m + 2)
  simp only [a]
  simp only [Nat.add_assoc, Nat.reduceAdd] at r1 r2 r3 s1 s2 s3 ⊢
  linarith

lemma a_0 : a 0 = 0 := by simp [a, b, e]
lemma a_1 : a 1 = 0 := by simp [a, b, e]
lemma a_2 : a 2 = 0 := by simp [a, b, e]
lemma a_3 : a 3 = 0 := by simp [a, b, e]
lemma a_4 : a 4 = 0 := by simp [a, b, e]
lemma a_5 : a 5 = 0 := by simp [a, b, e]
lemma a_6 : a 6 = 0 := by simp [a, b, e]
lemma a_7 : a 7 = 0 := by simp [a, b, e]
lemma a_8 : a 8 = 0 := by simp [a, b, e]
lemma a_9 : a 9 = 0 := by simp [a, b, e]
lemma a_10 : a 10 = 5 := by simp [a, b, e]
lemma a_11 : a 11 = 0 := by simp [a, b, e]
lemma a_12 : a 12 = 12 := by simp [a, b, e]

end A007392Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a007392.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have hr := A007392Proof.rec13 m
    have e2 : m + 13 - 2 = m + 11 := by omega
    have e4 : m + 13 - 4 = m + 9 := by omega
    have e5 : m + 13 - 5 = m + 8 := by omega
    have e6 : m + 13 - 6 = m + 7 := by omega
    have e7 : m + 13 - 7 = m + 6 := by omega
    have e9 : m + 13 - 9 = m + 4 := by omega
    rw [e2, e4, e5, e6, e7, e9]
    exact hr
  · have hD : ((PowerSeries.X ^ 5 + PowerSeries.X ^ 2 - 1) * (PowerSeries.X - 1) ^ 2
          * (1 + PowerSeries.X) ^ 2 : PowerSeries ℤ)
        = -1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 2 + PowerSeries.X ^ 2 - PowerSeries.X ^ 4
          - PowerSeries.X ^ 4 - PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6
          - PowerSeries.X ^ 7 - PowerSeries.X ^ 7 + PowerSeries.X ^ 9 := by
      ring
    have hN : (PowerSeries.X ^ 10 * (-5 + 3 * PowerSeries.X ^ 2) : PowerSeries ℤ)
        = PowerSeries.X ^ 12 + PowerSeries.X ^ 12 + PowerSeries.X ^ 12 - PowerSeries.X ^ 10
          - PowerSeries.X ^ 10 - PowerSeries.X ^ 10 - PowerSeries.X ^ 10 - PowerSeries.X ^ 10 := by
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, mul_sub, mul_neg, mul_one, map_add, map_sub, map_neg,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8
        ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ 13 ≤ n)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · simp [A007392Proof.a_0]
    · simp [A007392Proof.a_1]
    · simp [A007392Proof.a_0, A007392Proof.a_2]
    · simp [A007392Proof.a_1, A007392Proof.a_3]
    · simp [A007392Proof.a_0, A007392Proof.a_2, A007392Proof.a_4]
    · simp [A007392Proof.a_0, A007392Proof.a_1, A007392Proof.a_3, A007392Proof.a_5]
    · simp [A007392Proof.a_0, A007392Proof.a_1, A007392Proof.a_2, A007392Proof.a_4,
        A007392Proof.a_6]
    · simp [A007392Proof.a_0, A007392Proof.a_1, A007392Proof.a_2, A007392Proof.a_3,
        A007392Proof.a_5, A007392Proof.a_7]
    · simp [A007392Proof.a_1, A007392Proof.a_2, A007392Proof.a_3, A007392Proof.a_4,
        A007392Proof.a_6, A007392Proof.a_8]
    · simp [A007392Proof.a_0, A007392Proof.a_2, A007392Proof.a_3, A007392Proof.a_4,
        A007392Proof.a_5, A007392Proof.a_7, A007392Proof.a_9]
    · simp [A007392Proof.a_1, A007392Proof.a_3, A007392Proof.a_4, A007392Proof.a_5,
        A007392Proof.a_6, A007392Proof.a_8, A007392Proof.a_10]
    · simp [A007392Proof.a_2, A007392Proof.a_4, A007392Proof.a_5, A007392Proof.a_6,
        A007392Proof.a_7, A007392Proof.a_9, A007392Proof.a_11]
    · simp [A007392Proof.a_3, A007392Proof.a_5, A007392Proof.a_6, A007392Proof.a_7,
        A007392Proof.a_8, A007392Proof.a_10, A007392Proof.a_12]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      have hr := A007392Proof.rec13 m
      have e2 : m + 13 - 2 = m + 11 := by omega
      have e4 : m + 13 - 4 = m + 9 := by omega
      have e5 : m + 13 - 5 = m + 8 := by omega
      have e6 : m + 13 - 6 = m + 7 := by omega
      have e7 : m + 13 - 7 = m + 6 := by omega
      have e9 : m + 13 - 9 = m + 4 := by omega
      have c2 : 2 ≤ m + 13 := by omega
      have c4 : 4 ≤ m + 13 := by omega
      have c5 : 5 ≤ m + 13 := by omega
      have c6 : 6 ≤ m + 13 := by omega
      have c7 : 7 ≤ m + 13 := by omega
      have c9 : 9 ≤ m + 13 := by omega
      have z10 : ¬ m + 13 = 10 := by omega
      have z12 : ¬ m + 13 = 12 := by omega
      simp only [if_pos c2, if_pos c4, if_pos c5, if_pos c6, if_pos c7, if_pos c9, if_neg z10,
        if_neg z12, e2, e4, e5, e6, e7, e9]
      rw [hr]
      ring

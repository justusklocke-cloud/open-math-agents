import OMAStatements.S_oeis_a174655
import Mathlib

namespace A174655Proof

open PowerSeries OMA.S_oeis_a174655

lemma tail_cf (n : ℕ) :
    2 * tail n = 4 * (n : ℤ) ^ 2 + 16 * (n : ℤ) + 21 - (-1) ^ n ∧
    2 * tail (n + 1) = 4 * ((n : ℤ) + 1) ^ 2 + 16 * ((n : ℤ) + 1) + 21 - (-1) ^ (n + 1) ∧
    2 * tail (n + 2) = 4 * ((n : ℤ) + 2) ^ 2 + 16 * ((n : ℤ) + 2) + 21 - (-1) ^ (n + 2) ∧
    2 * tail (n + 3) = 4 * ((n : ℤ) + 3) ^ 2 + 16 * ((n : ℤ) + 3) + 21 - (-1) ^ (n + 3) := by
  induction n with
  | zero => refine ⟨by norm_num [tail], by norm_num [tail], by norm_num [tail], by norm_num [tail]⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have ht : tail (n + 4) = 2 * tail (n + 3) - 2 * tail (n + 1) + tail n := by rw [tail]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · rw [show n + 1 + 3 = n + 4 from rfl, ht]
      linear_combination 2 * h3 - 2 * h1 + h0

lemma b3 (m : ℕ) : b (m + 3) = tail m := by rw [b]

lemma a_succ (n : ℕ) : a (n + 1) = a n + b (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a0 : a 0 = 0 := by simp [a]
lemma a1 : a 1 = 1 := by simp [a, b]
lemma a2 : a 2 = 5 := by simp [a, Finset.sum_range_succ, b]
lemma a3 : a 3 = 15 := by simp [a, Finset.sum_range_succ, b, tail]
lemma a4 : a 4 = 36 := by simp [a, Finset.sum_range_succ, b, tail]
lemma a5 : a 5 = 70 := by simp [a, Finset.sum_range_succ, b, tail]
lemma a6 : a 6 = 123 := by simp [a, Finset.sum_range_succ, b, tail]

lemma a_cf (m : ℕ) :
    12 * a (m + 2) = 3 * (-9 + (-1) ^ (m + 2)) + 34 * ((m : ℤ) + 2) - 12 * ((m : ℤ) + 2) ^ 2
      + 8 * ((m : ℤ) + 2) ^ 3 := by
  induction m with
  | zero => rw [a2]; norm_num
  | succ m ih =>
    have hs : a (m + 1 + 2) = a (m + 2) + tail m := by
      rw [show m + 1 + 2 = m + 2 + 1 from rfl, a_succ, show m + 2 + 1 = m + 3 from rfl, b3]
    have ht := (tail_cf m).1
    rw [hs]
    push_cast
    linear_combination ih + 6 * ht

lemma rec7 (m : ℕ) :
    a (m + 7) = 3 * a (m + 6) - 2 * a (m + 5) - 2 * a (m + 4) + 3 * a (m + 3) - a (m + 2) := by
  have s6 : a (m + 7) = a (m + 6) + tail (m + 4) := by
    rw [show m + 7 = m + 6 + 1 from rfl, a_succ, show m + 6 + 1 = m + 4 + 3 from rfl, b3]
  have s5 : a (m + 6) = a (m + 5) + tail (m + 3) := by
    rw [show m + 6 = m + 5 + 1 from rfl, a_succ, show m + 5 + 1 = m + 3 + 3 from rfl, b3]
  have s3 : a (m + 4) = a (m + 3) + tail (m + 1) := by
    rw [show m + 4 = m + 3 + 1 from rfl, a_succ, show m + 3 + 1 = m + 1 + 3 from rfl, b3]
  have s2 : a (m + 3) = a (m + 2) + tail m := by
    rw [show m + 3 = m + 2 + 1 from rfl, a_succ, show m + 2 + 1 = m + 3 from rfl, b3]
  have ht : tail (m + 4) = 2 * tail (m + 3) - 2 * tail (m + 1) + tail m := by rw [tail]
  linarith

lemma gf : PowerSeries.mk a * ((X - 1) ^ 4 * (X + 1))
    = X * (X ^ 5 - X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1) := by
  have hD : (((X - 1) ^ 4 * (X + 1)) : PowerSeries ℤ) = C (1) + C (-3) * X ^ 1 + C (2) * X ^ 2 + C (2) * X ^ 3 + C (-3) * X ^ 4 + C (1) * X ^ 5 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have hN : ((X * (X ^ 5 - X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1)) : PowerSeries ℤ) = C (1) * X ^ 1 + C (2) * X ^ 2 + C (2) * X ^ 3 + C (3) * X ^ 4 + C (-1) * X ^ 5 + C (1) * X ^ 6 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, ← mul_assoc, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · norm_num [a0]
  · norm_num [a0, a1]
  · norm_num [a0, a1, a2]
  · norm_num [a0, a1, a2, a3]
  · norm_num [a0, a1, a2, a3, a4]
  · norm_num [a0, a1, a2, a3, a4, a5]
  · norm_num [a0, a1, a2, a3, a4, a5, a6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := rec7 m
    have c1 : 1 ≤ m + 7 := by omega
    have e1 : m + 7 - 1 = m + 6 := by omega
    have c2 : 2 ≤ m + 7 := by omega
    have e2 : m + 7 - 2 = m + 5 := by omega
    have c3 : 3 ≤ m + 7 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    have c4 : 4 ≤ m + 7 := by omega
    have e4 : m + 7 - 4 = m + 3 := by omega
    have c5 : 5 ≤ m + 7 := by omega
    have e5 : m + 7 - 5 = m + 2 := by omega
    have c6 : 6 ≤ m + 7 := by omega
    have e6 : m + 7 - 6 = m + 1 := by omega
    have z1 : ¬ (m + 1 = 0) := by omega
    have z2 : ¬ (m + 2 = 0) := by omega
    have z3 : ¬ (m + 3 = 0) := by omega
    have z4 : ¬ (m + 4 = 0) := by omega
    have z5 : ¬ (m + 5 = 0) := by omega
    have z6 : ¬ (m + 6 = 0) := by omega
    simp only [if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_pos c5, if_pos c6, e1, e2, e3, e4, e5, e6, if_neg z1, if_neg z2, if_neg z3, if_neg z4, if_neg z5, if_neg z6]
    rw [hr]
    ring

end A174655Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a174655.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := A174655Proof.a_cf m
    push_cast
    linear_combination h
  · rw [mul_comm]
    exact A174655Proof.gf

import OMAStatements.S_oeis_a027175
import Mathlib

namespace A027175Proof

open OMA.S_oeis_a027175

lemma ratioQ (k : ℕ) :
    ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ) = 2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

lemma q1 (k : ℕ) : 2 * (((2 * k + 3).choose (k + 1) : ℕ) : ℚ) = ((k + 2).centralBinom : ℚ) := by
  have e : 2 * (k + 2) = 2 * k + 3 + 1 := by ring
  have h1 : (k + 2).centralBinom = (2 * k + 3).choose (k + 1) + (2 * k + 3).choose (k + 1 + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, e]
    exact Nat.choose_succ_succ' (2 * k + 3) (k + 1)
  have h2 := Nat.choose_symm_half (k + 1)
  have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  rw [e2] at h2
  rw [h1, h2]
  push_cast
  ring

lemma q2 (k : ℕ) : (((2 * k + 2).choose (k + 1) : ℕ) : ℚ) = ((k + 1).centralBinom : ℚ) := by
  have e : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [Nat.centralBinom_eq_two_mul_choose, e]

lemma q3 (k : ℕ) :
    (((2 * k + 2).choose k : ℕ) : ℚ) * ((k : ℚ) + 2) = ((k + 1).centralBinom : ℚ) * ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (2 * k + 2) k
  have e : 2 * k + 2 - k = k + 2 := by omega
  rw [e] at h
  rw [← q2 k]
  have hq : (((2 * k + 2).choose (k + 1) * (k + 1) : ℕ) : ℚ) = (((2 * k + 2).choose k * (k + 2) : ℕ) : ℚ) := by
    rw [h]
  push_cast at hq
  linarith

lemma q4 (k : ℕ) : 2 * (((2 * k + 1).choose k : ℕ) : ℚ) = ((k + 1).centralBinom : ℚ) := by
  have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have h1 : (k + 1).centralBinom = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, e]
    exact Nat.choose_succ_succ' (2 * k + 1) k
  rw [h1, Nat.choose_symm_half]
  push_cast
  ring

lemma formQ (k : ℕ) :
    ((a k : ℤ) : ℚ) = ((k + 1).centralBinom : ℚ) * (9 * (k : ℚ) + 14) / (2 * ((k : ℚ) + 2)) - 4 := by
  have h1 := q1 k
  have h2 := q2 k
  have h3 := q3 k
  have h4 := q4 k
  have r := ratioQ (k + 1)
  have hk : (2 * ((k : ℚ) + 2)) ≠ 0 := by positivity
  have key : 2 * ((k : ℚ) + 2) * ((((2 * k + 3).choose (k + 1) : ℕ) : ℚ)
      + (((2 * k + 2).choose k : ℕ) : ℚ) + (((2 * k + 2).choose (k + 1) : ℕ) : ℚ)
      + (((2 * k + 1).choose k : ℕ) : ℚ))
      = ((k + 1).centralBinom : ℚ) * (9 * (k : ℚ) + 14) := by
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    push_cast at r
    linear_combination ((k : ℚ) + 2) * h1 + r + 2 * h3 + 2 * ((k : ℚ) + 2) * h2 + ((k : ℚ) + 2) * h4
  have hsum : (((2 * k + 3).choose (k + 1) : ℕ) : ℚ)
      + (((2 * k + 2).choose k : ℕ) : ℚ) + (((2 * k + 2).choose (k + 1) : ℕ) : ℚ)
      + (((2 * k + 1).choose k : ℕ) : ℚ)
      = ((k + 1).centralBinom : ℚ) * (9 * (k : ℚ) + 14) / (2 * ((k : ℚ) + 2)) := by
    rw [eq_div_iff hk]
    linarith
  unfold a
  push_cast
  linarith

end A027175Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a027175.main := by
  intro n
  have key : (2 * ((n : ℚ) + 4) * ((OMA.S_oeis_a027175.a (n + 2) : ℤ) : ℚ)
      + (-7 * (n : ℚ) - 26) * ((OMA.S_oeis_a027175.a (n + 1) : ℤ) : ℚ)
      + 2 * (-2 * (n : ℚ) - 3) * ((OMA.S_oeis_a027175.a n : ℤ) : ℚ)
      + 12 * (-3 * (n : ℚ) - 8)) = 0 := by
    rw [A027175Proof.formQ (n + 2), A027175Proof.formQ (n + 1), A027175Proof.formQ n]
    have r2 := A027175Proof.ratioQ (n + 2)
    have r1 := A027175Proof.ratioQ (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r2 r1 ⊢
    push_cast at r2 r1 ⊢
    have h2 : ((n + 2).centralBinom : ℚ)
        = 2 * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2) * ((n + 1).centralBinom : ℚ) := by
      have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp
      linarith
    have h3 : ((n + 3).centralBinom : ℚ)
        = 2 * (2 * (n : ℚ) + 5) / ((n : ℚ) + 3) * ((n + 2).centralBinom : ℚ) := by
      have hn : ((n : ℚ) + 3) ≠ 0 := by positivity
      field_simp
      linarith
    rw [h3, h2]
    have n2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    have n3 : ((n : ℚ) + 3) ≠ 0 := by positivity
    have n4 : ((n : ℚ) + 4) ≠ 0 := by positivity
    field_simp
    ring
  exact_mod_cast key

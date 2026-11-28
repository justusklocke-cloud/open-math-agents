import OMAStatements.S_oeis_a027171
import Mathlib

namespace A027171Proof

open OMA.S_oeis_a027171

lemma ratio (k : ℕ) :
    ((k : ℤ) + 1) * ((k + 1).centralBinom : ℤ) = 2 * (2 * (k : ℤ) + 1) * (k.centralBinom : ℤ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

lemma form (k : ℕ) : a k = 2 * ((k + 1).centralBinom : ℤ) + (k.centralBinom : ℤ) - 4 := by
  have e : 2 * (k + 1) = 2 * k + 2 := by ring
  have h1 : (k + 1).centralBinom = (2 * k + 2).choose (k + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, e]
  have h2 : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ' (2 * k + 1) k
  have h3 : k.centralBinom = (2 * k).choose k := Nat.centralBinom_eq_two_mul_choose k
  have h2z : (((2 * k + 2).choose (k + 1) : ℕ) : ℤ)
      = (((2 * k + 1).choose k : ℕ) : ℤ) + (((2 * k + 1).choose (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast h2
  unfold a
  rw [h1, h3]
  linarith

end A027171Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a027171.main := by
  intro n
  have r2 := A027171Proof.ratio (n + 2)
  have r1 := A027171Proof.ratio (n + 1)
  have r0 := A027171Proof.ratio n
  rw [A027171Proof.form (n + 2), A027171Proof.form (n + 1), A027171Proof.form n]
  simp only [Nat.add_assoc, Nat.reduceAdd] at r2 r1 ⊢
  push_cast at r2 r1 r0 ⊢
  linear_combination 4 * r2 + 4 * r1 + r0

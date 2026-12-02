import OMAStatements.S_oeis_a288476
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A288476Aux

def W : ℕ → List Bool × List Bool × List Bool
  | 0 => ([false, false], [false, true], [true])
  | n + 1 => ((W n).2.1 ++ (W n).2.1, (W n).1 ++ ((W n).2.2 ++ (W n).2.2), (W n).2.1 ++ (W n).2.2)

lemma Wa (n : ℕ) : (W (n + 1)).1 = (W n).2.1 ++ (W n).2.1 := rfl
lemma Wb (n : ℕ) : (W (n + 1)).2.1 = (W n).1 ++ ((W n).2.2 ++ (W n).2.2) := rfl
lemma Wi (n : ℕ) : (W (n + 1)).2.2 = (W n).2.1 ++ (W n).2.2 := rfl

open OMA.S_oeis_a288476 in
lemma key (n : ℕ) : ∀ r : List Bool,
    rewrite ((W n).1 ++ r) = (W (n + 1)).1 ++ rewrite r ∧
    rewrite ((W n).2.1 ++ r) = (W (n + 1)).2.1 ++ rewrite r ∧
    rewrite ((W n).2.2 ++ r) = (W (n + 1)).2.2 ++ rewrite r := by
  induction n with
  | zero =>
    intro r
    refine ⟨?_, ?_, ?_⟩
    · show rewrite (false :: false :: r) = [false, true, false, true] ++ rewrite r
      simp [rewrite]
    · show rewrite (false :: true :: r) = [false, false, true, true] ++ rewrite r
      simp [rewrite]
    · show rewrite (true :: r) = [false, true, true] ++ rewrite r
      simp [rewrite]
  | succ n ih =>
    intro r
    have hA := fun r => (ih r).1
    have hB := fun r => (ih r).2.1
    have hI := fun r => (ih r).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Wa n, Wa (n + 1)]
      simp only [List.append_assoc, hB]
    · rw [Wb n, Wb (n + 1)]
      simp only [List.append_assoc, hA, hI]
    · rw [Wi n, Wi (n + 1)]
      simp only [List.append_assoc, hB, hI]

open OMA.S_oeis_a288476 in
lemma word_eq (n : ℕ) : word n = (W n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := (key n []).1
    simp only [List.append_nil] at h
    rw [show word (n + 1) = rewrite (word n) from rfl, ih, h]
    simp [rewrite]

def L : ℕ → ℤ × ℤ × ℤ
  | 0 => (2, 2, 1)
  | n + 1 => (2 * (L n).2.1, (L n).1 + 2 * (L n).2.2, (L n).2.1 + (L n).2.2)

lemma La (n : ℕ) : (L (n + 1)).1 = 2 * (L n).2.1 := rfl
lemma Lb (n : ℕ) : (L (n + 1)).2.1 = (L n).1 + 2 * (L n).2.2 := rfl
lemma Li (n : ℕ) : (L (n + 1)).2.2 = (L n).2.1 + (L n).2.2 := rfl

lemma len_eq (n : ℕ) : (((W n).1.length : ℤ) = (L n).1) ∧ (((W n).2.1.length : ℤ) = (L n).2.1) ∧
    (((W n).2.2.length : ℤ) = (L n).2.2) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [Wa n, La n, List.length_append]
      push_cast
      rw [h2]
      ring
    · rw [Wb n, Lb n, List.length_append, List.length_append]
      push_cast
      rw [h1, h3]
      ring
    · rw [Wi n, Li n, List.length_append]
      push_cast
      rw [h2, h3]

open OMA.S_oeis_a288476 in
lemma ref_eq (n : ℕ) : (L n).1 = reference n ∧ (L (n + 1)).1 = reference (n + 1) ∧
    (L (n + 2)).1 = reference (n + 2) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    have e : (L (n + 3)).1 = (L (n + 2)).1 + 4 * (L (n + 1)).1 - 2 * (L n).1 := by
      simp only [La, Lb, Li]
      ring
    have r : reference (n + 3) = 1 * reference (n + 2) + 4 * reference (n + 1) - 2 * reference n := by
      rw [reference]
    show (L (n + 3)).1 = reference (n + 3)
    rw [e, r, h0, h1, h2]
    ring

end A288476Aux

open OMA.S_oeis_a288476 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288476.main := by
  intro n
  rw [A288476Aux.word_eq, (A288476Aux.len_eq n).1, (A288476Aux.ref_eq n).1]

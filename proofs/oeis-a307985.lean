import OMAStatements.S_oeis_a307985
import Mathlib

namespace A307985Aux

open OMA.S_oeis_a307985 in
lemma mem_tri (n x y z : ℕ) : (x, y, z) ∈ triangles n ↔
    1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n ∧ 1 ≤ z ∧ z ≤ n ∧
      x + y + z = n ∧ x ≤ y ∧ y ≤ z ∧ z < x + y ∧ y ∣ n := by
  unfold triangles
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

open OMA.S_oeis_a307985 in
lemma three (n x y z : ℕ) (h : (x, y, z) ∈ triangles n) : n = 3 * y := by
  rw [mem_tri] at h
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2, hs, hxy, hyz, hlt, ⟨k, hk⟩⟩ := h
  have h1 : 2 * y < y * k := by omega
  have h2 : y * k < 4 * y := by omega
  have hk3 : k = 3 := by
    rcases Nat.lt_or_ge k 3 with h | h
    · have h5 : y * k ≤ y * 2 := Nat.mul_le_mul_left y (by omega)
      omega
    · rcases Nat.lt_or_ge 3 k with h' | h'
      · have h5 : y * 4 ≤ y * k := Nat.mul_le_mul_left y (by omega)
        omega
      · omega
  rw [hk3] at hk
  omega

open OMA.S_oeis_a307985 in
lemma a_mul (m : ℕ) : a (3 * m) = m - m / 2 := by
  have hc : (Finset.Ioc (m / 2) m).card = m - m / 2 := by simp
  unfold a
  rw [← hc]
  symm
  apply Finset.card_bij (fun x _ => (x, m, 2 * m - x))
  · intro x hx
    rw [Finset.mem_Ioc] at hx
    rw [mem_tri]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, dvd_mul_left m 3⟩
  · intro x1 _ x2 _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨x, y, z⟩ h
    have h3 := three _ _ _ _ h
    rw [mem_tri] at h
    obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2, hs, hxy, hyz, hlt, _⟩ := h
    have hy : m = y := by omega
    have hz : 2 * m - x = z := by omega
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      omega
    · show (x, m, 2 * m - x) = (x, y, z)
      rw [hz, hy]

open OMA.S_oeis_a307985 in
lemma a_not (n : ℕ) (h : n % 3 ≠ 0) : a n = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y, z⟩ hm
  have h3 := three _ _ _ _ hm
  omega

open OMA.S_oeis_a307985 in
lemma a_eq (n : ℕ) : a n = if n % 3 = 0 then n / 3 - n / 3 / 2 else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    rw [a_mul]
    omega
  · exact a_not n h

end A307985Aux

open OMA.S_oeis_a307985 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307985.main := by
  intro n hn
  by_cases h3 : n % 3 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3 * (j + 4) := ⟨n / 3 - 4, by omega⟩
    have e0 : a (3 * (j + 4)) = (j + 4) - (j + 4) / 2 := A307985Aux.a_mul (j + 4)
    have e1 : a (3 * (j + 4) - 3) = (j + 3) - (j + 3) / 2 := by
      rw [show 3 * (j + 4) - 3 = 3 * (j + 3) by omega]
      exact A307985Aux.a_mul (j + 3)
    have e2 : a (3 * (j + 4) - 6) = (j + 2) - (j + 2) / 2 := by
      rw [show 3 * (j + 4) - 6 = 3 * (j + 2) by omega]
      exact A307985Aux.a_mul (j + 2)
    have e3 : a (3 * (j + 4) - 9) = (j + 1) - (j + 1) / 2 := by
      rw [show 3 * (j + 4) - 9 = 3 * (j + 1) by omega]
      exact A307985Aux.a_mul (j + 1)
    rw [e0, e1, e2, e3]
    omega
  · rw [A307985Aux.a_not n h3, A307985Aux.a_not (n - 3) (by omega),
      A307985Aux.a_not (n - 6) (by omega), A307985Aux.a_not (n - 9) (by omega)]
    simp

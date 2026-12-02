import OMAStatements.S_oeis_a233579
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A233579Proof

lemma prime_cases (p : ℕ) (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  by_contra h
  have h2 := hp.two_le
  have h4 : p = 4 := by omega
  subst h4
  exact absurd hp (by norm_num)

lemma coprime_six (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : Nat.Coprime 6 p := by
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have hle := Nat.le_of_dvd (by norm_num) h
  have h56 : p = 5 ∨ p = 6 := by omega
  rcases h56 with rfl | rfl
  · omega
  · exact absurd hp (by norm_num)

/-- A sum of reciprocals of distinct primes, written over the product of the primes. -/
lemma recip_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ T : ℕ, (∑ p ∈ S, (1 : ℚ) / p) = (T : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ) ∧
      Nat.Coprime T (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert p S hp ih =>
    obtain ⟨T, hT, hc⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hPpos : 0 < ∏ q ∈ S, q :=
      Finset.prod_pos (fun q hq => (hS q (Finset.mem_insert_of_mem hq)).pos)
    have hpP : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' : q.Prime := hS q (Finset.mem_insert_of_mem hq)
      refine (Nat.coprime_primes hpp hq').mpr ?_
      intro h
      rw [h] at hp
      exact hp hq
    refine ⟨(∏ q ∈ S, q) + p * T, ?_, ?_⟩
    · rw [Finset.sum_insert hp, Finset.prod_insert hp, hT]
      have h1 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.pos.ne'
      have h2 : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
      push_cast at h2 ⊢
      field_simp
    · rw [Finset.prod_insert hp]
      apply Nat.Coprime.mul_right
      · exact (Nat.coprime_add_mul_left_left _ p T).mpr hpP.symm
      · rw [add_comm]
        exact Nat.coprime_add_self_left.mpr (Nat.Coprime.mul_left hpP hc)

def SS (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)

def S5 (k : ℕ) : Finset ℕ := (SS k).filter (fun p => 5 ≤ p)

lemma mem_SS (k p : ℕ) : p ∈ SS k ↔ p < 2 * k + 2 ∧ p.Prime ∧ (p - 1) ∣ 2 * k := by
  unfold SS
  rw [Finset.mem_filter, Finset.mem_range]

lemma mem_S5 (k p : ℕ) : p ∈ S5 k ↔ p ∈ SS k ∧ 5 ≤ p := by
  unfold S5
  rw [Finset.mem_filter]

lemma SS_eq (k : ℕ) (hk : 1 ≤ k) : SS k = insert 2 (insert 3 (S5 k)) := by
  ext p
  rw [Finset.mem_insert, Finset.mem_insert, mem_S5, mem_SS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases prime_cases p h2 with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact ⟨⟨h1, h2, h3⟩, h⟩
  · rintro (rfl | rfl | ⟨h, _⟩)
    · exact ⟨by omega, Nat.prime_two, one_dvd _⟩
    · exact ⟨by omega, Nat.prime_three, dvd_mul_right 2 k⟩
    · exact h

lemma sum_SS (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ SS k, (1 : ℚ) / p = 1 / 2 + 1 / 3 + ∑ p ∈ S5 k, (1 : ℚ) / p := by
  have h3 : (3 : ℕ) ∉ S5 k := by
    intro h
    have := ((mem_S5 k 3).mp h).2
    omega
  have h2 : (2 : ℕ) ∉ insert 3 (S5 k) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have := ((mem_S5 k 2).mp h).2
      omega
  rw [SS_eq k hk, Finset.sum_insert h2, Finset.sum_insert h3]
  push_cast
  ring

lemma five_dvd (k : ℕ) (hk : 1 ≤ k) : 5 ∣ ∏ p ∈ S5 k, p ↔ k % 2 = 0 := by
  constructor
  · intro h
    obtain ⟨p, hp, h5⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    obtain ⟨⟨_, hpp, hd⟩, _⟩ := (mem_S5 k p).mp hp |>.imp_left (mem_SS k p).mp
    have e : 5 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hpp).mp h5
    subst e
    have hd' : 4 ∣ 2 * k := hd
    omega
  · intro h
    apply Finset.dvd_prod_of_mem (fun p => p)
    rw [mem_S5, mem_SS]
    have hd : 4 ∣ 2 * k := by omega
    exact ⟨⟨by omega, Nat.prime_five, hd⟩, le_refl 5⟩

lemma sign_aux (k : ℕ) (hk : k ≠ 0) :
    0 < (-1 : ℝ) ^ (k + 1) * ((bernoulli (2 * k) : ℚ) : ℝ) := by
  have h := hasSum_zeta_nat hk
  have hpos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) :=
    h.summable.tsum_pos (fun n => by positivity) 1 (by norm_num)
  rw [h.tsum_eq] at hpos
  have hc : 0 < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    positivity
  have e : (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
      ((bernoulli (2 * k) : ℚ) : ℝ) / ((2 * k).factorial : ℝ) =
      ((-1 : ℝ) ^ (k + 1) * ((bernoulli (2 * k) : ℚ) : ℝ)) *
        ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    ring
  rw [e] at hpos
  exact (mul_pos_iff_of_pos_right hc).mp hpos

lemma sign_odd (k : ℕ) (hk : k % 2 = 1) : 0 < (bernoulli (2 * k)).num := by
  have h := sign_aux k (by omega)
  have he : Even (k + 1) := by
    rw [Nat.even_iff]
    omega
  rw [he.neg_one_pow, one_mul] at h
  rw [Rat.num_pos]
  exact_mod_cast h

lemma sign_even (k : ℕ) (hk0 : 1 ≤ k) (hk : k % 2 = 0) : (bernoulli (2 * k)).num < 0 := by
  have h := sign_aux k (by omega)
  have he : Odd (k + 1) := by
    rw [Nat.odd_iff]
    omega
  rw [he.neg_one_pow] at h
  rw [Rat.num_neg]
  have h' : ((bernoulli (2 * k) : ℚ) : ℝ) < 0 := by linarith
  exact_mod_cast h'

/-- The shape of the even-index Bernoulli numbers given by von Staudt and Clausen. -/
lemma core (k : ℕ) (hk : 1 ≤ k) : ∃ D : ℕ, (bernoulli (2 * k)).den = 6 * D ∧ D % 2 = 1 ∧
    D % 3 ≠ 0 ∧ (D % 5 = 0 ↔ k % 2 = 0) ∧ ((bernoulli (2 * k)).num - (D : ℤ)) % 6 = 0 := by
  have hprime : ∀ p ∈ S5 k, p.Prime := fun p hp =>
    ((mem_SS k p).mp ((mem_S5 k p).mp hp).1).2.1
  obtain ⟨T, hT, hTD⟩ := recip_sum (S5 k) hprime
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  change (I : ℚ) = bernoulli (2 * k) + ∑ p ∈ SS k, (1 : ℚ) / p at hI
  have h6D : Nat.Coprime 6 (∏ p ∈ S5 k, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact coprime_six p (hprime p hp) ((mem_S5 k p).mp hp).2
  have h5 := five_dvd k hk
  have hDpos : 0 < ∏ p ∈ S5 k, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  generalize (∏ p ∈ S5 k, p) = D at hT hTD h6D h5 hDpos
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hB : bernoulli (2 * k) =
      ((6 * D * I - 5 * D - 6 * T : ℤ) : ℚ) / ((6 * D : ℤ) : ℚ) := by
    have hB' : bernoulli (2 * k) = (I : ℚ) - 1 / 2 - 1 / 3 - (T : ℚ) / (D : ℚ) := by
      rw [hI, sum_SS k hk, hT]
      ring
    rw [hB']
    push_cast
    field_simp
    ring
  have hc1 : IsCoprime (D : ℤ) (6 : ℤ) := by
    have h := Nat.isCoprime_iff_coprime.mpr h6D.symm
    exact_mod_cast h
  have hcA : IsCoprime (6 * D * I - 5 * D - 6 * T : ℤ) (6 : ℤ) := by
    have e : (6 * D * I - 5 * D - 6 * T : ℤ) = (D : ℤ) + 6 * (D * I - D - T) := by ring
    rw [e]
    exact hc1.add_mul_left_left _
  have hcB : IsCoprime (6 * D * I - 5 * D - 6 * T : ℤ) (D : ℤ) := by
    have e : (6 * D * I - 5 * D - 6 * T : ℤ) = -((6 * T : ℕ) : ℤ) + D * (6 * I - 5) := by
      push_cast
      ring
    rw [e]
    have h6T : Nat.Coprime (6 * T) D := Nat.Coprime.mul_left h6D hTD
    exact (Nat.isCoprime_iff_coprime.mpr h6T).neg_left.add_mul_left_left _
  have hcop : IsCoprime (6 * D * I - 5 * D - 6 * T : ℤ) (6 * D : ℤ) := hcA.mul_right hcB
  have hpos : (0 : ℤ) < 6 * D := by positivity
  have hnum : (bernoulli (2 * k)).num = 6 * D * I - 5 * D - 6 * T := by
    rw [hB]
    exact Rat.num_div_eq_of_coprime hpos (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have hden : ((bernoulli (2 * k)).den : ℤ) = 6 * D := by
    rw [hB]
    exact Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : ¬ 2 ∣ D := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
    (Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 6) h6D)
  have h3 : ¬ 3 ∣ D := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
    (Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 6) h6D)
  refine ⟨D, by exact_mod_cast hden, by omega, by omega, ?_, ?_⟩
  · rw [← h5]
    omega
  · rw [hnum]
    have e : (6 * D * I - 5 * D - 6 * T - D : ℤ) = 6 * ((D : ℤ) * I - D - T) := by ring
    rw [e]
    exact Int.mul_emod_right 6 _

end A233579Proof

open A233579Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a233579.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨D, hden, h2, h3, h5, hnum⟩ := core k hk
      rw [hden, Nat.mul_div_cancel_left D (by norm_num : 0 < 6)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
      · have hs := sign_even k hk hk2
        have hab := Int.ofNat_natAbs_of_nonpos (le_of_lt hs)
        omega
      · have hs := sign_odd k hk2
        have hab := Int.natAbs_of_nonneg (le_of_lt hs)
        omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [bernoulli_one]
    · have hz : bernoulli (2 * k + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
      rw [hz]
      simp

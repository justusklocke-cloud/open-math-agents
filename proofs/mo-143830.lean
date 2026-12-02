import OMAStatements.S_mo_143830
import Mathlib

namespace Mo143830Proof

/-- The elements a + b sqrt 2 with b even form a subring. -/
def T : Subring (ℤ√2) where
  carrier := {z | 2 ∣ z.im}
  mul_mem' := by
    intro a b ha hb
    have ha' : 2 ∣ a.im := ha
    have hb' : 2 ∣ b.im := hb
    show 2 ∣ (a * b).im
    rw [Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right hb' _) (dvd_mul_of_dvd_left ha' _)
  one_mem' := by
    show 2 ∣ (1 : ℤ√2).im
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : 2 ∣ a.im := ha
    have hb' : 2 ∣ b.im := hb
    show 2 ∣ (a + b).im
    rw [Zsqrtd.im_add]
    exact dvd_add ha' hb'
  zero_mem' := by
    show 2 ∣ (0 : ℤ√2).im
    simp
  neg_mem' := by
    intro a ha
    have ha' : 2 ∣ a.im := ha
    show 2 ∣ (-a).im
    rw [Zsqrtd.im_neg]
    exact (dvd_neg).mpr ha'

/-- A solution of x^2 - 2 y^2 = 1 has y even: otherwise x^2 would be 3 modulo 8. -/
lemma im_even (x y : ℤ) (h : x * x - 2 * y * y = 1) : 2 ∣ y := by
  by_contra hy
  obtain ⟨k, hk⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
  have hx : x * x = 8 * (k * k + k) + 3 := by
    rw [hk] at h
    linear_combination h
  have hm := Int.mul_emod x x 8
  have h8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6
      ∨ x % 8 = 7 := by omega
  rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8 <;> rw [h8] at hm <;> omega

end Mo143830Proof

-- For sqrt 2 the norm 1 elements lie in the subring of elements with even sqrt 2 part, which misses sqrt 2.
-- For sqrt 3 the element 2 + sqrt 3 has norm 1, so sqrt 3 and hence everything is generated.
theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · intro htop
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ Mo143830Proof.T := by
      apply Subring.closure_le.mpr
      intro z hz
      have hz' : Zsqrtd.norm z = 1 := hz
      rw [Zsqrtd.norm_def] at hz'
      exact Mo143830Proof.im_even z.re z.im hz'
    have hmem : (⟨0, 1⟩ : ℤ√2) ∈ Mo143830Proof.T := hle (htop ▸ Subring.mem_top _)
    have h21 : (2 : ℤ) ∣ 1 := hmem
    omega
  · apply eq_top_iff.mpr
    intro z _
    have h1 : (⟨2, 1⟩ : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := by
      apply Subring.subset_closure
      show Zsqrtd.norm (⟨2, 1⟩ : ℤ√3) = 1
      rw [Zsqrtd.norm_def]
      norm_num
    have h2 : ((2 : ℤ) : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := intCast_mem _ 2
    have hs : (⟨0, 1⟩ : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := by
      have h3 := Subring.sub_mem _ h1 h2
      have e : (⟨2, 1⟩ : ℤ√3) - ((2 : ℤ) : ℤ√3) = ⟨0, 1⟩ := by
        ext <;> simp
      rw [e] at h3
      exact h3
    have hz : z = ((z.re : ℤ) : ℤ√3) + ((z.im : ℤ) : ℤ√3) * ⟨0, 1⟩ := by
      ext <;> simp
    rw [hz]
    exact Subring.add_mem _ (intCast_mem _ _) (Subring.mul_mem _ (intCast_mem _ _) hs)

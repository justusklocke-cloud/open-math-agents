import OMAStatements.S_mo_253925
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace MO253925

open OMA.S_mo_253925

lemma slope3 (G : ℝ → ℝ) (hG : ConcaveOn ℝ Set.univ G) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (G c - G b) / (c - b) ≤ (G b - G a) / (b - a) :=
  hG.slope_anti_adjacent (Set.mem_univ a) (Set.mem_univ c) hab hbc

/-- slopes of chords to the right of `c` -/
def slopesR (G : ℝ → ℝ) (c : ℝ) : Set ℝ := {s | ∃ y, c < y ∧ s = (G y - G c) / (y - c)}

/-- slopes of chords to the left of `c` -/
def slopesL (G : ℝ → ℝ) (c : ℝ) : Set ℝ := {s | ∃ z, z < c ∧ s = (G c - G z) / (c - z)}

lemma mem_slopesR (G : ℝ → ℝ) (c s : ℝ) :
    s ∈ slopesR G c ↔ ∃ y, c < y ∧ s = (G y - G c) / (y - c) := Iff.rfl

lemma mem_slopesL (G : ℝ → ℝ) (c s : ℝ) :
    s ∈ slopesL G c ↔ ∃ z, z < c ∧ s = (G c - G z) / (c - z) := Iff.rfl

lemma supergrad_right (G : ℝ → ℝ) (hG : ConcaveOn ℝ Set.univ G) (c y0 : ℝ) (hy0 : c < y0)
    (hG0 : G c < G y0) : ∃ h : ℝ, 0 < h ∧ ∀ y, G y ≤ G c + h * (y - c) := by
  have hne : (slopesR G c).Nonempty := ⟨_, (mem_slopesR G c _).mpr ⟨y0, hy0, rfl⟩⟩
  have hbd : BddAbove (slopesR G c) := by
    refine ⟨(G c - G (c - 1)) / (c - (c - 1)), ?_⟩
    intro s hs
    obtain ⟨y, hy, rfl⟩ := (mem_slopesR G c s).mp hs
    exact slope3 G hG (by linarith) hy
  refine ⟨sSup (slopesR G c), ?_, ?_⟩
  · have h1 : (G y0 - G c) / (y0 - c) ≤ sSup (slopesR G c) :=
      le_csSup hbd ((mem_slopesR G c _).mpr ⟨y0, hy0, rfl⟩)
    have h2 : 0 < (G y0 - G c) / (y0 - c) := div_pos (by linarith) (by linarith)
    linarith
  · intro y
    rcases lt_trichotomy y c with hlt | heq | hgt
    · have h1 : sSup (slopesR G c) ≤ (G c - G y) / (c - y) := by
        apply csSup_le hne
        intro s hs
        obtain ⟨y', hy', rfl⟩ := (mem_slopesR G c s).mp hs
        exact slope3 G hG hlt hy'
      have h2 : sSup (slopesR G c) * (c - y) ≤ G c - G y :=
        (le_div_iff₀ (by linarith)).mp h1
      linarith
    · rw [heq]; simp
    · have h1 : (G y - G c) / (y - c) ≤ sSup (slopesR G c) :=
        le_csSup hbd ((mem_slopesR G c _).mpr ⟨y, hgt, rfl⟩)
      have h2 : G y - G c ≤ sSup (slopesR G c) * (y - c) :=
        (div_le_iff₀ (by linarith)).mp h1
      linarith

lemma supergrad_left (G : ℝ → ℝ) (hG : ConcaveOn ℝ Set.univ G) (c y0 : ℝ) (hy0 : y0 < c)
    (hG0 : G c < G y0) : ∃ h : ℝ, h < 0 ∧ ∀ y, G y ≤ G c + h * (y - c) := by
  have hne : (slopesL G c).Nonempty := ⟨_, (mem_slopesL G c _).mpr ⟨y0, hy0, rfl⟩⟩
  have hbd : BddBelow (slopesL G c) := by
    refine ⟨(G (c + 1) - G c) / (c + 1 - c), ?_⟩
    intro s hs
    obtain ⟨z, hz, rfl⟩ := (mem_slopesL G c s).mp hs
    exact slope3 G hG hz (by linarith)
  refine ⟨sInf (slopesL G c), ?_, ?_⟩
  · have h1 : sInf (slopesL G c) ≤ (G c - G y0) / (c - y0) :=
      csInf_le hbd ((mem_slopesL G c _).mpr ⟨y0, hy0, rfl⟩)
    have h2 : (G c - G y0) / (c - y0) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · intro y
    rcases lt_trichotomy y c with hlt | heq | hgt
    · have h1 : sInf (slopesL G c) ≤ (G c - G y) / (c - y) :=
        csInf_le hbd ((mem_slopesL G c _).mpr ⟨y, hlt, rfl⟩)
      have h2 : sInf (slopesL G c) * (c - y) ≤ G c - G y :=
        (le_div_iff₀ (by linarith)).mp h1
      linarith
    · rw [heq]; simp
    · have h1 : (G y - G c) / (y - c) ≤ sInf (slopesL G c) := by
        apply le_csInf hne
        intro s hs
        obtain ⟨z, hz, rfl⟩ := (mem_slopesL G c s).mp hs
        exact slope3 G hG hz hgt
      have h2 : G y - G c ≤ sInf (slopesL G c) * (y - c) :=
        (div_le_iff₀ (by linarith)).mp h1
      linarith

lemma bdd (G : ℝ → ℝ) (hG : ConcaveOn ℝ Set.univ G) (a b : ℝ) :
    BddAbove (G '' Set.Icc a b) := by
  refine ⟨G a + |G a - G (a - 1)| * (b - a), ?_⟩
  rintro v ⟨z, ⟨hz1, hz2⟩, rfl⟩
  rcases eq_or_lt_of_le hz1 with heq | hlt
  · rw [← heq]
    have h0 : 0 ≤ |G a - G (a - 1)| * (b - a) := mul_nonneg (abs_nonneg _) (by linarith)
    linarith
  · have h1 : (G z - G a) / (z - a) ≤ (G a - G (a - 1)) / (a - (a - 1)) :=
      slope3 G hG (by linarith) hlt
    have e : a - (a - 1) = 1 := by ring
    rw [e, div_one] at h1
    have h2 : G z - G a ≤ (G a - G (a - 1)) * (z - a) := (div_le_iff₀ (by linarith)).mp h1
    have h3 : (G a - G (a - 1)) * (z - a) ≤ |G a - G (a - 1)| * (z - a) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h4 : |G a - G (a - 1)| * (z - a) ≤ |G a - G (a - 1)| * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith

lemma exists_h (G : ℝ → ℝ) (ε : ℝ) (hG : ConcaveOn ℝ Set.univ G) (hε : 0 ≤ ε) (x : ℝ) :
    ∃ h : ℝ, ∀ y : ℝ, Geps G ε x + h * (y - x) - ε * |h| ≥ G y := by
  have hM : ∀ z ∈ Set.Icc (x - ε) (x + ε), G z ≤ Geps G ε x := by
    intro z hz
    exact le_csSup (bdd G hG _ _) (Set.mem_image_of_mem G hz)
  by_cases hall : ∀ y, G y ≤ Geps G ε x
  · refine ⟨0, fun y => ?_⟩
    have := hall y
    simp
    linarith
  · obtain ⟨y0, hy0⟩ := not_forall.mp hall
    have hy0' : Geps G ε x < G y0 := not_le.mp hy0
    have hout : y0 < x - ε ∨ x + ε < y0 := by
      by_contra hc
      have h1 : x - ε ≤ y0 := by
        by_contra h'
        exact hc (Or.inl (not_le.mp h'))
      have h2 : y0 ≤ x + ε := by
        by_contra h'
        exact hc (Or.inr (not_le.mp h'))
      exact absurd (hM y0 ⟨h1, h2⟩) hy0
    rcases hout with hlt | hgt
    · have hc : G (x - ε) ≤ Geps G ε x := hM _ ⟨le_refl _, by linarith⟩
      obtain ⟨h, hneg, hh⟩ := supergrad_left G hG (x - ε) y0 hlt (by linarith)
      refine ⟨h, fun y => ?_⟩
      have h1 := hh y
      rw [abs_of_neg hneg]
      have e : h * (y - (x - ε)) = h * (y - x) - ε * -h := by ring
      rw [e] at h1
      linarith
    · have hc : G (x + ε) ≤ Geps G ε x := hM _ ⟨by linarith, le_refl _⟩
      obtain ⟨h, hpos, hh⟩ := supergrad_right G hG (x + ε) y0 hgt (by linarith)
      refine ⟨h, fun y => ?_⟩
      have h1 := hh y
      rw [abs_of_pos hpos]
      have e : h * (y - (x + ε)) = h * (y - x) - ε * h := by ring
      rw [e] at h1
      linarith

end MO253925

theorem OMA.solution : type_of% @OMA.S_mo_253925.main := by
  intro G ε hG hε
  choose h hh using MO253925.exists_h G ε hG hε
  exact ⟨h, hh⟩

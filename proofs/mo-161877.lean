import OMAStatements.S_mo_161877
import Mathlib

-- The dihedral group of order 8 has an element of order 4. In the target group every element whose
-- fourth power is 1 has square 1 (checked on the 120 permutations of five points), so no injection exists.
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have keyA : ∀ s : Equiv.Perm (Fin 5), s ^ 4 = 1 → Equiv.Perm.sign s = 1 → s ^ 2 = 1 := by
    decide
  have hr4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by decide
  have h4 : (f (DihedralGroup.r 1)) ^ 4 = 1 := by rw [← map_pow, hr4, map_one]
  have hA4 : ((f (DihedralGroup.r 1)).2 : Equiv.Perm (Fin 5)) ^ 4 = 1 := by
    have := congrArg (fun x : Multiplicative (ZMod 2) × alternatingGroup (Fin 5) => (x.2 : Equiv.Perm (Fin 5))) h4
    simpa using this
  have hA2 := keyA _ hA4 (Equiv.Perm.mem_alternatingGroup.mp (f (DihedralGroup.r 1)).2.2)
  have hZ : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide
  have h2 : (f (DihedralGroup.r 1)) ^ 2 = 1 := by
    apply Prod.ext
    · exact hZ _
    · apply Subtype.ext
      simpa using hA2
  rw [← map_pow] at h2
  have h3 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = 1 := hf (by rw [h2, map_one])
  exact absurd h3 (by decide)

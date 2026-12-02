import OMAStatements.S_mo_267905
import Mathlib

-- Each of the four elements is written as (p + q) - (r + s) with p, q, r, s in A.
theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h := Finset.sub_mem_sub (Finset.add_mem_add ha ha) (Finset.add_mem_add ha ha)
    convert h using 1
    ring
  · have h := Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hc)
    convert h using 1
    ring
  · have h := Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add ha hd)
    convert h using 1
    ring
  · have h := Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hd)
    convert h using 1
    ring

module

public import TopComb.NSWSpheres.Passage

/-!
# Restriction vertices on the outside and exiting walls

Each smaller-potential move either meets a preceding wall or a tile of
the supporting edge layer. Their restriction vertices force any other
cell containing them to have higher potential.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

theorem exit_height (hf : (side x i false k).Valid n c) (hi : x i < n) :
    (d : ℤ) ≤ ht k x := by
  obtain ⟨h, hn⟩ := side_valid.mp hf
  have := h.lo
  by_contra! h'
  unfold ht at h'
  apply hn (active_inside h.band (h.box.up hi) _ _)
  · rw [total_shift, ite_eq_right (by decide)]; omega
  unfold stop
  rw [total_shift, ite_eq_right (by decide)]
  omega

theorem after_neighbor (hf : (side x i b k).Valid n c) (ha : After x i b) (hij : i < j)
    (hm : if a then ht k x ≤ j.val else (j.val : ℤ) ≤ ht k x)
    (hy : Active n c k (shift x j a)) :
    (side (shift x j a) i b k).Valid n c ∧
      cost n (shift x j a) i b k < cost n x i b k := by
  obtain ⟨h, _⟩ := side_valid.mp hf
  have pp : potential k (shift x j a) < potential k x := by
    cases a
    · exact potential_up hm
    exact potential_down hm
  have hs := shift_ne x a hij.ne
  by_cases out : (if b then x i = 0 else x i = n)
  · constructor
    · refine side_valid.mpr ⟨hy, fun ht => ?_⟩
      have hb := ht.box i
      cases b <;> simp [hs] at hb out <;> omega
    simp only [cost, hs, ite_eq_left out, pp]
  have hb : b = false := by cases b <;> simp_all [After]
  subst b
  simp at out
  have hx := exit_height hf (lt_of_le_of_ne (h.box i).2 out)
  have hand : a = false := by cases a <;> simp at hm ⊢; omega
  subst a
  constructor
  · refine side_valid.mpr ⟨hy, fun ht => ?_⟩
    have hu := ht.hi
    simp [total_shift, stop] at hu
    unfold NSWSpheres.ht at hx
    omega
  simp [cost, hs, out, total_shift]

theorem after_drop (hf : (side x i b k).Valid n c) (ha : After x i b) (hij : i < j)
    (hl : Locked n c G (side x i b k))
    (hm : Active n c k (shift x j a) →
      if a then ht k x ≤ j.val else (j.val : ℤ) ≤ ht k x) :
    endpt x j a ∈ G.face := by
  have he := @endpoint_mem_side d x i j k b a hij.ne'
  by_cases hy : Active n c k (shift x j a)
  · obtain ⟨hv, hc⟩ := after_neighbor hf ha hij (hm hy) hy
    apply hl _ he _ hv (side_earlier (fun u hu => shift_ne _ _ (hu.trans_lt hij).ne) hc)
    rw [erase_endpt, side_face]
    exact insert_subset_insert _ (ridge_cross hij.ne)
  apply hl _ he (side x j a k) ⟨(side_valid.mp hf).1, hy⟩ _ erase_endpt_sub
  apply earlier (side_ready.mpr hij.le) (side_ready.mpr le_rfl) (fun _ _ => rfl)
  rw [code_here, side_code, ite_eq_left hij]
  exact ha.code

theorem after_extend (hf : (side x i b k).Valid n c) (ha : After x i b)
    (hl : Locked n c G (side x i b k)) (he : Extends G i x y) (j : Fin d) :
    (0 ≤ y j ∧ y j ≤ n) ∧ (y j = x j ∨
      (y j = x j + 1 ∧ ht k x < j.val) ∨
      (y j = x j - 1 ∧ 0 < j.val ∧ (j.val : ℤ) < ht k x)) := by
  have hbox := (side_valid.mp hf).1.box j
  rcases le_or_gt j i with h | h
  · rw [he.1 _ h]
    exact ⟨hbox, .inl rfl⟩
  have hlow (hv : (j.val : ℤ) ≤ ht k x ∨ x j = n) : x j = y j ∨ x j = y j + 1 := by
    apply mem_cube.mp
    apply he.2 _ h
    have hf' : endpt x j false ∈ G.face := by
      apply after_drop hf ha h hl
      intro hy
      have hb := (hy.box j).2
      simp at hb ⊢
      omega
    simpa [endpt] using hf'
  have hhigh (hv : ht k x ≤ j.val ∨ x j = 0) :
      x j + 1 = y j ∨ x j + 1 = y j + 1 := by
    apply mem_cube.mp
    apply he.2 _ h
    have hf' : endpt x j true ∈ G.face := by
      apply after_drop hf ha h hl
      intro hy
      have hb := (hy.box j).1
      simp at hb ⊢
      omega
    simpa [endpt] using hf'
  by_cases hb : ht k x ≤ j.val
  · have hu := hhigh (.inl hb)
    by_cases heq : ht k x = j.val ∨ x j = n
    · have := hlow (by omega)
      omega
    omega
  have hh := hlow (.inl (by omega))
  by_cases heq : x j = 0
  · have := hhigh (.inr heq)
    omega
  omega

theorem after_impossible (hf : (side x i b k).Valid n c) (hg : G.Valid n c)
    (hm : Meet n G (side x i b k) i) (hl : Locked n c G (side x i b k)) (ha : After x i b)
    (hne : G ≠ side x i b k) : False := by
  have hx := (side_valid.mp hf).1
  apply after_step hx hg hm hl ha hne
  intro y he
  by_cases h : y = x
  · exact ⟨h.symm ▸ hx, .inl h⟩
  have hy := after_extend hf ha hl he
  obtain ⟨hl', hu', hp⟩ := potential_rise hx h (fun j => (hy j).2)
  refine ⟨active_inside hx.band (fun j => (hy j).1) hl' hu', .inr ?_⟩
  simp only [cost, he.1 i le_rfl]
  by_cases out : (if b then x i = 0 else x i = n)
  · simpa only [ite_eq_left out] using hp
  rw [ite_eq_right out, ite_eq_right out]
  have hb : b = false := by cases b <;> simp_all [After]
  subst b
  simp at out
  have hh := exit_height hf (lt_of_le_of_ne (hx.box i).2 out)
  have hl : total y < total x := by
    unfold total
    apply add_lt_add_right
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hle (u : Fin d) : y u ≤ x u := by have := (hy u).2; omega
    exact sum_lt_sum (fun u _ => hle u) ⟨j, mem_univ _, (hle j).lt_of_ne hj⟩
  exact neg_lt_neg hl

end TopComb.NSWSpheres.Tile

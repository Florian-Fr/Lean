module

public import TopComb.NSWSpheres.Passage

/-!
# Entering walls

For the walls encountered before their edge layer, the apex and each
low endpoint away from the maximum on the remaining axes force the
cell to lie either in the same position or outside the current slab.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

theorem total_lt_of_le (h : ∀ i, y i ≤ x i) (he : y ≠ x) : total y < total x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  exact add_lt_add_right (sum_lt_sum (fun u _ => h u) ⟨i, mem_univ _, (h i).lt_of_ne hi⟩) _

theorem enter_height (hf : (side x i true k).Valid n c) (hi : 0 < x i) :
    total x ≤ start d k + 1 := by
  obtain ⟨hx, hn⟩ := side_valid.mp hf
  have := hx.hi
  by_contra! h
  apply hn (active_inside hx.band (hx.box.down hi) _ _) <;>
    rw [total_shift, ite_eq_left rfl] <;> omega

theorem enter_apex (hf : (side x i true k).Valid n c) (hi : 0 < x i)
    (hl : Locked n c G (side x i true k)) : ap k ∈ G.face := by
  obtain ⟨hx, hn⟩ := side_valid.mp hf
  obtain ⟨l, hy⟩ := hx.toBlock.down hi
  rcases hy.active_or_flat c with h | h
  · have hno : ¬ Active n c l (shift (shift x i true) i false) := by
      rw [show false = (!true) from rfl, shift_back]
      intro he
      exact hn ((he.toBlock.unique hx.toBlock) ▸ h)
    refine hl _ (mem_insert_self _ _) (side (shift x i true) i false l) ⟨h, hno⟩ ?_ ?_
    · apply lower_key (i := i) (side_ready.mpr le_rfl) (side_ready.mpr le_rfl)
      · exact fun j hj => shift_ne _ _ hj.ne
      simp
    rw [erase_apex, side_face, show false = (!true) from rfl, ridge_shift]
    exact subset_insert _ _
  refine hl _ (mem_insert_self _ _) (plain (shift x i true)) h ?_ ?_
  · apply lower_key (i := i) plain_ready (side_ready.mpr le_rfl)
    · exact fun j hj => shift_ne _ _ hj.ne
    simp
  rw [erase_apex]
  exact ridge_sub_shift _ _ _

theorem enter_low (hf : (side x i true k).Valid n c) (hi : 0 < x i)
    (hl : Locked n c G (side x i true k)) (hj : i < j) (hb : x j < n) :
    endpt x j false ∈ G.face := by
  have hx := (side_valid.mp hf).1
  have hy : Active n c k (shift x j false) := by
    have h := enter_height hf hi
    have := hx.lo
    apply active_inside hx.band (hx.box.up hb) <;>
      simp only [total_shift, stop, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hv := @endpoint_mem_side d x i j k true false hj.ne'
  by_cases hz : Active n c k (shift (shift x j false) i true)
  · have hno : ¬ Active n c k (shift (shift (shift x j false) i true) j true) := by
      rw [commute x false true hj.ne', show true = (!false) from rfl, shift_back]
      exact (side_valid.mp hf).2
    refine hl _ hv (side (shift (shift x j false) i true) j true k) ⟨hz, hno⟩ ?_ ?_
    · apply lower_key (side_ready.mpr hj.le) (side_ready.mpr le_rfl)
      · intro u hu
        simp only [side_x, shift_ne _ _ hu.ne, shift_ne _ _ (hu.trans hj).ne]
      simp [shift_ne _ _ hj.ne]
    rw [erase_endpt, side_face, commute x false true hj.ne', show true = (!false) from rfl,
      ridge_shift]
    conv_rhs =>
      enter [2]
      unfold ridge
      rw [endpt_ne_shift _ _ _ hj.ne']
    exact insert_subset_insert _ (erase_subset_erase _ (ridge_sub_shift x i true))
  apply hl _ hv (side (shift x j false) i true k) ⟨hy, hz⟩
  · apply side_earlier (fun u hu => shift_ne _ _ (hu.trans_lt hj).ne)
    simp [cost, shift_ne _ _ hj.ne, hi.ne', total_shift]
  rw [erase_endpt, side_face]
  exact insert_subset_insert _ (ridge_cross hj.ne)

theorem enter_impossible (hf : (side x i true k).Valid n c) (hg : G.Valid n c)
    (hm : Meet n G (side x i true k) i) (hl : Locked n c G (side x i true k))
    (hi : 0 < x i) (hne : G ≠ side x i true k) : False := by
  have hx := (side_valid.mp hf).1
  have hga := hg.ap_mem (enter_apex hf hi hl)
  have hc := hm.le
  rw [code_here] at hc
  simp only [place, ↓reduceIte, ite_eq_right hi.ne'] at hc
  have hb := hm.early.code_bounds
  have hle (j) : G.x j ≤ x j := by
    rcases lt_trichotomy j i with hj|hj|hj
    · exact (hm.prefixEq _ hj).le
    · subst j; omega
    by_cases he : x j < n
    · have := pt_mem (enter_low hf hi hl hj he)
      simp at this
      omega
    exact (hg.box j).2.trans (not_lt.mp he)
  have heq : G.x i = x i := by
    by_contra h
    have he : ∀ j, G.x j ≤ shift x i true j := by
      intro j
      by_cases e : j = i
      · subst j; simp only [shift_self, ↓reduceIte]; omega
      rw [shift_ne _ _ e]; exact hle _
    by_cases eq : G.x = shift x i true
    · exact (side_valid.mp hf).2 (eq ▸ hga)
    have ht := total_lt_of_le he eq
    rw [total_shift, ite_eq_left rfl] at ht
    have := enter_height hf hi
    have := hga.lo
    omega
  rcases hm.early.cases with he | ⟨b, l, he⟩
  · omega
  have hs : G.code i = place (G.x i) b := (congrArg (fun t => code t i) he).trans code_here
  have hb : b = true := by unfold place at hs; split_ifs at hs <;> omega
  subst b
  obtain rfl := (side_valid.mp (show (side G.x i true l).Valid n c from he ▸ hg)).1.toBlock.unique
    hga.toBlock
  by_cases eq : G.x = x
  · rw [eq] at he
    exact hne he
  have hlt := total_lt_of_le hle eq
  have hp : ∀ u ≤ i, x u = G.x u := by
    intro u hu
    rcases hu.eq_or_lt with rfl|h
    · exact heq.symm
    exact (hm.prefixEq _ h).symm
  apply hm.first.not_gt
  conv_rhs => rw [he]
  apply side_earlier hp
  simp [cost, heq, hi.ne', hlt]

end TopComb.NSWSpheres.Tile

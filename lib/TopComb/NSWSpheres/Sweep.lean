module

public import TopComb.NSWSpheres.Order

/-!
# The edge layers and their predecessors in the sweep

For every tile containing the edge of a noninitial layer, deleting
its high endpoint gives a face already present in the sweep.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

/-- Contains every vertex whose opposite ridge is in an earlier tile. -/
def Locked (n : ℤ) (c : Cell d → Prop) (G F : Tile d) :=
  ∀ v ∈ F.face, ∀ H : Tile d, H.Valid n c → H.key n < F.key n →
    F.face.erase v ⊆ H.face → v ∈ G.face

theorem endpoint_mem_side (h : j ≠ i) : endpt x j b ∈ (side x i a k).face :=
  mem_insert_of_mem (mem_erase.mpr ⟨mt (fun h => (endpt_inj.mp h).1) h, endpt_mem⟩)

theorem erase_apex : (side x i b k).face.erase (ap k) = ridge x i b :=
  erase_insert (by simp [ridge])

theorem erase_endpt : (side x i a k).face.erase (endpt x j b) =
    insert (ap k) ((ridge x i a).erase (endpt x j b)) :=
  erase_insert_of_ne (by simp [endpt, pt, ap])

theorem erase_endpt_sub :
    (side x i a k).face.erase (endpt x j b) ⊆ (side x j b k).face := by
  rw [erase_endpt, side_face]
  exact insert_subset_insert _ (erase_subset_erase _ (ridge_sub _ _ _))

theorem lower_key (hG : G.Ready i) (hF : F.Ready i) (he : ∀ j < i, G.x j = F.x j)
    (hl : G.x i < F.x i) : G.key n < F.key n := by
  apply earlier hG hF he
  have := hF.code_bounds
  have := hG.code_bounds
  omega

theorem locked_plain (hx : Flat n c x) (h : Locked n c G (plain x)) (hi : 0 < x i) :
    endpt x i true ∈ G.face := by
  have hflat := hx
  obtain ⟨_, hb, _⟩ := hflat
  obtain ⟨k, hy⟩ := hb.down hi
  rcases hy.active_or_flat c with h1 | h1
  · have ha : ¬ Active n c k (shift (shift x i true) i false) := by
      rw [show false = (!true) from rfl, shift_back]
      exact fun hg => hg.not_flat hx
    refine h _ endpt_mem (side (shift x i true) i false k)
      (side_valid.mpr ⟨h1, ha⟩) ?_ ?_
    · apply lower_key (i := i) (side_ready.mpr le_rfl) plain_ready
      · exact fun j hj => shift_ne _ _ hj.ne
      simp
    · rw [side_face, show false = (!true) from rfl, ridge_shift]
      exact subset_insert _ _
  refine h _ endpt_mem (plain (shift x i true)) (plain_valid.mpr h1)
    ?_ (ridge_sub_shift x i true)
  apply lower_key (i := i) plain_ready plain_ready
  · exact fun j hj => shift_ne _ _ hj.ne
  simp

theorem locked_layer (hf : (side x j a k).Valid n c)
    (h : Locked n c G (side x j a k)) (hi : 0 < x i) (hij : i < j) :
    endpt x i true ∈ G.face := by
  obtain ⟨ha, hn⟩ := side_valid.mp hf
  have ready : (side x j a k).Ready i := side_ready.mpr hij.le
  have hm := @endpoint_mem_side d x j i k a true hij.ne
  by_cases hy : Active n c k (shift x i true)
  · by_cases hz : Active n c k (shift (shift x i true) j a)
    · have hno : ¬ Active n c k (shift (shift (shift x i true) j a) i false) := by
        rw [commute x true a hij.ne, show false = (!true) from rfl, shift_back]
        exact hn
      refine h _ hm (side (shift (shift x i true) j a) i false k) ⟨hz, hno⟩ ?_ ?_
      · apply lower_key (side_ready.mpr le_rfl) ready
        · intro u hu
          simp only [side_x, shift_ne _ _ (hu.trans hij).ne, shift_ne _ _ hu.ne]
        simp [shift_ne _ _ hij.ne]
      rw [erase_endpt, side_face, commute x true a hij.ne,
        show false = (!true) from rfl, ridge_shift]
      conv_rhs =>
        enter [2]
        unfold ridge
        rw [endpt_ne_shift _ _ _ hij.ne]
      exact insert_subset_insert _ (erase_subset_erase _ (ridge_sub_shift x j a))
    refine h _ hm (side (shift x i true) j a k) ⟨hy, hz⟩ ?_ ?_
    · apply lower_key (side_ready.mpr hij.le) ready
      · exact fun u hu => shift_ne _ _ hu.ne
      simp
    rw [erase_endpt, side_face]
    exact insert_subset_insert _ (ridge_cross hij.ne')
  refine h _ hm (side x i true k) ⟨ha, hy⟩ ?_ erase_endpt_sub
  apply earlier (side_ready.mpr le_rfl) ready (fun _ _ => rfl)
  rw [code_here, side_code, ite_eq_left hij]
  simp [place, hi.ne']

theorem edge_step (hf : F.Valid n c) (hg : G.Valid n c) (hm : Meet n G F i)
    (hl : Locked n c G F) (he : F.code i = 4 * F.x i) : False := by
  have hc : G.code i < 4 * F.x i := by
    rcases hm.diff with h | ⟨x, b, k, rfl⟩
    · exact h.trans_eq he
    rw [code_here, side_x] at he
    unfold place at he
    split_ifs at he <;> omega
  have hh : G.x i ≤ F.x i := by have := hm.early.code_bounds; omega
  have hp : 0 < F.x i := by
    have hg₀ := (hg.box i).1
    rcases hm.early.cases with hs | ⟨u, l, hs⟩
    · omega
    have h : G.code i = place (G.x i) u := (congrArg (fun t => code t i) hs).trans code_here
    unfold place at h; split_ifs at h <;> omega
  have hx : endpt F.x i true ∈ G.face := by
    rcases F with ⟨x, _ | ⟨j, a, l⟩⟩
    · exact locked_plain (plain_valid.mp hf) hl hp
    rcases (side_ready.mp hm.late).eq_or_lt with h | h
    · subst j
      change (side x i a l).code i = 4 * x i at he
      rw [code_here] at he; unfold place at he; split_ifs at he <;> omega
    exact locked_layer hf hl hp h
  have hv := pt_mem hx
  simp only [↓reduceIte] at hv
  have heq : G.x i = F.x i := by omega
  rcases hm.early.cases with hm | ⟨b, k, hm⟩
  · omega
  have hs : G.code i = place (G.x i) b := (congrArg (fun t => code t i) hm).trans code_here
  have hb : b = true := by unfold place at hs; split_ifs at hs <;> omega
  subst b
  have eq : endpt F.x i true = endpt G.x i true := by simp [endpt, heq]
  rw [eq] at hx
  have hnot : endpt G.x i true ∉ (side G.x i true k).face := by simp [ridge, endpt, pt, ap]
  exact hnot (hm ▸ hx)

end TopComb.NSWSpheres.Tile

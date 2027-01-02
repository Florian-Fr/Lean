import HananiTutteGenusThree.UpperDrawing
import HananiTutteGenusThree.UpperGadget

/-!
# An independently-even drawing of `K` in genus at most three

The verified genus-two planarization of the relative gadget is glued into the annular grid
(`UpperGadget`). The resulting glued surface is an actual closed orientable surface of genus
`g ≤ 3`. Each star edge of `K` is drawn along its colour path of the planarization, now ending
at its port instead of at `P` or `Q`; each grid edge is drawn along its own dart.

Two independent edges meet exactly at the crossing vertices common to their colour paths. For
two star edges with different centres — including the pairs that shared the terminal `P` or `Q`
in the gadget, which become independent in `K` — the number of common crossing vertices is even.
This is checked here directly from the certificate's colour paths, so the gluing does not rely
on the restricted parity statement packaged in `genusTwoIndependentlyEvenGadget`.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Set
open HananiTutteGenusThree.Planarization
open TopComb.Nerve TopComb.TriangulatedSurfaces

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def tailList (s : Nat) : List Nat := (row paths s).map Planarization.tail

/-- The colour path of colour `s` starts at `U_{s/4}`, runs through crossing vertices only, ends
at `P` or `Q`, is simple and uses only darts of colour `s`. -/
def PathProps (s : Nat) : Prop :=
  let p := row paths s
  0<p.length ∧ Planarization.tail (lg p 0) = s/4 ∧
  (∀ i<p.length, lg p i<1228 ∧ color (lg p i) = s) ∧
  (∀ i<p.length, 0 < i → 5≤Planarization.tail (lg p i) ∧ Planarization.tail (lg p i)<306) ∧
  (∀ i<p.length, i+1<p.length → head (lg p i) = Planarization.tail (lg p (i+1))) ∧
  (head (lg p (p.length-1)) = 3 ∨ head (lg p (p.length-1)) = 4) ∧
  (tailList s).Nodup

instance (s : Nat) : Decidable (PathProps s) := by unfold PathProps; infer_instance

theorem pathProps : ∀ s : Fin 12, PathProps s.val := by decide

/-- **Parity of the certificate.** Two colour paths whose star centres differ share an even
number of crossing vertices. This includes the pairs of colours that both end at `P` or both
end at `Q`. -/
theorem pathParity : ∀ s t : Fin 12, s.val/4≠t.val/4 →
    ((tailList s.val).toFinset ∩ (tailList t.val).toFinset).card % 2 = 0 := by
  decide

def pathLen (s : Fin 12) : Nat := (row paths s.val).length
def pathDart (s : Fin 12) (i : Nat) : IDart 614 := decodeNat (lg (row paths s.val) i)

theorem pathDart_code (s : Fin 12) {i : Nat} (hi : i<pathLen s) :
    code (pathDart s i) = lg (row paths s.val) i :=
  code_decode ((pathProps s).2.2.1 i hi).1

theorem rev_div2 (d : Nat) : Planarization.rev d / 2 = d / 2 := by
  unfold Planarization.rev
  split <;> rename_i h <;> simp at h <;> omega

theorem gTail_nonterm {c : IDart 614} {t : Nat} (h : Planarization.tail (code c) = t)
    (ht : ¬ (t=3 ∨ t=4)) : gTail c = .inl (innerV t) := by
  unfold gTail; rw [h,ite_eq_right ht]

theorem gTail_terminal {c : IDart 614} (h : Planarization.tail (code c)=3 ∨
    Planarization.tail (code c)=4) :
    gTail c = .inr ⟨color (code c)%12,Nat.mod_lt _ (by omega)⟩ := by
  unfold gTail; rw [ite_eq_left h]; rfl

theorem uvertex_path (s : Fin 12) {i : Nat} (hi : i<pathLen s) :
    uvertex gadgetData (innerDart (pathDart s i)) =
      .inr (innerV (Planarization.tail (lg (row paths s.val) i))) := by
  obtain ⟨-,h0,-,hin,-⟩ := pathProps s
  rw [uvertex_inner]
  have hnt : ¬ (Planarization.tail (lg (row paths s.val) i)=3 ∨
      Planarization.tail (lg (row paths s.val) i)=4) := by
    by_cases hi0 : i=0
    · subst hi0; rw [h0]; have := s.isLt; omega
    · have := (hin i hi (by omega)).1; omega
  rw [show gadgetData.itail (pathDart s i) = gTail (pathDart s i) from rfl]
  rw [gTail_nonterm (t := Planarization.tail (lg (row paths s.val) i))
    (by rw [pathDart_code s hi]) hnt]

theorem uvertex_path_rev (s : Fin 12) {i : Nat} (hi : i+1<pathLen s) :
    uvertex gadgetData (urev (innerDart (pathDart s i))) =
      .inr (innerV (Planarization.tail (lg (row paths s.val) (i+1)))) := by
  obtain ⟨-,-,-,hin,hch,-⟩ := pathProps s
  have h := hch i (by unfold pathLen at hi; omega) hi
  change uvertex gadgetData (innerDart ((pathDart s i).1,!(pathDart s i).2)) = _
  rw [uvertex_inner]
  have hc : Planarization.tail (code ((pathDart s i).1,!(pathDart s i).2)) =
      Planarization.tail (lg (row paths s.val) (i+1)) := by
    rw [code_flip,pathDart_code s (by omega)]; exact h
  have hnt := (hin (i+1) hi (by omega)).1
  rw [show gadgetData.itail ((pathDart s i).1,!(pathDart s i).2) =
    gTail ((pathDart s i).1,!(pathDart s i).2) from rfl]
  rw [gTail_nonterm hc (by omega)]

theorem uvertex_path_last (s : Fin 12) :
    uvertex gadgetData (urev (innerDart (pathDart s (pathLen s-1)))) = .inl (port s) := by
  obtain ⟨hpos,-,hcol,-,-,hlast,-⟩ := pathProps s
  change uvertex gadgetData (innerDart ((pathDart s _).1,!(pathDart s _).2)) = _
  rw [uvertex_inner]
  have hc : code ((pathDart s (pathLen s-1)).1,!(pathDart s (pathLen s-1)).2) =
      Planarization.rev (lg (row paths s.val) (pathLen s-1)) := by
    rw [code_flip,pathDart_code s (by unfold pathLen; omega)]
  have ht : Planarization.tail (code ((pathDart s (pathLen s-1)).1,
      !(pathDart s (pathLen s-1)).2)) = 3 ∨ Planarization.tail (code ((pathDart s
      (pathLen s-1)).1,!(pathDart s (pathLen s-1)).2)) = 4 := by
    rw [hc]; exact hlast
  rw [show gadgetData.itail ((pathDart s (pathLen s-1)).1,!(pathDart s (pathLen s-1)).2) =
    gTail ((pathDart s (pathLen s-1)).1,!(pathDart s (pathLen s-1)).2) from rfl]
  rw [gTail_terminal ht]
  simp only [Sum.inl.injEq]
  congr 1
  apply Fin.ext
  simp only
  rw [hc]
  have hcs := (hcol (pathLen s-1) (by unfold pathLen; omega)).2
  have hrev : color (Planarization.rev (lg (row paths s.val) (pathLen s-1))) =
      color (lg (row paths s.val) (pathLen s-1)) := by
    unfold color
    rw [rev_div2]
  rw [hrev,hcs]
  exact Nat.mod_eq_of_lt s.isLt

/-- The walk of the star edge of colour `s`. -/
def gadgetWalk (s : Fin 12) : DartWalk (gluedRibbon gadgetData) where
  r := pathLen s
  r_pos := (pathProps s).1
  ds i := innerDart (pathDart s i)
  chain i hi := by
    show uvertex gadgetData (urev (innerDart (pathDart s i))) =
      uvertex gadgetData (innerDart (pathDart s (i+1)))
    rw [uvertex_path_rev s hi,uvertex_path s hi]

theorem gadgetWalk_vtx (s : Fin 12) {i : Nat} (hi : i<pathLen s) :
    (gadgetWalk s).vtx i = .inr (innerV (Planarization.tail (lg (row paths s.val) i))) := by
  rw [DartWalk.vtx_lt _ hi]; exact uvertex_path s hi

theorem gadgetWalk_last (s : Fin 12) : (gadgetWalk s).vtx (pathLen s) = .inl (port s) := by
  simp only [DartWalk.vtx,gadgetWalk,lt_irrefl,ite_false]
  exact uvertex_path_last s

theorem tail_path_ok (s : Fin 12) {i : Nat} (hi : i<pathLen s) :
    Planarization.tail (lg (row paths s.val) i)<306 ∧
      ¬ (Planarization.tail (lg (row paths s.val) i)=3 ∨
        Planarization.tail (lg (row paths s.val) i)=4) := by
  obtain ⟨-,h0,-,hin,-⟩ := pathProps s
  by_cases hi0 : i=0
  · subst hi0; rw [h0]; have := s.isLt; omega
  · have := hin i hi (by omega); omega

theorem innerV_inj {x y : Nat} (hx : x<306 ∧ ¬ (x=3 ∨ x=4)) (hy : y<306 ∧ ¬ (y=3 ∨ y=4))
    (h : innerV x = innerV y) : x = y := by
  have h' := congrArg Fin.val h
  unfold innerV at h'
  simp only at h'
  split_ifs at h' <;> omega

theorem lg_eq_getElem (p : List Nat) {i : Nat} (hi : i<p.length) : lg p i = p[i] := by
  unfold lg; rw [List.getElem?_eq_getElem hi]; rfl

theorem tail_index_inj (s : Fin 12) {i j : Nat} (hi : i<pathLen s) (hj : j<pathLen s)
    (h : Planarization.tail (lg (row paths s.val) i) =
      Planarization.tail (lg (row paths s.val) j)) : i = j := by
  have hnd := (pathProps s).2.2.2.2.2.2
  have hl : (tailList s.val).length = pathLen s := by simp [tailList,pathLen]
  have e1 : (tailList s.val)[i]'(by omega) = Planarization.tail (lg (row paths s.val) i) := by
    simp [tailList,lg,List.getElem?_eq_getElem (show i<(row paths s.val).length from hi)]
  have e2 : (tailList s.val)[j]'(by omega) = Planarization.tail (lg (row paths s.val) j) := by
    simp [tailList,lg,List.getElem?_eq_getElem (show j<(row paths s.val).length from hj)]
  exact (List.Nodup.getElem_inj_iff hnd).1 (e1.trans (h.trans e2.symm))

theorem color_of_edge (s t : Fin 12) {i j : Nat} (hi : i<pathLen s) (hj : j<pathLen t)
    (h : (pathDart s i).1 = (pathDart t j).1) : s = t := by
  have hs := (pathProps s).2.2.1 i hi
  have ht := (pathProps t).2.2.1 j hj
  have h' := congrArg Fin.val h
  simp only [pathDart,decodeNat] at h'
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h'
  apply Fin.ext
  rw [← hs.2,← ht.2]
  unfold color
  rw [h']

/-- The colour paths as star walks of the glued graph. -/
def gadgetWalks : StarWalks gadgetData (by omega : 3≤304) where
  walk := gadgetWalk
  simple s := by
    intro i j hi hj h
    change i≤pathLen s at hi; change j≤pathLen s at hj
    by_cases hir : i<pathLen s <;> by_cases hjr : j<pathLen s
    · rw [gadgetWalk_vtx s hir,gadgetWalk_vtx s hjr] at h
      simp only [Sum.inr.injEq] at h
      exact tail_index_inj s hir hjr (innerV_inj (tail_path_ok s hir) (tail_path_ok s hjr) h)
    · have hj' : j = pathLen s := by omega
      subst hj'
      rw [gadgetWalk_vtx s hir] at h
      change _ = (gadgetWalk s).vtx (pathLen s) at h
      rw [gadgetWalk_last] at h; simp at h
    · have hi' : i = pathLen s := by omega
      subst hi'
      rw [gadgetWalk_vtx s hjr] at h
      change (gadgetWalk s).vtx (pathLen s) = _ at h
      rw [gadgetWalk_last] at h; simp at h
    · omega
  start s := by
    rw [gadgetWalk_vtx s (pathProps s).1,(pathProps s).2.1]
    simp only [uK,Sum.inr.injEq]
    apply Fin.ext
    simp [innerV,centerOf]
    split_ifs <;> omega
  finish s := gadgetWalk_last s
  inner s i h0 hi := by
    refine ⟨innerV (Planarization.tail (lg (row paths s.val) i)),?_,gadgetWalk_vtx s hi⟩
    have := ((pathProps s).2.2.2.1 i hi h0)
    unfold innerV; simp only
    split_ifs <;> omega
  inner_edges s i _ := ⟨(pathDart s i).1,rfl⟩
  disjoint s t i j hst hi hj := by
    intro h
    change (Sum.inr (Sum.inr (pathDart s i).1) : UEdge 614) = .inr (.inr (pathDart t j).1) at h
    simp only [Sum.inr.injEq] at h
    exact hst (color_of_edge s t hi hj h)

local notation "hk3" => (by omega : 3≤304)

theorem gadget_walkVerts (s : Fin 12) (a : UVertex 304) :
    a ∈ walkVerts gadgetData gadgetWalks (.inr (.inr s)) ↔
      a = .inl (port s) ∨ ∃ x ∈ tailList s.val, a = .inr (innerV x) := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i≤pathLen s at hi
    by_cases hir : i<pathLen s
    · refine .inr ⟨_,?_,gadgetWalk_vtx s hir⟩
      unfold tailList
      rw [lg_eq_getElem _ hir]
      exact List.mem_map.2 ⟨_,List.getElem_mem _,rfl⟩
    · have : i = pathLen s := by omega
      subst this
      exact .inl (gadgetWalk_last s)
  · rintro (rfl|⟨x,hx,rfl⟩)
    · exact ⟨pathLen s,le_rfl,gadgetWalk_last s⟩
    · unfold tailList at hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_map] at hi
      refine ⟨i,hi.le,?_⟩
      rw [List.getElem_map,← lg_eq_getElem _ hi]
      exact gadgetWalk_vtx s hi

theorem tailList_ok (s : Fin 12) {x : Nat} (hx : x ∈ tailList s.val) :
    x<306 ∧ ¬ (x=3 ∨ x=4) := by
  unfold tailList at hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_map] at hi
  rw [List.getElem_map,← lg_eq_getElem _ hi]
  exact tail_path_ok s hi

theorem star_common (s t : Fin 12) (hst : s≠t) :
    walkVerts gadgetData gadgetWalks (.inr (.inr s)) ∩
        walkVerts gadgetData gadgetWalks (.inr (.inr t)) =
      (fun x => (.inr (innerV x) : UVertex 304)) ''
        ↑((tailList s.val).toFinset ∩ (tailList t.val).toFinset) := by
  ext a
  simp only [mem_inter_iff,gadget_walkVerts,mem_image,Finset.coe_inter,List.coe_toFinset,
    mem_ofPred_eq]
  constructor
  · rintro ⟨h1|⟨x,hx,rfl⟩,h2|⟨y,hy,h2⟩⟩
    · rw [h1] at h2; simp only [Sum.inl.injEq] at h2; exact (hst (port_injective h2)).elim
    · rw [h1] at h2; simp at h2
    · simp at h2
    · simp only [Sum.inr.injEq] at h2
      have := innerV_inj (tailList_ok s hx) (tailList_ok t hy) h2
      subst this
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨.inr ⟨x,hx,rfl⟩,.inr ⟨x,hy,rfl⟩⟩

theorem kIndependent_symm {e f : KEdge} (h : KIndependent e f) : KIndependent f e := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨fun h => h1 h.symm,fun h => h3 h.symm,fun h => h2 h.symm,fun h => h4 h.symm⟩

theorem kIndependent_ne {e f : KEdge} (h : KIndependent e f) : e≠f := by
  rintro rfl; exact h.1 rfl

/-- The glued drawing of `K` is independently even. -/
theorem gadgetDrawing_independentlyEven :
    (gluedDrawing gadgetData gadgetWalks).IndependentlyEven := by
  intro e f hef
  rw [gluedDrawing_inter _ _ e f (kIndependent_ne hef)]
  refine ⟨toFinite _,?_⟩
  rw [ncard_image_of_injective _ (vertexSite_injective _)]
  by_cases hg : ∀ s : Fin 12, e ≠ .inr (.inr s)
  · rw [walkVerts_indep_grid _ _ e f hef hg]; simp
  by_cases hg' : ∀ s : Fin 12, f ≠ .inr (.inr s)
  · rw [inter_comm,walkVerts_indep_grid _ _ f e (kIndependent_symm hef) hg']; simp
  simp only [not_forall,not_not] at hg hg'
  obtain ⟨s,rfl⟩ := hg
  obtain ⟨t,rfl⟩ := hg'
  have hst : s≠t := fun h => kIndependent_ne hef (by rw [h])
  have hc : s.val/4≠t.val/4 := by
    intro h
    apply hef.1
    change Sum.inr (centerOf s) = Sum.inr (centerOf t)
    simp [centerOf,h]
  rw [star_common s t hst,InjOn.ncard_image,ncard_coe_finset]
  · exact pathParity s t hc
  · intro x hx y hy h
    simp only [Finset.coe_inter,List.coe_toFinset,mem_inter_iff,mem_ofPred_eq] at hx hy
    simp only [Sum.inr.injEq] at h
    exact innerV_inj (tailList_ok s hx.1) (tailList_ok s hy.1) h

/-- **`K` has an independently-even drawing on the closed orientable surface of some genus
`g ≤ 3`**: a drawing by closed embedded arcs meeting no other vertex, in which every two edges
without a common endpoint meet in a finite set of even cardinality. -/
theorem K_independentlyEven_genus_le_three : ∃ g : Nat, g≤3 ∧
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable g).word), Dr.IndependentlyEven := by
  obtain ⟨g,h1,-,⟨φ⟩,-⟩ := glued_surface gadgetData
  refine ⟨g,?_,(gluedDrawing gadgetData gadgetWalks).map φ,
    KDrawing.map_independentlyEven _ φ gadgetDrawing_independentlyEven⟩
  push_cast at h1
  omega

end HananiTutteGenusThree.Upper

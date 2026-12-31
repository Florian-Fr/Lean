import RandomThresholds.LocalGlobalPathCost
import RandomThresholds.PruningBaryShortWords
import RandomThresholds.TopologyMorphism
import RandomThresholds.LocalGlobalBaryWord

/-! Quantitative contraction of two actual paths in the carrier cone
of one barycentric flag. This is elementary edge-path homotopy, not
an unquantified fundamental-group equality. -/
namespace RandomThresholds.Pruning
open TopComb AbstractSimplicialComplex LocalGlobal TriComplex
noncomputable section
set_option linter.unusedSectionVars false

namespace CarrierCost
variable {ι : Type} {K : AbstractSimplicialComplex ι} (o : ι)

inductive ConePath : {a b : ι} → K.EdgePath a b → Prop
  | nil (a : ι) (h : K.IsEdge a o) : ConePath (.nil : K.EdgePath a a)
  | cons {a b c : ι} {h : K.IsEdge a b} {p : K.EdgePath b c}
      (ht : K.IsTriangle a b o) (hp : ConePath p) : ConePath (.cons h p)

theorem ConePath.end_edge {a b : ι} {p : K.EdgePath a b} (h : ConePath o p) :
    K.IsEdge b o := by induction h <;> assumption

theorem ConePath.start_edge {a b : ι} {p : K.EdgePath a b} (h : ConePath o p) :
    K.IsEdge a o := by cases h with
    | nil _ h => exact h
    | cons h _ => exact h.isEdge₁₃

theorem ConePath.append {a b c : ι} {p : K.EdgePath a b} {q : K.EdgePath b c}
    (hp : ConePath o p) (hq : ConePath o q) : ConePath o (p.append q) := by
  induction hp with
  | nil => exact hq
  | cons ht hp ih => exact .cons ht (ih hq)

theorem ConePath.single {a b : ι} (h : K.IsEdge a b) (ht : K.IsTriangle a b o) :
    ConePath o (EdgePath.single h) := .cons ht (.nil _ ht.isEdge₂₃)

theorem ConePath.contract {a b : ι} {p : K.EdgePath a b} (hp : ConePath o p) :
    PathCost (edgePathLength p) (p.append (EdgePath.single hp.end_edge)) (EdgePath.single hp.start_edge) := by
  induction hp with
  | nil =>
    exact PathCost.of_steps (.zero _)
  | @cons a b c h p ht hp ih =>
    have H := ih.append_left (EdgePath.single h)
    have H' := PathCost.of_steps (EdgePathSteps.contract_triangle h hp.start_edge ht.isEdge₁₃ ht)
    simpa [EdgePath.single_def,EdgePath.append_assoc,edgePathLength_cons]
      using H.trans H'

theorem compare {a b : ι} {p q : K.EdgePath a b} (hp : ConePath o p) (hq : ConePath o q) :
    PathCost (edgePathLength p + edgePathLength q + 4) p q := by
  let e := EdgePath.single hp.end_edge
  have H1 : PathCost 2 p ((p.append e).append (EdgePath.single hp.end_edge.symm)) := by
    simpa [e,EdgePath.append_assoc] using
      (PathCost.of_steps (EdgePathSteps.contract_spur hp.end_edge)).symm.append_left p
  have H2 := hp.contract.append_right (EdgePath.single hp.end_edge.symm)
  have H3 := hq.contract.symm.append_right (EdgePath.single hp.end_edge.symm)
  have H4 : PathCost 2 ((q.append e).append (EdgePath.single hp.end_edge.symm)) q := by
    simpa [e,EdgePath.append_assoc] using
      (PathCost.of_steps (EdgePathSteps.contract_spur hq.end_edge)).append_left q
  have H := ((H1.trans H2).trans H3).trans H4
  exact H.mono (by omega)

end CarrierCost

variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
open CarrierCost

/-- The anchor connector in the direction from a barycentric cell
to its actual original vertex. -/
def anchorConnector (c : Cell V E F) : X.barycentric.EdgePath c (.vertex (X.anchor c)) :=
  EdgePath.single (X.anchorEdge c).symm

theorem face_anchorCone (f : F) (i : Fin 3) (b : Bool) (c : Cell V E F)
    (hc : c ∈ ({Cell.vertex (X.endpoint (X.boundary f i).1 b),Cell.edge (X.boundary f i).1,Cell.face f} : Finset (Cell V E F))) :
    ConePath (.face f) (anchorConnector X c) := by
  have ht := (X.anchor_face_flag f i b c hc).2
  exact ConePath.single _ _ ht.perm₂₁₃

theorem face_baryDartCone (f : F) (d : Dart E)
    (hd : ∃ i : Fin 3, d.1 = (X.boundary f i).1) :
    ConePath (.face f) (X.dartPath d) := by
  obtain ⟨i,hi⟩ := hd
  have h₁ := X.flag_triangle f i d.2
  have h₂ := X.flag_triangle f i (!d.2)
  rw [← hi] at h₁ h₂
  exact ConePath.cons h₁ (ConePath.cons h₂.perm₂₁₃ (ConePath.nil _ h₂.isEdge₁₃))

theorem face_baryWordCone (f : F) {a b : V} {w : List (Dart E)}
    (hw : X.Walk a b w)
    (he : ∀ e ∈ w, ∃ i : Fin 3, e.1 = (X.boundary f i).1)
    (hc : X.barycentric.IsEdge (.vertex a) (.face f))
    (hlen : w.length ≤ 1) :
    ConePath (.face f) (X.baryPath hw) := by
  cases w with
  | nil =>
    have hab := Walk.nil_eq X hw
    subst b
    rw [X.baryPath_nil]
    exact ConePath.nil _ hc
  | cons e w =>
    have hnil : w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst w
    have ha := (Walk.cons_data X hw).1
    have hb := Walk.nil_eq X (Walk.cons_data X hw).2
    subst a
    subst b
    rw [X.baryPath_single]
    exact face_baryDartCone X f e (he e (by simp))


theorem edge_anchorCone (e : E) (b : Bool) (c : Cell V E F)
    (hc : c ∈ ({Cell.vertex (X.endpoint e b),Cell.edge e} : Finset (Cell V E F))) :
    ConePath (.edge e) (anchorConnector X c) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact ConePath.single _ _ (X.flag_edge e b).isTriangle_left
  · exact ConePath.single _ _ (X.flag_edge e false).symm.isTriangle_back

theorem edge_baryDartCone (e : E) (d : Dart E) (hd : d.1=e) :
    ConePath (.edge e) (X.dartPath d) := by
  have h₁ := X.flag_edge e d.2
  have h₂ := X.flag_edge e (!d.2)
  rw [← hd] at h₁ h₂
  subst e
  exact ConePath.cons h₁.isTriangle_right (ConePath.cons h₂.symm.isTriangle_back (ConePath.nil _ h₂))

theorem edge_baryWordCone (e : E) {a b : V} {w : List (Dart E)}
    (hw : X.Walk a b w)
    (he : ∀ d ∈ w, d.1 = e)
    (hc : X.barycentric.IsEdge (.vertex a) (.edge e))
    (hlen : w.length ≤ 1) :
    ConePath (.edge e) (X.baryPath hw) := by
  cases w with
  | nil =>
    have hab := Walk.nil_eq X hw
    subst b
    rw [X.baryPath_nil]
    exact ConePath.nil _ hc
  | cons d w =>
    have hnil : w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst w
    have ha := (Walk.cons_data X hw).1
    have hb := Walk.nil_eq X (Walk.cons_data X hw).2
    subst a
    subst b
    rw [X.baryPath_single]
    exact edge_baryDartCone X e d (he d (by simp))

/-- Each actual barycentric step can be moved past the anchor
connectors at constant cost, with any universally fitted original
word of length at most one. -/
theorem base_connector_cost {c d : Cell V E F} (h : X.barycentric.IsEdge c d)
    {w : List (Dart E)} (hw : X.Walk (X.anchor c) (X.anchor d) w)
    (hf : X.universalFit c d w) (hlen : w.length ≤ 1) :
    PathCost 9 ((EdgePath.single h).append (anchorConnector X d))
      ((anchorConnector X c).append (X.baryPath hw)) := by
  have hcopy := h
  obtain ⟨s,hs,hc,hd⟩ := hcopy
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  have hfit := hf t ht (hst hc) (hst hd)
  have hc' := hst hc
  have hd' := hst hd
  rcases ht with ⟨u,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · simp only [Finset.mem_singleton] at hc' hd'
    subst c; subst d
    have hnil := hfit.1 u rfl
    subst w
    rw [X.baryPath_nil,EdgePath.append_nil]
    exact (PathCost.of_steps (EdgePathSteps.single
      (EdgePathStep.loop_del .nil h (anchorConnector X u)))).mono (by decide)
  · let Y := X.barycentric
    have Hc := edge_anchorCone X e b c hc'
    have Hd := edge_anchorCone X e b d hd'
    have htri : Y.IsTriangle c d (.edge e) :=
      ⟨_,X.flag_mem _ (Or.inr (Or.inl ⟨e,b,rfl⟩)) (by simp),hc',hd',by simp⟩
    have HP := ConePath.append _ (ConePath.single _ h htri) Hd
    have HQ := ConePath.append _ Hc (edge_baryWordCone X e hw (hfit.2.1 e b rfl) (ConePath.end_edge _ Hc) hlen)
    apply (CarrierCost.compare _ HP HQ).mono
    rw [edgePathLength_append,edgePathLength_append,baryPath_length]
    change 1+1+(1+2*w.length)+4 ≤ 9
    omega
  · let Y := X.barycentric
    have Hc := face_anchorCone X f i b c hc'
    have Hd := face_anchorCone X f i b d hd'
    have htri : Y.IsTriangle c d (.face f) :=
      ⟨_,X.flag_mem _ (Or.inr (Or.inr ⟨f,i,b,rfl⟩)) (by simp),hc',hd',by simp⟩
    have HP := ConePath.append _ (ConePath.single _ h htri) Hd
    have HQ := ConePath.append _ Hc (face_baryWordCone X f hw (hfit.2.2 f i b rfl) (ConePath.end_edge _ Hc) hlen)
    apply (CarrierCost.compare _ HP HQ).mono
    rw [edgePathLength_append,edgePathLength_append,baryPath_length]
    change 1+1+(1+2*w.length)+4 ≤ 9
    omega


/-- Concatenate the actual short base words and the quantitative
connector homotopies. The anchored word has at most one original
dart per barycentric edge and exactly the existing inverse class. -/
theorem base_path_connector_cost {c d : Cell V E F} (p : X.barycentric.EdgePath c d) :
    ∃ w : List (Dart E), ∃ hw : X.Walk (X.anchor c) (X.anchor d) w,
      w.length ≤ edgePathLength p ∧ WordClass.mk hw = X.liftClass p ∧
      PathCost (9*edgePathLength p) (p.append (anchorConnector X d))
        ((anchorConnector X c).append (X.baryPath hw)) := by
  induction p with
  | @nil a =>
    refine ⟨[],.nil _,by simp [edgePathLength],rfl,?_⟩
    rw [X.baryPath_nil,EdgePath.nil_append,EdgePath.append_nil]
    exact PathCost.of_steps (.zero _)
  | @cons c a d h p ih =>
    obtain ⟨u,hu,hfu,hlu⟩ := X.exists_short_universal_lift c a h
    obtain ⟨v,hv,hlv,hcv,H⟩ := ih
    refine ⟨u++v,hu.append hv,by simp only [List.length_append,edgePathLength_cons]; omega,?_,?_⟩
    · change (WordClass.mk hu).comp (WordClass.mk hv) = _
      rw [X.short_lift_class h hu hfu,hcv,X.liftClass_cons]
    · have H1 := H.append_left (EdgePath.single h)
      have H2 := (base_connector_cost X h hu hfu hlu).append_right (X.baryPath hv)
      have H1' : PathCost (9*edgePathLength p)
          ((EdgePath.cons h p).append (anchorConnector X d))
          (((EdgePath.single h).append (anchorConnector X a)).append (X.baryPath hv)) := by
        simpa [EdgePath.single_def,EdgePath.append_assoc] using H1
      have H3 := H1'.trans H2
      rw [X.baryPath_append hu hv]
      simpa [EdgePath.append_assoc,edgePathLength_cons,Nat.mul_add] using H3

#print axioms base_path_connector_cost
#print axioms base_connector_cost
#print axioms CarrierCost.compare
#print axioms face_baryWordCone
end
end RandomThresholds.Pruning

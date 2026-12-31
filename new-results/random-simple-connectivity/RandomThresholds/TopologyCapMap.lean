import RandomThresholds.TopologyCap

/-! Actual map from a punctured capped sheet into any triangular target.
A coherent family of boundary root paths precisely witnesses the nullity
of the boundary attachments. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F W D H : Type*} (X : TriComplex V E F) [Fintype F]
variable (Y : TriComplex W D H) (vm : V → W) (f₀ : F)

abbrev PuncturedSheet := X.restrictFaces {f | f ≠ f₀}
abbrev PuncturedCap := X.capped.restrictFaces {f | f ≠ .inl f₀}

/-- An attachment-null path system in the target, with the winding
compatibility tested on every actual boundary edge. -/
structure CapLegs (g : (X.PuncturedSheet f₀).VertexWordMorphism Y vm) where
  center : X.BoundaryComponent → W
  leg : ∀ v : X.BoundaryVertex, Y.WordClass (vm v.1) (center (X.component v))
  coherent : ∀ e : X.BoundaryEdge,
    HEq ((g.dart (e.1,false)).comp (leg (X.boundaryEndpoint e true)))
      (leg (X.boundaryEndpoint e false))

variable {X Y vm f₀}

namespace CapLegs
variable {g : (X.PuncturedSheet f₀).VertexWordMorphism Y vm} (C : X.CapLegs Y vm f₀ g)

def vertex : X.CappedVertex → W
  | .inl v => vm v
  | .inr c => C.center c

def dart : ∀ d : Dart X.CappedEdge,
    Y.WordClass (C.vertex ((X.PuncturedCap f₀).start d)) (C.vertex ((X.PuncturedCap f₀).finish d))
  | (.inl e,b) => g.dart (e,b)
  | (.inr v,false) => C.leg v
  | (.inr v,true) => (C.leg v).inv

theorem spur (d : Dart X.CappedEdge) :
    (X.PuncturedCap f₀).evalMappedWord Y C.vertex C.dart [d,d.rev]
      (Walk.spur (X:=X.PuncturedCap f₀) d) = WordClass.id (C.vertex (X.capped.start d)) := by
  rcases d with ⟨e,b⟩
  cases e with
  | inl e =>
    cases b
    · exact g.spur (e,false)
    · exact g.spur (e,true)
  | inr v =>
    cases b
    · change (C.leg v).comp ((C.leg v).inv.comp (WordClass.id _)) = _
      rw [WordClass.comp_id,WordClass.comp_inv]
      rfl
    · change (C.leg v).inv.comp ((C.leg v).comp (WordClass.id _)) = _
      rw [WordClass.comp_id,WordClass.inv_comp]
      rfl

/-- The actual new triangle relation follows from coherence of the two
radial paths, with the component endpoint transport made explicit. -/
theorem cap_triangle (e : X.BoundaryEdge) :
    (X.PuncturedCap f₀).evalMappedWord Y C.vertex C.dart
      ((X.PuncturedCap f₀).faceWord ⟨.inr e,by simp⟩)
      ((X.PuncturedCap f₀).faceWord_walk ⟨.inr e,by simp⟩) =
      WordClass.id (vm (X.endpoint e.1 false)) := by
  have h := C.coherent e
  let a := vm (X.endpoint e.1 false)
  let b := vm (X.endpoint e.1 true)
  let z := C.center (X.component (X.boundaryEndpoint e true))
  let z' := C.center (X.component (X.boundaryEndpoint e false))
  have hz : z = z' := congrArg C.center (X.component_edge e).symm
  let u : Y.WordClass a b := g.dart (e.1,false)
  let r : Y.WordClass b z := C.leg (X.boundaryEndpoint e true)
  let s : Y.WordClass a z' := C.leg (X.boundaryEndpoint e false)
  have he : HEq (u.comp r) s := h
  have haux (z z' : W) (hz : z = z') (r : Y.WordClass b z)
      (s : Y.WordClass a z') (he : HEq (u.comp r) s) :
      (u.comp r).comp (hz.symm ▸ s).inv = WordClass.id a := by
    subst z'
    rw [eq_of_heq he,WordClass.comp_inv]
  have hh := haux z z' hz r s he
  -- Evaluate via side paths rather than making endpoint equality definitional.
  rw [(X.PuncturedCap f₀).evalMappedFace_eq Y C.vertex C.dart]
  have h0 := (X.PuncturedCap f₀).evalMappedSide_heq Y C.vertex C.dart
    ⟨Sum.inr e,by simp⟩ 0
  have h1 := (X.PuncturedCap f₀).evalMappedSide_heq Y C.vertex C.dart
    ⟨Sum.inr e,by simp⟩ 1
  have h2 := (X.PuncturedCap f₀).evalMappedSide_heq Y C.vertex C.dart
    ⟨Sum.inr e,by simp⟩ 2
  -- The middle side ends at the start-cap component chosen by side two.
  have h0' : (X.PuncturedCap f₀).evalMappedSide Y C.vertex C.dart
    ⟨Sum.inr e,by simp⟩ 0 = u := eq_of_heq h0
  have h2' : (X.PuncturedCap f₀).evalMappedSide Y C.vertex C.dart
    ⟨Sum.inr e,by simp⟩ 2 = s.inv := eq_of_heq h2
  rw [h0',h2']
  have h3 : (X.PuncturedCap f₀).evalMappedSide Y C.vertex C.dart
    ⟨Sum.inr e,by simp⟩ 1 = hz ▸ r := by
    apply eq_of_heq
    have htransport : HEq (hz ▸ r : Y.WordClass b z') r := by
      exact eqRec_heq hz r
    exact h1.trans htransport.symm
  rw [h3]
  have haux' (z z' : W) (hz : z = z') (r : Y.WordClass b z)
      (s : Y.WordClass a z') (he : HEq (u.comp r) s) :
      (u.comp (hz ▸ r)).comp s.inv = WordClass.id a := by
    subst z'
    rw [eq_of_heq he,WordClass.comp_inv]
  exact haux' z z' hz r s he

theorem oldWalk {a b : V} {w : List (Dart E)}
    (h : (X.PuncturedSheet f₀).Walk a b w) :
    (X.PuncturedCap f₀).Walk (.inl a) (.inl b) (w.map (fun d => (Sum.inl d.1,d.2))) := by
  induction h with
  | nil => exact .nil _
  | cons d h ih => exact .cons (Sum.inl d.1,d.2) ih

theorem evalOld {a b : V} {w : List (Dart E)}
    (h : (X.PuncturedSheet f₀).Walk a b w) :
    (X.PuncturedCap f₀).evalMappedWord Y C.vertex C.dart
      (w.map (fun d => (Sum.inl d.1,d.2))) (oldWalk h) =
    (X.PuncturedSheet f₀).evalMappedWord Y vm g.dart w h := by
  induction h with
  | nil => rfl
  | cons d h ih =>
    change (C.dart (Sum.inl d.1,d.2)).comp
      ((X.PuncturedCap f₀).evalMappedWord Y C.vertex C.dart _ (oldWalk h)) =
      (g.dart d).comp ((X.PuncturedSheet f₀).evalMappedWord Y vm g.dart _ h)
    exact congrArg (fun p => (g.dart d).comp p) ih

/-- The genuine punctured-cap word map extends the original punctured
sheet map, respecting every attached triangular cap relation. -/
def extend : (X.PuncturedCap f₀).VertexWordMorphism Y C.vertex where
  dart := C.dart
  spur := C.spur
  triangle := by
    rintro ⟨f,hf⟩
    cases f with
    | inl f =>
      have h : f ≠ f₀ := fun h => hf (congrArg Sum.inl h)
      have H := C.evalOld ((X.PuncturedSheet f₀).faceWord_walk ⟨f,h⟩)
      exact H.trans (g.triangle ⟨f,h⟩)
    | inr e => exact C.cap_triangle e

include C in
/-- Every mapped loop of the punctured sheet is null when its caps form a
punctured genus-zero sheet. -/
theorem all_loops_null
    (hcap : ∀ a : X.CappedVertex, Subsingleton ((X.PuncturedCap f₀).EdgeLoopClass a))
    {a : V} {w : List (Dart E)} (h : (X.PuncturedSheet f₀).Walk a a w) :
    (X.PuncturedSheet f₀).evalMappedWord Y vm g.dart w h = WordClass.id (vm a) := by
  let Z := X.PuncturedCap f₀
  have : Subsingleton (Z.EdgeLoopClass (.inl a)) := hcap _
  have hword : WordClass.mk (oldWalk h) = (WordClass.id (X:=Z) (Sum.inl a) : Z.WordClass (.inl a) (.inl a)) :=
    (Z.loopWordEquiv (.inl a)).symm.injective (Subsingleton.elim _ _)
  have H := congrArg (C.extend.mapClass (a:=.inl a) (b:=.inl a)) hword
  rw [VertexWordMorphism.mapClass_mk,VertexWordMorphism.mapClass_id] at H
  exact (C.evalOld h).symm.trans H

include C in
/-- For a coherent cap map on a punctured genus-zero sheet, the deleted
original triangular relator is already null in the target. -/
theorem missing_face_null
    (hcap : ∀ a : X.CappedVertex, Subsingleton ((X.PuncturedCap f₀).EdgeLoopClass a)) :
    (X.PuncturedSheet f₀).evalMappedWord Y vm g.dart (X.faceWord f₀)
      ((X.restrict_walk_iff _).mpr (X.faceWord_walk f₀)) =
      WordClass.id (vm (X.start (X.boundary f₀ 0))) :=
  C.all_loops_null hcap _

end CapLegs

/-- Actual degree-one paths joining boundary vertices in one component. -/
theorem boundary_component_walk (v w : X.BoundaryVertex)
    (h : X.component v = X.component w) :
    ∃ p : List (Dart E), (X.PuncturedSheet f₀).Walk v.1 w.1 p ∧
      ∀ d ∈ p, X.degree d.1 = 1 := by
  have H : Relation.EqvGen X.boundaryAdj v w := Quotient.exact h
  clear h
  induction H with
  | rel v w h =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact ⟨[(e.1,false)],Walk.single (X:=X.PuncturedSheet f₀) (e.1,false),
      fun d hd => by rw [List.mem_singleton.mp hd]; exact e.2⟩
  | refl v => exact ⟨[],.nil _,by simp⟩
  | symm v w h ih =>
    obtain ⟨p,hp,hi⟩ := ih
    refine ⟨reverseWord p,Walk.reverse _ hp,?_⟩
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact hi e (List.mem_reverse.mp he)
  | trans v w z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨p,hp,hi⟩ := ih₁
    obtain ⟨q,hq,hj⟩ := ih₂
    exact ⟨p++q,hp.append hq,fun d hd => (List.mem_append.mp hd).elim (hi d) (hj d)⟩

variable {g : (X.PuncturedSheet f₀).VertexWordMorphism Y vm}

/-- Every directed loop following actual degree-one edges maps to the
identity in the target. -/
def BoundaryMapsNull : Prop :=
    ∀ (a : V) (w : List (Dart E)) (h : (X.PuncturedSheet f₀).Walk a a w),
      (∀ d ∈ w, X.degree d.1 = 1) →
      (X.PuncturedSheet f₀).evalMappedWord Y vm g.dart w h = WordClass.id (vm a)

theorem mapped_boundary_path_unique (hn : BoundaryMapsNull (g:=g))
    {a b : V} {u v : List (Dart E)}
    (hu : (X.PuncturedSheet f₀).Walk a b u) (hv : (X.PuncturedSheet f₀).Walk a b v)
    (hi : ∀ d ∈ u, X.degree d.1 = 1) (hj : ∀ d ∈ v, X.degree d.1 = 1) :
    g.mapClass (WordClass.mk hu) = g.mapClass (WordClass.mk hv) := by
  have hw := hu.append (Walk.reverse _ hv)
  have hfree : ∀ d ∈ u ++ reverseWord v, X.degree d.1 = 1 := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact hi d h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact hj e (List.mem_reverse.mp he)
  have H : g.mapClass ((WordClass.mk hu).comp (WordClass.mk hv).inv) = WordClass.id (vm a) :=
    hn a _ hw hfree
  rw [g.mapClass_comp,g.mapClass_inv] at H
  have hh := congrArg (fun t => t.comp (g.mapClass (WordClass.mk hv))) H
  rw [WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id,WordClass.id_comp] at hh
  exact hh


/-- The coherent root paths are constructed from actual nullity of all
boundary walks, not assumed independently. -/
noncomputable def CapLegs.ofNull (hn : BoundaryMapsNull (g:=g)) : X.CapLegs Y vm f₀ g := by
  let rep : X.BoundaryComponent → X.BoundaryVertex := fun c => Classical.choose (Quotient.exists_rep c)
  have hrep (c : X.BoundaryComponent) : X.component (rep c) = c :=
    Classical.choose_spec (Quotient.exists_rep c)
  have hpath (v : X.BoundaryVertex) :
      ∃ w : List (Dart E), (X.PuncturedSheet f₀).Walk v.1 (rep (X.component v)).1 w ∧
        ∀ d ∈ w, X.degree d.1 = 1 :=
    boundary_component_walk v (rep (X.component v)) (hrep _).symm
  let word (v : X.BoundaryVertex) := Classical.choose (hpath v)
  have hwalk (v : X.BoundaryVertex) :
    (X.PuncturedSheet f₀).Walk v.1 (rep (X.component v)).1 (word v) :=
    (Classical.choose_spec (hpath v)).1
  have hf (v : X.BoundaryVertex) : ∀ d ∈ word v, X.degree d.1 = 1 :=
    (Classical.choose_spec (hpath v)).2
  refine ⟨fun c => vm (rep c).1,fun v => g.mapClass (WordClass.mk (hwalk v)),?_⟩
  intro e
  let a := X.boundaryEndpoint e false
  let b := X.boundaryEndpoint e true
  have hroot : (rep (X.component b)).1 = (rep (X.component a)).1 :=
    congrArg (fun c => (rep c).1) (X.component_edge e).symm
  have haux {a b c : V} (hbc : b = c) {u v : List (Dart E)}
      (hu : (X.PuncturedSheet f₀).Walk a b u) (hv : (X.PuncturedSheet f₀).Walk a c v)
      (hi : ∀ d ∈ u, X.degree d.1 = 1) (hj : ∀ d ∈ v, X.degree d.1 = 1) :
      HEq (g.mapClass (WordClass.mk hu)) (g.mapClass (WordClass.mk hv)) := by
    subst c
    exact heq_of_eq (mapped_boundary_path_unique hn hu hv hi hj)
  have h := haux hroot ((Walk.single (X:=X.PuncturedSheet f₀) (e.1,false)).append (hwalk b))
    (hwalk a) (by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · rw [List.mem_singleton.mp h]; exact e.2
      · exact hf b d h) (hf a)
  have hh : g.mapClass (WordClass.mk
      ((Walk.single (X:=X.PuncturedSheet f₀) (e.1,false)).append (hwalk b))) =
      (g.dart (e.1,false)).comp (g.mapClass (WordClass.mk (hwalk b))) :=
    (g.mapClass_comp (WordClass.ofDart (e.1,false)) (WordClass.mk (hwalk b))).trans
      (congrArg (fun t : Y.WordClass (vm a.1) (vm b.1) => t.comp (g.mapClass (WordClass.mk (hwalk b)))) (g.mapClass_ofDart (e.1,false)))
  exact (heq_of_eq hh.symm).trans h

/-- Actual redundant-face theorem: null boundary attachments and triviality
of the capped puncture imply the missing face relation already holds. -/
theorem missing_sheet_face_null (hn : BoundaryMapsNull (g:=g))
    (hcap : ∀ a : X.CappedVertex, Subsingleton ((X.PuncturedCap f₀).EdgeLoopClass a)) :
    (X.PuncturedSheet f₀).evalMappedWord Y vm g.dart (X.faceWord f₀)
      ((X.restrict_walk_iff _).mpr (X.faceWord_walk f₀)) =
      WordClass.id (vm (X.start (X.boundary f₀ 0))) :=
  (CapLegs.ofNull hn).missing_face_null hcap

section GenusZero
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
variable [Fintype V] [Fintype E]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance : Fintype X.BoundaryComponent := Fintype.ofFinite _

/-- Main geometric redundancy step: any actual genus-zero sheet has a
redundant missing face in a target where all its boundary loops map to
the identity. All degree and Euler data refer to actual cells. -/
theorem genusZero_missing_face_null
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (hg : X.GraphConnected) (hdual : X.DualConnected)
    (hχ : X.chi + (Fintype.card X.BoundaryComponent : ℤ) = 2)
    (hn : BoundaryMapsNull (g:=g)) :
    (X.PuncturedSheet f₀).evalMappedWord Y vm g.dart (X.faceWord f₀)
      ((X.restrict_walk_iff _).mpr (X.faceWord_walk f₀)) =
      WordClass.id (vm (X.start (X.boundary f₀ 0))) :=
  missing_sheet_face_null hn
    (X.capped_puncture_trivial he hv hd hc hg hdual hχ (.inl f₀))

end GenusZero
end TriComplex
end RandomThresholds

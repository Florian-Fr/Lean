import RandomThresholds.TopologyBoundaryNoBridge

/-! Actual map from a punctured capped sheet into any triangular target.
A coherent family of boundary root paths precisely witnesses the nullity
of the boundary attachments. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F W D H : Type*} (X : TriComplex V E F) [Fintype F]
variable (Y : TriComplex W D H) (vm : V → W) (e₀ : X.BoundaryEdge)

abbrev MissingCap := X.capped.restrictFaces {f | f ≠ .inr e₀}

/-- An attachment-null path system in the target, with the winding
compatibility tested on every actual boundary edge. -/
structure PartialCapLegs (g : X.VertexWordMorphism Y vm) where
  center : X.BoundaryComponent → W
  leg : ∀ v : X.BoundaryVertex, Y.WordClass (vm v.1) (center (X.component v))
  coherent : ∀ e : X.BoundaryEdge, e ≠ e₀ →
    HEq ((g.dart (e.1,false)).comp (leg (X.boundaryEndpoint e true)))
      (leg (X.boundaryEndpoint e false))

variable {X Y vm e₀}

namespace PartialCapLegs
variable {g : X.VertexWordMorphism Y vm} (C : X.PartialCapLegs Y vm e₀ g)

def vertex : X.CappedVertex → W
  | .inl v => vm v
  | .inr c => C.center c

def dart : ∀ d : Dart X.CappedEdge,
    Y.WordClass (C.vertex ((X.MissingCap e₀).start d)) (C.vertex ((X.MissingCap e₀).finish d))
  | (.inl e,b) => g.dart (e,b)
  | (.inr v,false) => C.leg v
  | (.inr v,true) => (C.leg v).inv

theorem spur (d : Dart X.CappedEdge) :
    (X.MissingCap e₀).evalMappedWord Y C.vertex C.dart [d,d.rev]
      (Walk.spur (X:=X.MissingCap e₀) d) = WordClass.id (C.vertex (X.capped.start d)) := by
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
theorem cap_triangle (e : X.BoundaryEdge) (hne : e ≠ e₀) :
    (X.MissingCap e₀).evalMappedWord Y C.vertex C.dart
      ((X.MissingCap e₀).faceWord ⟨.inr e,by simpa using hne⟩)
      ((X.MissingCap e₀).faceWord_walk ⟨.inr e,by simpa using hne⟩) =
      WordClass.id (vm (X.endpoint e.1 false)) := by
  have h := C.coherent e hne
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
  rw [(X.MissingCap e₀).evalMappedFace_eq Y C.vertex C.dart]
  have h0 := (X.MissingCap e₀).evalMappedSide_heq Y C.vertex C.dart
    ⟨Sum.inr e,by simpa using hne⟩ 0
  have h1 := (X.MissingCap e₀).evalMappedSide_heq Y C.vertex C.dart
    ⟨Sum.inr e,by simpa using hne⟩ 1
  have h2 := (X.MissingCap e₀).evalMappedSide_heq Y C.vertex C.dart
    ⟨Sum.inr e,by simpa using hne⟩ 2
  -- The middle side ends at the start-cap component chosen by side two.
  have h0' : (X.MissingCap e₀).evalMappedSide Y C.vertex C.dart
    ⟨Sum.inr e,by simpa using hne⟩ 0 = u := eq_of_heq h0
  have h2' : (X.MissingCap e₀).evalMappedSide Y C.vertex C.dart
    ⟨Sum.inr e,by simpa using hne⟩ 2 = s.inv := eq_of_heq h2
  rw [h0',h2']
  have h3 : (X.MissingCap e₀).evalMappedSide Y C.vertex C.dart
    ⟨Sum.inr e,by simpa using hne⟩ 1 = hz ▸ r := by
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
    (h : X.Walk a b w) :
    (X.MissingCap e₀).Walk (.inl a) (.inl b) (w.map (fun d => (Sum.inl d.1,d.2))) := by
  induction h with
  | nil => exact .nil _
  | cons d h ih => exact .cons (Sum.inl d.1,d.2) ih

theorem evalOld {a b : V} {w : List (Dart E)}
    (h : X.Walk a b w) :
    (X.MissingCap e₀).evalMappedWord Y C.vertex C.dart
      (w.map (fun d => (Sum.inl d.1,d.2))) (oldWalk h) =
    X.evalMappedWord Y vm g.dart w h := by
  induction h with
  | nil => rfl
  | cons d h ih =>
    change (C.dart (Sum.inl d.1,d.2)).comp
      ((X.MissingCap e₀).evalMappedWord Y C.vertex C.dart _ (oldWalk h)) =
      (g.dart d).comp (X.evalMappedWord Y vm g.dart _ h)
    exact congrArg (fun p => (g.dart d).comp p) ih

/-- The genuine punctured-cap word map extends the original punctured
sheet map, respecting every attached triangular cap relation. -/
def extend : (X.MissingCap e₀).VertexWordMorphism Y C.vertex where
  dart := C.dart
  spur := C.spur
  triangle := by
    rintro ⟨f,hf⟩
    cases f with
    | inl f =>
      have H := C.evalOld (X.faceWord_walk f)
      exact H.trans (g.triangle f)
    | inr e => exact C.cap_triangle e (fun h => hf (congrArg Sum.inr h))

include C in
/-- The missing cap triangle in a trivial punctured capped sheet forces
coherence on the distinguished actual boundary edge. -/
theorem distinguished_coherence
    (hcap : Subsingleton ((X.MissingCap e₀).EdgeLoopClass (.inl (X.endpoint e₀.1 false)))) :
    HEq ((g.dart (e₀.1,false)).comp (C.leg (X.boundaryEndpoint e₀ true)))
      (C.leg (X.boundaryEndpoint e₀ false)) := by
  let Z := X.MissingCap e₀
  let a := vm (X.endpoint e₀.1 false)
  let b := vm (X.endpoint e₀.1 true)
  let z := C.center (X.component (X.boundaryEndpoint e₀ true))
  let z' := C.center (X.component (X.boundaryEndpoint e₀ false))
  have hz : z = z' := congrArg C.center (X.component_edge e₀).symm
  let u : Y.WordClass a b := g.dart (e₀.1,false)
  let r : Y.WordClass b z := C.leg (X.boundaryEndpoint e₀ true)
  let s : Y.WordClass a z' := C.leg (X.boundaryEndpoint e₀ false)
  let f : X.CappedFace := .inr e₀
  let w := X.capped.faceWord f
  let hwalk : Z.Walk (.inl (X.endpoint e₀.1 false)) (.inl (X.endpoint e₀.1 false)) w :=
    (X.capped.restrict_walk_iff _).mpr (X.capped.faceWord_walk f)
  have H : WordClass.mk hwalk = WordClass.id (X:=Z) (.inl (X.endpoint e₀.1 false)) :=
    (Z.loopWordEquiv _).symm.injective (hcap.elim _ _)
  have H' := congrArg (C.extend.mapClass (a:=.inl (X.endpoint e₀.1 false))
      (b:=.inl (X.endpoint e₀.1 false))) H
  rw [VertexWordMorphism.mapClass_mk,VertexWordMorphism.mapClass_id] at H'
  have H'' : X.capped.evalMappedWord Y C.vertex C.dart w (X.capped.faceWord_walk f) =
      WordClass.id a := by
    -- The evaluators depend only on the graph, and the three edges are identical.
    exact H'
  rw [X.capped.evalMappedFace_eq Y C.vertex C.dart] at H''
  have h0 := X.capped.evalMappedSide_heq Y C.vertex C.dart f 0
  have h1 := X.capped.evalMappedSide_heq Y C.vertex C.dart f 1
  have h2 := X.capped.evalMappedSide_heq Y C.vertex C.dart f 2
  have h0' : X.capped.evalMappedSide Y C.vertex C.dart f 0 = u := eq_of_heq h0
  have h2' : X.capped.evalMappedSide Y C.vertex C.dart f 2 = s.inv := eq_of_heq h2
  rw [h0',h2'] at H''
  have h3 : X.capped.evalMappedSide Y C.vertex C.dart f 1 = (hz ▸ r : Y.WordClass b z') := by
    apply eq_of_heq
    have ht : HEq (hz ▸ r : Y.WordClass b z') r := eqRec_heq hz r
    exact h1.trans ht.symm
  rw [h3] at H''
  have T := congrArg (fun w => w.comp s) H''
  have T' : u.comp (hz ▸ r) = s := by
    calc
      _ = (u.comp (hz ▸ r)).comp (WordClass.id z') := (WordClass.comp_id _).symm
      _ = (u.comp (hz ▸ r)).comp (s.inv.comp s) := congrArg _ (WordClass.inv_comp s).symm
      _ = ((u.comp (hz ▸ r)).comp s.inv).comp s := (WordClass.comp_assoc _ _ _).symm
      _ = (WordClass.id a).comp s := T
      _ = s := WordClass.id_comp _
  have haux (z z' : W) (hz : z = z') (r : Y.WordClass b z)
      (s : Y.WordClass a z') (H : u.comp (hz ▸ r) = s) : HEq (u.comp r) s := by
    subst z'
    exact heq_of_eq H
  exact haux z z' hz r s T'

end PartialCapLegs

variable {g : X.VertexWordMorphism Y vm}

/-- Every directed loop following actual degree-one edges maps to the
identity in the target. -/
def BoundaryAwayMapsNull (e₀ : X.BoundaryEdge) : Prop :=
    ∀ (a : V) (w : List (Dart E)) (h : X.Walk a a w),
      (∀ d ∈ w, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1) →
      X.evalMappedWord Y vm g.dart w h = WordClass.id (vm a)

theorem mapped_boundaryAway_path_unique (hn : BoundaryAwayMapsNull (g:=g) e₀)
    {a b : V} {u v : List (Dart E)}
    (hu : X.Walk a b u) (hv : X.Walk a b v)
    (hi : ∀ d ∈ u, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1) (hj : ∀ d ∈ v, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1) :
    g.mapClass (WordClass.mk hu) = g.mapClass (WordClass.mk hv) := by
  have hw := hu.append (Walk.reverse _ hv)
  have hfree : ∀ d ∈ u ++ reverseWord v, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1 := by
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


open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces in
/-- The coherent root paths are constructed from actual nullity of all
boundary walks, not assumed independently. -/
noncomputable def PartialCapLegs.ofNullAway [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (he' : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv' : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd' : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc' : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (hn : BoundaryAwayMapsNull (g:=g) e₀) : X.PartialCapLegs Y vm e₀ g := by
  let rep : X.BoundaryComponent → X.BoundaryVertex := fun c => Classical.choose (Quotient.exists_rep c)
  have hrep (c : X.BoundaryComponent) : X.component (rep c) = c :=
    Classical.choose_spec (Quotient.exists_rep c)
  have hpath (v : X.BoundaryVertex) :
      ∃ w : List (Dart E), X.Walk v.1 (rep (X.component v)).1 w ∧
        ∀ d ∈ w, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1 :=
    X.boundaryAway_walk e₀ v (rep (X.component v))
      (X.boundaryAway_of_component he' hv' hd' hc' e₀ v (rep (X.component v)) (hrep _).symm)
  let word (v : X.BoundaryVertex) := Classical.choose (hpath v)
  have hwalk (v : X.BoundaryVertex) :
    X.Walk v.1 (rep (X.component v)).1 (word v) :=
    (Classical.choose_spec (hpath v)).1
  have hf (v : X.BoundaryVertex) : ∀ d ∈ word v, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1 :=
    (Classical.choose_spec (hpath v)).2
  refine ⟨fun c => vm (rep c).1,fun v => g.mapClass (WordClass.mk (hwalk v)),?_⟩
  intro e hne
  let a := X.boundaryEndpoint e false
  let b := X.boundaryEndpoint e true
  have hroot : (rep (X.component b)).1 = (rep (X.component a)).1 :=
    congrArg (fun c => (rep c).1) (X.component_edge e).symm
  have haux {a b c : V} (hbc : b = c) {u v : List (Dart E)}
      (hu : X.Walk a b u) (hv : X.Walk a c v)
      (hi : ∀ d ∈ u, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1) (hj : ∀ d ∈ v, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1) :
      HEq (g.mapClass (WordClass.mk hu)) (g.mapClass (WordClass.mk hv)) := by
    subst c
    exact heq_of_eq (mapped_boundaryAway_path_unique hn hu hv hi hj)
  have h := haux hroot ((Walk.single (X:=X) (e.1,false)).append (hwalk b))
    (hwalk a) (by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · rw [List.mem_singleton.mp h]; exact ⟨e.2,fun h => hne (Subtype.ext h)⟩
      · exact hf b d h) (hf a)
  have hh : g.mapClass (WordClass.mk
      ((Walk.single (X:=X) (e.1,false)).append (hwalk b))) =
      (g.dart (e.1,false)).comp (g.mapClass (WordClass.mk (hwalk b))) :=
    (g.mapClass_comp (WordClass.ofDart (e.1,false)) (WordClass.mk (hwalk b))).trans
      (congrArg (fun t : Y.WordClass (vm a.1) (vm b.1) => t.comp (g.mapClass (WordClass.mk (hwalk b)))) (g.mapClass_ofDart (e.1,false)))
  exact (heq_of_eq hh.symm).trans h


namespace PartialCapLegs
variable (C : X.PartialCapLegs Y vm e₀ g)

/-- A tagged leg remembers its target endpoint, so coherence and
concatenation use ordinary equality of dependent pairs. -/
def tagged (v : X.BoundaryVertex) : Σ z : W, Y.WordClass (vm v.1) z :=
  ⟨C.center (X.component v),C.leg v⟩

def prepend {a b : W} (u : Y.WordClass a b) (p : Σ z : W, Y.WordClass b z) :
    Σ z : W, Y.WordClass a z := ⟨p.1,u.comp p.2⟩

theorem prepend_comp {a b c : W} (u : Y.WordClass a b) (v : Y.WordClass b c)
    (p : Σ z : W, Y.WordClass c z) :
    prepend (u.comp v) p = prepend u (prepend v p) := by
  exact Sigma.ext rfl (heq_of_eq (WordClass.comp_assoc _ _ _))

theorem prepend_id {a : W} (p : Σ z : W, Y.WordClass a z) :
    prepend (WordClass.id a) p = p :=
  Sigma.ext rfl (heq_of_eq (WordClass.id_comp _))

theorem tagged_coherence_forward (h₀ :
    HEq ((g.dart (e₀.1,false)).comp (C.leg (X.boundaryEndpoint e₀ true)))
      (C.leg (X.boundaryEndpoint e₀ false))) (e : X.BoundaryEdge) :
    prepend (g.dart (e.1,false)) (C.tagged (X.boundaryEndpoint e true)) =
      C.tagged (X.boundaryEndpoint e false) := by
  classical
  have H := if h : e = e₀ then h ▸ h₀ else C.coherent e h
  exact Sigma.ext (congrArg C.center (X.component_edge e).symm) H

theorem tagged_coherence_reverse (h₀ :
    HEq ((g.dart (e₀.1,false)).comp (C.leg (X.boundaryEndpoint e₀ true)))
      (C.leg (X.boundaryEndpoint e₀ false))) (e : X.BoundaryEdge) :
    prepend (g.dart (e.1,true)) (C.tagged (X.boundaryEndpoint e false)) =
      C.tagged (X.boundaryEndpoint e true) := by
  have H := congrArg (prepend (g.dart (e.1,true))) (C.tagged_coherence_forward h₀ e)
  have H' := (prepend_comp (g.dart (e.1,true)) (g.dart (e.1,false))
    (C.tagged (X.boundaryEndpoint e true))).trans H
  have hsp := g.spur (e.1,true)
  change (g.dart (e.1,true)).comp ((g.dart (e.1,false)).comp (WordClass.id _)) = _ at hsp
  rw [WordClass.comp_id] at hsp
  have H'' := (congrArg (fun t : Y.WordClass (vm (X.endpoint e.1 true)) (vm (X.endpoint e.1 true)) =>
    prepend t (C.tagged (X.boundaryEndpoint e true))) hsp).symm.trans H'
  exact H''.symm.trans (prepend_id _)

theorem tagged_path_coherence (h₀ :
    HEq ((g.dart (e₀.1,false)).comp (C.leg (X.boundaryEndpoint e₀ true)))
      (C.leg (X.boundaryEndpoint e₀ false))) {a b : V} {w : List (Dart E)}
    (h : X.Walk a b w) (hf : ∀ d ∈ w, X.degree d.1 = 1)
    (ha : ∃ e : X.BoundaryEdge, ∃ b, X.endpoint e.1 b = a)
    (hb : ∃ e : X.BoundaryEdge, ∃ b', X.endpoint e.1 b' = b) :
    prepend (g.mapClass (WordClass.mk h)) (C.tagged ⟨b,hb⟩) = C.tagged ⟨a,ha⟩ := by
  induction h with
  | nil => exact prepend_id _
  | cons d h ih =>
    have hd := hf d (by simp)
    let e : X.BoundaryEdge := ⟨d.1,hd⟩
    have hmid : ∃ e : X.BoundaryEdge, ∃ b, X.endpoint e.1 b = X.finish d :=
      ⟨e,!d.2,rfl⟩
    have H := ih (fun k hk => hf k (by simp [hk])) hmid hb
    have hcomp : g.mapClass (WordClass.mk (Walk.cons d h)) =
      (g.dart d).comp (g.mapClass (WordClass.mk h)) := rfl
    rw [hcomp,prepend_comp,H]
    rcases d with ⟨e',b⟩
    cases b
    · exact C.tagged_coherence_forward h₀ e
    · exact C.tagged_coherence_reverse h₀ e

/-- Once the missing edge is coherent, every actual boundary loop maps
to the identity, even arbitrary repeated-edge walks. -/
theorem all_boundary_null (h₀ :
    HEq ((g.dart (e₀.1,false)).comp (C.leg (X.boundaryEndpoint e₀ true)))
      (C.leg (X.boundaryEndpoint e₀ false))) (a : V) (w : List (Dart E))
    (h : X.Walk a a w) (hf : ∀ d ∈ w, X.degree d.1 = 1) :
    X.evalMappedWord Y vm g.dart w h = WordClass.id (vm a) := by
  cases w with
  | nil =>
    have hw : h = Walk.nil a := Subsingleton.elim _ _
    subst hw
    rfl
  | cons d w =>
    have hd := (Walk.cons_data X h).1
    have ha : ∃ e : X.BoundaryEdge, ∃ b, X.endpoint e.1 b = a :=
      ⟨⟨d.1,hf d (by simp)⟩,d.2,hd⟩
    have H := C.tagged_path_coherence h₀ h hf ha ha
    have H' : (g.mapClass (WordClass.mk h)).comp (C.leg ⟨a,ha⟩) = C.leg ⟨a,ha⟩ :=
      eq_of_heq (Sigma.ext_iff.mp H).2
    have H'' := congrArg (fun t => t.comp (C.leg ⟨a,ha⟩).inv) H'
    rw [WordClass.comp_assoc,WordClass.comp_inv,WordClass.comp_id] at H''
    exact H''

end PartialCapLegs

section GenusZero
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
variable [Fintype V] [Fintype E]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance : Fintype X.BoundaryComponent := Fintype.ofFinite _

/-- One-copy genus-zero winding kill: all boundary paths avoiding a
distinguished actual side contract in the target. Then all boundary
loops contract, using the punctured cap, not any winding convention. -/
theorem single_boundary_edge_genus_zero_kill
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (hg : X.GraphConnected) (hdual : X.DualConnected)
    (hχ : X.chi + (Fintype.card X.BoundaryComponent : ℤ) = 2)
    (hn : BoundaryAwayMapsNull (g:=g) e₀)
    (a : V) (w : List (Dart E)) (h : X.Walk a a w)
    (hf : ∀ d ∈ w, X.degree d.1 = 1) :
    X.evalMappedWord Y vm g.dart w h = WordClass.id (vm a) := by
  let C := PartialCapLegs.ofNullAway he hv hd hc hn
  exact C.all_boundary_null
    (C.distinguished_coherence (X.capped_puncture_trivial he hv hd hc hg hdual hχ
      (.inr e₀) (.inl (X.endpoint e₀.1 false)))) a w h hf

end GenusZero
end TriComplex
end RandomThresholds

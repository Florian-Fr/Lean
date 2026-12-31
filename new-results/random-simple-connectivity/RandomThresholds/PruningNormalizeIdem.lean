import RandomThresholds.PruningFaceSwapVoltage

/-! Vertex-link normalization is idempotent, including restriction to
an actual connected component of the normalized triangular multigraph.
This is the exact bridge to the degree-two surface classification. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
variable {V E F : Type*} (X : TriComplex V E F)

/-- Link equivalence is insensitive to the vertex labels: actual
triangle boundaries and dart germs are unchanged by normalization. -/
theorem normalize_linkSetoid_eq : X.normalize.linkSetoid = X.linkSetoid := rfl

theorem normalProjection_inj_of_links
    (h : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    Function.Injective X.normalProjection := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ d =>
    induction b using Quotient.inductionOn with
    | _ e =>
      exact Quotient.sound (h d e hab)

/-- An already normalized regular complex is exactly isomorphic to its
own normalized copy. -/
noncomputable def normalizeRelabel
    (hlinks : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hinc : ∀ v : V, ∃ d : Dart E, X.start d = v) :
    X.normalize.CellRelabel X where
  vertex := Equiv.ofBijective X.normalProjection
    ⟨X.normalProjection_inj_of_links hlinks,X.normalProjection_surjective hinc⟩
  edge := Equiv.refl _
  face := Equiv.refl _
  endpoints _ _ := rfl
  boundaries _ _ := rfl

theorem normalize_connected_links (d e : Dart E) (h : X.normalize.start d = X.normalize.start e) :
    X.normalize.linkSetoid.r d e := Quotient.exact h

theorem normalize_every_vertex_incident (v : X.NormalVertex) :
    ∃ d : Dart E, X.normalize.start d = v := by
  induction v using Quotient.inductionOn with
  | _ d => exact ⟨d,rfl⟩

variable (c : X.normalize.GraphComponent)

abbrev NormComponent := X.normalize.componentComplex c

def componentDart (d : Dart E) (hd : X.normalize.componentEdge d.1 = c) :
    Dart (X.normalize.ComponentE c) := (⟨d.1,hd⟩,d.2)

/-- All original link-equivalent germs in a normalized component
remain link-equivalent when actual cells are restricted to that
component. -/
theorem component_link_lift {d e : Dart E} (h : X.linkSetoid.r d e)
    (hd : X.normalize.componentEdge d.1 = c)
    (he : X.normalize.componentEdge e.1 = c) :
    (X.NormComponent c).linkSetoid.r (X.componentDart c d hd) (X.componentDart c e he) := by
  induction h with
  | refl d => exact Relation.EqvGen.refl _
  | rel d e h =>
    obtain ⟨f,i,hd',he'⟩ := h
    have hf : X.normalize.componentFace f = c := by
      rw [← X.normalize.component_side f i]
      exact (congrArg (fun d : Dart E => X.normalize.componentEdge d.1) hd').symm.trans hd
    apply Relation.EqvGen.rel
    refine ⟨⟨f,hf⟩,i,?_,?_⟩
    · have he' := congrArg (fun d : Dart E => d.1) hd'
      exact Prod.ext (Subtype.ext he') (congrArg (fun d : Dart E => d.2) hd')
    · exact Prod.ext (Subtype.ext (congrArg (fun d : Dart E => d.1) he')) (congrArg (fun d : Dart E => d.2) he')
  | symm _ _ h ih => exact Relation.EqvGen.symm _ _ (ih he hd)
  | trans d e f h₁ h₂ ih₁ ih₂ =>
    have hmid : X.normalize.componentEdge e.1 = c := by
      rw [← X.normalize.component_endpoint e.1 e.2]
      have hnorm : X.normalize.start d = X.normalize.start e := Quotient.sound h₁
      change X.normalize.componentVertex (X.normalize.start e) = c
      rw [← hnorm]
      exact (X.normalize.component_endpoint d.1 d.2).trans hd
    exact Relation.EqvGen.trans _ _ _ (ih₁ hd hmid) (ih₂ hmid he)

/-- Each actual normalized component already has connected vertex links. -/
theorem normComponent_connected_links
    (d e : Dart (X.normalize.ComponentE c))
    (h : (X.NormComponent c).start d = (X.NormComponent c).start e) :
    (X.NormComponent c).linkSetoid.r d e := by
  rcases d with ⟨⟨d,hd⟩,b⟩
  rcases e with ⟨⟨e,he⟩,t⟩
  have hh : X.normalize.start (d,b) = X.normalize.start (e,t) := congrArg Subtype.val h
  exact X.component_link_lift c (Quotient.exact hh) hd he

theorem normComponent_every_vertex_incident (v : X.normalize.ComponentV c) :
    ∃ d : Dart (X.normalize.ComponentE c), (X.NormComponent c).start d = v := by
  obtain ⟨d,hd⟩ := X.normalize_every_vertex_incident v.1
  have hmem : X.normalize.componentEdge d.1 = c := by
    rw [← X.normalize.component_endpoint d.1 d.2]
    exact (congrArg X.normalize.componentVertex hd).trans v.2
  exact ⟨X.componentDart c d hmem,Subtype.ext hd⟩

/-- Exact cell relabel of the twice-normalized actual component to the
once-normalized component, preserving all actual word groups. -/
noncomputable def normComponent_idem :
    (X.NormComponent c).normalize.CellRelabel (X.NormComponent c) :=
  (X.NormComponent c).normalizeRelabel (X.normComponent_connected_links c)
    (X.normComponent_every_vertex_incident c)

#print axioms normalizeRelabel
#print axioms normComponent_idem
end RandomThresholds.TriComplex

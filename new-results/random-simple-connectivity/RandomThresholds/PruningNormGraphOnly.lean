import RandomThresholds.PruningNormDual

/-! Actual graph-only normalized components have a single edge and
trivial loop group. No graph-only vertices are silently discarded. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph
variable {V E F : Type*} (X : TriComplex V E F)

def edgeIsolated (e : E) : Prop := ∀ f : F, ¬ X.incident e f

theorem isolated_germ_link {d e : Dart E} (h : X.linkSetoid.r d e)
    (hi : X.edgeIsolated d.1) : d = e := by
  have stronger : (X.edgeIsolated d.1 → d = e) ∧ (X.edgeIsolated e.1 → d = e) := by
    clear hi
    induction h with
    | refl _ => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | rel d e h =>
      obtain ⟨f,i,rfl,rfl⟩ := h
      exact ⟨fun hi => False.elim (hi f ⟨i,rfl⟩),fun hi => False.elim (hi f ⟨i+1,rfl⟩)⟩
    | symm _ _ _ ih => exact ⟨fun h => (ih.2 h).symm,fun h => (ih.1 h).symm⟩
    | trans d e f _ _ ih₁ ih₂ =>
      constructor
      · intro h
        have he := ih₁.1 h
        subst e
        exact ih₂.1 h
      · intro h
        have he := ih₂.2 h
        subst e
        exact ih₁.2 h
  exact stronger.1 hi

variable (c : X.normalize.GraphComponent)

theorem normGraphOnly_isolated (hn : IsEmpty (X.normalize.ComponentF c)) (e : X.normalize.ComponentE c) :
    X.edgeIsolated e.1 := by
  rintro f ⟨i,hi⟩
  have hf : X.normalize.componentFace f = c :=
    (X.normalize.component_side f i).symm.trans ((congrArg X.normalize.componentEdge hi).trans e.2)
  exact hn.false ⟨f,hf⟩

/-- Every vertex of a graph-only normalized component has exactly one
incident dart. -/
theorem normGraphOnly_unique_germ (hn : IsEmpty (X.normalize.ComponentF c))
    (d e : Dart (X.normalize.ComponentE c)) (h : (X.NormComponent c).start d = (X.NormComponent c).start e) :
    d = e := by
  have he : X.normalize.start (d.1.1,d.2) = X.normalize.start (e.1.1,e.2) :=
    congrArg Subtype.val h
  have hh := X.isolated_germ_link (Quotient.exact he) (X.normGraphOnly_isolated c hn d.1)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun d : Dart E => d.2) hh)

/-- A purely graph-only triangular complex with at most one possible
outgoing dart at every vertex has no nontrivial edge-word loops. -/
theorem singletonGerm_null (huniq : ∀ d e : Dart E, X.start d = X.start e → d = e)
    {b : V} {w : List (Dart E)} (hw : X.Walk b b w) : X.PathRel b b w [] := by
  induction hn : w.length using Nat.strong_induction_on generalizing b w with
  | ind n ih =>
    cases w with
    | nil => exact .refl (.nil _)
    | cons d w =>
      obtain ⟨hd,hp⟩ := Walk.cons_data X hw
      subst b
      cases w with
      | nil =>
        exact False.elim (X.start_ne_finish d (Walk.nil_eq X hp).symm)
      | cons e w =>
        obtain ⟨he,hrest⟩ := Walk.cons_data X hp
        have hd : e = d.rev := huniq e d.rev (he.trans (X.start_rev d).symm)
        subst e
        rw [X.finish_rev] at hrest
        have htail := ih w.length (by simp at hn; omega) hrest rfl
        have h := PathRel.append (PathRel.spur (X := X) d) htail
        simpa only [List.nil_append,List.cons_append] using h

theorem normGraphOnly_word_subsingleton (hn : IsEmpty (X.normalize.ComponentF c))
    (b : X.normalize.ComponentV c) : Subsingleton ((X.NormComponent c).WordClass b b) := by
  refine ⟨fun u v => ?_⟩
  have h (q : (X.NormComponent c).WordClass b b) : q = WordClass.id b := by
    induction q using Quotient.inductionOn with
    | _ q => exact WordClass.sound ((X.NormComponent c).singletonGerm_null
        (X.normGraphOnly_unique_germ c hn) q.2)
  exact (h u).trans (h v).symm

theorem singletonGerm_walk_ends (huniq : ∀ d e : Dart E, X.start d = X.start e → d = e)
    (d : Dart E) {u v : V} {w : List (Dart E)} (hw : X.Walk u v w)
    (hu : u = X.start d ∨ u = X.finish d) :
    v = X.start d ∨ v = X.finish d := by
  induction hw with
  | nil => exact hu
  | cons e h ih =>
    apply ih
    rcases hu with hu|hu
    · have he := huniq e d hu
      exact Or.inr (congrArg X.finish he)
    · have he := huniq e d.rev (hu.trans (X.start_rev d).symm)
      exact Or.inl ((congrArg X.finish he).trans (X.finish_rev d))

/-- Graph-only normalization components contain exactly the two
endpoints of one edge. -/
theorem normGraphOnly_two_vertices (hn : IsEmpty (X.normalize.ComponentF c)) :
    Nonempty (X.normalize.ComponentV c ≃ Bool) := by
  let Y := X.NormComponent c
  obtain ⟨v⟩ := X.normalize.component_nonempty c
  obtain ⟨d,hd⟩ := X.normComponent_every_vertex_incident c v
  have hsurj : Function.Surjective (fun b : Bool => if b then Y.finish d else Y.start d) := by
    intro u
    obtain ⟨w,hw⟩ := X.normalize.component_connected c (Y.start d) u
    rcases Y.singletonGerm_walk_ends (X.normGraphOnly_unique_germ c hn) d hw (Or.inl rfl) with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  have hinj : Function.Injective (fun b : Bool => if b then Y.finish d else Y.start d) := by
    intro b t h
    cases b <;> cases t <;> first | rfl |
      exact False.elim (Y.start_ne_finish d h) | exact False.elim (Y.start_ne_finish d h.symm)
  exact ⟨(Equiv.ofBijective _ ⟨hinj,hsurj⟩).symm⟩

#print axioms normGraphOnly_two_vertices
#print axioms normGraphOnly_unique_germ
#print axioms normGraphOnly_word_subsingleton
end RandomThresholds.TriComplex

import RandomThresholds.LocalGlobalSeparatedSupport
import RandomThresholds.LocalGlobalProtectedFreeEdge

/-! Actual minimal supports have no unused graph-only edge, and every
nonempty dual component contains an edge of the original word. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {S : FaceState X.incident}

def flattenNullState (T : FaceState (stateComplex X S).incident) : FaceState X.incident where
  edges := T.edges.image Subtype.val
  faces := T.faces.image Subtype.val
  closed f hf e he := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    let k : StateEdge X S := ⟨e,S.closed g.1 g.2 e he⟩
    exact Finset.mem_image.mpr ⟨k,T.closed g hg k ((state_incident_iff X S k g).mpr he),rfl⟩

noncomputable def flattenNullState_relabel (T : FaceState (stateComplex X S).incident) :
    (stateComplex (stateComplex X S) T).CellRelabel (stateComplex X (flattenNullState T)) := by
  classical
  let e : StateEdge (stateComplex X S) T ≃ StateEdge X (flattenNullState T) :=
    Equiv.ofBijective (fun e => ⟨e.1.1,Finset.mem_image.mpr ⟨e.1,e.2,rfl⟩⟩) ⟨
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun e : StateEdge X (flattenNullState T) => e.1) h)),
      fun e => by
        obtain ⟨k,hk,h⟩ := Finset.mem_image.mp e.2
        exact ⟨⟨k,hk⟩,Subtype.ext h⟩⟩
  let f : StateFace (stateComplex X S) T ≃ StateFace X (flattenNullState T) :=
    Equiv.ofBijective (fun f => ⟨f.1.1,Finset.mem_image.mpr ⟨f.1,f.2,rfl⟩⟩) ⟨
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun f : StateFace X (flattenNullState T) => f.1) h)),
      fun f => by
        obtain ⟨k,hk,h⟩ := Finset.mem_image.mp f.2
        exact ⟨⟨k,hk⟩,Subtype.ext h⟩⟩
  exact ⟨Equiv.refl _,e,f,fun _ _ => rfl,fun _ _ => rfl⟩

theorem flattenNullState_edges (T : FaceState (stateComplex X S).incident) :
    (flattenNullState T).edges.card = T.edges.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

theorem flattenNullState_faces (T : FaceState (stateComplex X S).incident) :
    (flattenNullState T).faces.card = T.faces.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]

theorem flattenNullState_null {a : V} {q : List (Dart (StateEdge X S))}
    {T : FaceState (stateComplex X S).incident}
    (h : NullSupportingState (stateComplex X S) a q T) :
    NullSupportingState X a (q.map (stateCellMap X S).dart) (flattenNullState T) := by
  obtain ⟨z,hz,heq⟩ := h
  let R := flattenNullState_relabel T
  refine ⟨z.map R.dart,?_,?_⟩
  · simpa [R,flattenNullState_relabel] using R.mapPathRel hz
  · rw [← heq,List.map_map,List.map_map]
    rfl

/-- Every separated proper substate containing the literal word fails to
be a minimum support. This includes disconnected ambient states. -/
theorem MinimalNullState.separated_full {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) (T : FaceState (stateComplex X S).incident)
    (sep : ∀ f ∉ T.faces, ∀ i, ((stateComplex X S).boundary f i).1 ∉ T.edges)
    (hkeep : ∀ d : Dart (StateEdge X S), (stateCellMap X S).dart d ∈ w → d.1 ∈ T.edges) :
    T.faces = Finset.univ ∧ T.edges = Finset.univ := by
  classical
  obtain ⟨q,hq,heq⟩ := H.null
  have hnull := separated_null_support (stateComplex X S) T a sep hq
    (fun d hd => hkeep d (heq ▸ List.mem_map.mpr ⟨d,hd,rfl⟩))
  have hn := flattenNullState_null hnull
  rw [heq] at hn
  have Hf := H.faces_min _ hn
  rw [flattenNullState_faces] at Hf
  have hF : T.faces = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa using Hf
  have hfc : (flattenNullState T).faces.card = S.faces.card := by
    rw [flattenNullState_faces,hF,Finset.card_univ,Fintype.card_coe]
  have He := H.edges_min _ hn hfc
  rw [flattenNullState_edges] at He
  exact ⟨hF,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using He)⟩

/-- Graph-only edges in a minimal null support are actual traversed edges. -/
theorem MinimalNullState.graphEdge_used {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) (e : StateEdge X S)
    (he : ∀ f, ¬ (stateComplex X S).incident e f) :
    ∃ d ∈ w, d.1 = e.1 := by
  classical
  by_contra h
  let T : FaceState (stateComplex X S).incident :=
    { edges := Finset.univ.erase e
      faces := Finset.univ
      closed := fun f _ g hg => Finset.mem_erase.mpr
        ⟨fun h => he f (h ▸ hg),Finset.mem_univ _⟩ }
  have hT := H.separated_full T (by simp [T]) (by
    intro d hd
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro hh
    exact h ⟨(stateCellMap X S).dart d,hd,congrArg Subtype.val hh⟩)
  have hm : e ∈ T.edges := hT.2.symm ▸ Finset.mem_univ e
  exact (Finset.mem_erase.mp hm).1 rfl

/-- The actual pure dual component containing a face. -/
def faceReach (f g : StateFace X S) : Prop :=
  Relation.EqvGen (stateComplex X S).FaceAdj f g

def inPureComponent (f : StateFace X S) (e : StateEdge X S) : Prop :=
  ∃ g, faceReach f g ∧ (stateComplex X S).incident e g

theorem faceReach_sameEdge {f g h : StateFace X S} {e : StateEdge X S}
    (hg : faceReach f g) (ge : (stateComplex X S).incident e g)
    (he : (stateComplex X S).incident e h) : faceReach f h :=
  .trans _ _ _ hg (.rel _ _ ⟨e,ge,he⟩)

noncomputable def removePureComponent (f : StateFace X S) :
    FaceState (stateComplex X S).incident := by
  classical
  exact
    { faces := Finset.univ.filter (fun g => ¬ faceReach f g)
      edges := Finset.univ.filter (fun e => ¬ inPureComponent f e)
      closed := by
        intro g hg e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        rintro ⟨h,hh,hi⟩
        exact (Finset.mem_filter.mp hg).2 (faceReach_sameEdge hh hi he) }

theorem removePureComponent_separated (f : StateFace X S) :
    ∀ g ∉ (removePureComponent f).faces, ∀ i,
      ((stateComplex X S).boundary g i).1 ∉ (removePureComponent f).edges := by
  classical
  intro g hg i
  have hfg : faceReach f g := by simpa [removePureComponent] using hg
  simp only [removePureComponent,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
  exact ⟨g,hfg,i,rfl⟩

theorem MinimalNullState.pureComponent_used {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) (f : StateFace X S) :
    ∃ d : Dart (StateEdge X S), (stateCellMap X S).dart d ∈ w ∧ inPureComponent f d.1 := by
  classical
  by_contra h
  have hT := H.separated_full (removePureComponent f) (removePureComponent_separated f) (by
    intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h' => h ⟨d,hd,h'⟩⟩)
  have hm : f ∈ (removePureComponent f).faces := hT.1.symm ▸ Finset.mem_univ f
  exact (Finset.mem_filter.mp hm).2 (.refl _)

#print axioms MinimalNullState.separated_full
#print axioms MinimalNullState.graphEdge_used
#print axioms MinimalNullState.pureComponent_used
end RandomThresholds.Pruning

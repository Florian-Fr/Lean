import RandomThresholds.LocalGlobalCompressState

/-! Exact quantitative decomposition of actual minimal null supports
into pure dual components and graph-only edges. Distinct traversed edges
are enough (and no more than the corresponding number of occurrences). -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {S : FaceState X.incident}

def pureSetoid (X : TriComplex V E F) (S : FaceState X.incident) : Setoid (StateFace X S) where
  r := faceReach
  iseqv := ⟨Relation.EqvGen.refl,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

abbrev PureClass (X : TriComplex V E F) (S : FaceState X.incident) :=
  Quotient (pureSetoid X S)

def pureClass (f : StateFace X S) : PureClass X S := Quotient.mk _ f

theorem pureClass_eq {f g : StateFace X S} :
    pureClass f = pureClass g ↔ faceReach f g := by
  change Quotient.mk (pureSetoid X S) f = Quotient.mk (pureSetoid X S) g ↔ (pureSetoid X S).r f g
  exact ⟨Quotient.exact,Quotient.sound⟩

noncomputable def pureEdgeClass (e : StateEdge X S) : Option (PureClass X S) := by
  classical
  by_cases h : ∃ f, (stateComplex X S).incident e f
  · exact some (pureClass (Classical.choose h))
  · exact none

theorem pureEdgeClass_none_iff (e : StateEdge X S) :
    pureEdgeClass e = none ↔ ∀ f, ¬ (stateComplex X S).incident e f := by
  classical
  unfold pureEdgeClass
  split
  · rename_i hh
    constructor
    · intro h
      contradiction
    · intro h
      obtain ⟨f,hf⟩ := hh
      exact (h f hf).elim
  · rename_i hh
    exact ⟨fun _ f hf => hh ⟨f,hf⟩,fun _ => rfl⟩

theorem pureEdgeClass_incident {e : StateEdge X S} {f : StateFace X S}
    (h : (stateComplex X S).incident e f) :
    pureEdgeClass e = some (pureClass f) := by
  classical
  unfold pureEdgeClass
  split
  · rename_i hi
    exact congrArg some (pureClass_eq.mpr (.rel _ _ ⟨e,Classical.choose_spec hi,h⟩))
  · rename_i hn
    exact (hn ⟨f,h⟩).elim

theorem pureEdgeClass_some_iff (e : StateEdge X S) (f : StateFace X S) :
    pureEdgeClass e = some (pureClass f) ↔ inPureComponent f e := by
  classical
  constructor
  · intro h
    unfold pureEdgeClass at h
    split at h
    · rename_i he
      exact ⟨Classical.choose he,pureClass_eq.mp (Option.some.inj h).symm,Classical.choose_spec he⟩
    · contradiction
  · rintro ⟨g,hg,he⟩
    rw [pureEdgeClass_incident he, pureClass_eq.mpr hg]

variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
noncomputable local instance : DecidableEq (PureClass X S) := Classical.decEq _
noncomputable local instance : Fintype (PureClass X S) :=
  Fintype.ofSurjective (Quotient.mk (pureSetoid X S)) Quotient.mk_surjective

def usedStateEdges (q : List (Dart (StateEdge X S))) : Finset (StateEdge X S) :=
  q.toFinset.image Prod.fst

theorem usedStateEdges_mem {e : StateEdge X S} {q : List (Dart (StateEdge X S))} :
    e ∈ usedStateEdges q ↔ ∃ d ∈ q, d.1 = e := by
  simp [usedStateEdges]

theorem usedStateEdges_card (q : List (Dart (StateEdge X S))) :
    (usedStateEdges q).card ≤ q.length :=
  Finset.card_image_le.trans (List.toFinset_card_le q)

noncomputable def minimumComponentEdges (c : Option (PureClass X S)) :
    Finset (StateEdge X S) := Finset.univ.filter (fun e => pureEdgeClass e = c)

noncomputable def componentUsed (q : List (Dart (StateEdge X S))) (c : Option (PureClass X S)) :
    Finset (StateEdge X S) := (usedStateEdges q).filter (fun e => pureEdgeClass e = c)

theorem componentUsed_subset (q : List (Dart (StateEdge X S))) (c : Option (PureClass X S)) :
    componentUsed q c ⊆ minimumComponentEdges c := by
  simp [componentUsed,minimumComponentEdges,Finset.subset_iff]

theorem componentUsed_sum (q : List (Dart (StateEdge X S))) :
    ∑ c : Option (PureClass X S), (componentUsed q c).card = (usedStateEdges q).card := by
  simpa [componentUsed] using Finset.sum_card_fiberwise_eq_card_filter
    (usedStateEdges q) (Finset.univ : Finset (Option (PureClass X S))) pureEdgeClass

theorem minimumComponentEdges_sum :
    ∑ c : Option (PureClass X S), (minimumComponentEdges c).card = S.edges.card := by
  simpa [minimumComponentEdges] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (StateEdge X S)) (Finset.univ : Finset (Option (PureClass X S))) pureEdgeClass

theorem usedStateEdges_of_ambient {w : List (Dart E)} {q : List (Dart (StateEdge X S))}
    (heq : q.map (stateCellMap X S).dart = w) {e : StateEdge X S}
    (h : ∃ d ∈ w, d.1 = e.1) : e ∈ usedStateEdges q := by
  obtain ⟨d,hd,he⟩ := h
  rw [← heq] at hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  exact usedStateEdges_mem.mpr ⟨k,hk,Subtype.ext he⟩

theorem MinimalNullState.graphOnly_count {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) {q : List (Dart (StateEdge X S))}
    (heq : q.map (stateCellMap X S).dart = w) :
    minimumComponentEdges (none : Option (PureClass X S)) = componentUsed q none := by
  apply Finset.Subset.antisymm _ (componentUsed_subset q _)
  intro e he
  have hi := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨usedStateEdges_of_ambient heq
    (H.graphEdge_used e ((pureEdgeClass_none_iff e).mp hi)),hi⟩

theorem MinimalNullState.componentUsed_pos {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) {q : List (Dart (StateEdge X S))}
    (heq : q.map (stateCellMap X S).dart = w) (c : PureClass X S) :
    0 < (componentUsed q (some c)).card := by
  obtain ⟨f,rfl⟩ := Quotient.mk_surjective c
  obtain ⟨d,hd,hi⟩ := H.pureComponent_used f
  have hmem : d ∈ q := by
    rw [← heq] at hd
    obtain ⟨k,hk,hkd⟩ := List.mem_map.mp hd
    have h : k = d := Prod.ext (Subtype.ext (congrArg Prod.fst hkd)) (congrArg (fun d : Dart E => d.2) hkd)
    exact h ▸ hk
  exact Finset.card_pos.mpr ⟨d.1,Finset.mem_filter.mpr
    ⟨usedStateEdges_mem.mpr ⟨d,hmem,rfl⟩,(pureEdgeClass_some_iff _ _).mpr hi⟩⟩

theorem MinimalNullState.degree_le_one_used {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) (e : StateEdge X S)
    (he : (stateComplex X S).degree e ≤ 1) :
    ∃ d ∈ w, d.1 = e.1 := by
  classical
  by_cases hz : (stateComplex X S).degree e = 0
  · apply H.graphEdge_used e
    intro f hf
    have h : f ∈ Finset.univ.filter (fun f => (stateComplex X S).incident e f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    have := Finset.card_pos.mpr ⟨f,h⟩
    change (stateComplex X S).degree e > 0 at this
    omega
  · have h1 : (stateComplex X S).degree e = 1 := by omega
    obtain ⟨f,hf⟩ := Finset.card_eq_one.mp h1
    have hin : (stateComplex X S).incident e f := by
      have hmem : f ∈ Finset.univ.filter (fun g => (stateComplex X S).incident e g) := by rw [hf]; simp
      exact (Finset.mem_filter.mp hmem).2
    obtain ⟨i,hi⟩ := hin
    let p : (stateComplex X S).FreePair :=
      ⟨f,i,fun g j h => by
        have hmem : g ∈ Finset.univ.filter (fun g => (stateComplex X S).incident e g) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,h.trans hi⟩
        rwa [hf,Finset.mem_singleton] at hmem⟩
    obtain ⟨d,hd,hd'⟩ := H.freePair_used p
    exact ⟨d,hd,hd'.trans (congrArg Subtype.val hi)⟩

theorem MinimalNullState.degree_le_one_count {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) :
    (Finset.univ.filter (fun e : StateEdge X S => (stateComplex X S).degree e ≤ 1)).card ≤ w.length := by
  classical
  obtain ⟨q,_,heq⟩ := H.null
  have hsub : Finset.univ.filter (fun e : StateEdge X S => (stateComplex X S).degree e ≤ 1) ⊆ usedStateEdges q := by
    intro e he
    exact usedStateEdges_of_ambient heq (H.degree_le_one_used e (Finset.mem_filter.mp he).2)
  exact (Finset.card_le_card hsub).trans ((usedStateEdges_card q).trans (by simpa using congrArg List.length heq |>.le))

/-- Summing true per-component edge bounds. The hypothesis is the
remaining quantitative local entropy/geometry statement: each actual
pure component has at most B*(number of distinct used edges+1) edges. -/
theorem MinimalNullState.edge_card_of_component_bounds {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) {q : List (Dart (StateEdge X S))}
    (heq : q.map (stateCellMap X S).dart = w) (B : ℕ) (hB : 1 ≤ B)
    (bound : ∀ c : PureClass X S,
      (minimumComponentEdges (some c)).card ≤ B*((componentUsed q (some c)).card+1)) :
    S.edges.card ≤ (2*B)*w.length := by
  classical
  rw [← minimumComponentEdges_sum (X:=X) (S:=S)]
  calc
    _ ≤ ∑ c : Option (PureClass X S), (2*B)*(componentUsed q c).card := by
      apply Finset.sum_le_sum
      intro c _
      cases c with
      | none =>
        rw [H.graphOnly_count heq]
        exact Nat.le_mul_of_pos_left _ (by omega)
      | some c =>
        have hp := H.componentUsed_pos heq c
        exact (bound c).trans (by
          -- a positive fiber pays for its own additive constant
          rw [Nat.mul_comm 2 B,Nat.mul_assoc]
          apply Nat.mul_le_mul_left
          omega)
    _ = (2*B)*(usedStateEdges q).card := by rw [← Finset.mul_sum, componentUsed_sum]
    _ ≤ (2*B)*w.length := Nat.mul_le_mul_left _
      ((usedStateEdges_card q).trans (by simpa using congrArg List.length heq |>.le))

/-- The entire genuine local-short-word compression conclusion reduces
to uniform quantitative bounds on the actual pure edge fibers of
minimum supports, with no ambient-global nullity assumption. -/
theorem localShortWordCompression_of_component_bounds
    (X : TriComplex V E F) (r M B : ℕ) (hB : 1 ≤ B)
    (bound : ∀ U : Finset V, U.card ≤ M →
      letI : Fintype (ChartV U) := Fintype.ofFinite _
      letI : Fintype (X.ChartE U) := Fintype.ofFinite _
      letI : Fintype (X.ChartF U) := Fintype.ofFinite _
      ∀ (a : ChartV U) (w : List (Dart (X.ChartE U))), w.length ≤ r →
        ∀ T : FaceState (X.vertexChart U).incident,
          MinimalNullState (X.vertexChart U) a w T →
          ∀ q : List (Dart (StateEdge (X.vertexChart U) T)),
            q.map (stateCellMap (X.vertexChart U) T).dart = w →
            ∀ c : PureClass (X.vertexChart U) T,
              (minimumComponentEdges (some c)).card ≤ B*((componentUsed q (some c)).card+1)) :
    LocalShortWordCompression X r M (2*(2*B)+1) := by
  apply localShortWordCompression_of_minimum_edge_bound X r M (2*B)
  intro U hU a w hw T hT
  letI : Nonempty (ChartV U) := ⟨a⟩
  by_cases he : Nonempty (X.ChartE U)
  · letI : Nonempty (X.ChartE U) := he
    obtain ⟨q,_,hq⟩ := hT.null
    exact (hT.edge_card_of_component_bounds hq B hB (bound U hU a w hw T hT q hq)).trans
      (Nat.mul_le_mul_left _ (by omega))
  · have h0 : T.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => he ⟨e⟩)
    simp [h0]

#print axioms localShortWordCompression_of_component_bounds
#print axioms MinimalNullState.graphOnly_count
#print axioms MinimalNullState.componentUsed_pos
#print axioms MinimalNullState.degree_le_one_count
#print axioms MinimalNullState.edge_card_of_component_bounds
end RandomThresholds.Pruning

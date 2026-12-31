import RandomThresholds.PruningHistoryMetric

/-! Face-only steps in actual finite pruning states. The word relations
must really be mutually redundant, not just have the same homology.
The cap-swap construction supplies these genuine relations. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type*} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)
variable {S T : FaceState X.incident}

def stateSameEdges (h : S.edges = T.edges) : StateEdge X S ≃ StateEdge X T where
  toFun e := ⟨e.1,h ▸ e.2⟩
  invFun e := ⟨e.1,h.symm ▸ e.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- New faces expressed using the old, identically retained edge labels. -/
def faceSwapComplex (h : S.edges = T.edges) : TriComplex V (StateEdge X S) (StateFace X T) where
  endpoint e := X.endpoint e.1
  endpoint_ne e := X.endpoint_ne e.1
  boundary f i := (⟨(X.boundary f.1 i).1,h.symm ▸ T.closed f.1 f.2 _ ⟨i,rfl⟩⟩,(X.boundary f.1 i).2)
  cyclic f i := X.cyclic f.1 i
  edge_inj f _ _ he := X.edge_inj f.1 (congrArg Subtype.val he)
  corner_inj f := X.corner_inj f.1

def faceSwapRelabel (h : S.edges = T.edges) :
    (faceSwapComplex X h).CellRelabel (stateComplex X T) where
  vertex := Equiv.refl _
  edge := stateSameEdges X h
  face := Equiv.refl _
  endpoints _ _ := rfl
  boundaries _ _ := Prod.ext (Subtype.ext rfl) rfl

theorem faceSwapSkeleton (h : S.edges = T.edges) :
    (stateComplex X S).SameSkeleton (faceSwapComplex X h) := ⟨rfl⟩

structure StateSwap (S T : FaceState X.incident) where
  sameEdges : S.edges = T.edges
  oldNull : (faceSwapSkeleton X sameEdges).FaceRelations
  newNull : (faceSwapSkeleton X sameEdges).symm.FaceRelations

variable {G : Type*} [Group G] (R : StateSwap X S T)

noncomputable def StateSwap.extend (ψ : StateVoltage (G := G) X T) :
    StateVoltage (G := G) X S := by
  let r := faceSwapRelabel X R.sameEdges
  let h := faceSwapSkeleton X R.sameEdges
  let φ := ψ.val ∘ r.edge
  let hφ := r.pull_face ψ.val ψ.faces
  exact ⟨φ,h.voltage_face φ hφ R.oldNull,
    fun b => h.voltage_eval_bijective φ hφ R.oldNull R.newNull b
      (r.pull_eval_bijective ψ.val ψ.faces b (ψ.faithful b))⟩

theorem StateSwap.extend_kept (ψ : StateVoltage (G := G) X T) :
    StateVoltage.agrees X (R.extend X ψ) ψ (fun _e he => R.sameEdges.symm ▸ he) := by
  intro e
  rfl

theorem StateSwap.extend_graph (ψ : StateVoltage (G := G) X T) :
    ((R.extend X ψ).graph X) = ψ.graph X := by
  apply le_antisymm
  · intro a b h
    obtain ⟨d,ha,hb⟩ := h
    have hd : d.1.2.1 ∈ T.edges := R.sameEdges ▸ d.1.2.2
    have H := StateVoltage.retained_adj X (R.extend X ψ) ψ
      (fun _e he => R.sameEdges.symm ▸ he) (R.extend_kept X ψ) d hd
    rwa [ha,hb] at H
  · exact StateVoltage.graph_mono X (R.extend X ψ) ψ _ (R.extend_kept X ψ)

#print axioms StateSwap.extend_kept
#print axioms StateSwap.extend_graph
end RandomThresholds.Pruning

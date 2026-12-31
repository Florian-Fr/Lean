import RandomThresholds.LocalGlobalComponentCount
import RandomThresholds.TopologyTerminalCore

/-! Actual pure components of the minimal state have the same underlying
edge fibers used in quantitative compression. Their normalized Euler
characteristic is at most one, and their actual free edges are among the
distinct traversed edges of that fiber. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {S : FaceState X.incident}
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
noncomputable section

local instance : DecidableEq (PureClass X S) := Classical.decEq _

def pureFaceSet (c : PureClass X S) : Set (StateFace X S) := {f | pureClass f = c}

abbrev PureSupportEdge (c : PureClass X S) := (stateComplex X S).SupportEdge (pureFaceSet c)
abbrev PureSupportVertex (c : PureClass X S) := (stateComplex X S).SupportVertex (pureFaceSet c)

local instance (c : PureClass X S) : Fintype (pureFaceSet c) := Fintype.ofFinite _
local instance (c : PureClass X S) : Fintype (PureSupportEdge c) := Fintype.ofFinite _
local instance (c : PureClass X S) : Fintype (PureSupportVertex c) := Fintype.ofFinite _

def pureSupport (c : PureClass X S) :=
  (stateComplex X S).supportComplex (pureFaceSet c)

theorem pureSupport_edge_iff (c : PureClass X S) (e : StateEdge X S) :
    (∃ f ∈ pureFaceSet c, (stateComplex X S).incident e f) ↔ pureEdgeClass e = some c := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact (pureEdgeClass_incident he).trans (congrArg some hf)
  · intro h
    obtain ⟨f,rfl⟩ := Quotient.mk_surjective c
    obtain ⟨g,hg,hi⟩ := (pureEdgeClass_some_iff e f).mp h
    exact ⟨g,(pureClass_eq.mpr hg).symm,hi⟩

def pureSupportEdgeEquiv (c : PureClass X S) :
    PureSupportEdge c ≃ {e : StateEdge X S // e ∈ minimumComponentEdges (some c)} where
  toFun e := ⟨e.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pureSupport_edge_iff c e.1).mp e.2⟩⟩
  invFun e := ⟨e.1,(pureSupport_edge_iff c e.1).mpr (Finset.mem_filter.mp e.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pureSupport_edge_card (c : PureClass X S) :
    Nat.card (PureSupportEdge c) = (minimumComponentEdges (some c)).card := by
  rw [Nat.card_congr (pureSupportEdgeEquiv c)]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem pureSupport_reach (c : PureClass X S) {f g : StateFace X S}
    (h : faceReach f g) (hf : f ∈ pureFaceSet c) :
    Relation.EqvGen (pureSupport c).FaceAdj ⟨f,hf⟩ ⟨g,(pureClass_eq.mpr h).symm.trans hf⟩ := by
  induction h with
  | rel f g h =>
    obtain ⟨e,he,hg⟩ := h
    exact .rel _ _ ⟨⟨e,f,hf,he⟩,
      by obtain ⟨i,hi⟩ := he; exact ⟨i,Subtype.ext hi⟩,
      by obtain ⟨i,hi⟩ := hg; exact ⟨i,Subtype.ext hi⟩⟩
  | refl => exact .refl _
  | symm f g h ih =>
    exact .symm _ _ (ih ((pureClass_eq.mpr h).trans hf))
  | trans f g k h₁ h₂ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ hf) (ih₂ ((pureClass_eq.mpr h₁).symm.trans hf))

theorem pureSupport_dual (c : PureClass X S) : (pureSupport c).DualConnected := by
  refine ⟨?_,?_⟩
  · obtain ⟨f,rfl⟩ := Quotient.mk_surjective c
    exact ⟨⟨f,rfl⟩⟩
  · intro f g
    exact pureSupport_reach c (pureClass_eq.mp (f.2.trans g.2.symm)) f.2

theorem pureSupport_ker (c : PureClass X S)
    (h : ((stateComplex X S).boundary2 (K:=ℚ)).ker = ⊥) :
    ((pureSupport c).boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  let P := pureFaceSet c
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hc := (stateComplex X S).extendSupport_cycle P ⟨x,hx⟩
  have hn : extendSupport P x ∈ ((stateComplex X S).boundary2 (K:=ℚ)).ker :=
    LinearMap.mem_ker.mpr hc
  rw [h,Submodule.mem_bot] at hn
  funext f
  have H := congrFun hn f.1
  simpa [extendSupport,f.2] using H

theorem pureSupport_normalizedChi_le_one (c : PureClass X S)
    (h : ((stateComplex X S).boundary2 (K:=ℚ)).ker = ⊥) :
    (pureSupport c).normalizedChi ≤ 1 := by
  classical
  let Z := pureSupport c
  letI : Fintype Z.NormalVertex := Fintype.ofSurjective (Quotient.mk Z.linkSetoid) Quotient.mk_surjective
  letI : Fintype (PureSupportVertex c) := Fintype.ofFinite _
  letI : Fintype (PureSupportEdge c) := Fintype.ofFinite _
  letI : Fintype (pureFaceSet c) := Fintype.ofFinite _
  have hd := Z.normalize_dualConnected (pureSupport_dual c)
  have hg := Z.normalize.graphConnected_of_dual ((stateComplex X S).support_every_edge (pureFaceSet c))
    Z.normalize_every_vertex_has_edge hd
  letI : Nonempty Z.NormalVertex := ⟨Z.normalize.corner (Classical.choice hd.1) 0⟩
  rw [normalizedChi_eq_chi]
  exact Z.normalize.rational_H2_free_chi_le_one hg (by
    rw [Z.normalize_boundary2]
    exact pureSupport_ker c h)

theorem pureSupport_incident_iff (c : PureClass X S) (e : PureSupportEdge c) (f : pureFaceSet c) :
    (pureSupport c).incident e f ↔ (stateComplex X S).incident e.1 f.1 := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Subtype.ext hi⟩

theorem pureSupport_incident_mem (c : PureClass X S) (e : PureSupportEdge c)
    (f : StateFace X S) (h : (stateComplex X S).incident e.1 f) :
    f ∈ pureFaceSet c := by
  have he := (pureSupport_edge_iff c e.1).mp e.2
  rw [pureEdgeClass_incident h] at he
  exact Option.some.inj he

theorem pureSupport_degree (c : PureClass X S) (e : PureSupportEdge c) :
    (pureSupport c).degree e = (stateComplex X S).degree e.1 := by
  classical
  unfold degree
  apply Finset.card_bij (fun f _ => f.1)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pureSupport_incident_iff c e f).mp (Finset.mem_filter.mp hf).2⟩
  · intro f _ g _ h
    exact Subtype.ext h
  · intro f hf
    have h := (Finset.mem_filter.mp hf).2
    let g : pureFaceSet c := ⟨f,pureSupport_incident_mem c e f h⟩
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pureSupport_incident_iff c e g).mpr h⟩,rfl⟩

theorem MinimalNullState.pureSupport_freeEdges_count {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) {q : List (Dart (StateEdge X S))}
    (heq : q.map (stateCellMap X S).dart = w) (c : PureClass X S) :
    (pureSupport c).freeEdges.card ≤ (componentUsed q (some c)).card := by
  classical
  have hinj : Function.Injective (fun e : PureSupportEdge c => e.1) := Subtype.val_injective
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  have hd := (Finset.mem_filter.mp hf).2
  rw [pureSupport_degree] at hd
  exact Finset.mem_filter.mpr ⟨usedStateEdges_of_ambient heq
    (H.degree_le_one_used f.1 hd.le),(pureSupport_edge_iff c f.1).mp f.2⟩

#print axioms pureSupport_dual
#print axioms pureSupport_normalizedChi_le_one
#print axioms pureSupport_edge_card
#print axioms MinimalNullState.pureSupport_freeEdges_count
end
end RandomThresholds.Pruning

import RandomThresholds.PruningFiniteChartDensity
import RandomThresholds.PruningComponentMargin

/-! Exact actual old face support of any nonempty active normalized
component. All normalized vertex/edge counts, dual connectivity and
rational Euler bound agree with the actual support inspected by the
random certificate exclusion. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M)
variable (c : ActiveComponent X A)

abbrev componentSupport : Set F := ↑(terminalFaceLabels X c)
abbrev componentSupportComplex := X.supportComplex (componentSupport X A c)

theorem componentSupport_eq :
    (stateCellMap X A.state).supportImage ((ActiveY X A).normComponentFaceSet c)=componentSupport X A c := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (terminalFaceLabels_mem X A c g.1).mpr ⟨g.2,hg⟩
  · intro hf
    obtain ⟨hg,hc⟩ := (terminalFaceLabels_mem X A c f).mp hf
    exact ⟨⟨f,hg⟩,hc,rfl⟩

noncomputable def componentSupportEquiv :
    ((ActiveY X A).supportComplex ((ActiveY X A).normComponentFaceSet c)).SupportCellEquiv
      (componentSupportComplex X A c) := by
  classical
  let g := stateCellMap X A.state
  letI : Fintype ((ActiveY X A).normComponentFaceSet c) := Fintype.ofFinite _
  letI : Fintype (g.supportImage ((ActiveY X A).normComponentFaceSet c)) := Fintype.ofFinite _
  have H (T : Set F) (he : g.supportImage ((ActiveY X A).normComponentFaceSet c)=T) :
      ((ActiveY X A).supportComplex ((ActiveY X A).normComponentFaceSet c)).SupportCellEquiv (X.supportComplex T) := by
    subst T
    exact g.supportImageEquiv _ Function.injective_id Subtype.val_injective Subtype.val_injective
  exact H _ (componentSupport_eq X A c)

noncomputable def componentSupport_normalEquiv
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    (ActiveY X A).normalize.ComponentV c ≃ (componentSupportComplex X A c).NormalVertex :=
  ((ActiveY X A).normComponent_supportNormEquiv c hc).trans (componentSupportEquiv X A c).normalEquiv

noncomputable def componentSupport_edgeEquiv
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    (ActiveY X A).normalize.ComponentE c ≃ X.SupportEdge (componentSupport X A c) :=
  ((ActiveY X A).normComponent_supportEdgeEquiv c hc).trans (componentSupportEquiv X A c).edge

theorem componentSupport_counts
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    Nat.card (componentSupportComplex X A c).NormalVertex=componentVertices X A c ∧
    Nat.card (X.SupportEdge (componentSupport X A c))=componentEdges X A c ∧
    Nat.card (componentSupport X A c)=(terminalFaceLabels X c).card := by
  refine ⟨(Nat.card_congr (componentSupport_normalEquiv X A c hc).symm),
    Nat.card_congr (componentSupport_edgeEquiv X A c hc).symm,?_⟩
  exact (Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset _)

theorem componentSupport_dual
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    (componentSupportComplex X A c).DualConnected := by
  let Y := ActiveY X A
  letI : Fintype (Y.normComponentFaceSet c) := Fintype.ofFinite _
  letI : Finite Y.NormalVertex := Finite.of_surjective (Quotient.mk Y.linkSetoid) Quotient.mk_surjective
  letI : Fintype (Y.normalize.ComponentV c) := Fintype.ofFinite _
  letI : Fintype (Y.normalize.ComponentE c) := Fintype.ofFinite _
  letI : Fintype (Y.normalize.ComponentF c) := Fintype.ofFinite _
  have h := (Y.normComponent_supportMap c hc).dualConnected_of_cells
    (Y.normComponent_supportEdgeEquiv c hc).injective Function.surjective_id (Y.normComponent_dualConnected c hc)
  exact (componentSupportEquiv X A c).dualConnected h

theorem componentSupport_chi_le_one
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    (componentSupportComplex X A c).normalizedChi≤1 := by
  classical
  let Y := ActiveY X A
  let Z := Y.NormComponent c
  letI : Finite Y.NormalVertex := Finite.of_surjective (Quotient.mk Y.linkSetoid) Quotient.mk_surjective
  letI : Fintype (Y.normalize.ComponentV c) := Fintype.ofFinite _
  letI : Fintype (Y.normalize.ComponentE c) := Fintype.ofFinite _
  letI : Fintype (Y.normalize.ComponentF c) := Fintype.ofFinite _
  letI : Nonempty (Y.normalize.ComponentV c) := Y.normalize.component_nonempty c
  have hh := Z.rational_H2_free_chi_le_one (Y.normalize.component_connected c)
    (Y.normComponent_boundary2_ker c (state_rational_free X A.state A.independent))
  have hcounts := componentSupport_counts X A c hc
  unfold normalizedChi
  rw [hcounts.1,hcounts.2.1,hcounts.2.2,terminalFaceLabels_card]
  unfold componentVertices componentEdges
  simpa only [← Nat.card_eq_fintype_card,chi] using hh

#print axioms componentSupport_counts
#print axioms componentSupport_dual
#print axioms componentSupport_chi_le_one
end
end RandomThresholds.Pruning

namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M)
variable (c : ActiveComponent X A)

theorem componentSupport_edge_mem (e : E)
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    e∈componentEdgeLabels X A c ↔ ∃ f∈componentSupport X A c,X.incident e f := by
  classical
  constructor
  · intro he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨f,hf⟩ := (ActiveY X A).normalized_component_pure c (Classical.choice hc) a
    have hfm : f.1.1∈terminalFaceLabels X c := (terminalFaceLabels_mem X A c f.1.1).mpr ⟨f.1.2,f.2⟩
    obtain ⟨i,hi⟩ := hf
    exact ⟨f.1.1,hfm,i,congrArg (fun z => z.1.1) hi⟩
  · rintro ⟨f,hf,he⟩
    exact componentEdgeLabels_mem_of_incident X A c hf e he

theorem componentSupport_degreeIn (e : X.SupportEdge (componentSupport X A c)) :
    letI : Fintype (componentSupport X A c) := Fintype.ofFinite _
    (componentSupportComplex X A c).degree e=X.degreeIn A.state.faces e.1 := by
  classical
  letI : Fintype (componentSupport X A c) := Fintype.ofFinite _
  let Z := componentSupportComplex X A c
  let P := (univ : Finset (componentSupport X A c)).filter (fun f=>Z.incident e f)
  let Q := A.state.faces.filter (X.incident e.1)
  change P.card=Q.card
  have heq : P.image Subtype.val=Q := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      exact mem_filter.mpr ⟨terminalFaceLabels_subset X c g.2,
        (X.supportCellMap (componentSupport X A c)).incident_map_iff Subtype.val_injective e g |>.mpr (mem_filter.mp hg).2⟩
    · intro hf
      obtain ⟨hf,hif⟩ := mem_filter.mp hf
      obtain ⟨g,hg,hig⟩ := e.2
      have hfc : f∈componentSupport X A c := terminalFaceLabels_adjacency X A c hg hf ⟨e.1,hig,hif⟩
      let f' : componentSupport X A c := ⟨f,hfc⟩
      exact mem_image.mpr ⟨f',mem_filter.mpr ⟨mem_univ _,(X.supportCellMap (componentSupport X A c)).incident_map_iff Subtype.val_injective e f' |>.mp hif⟩,rfl⟩
  exact (card_image_of_injective P Subtype.val_injective).symm.trans (congrArg Finset.card heq)

theorem degreeIn_eq_one_iff_free (e : E) (he : e∈A.state.edges) :
    X.degreeIn A.state.faces e=1 ↔ e∈freeEdges A.state := by
  classical
  unfold TriComplex.degreeIn freeEdges
  simp only [mem_filter,he,true_and,card_eq_one]
  constructor
  · rintro ⟨f,hf⟩
    have hfm := mem_filter.mp (hf.symm ▸ mem_singleton_self f)
    exact ⟨f,hfm.1,hfm.2,fun g hg hig=>mem_singleton.mp (hf ▸ mem_filter.mpr ⟨hg,hig⟩)⟩
  · rintro ⟨f,hf,hif,hunique⟩
    refine ⟨f,?_⟩
    ext g
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h=>hunique g h.1 h.2,fun h=>h.symm ▸ ⟨hf,hif⟩⟩

theorem componentSupport_free_count
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    letI : Fintype (componentSupport X A c) := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge (componentSupport X A c)) := Fintype.ofFinite _
    (componentSupportComplex X A c).freeEdges.card=(componentFreeEdges X A c).card := by
  classical
  letI : Fintype (componentSupport X A c) := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge (componentSupport X A c)) := Fintype.ofFinite _
  let Z := componentSupportComplex X A c
  have heq : Z.freeEdges.image Subtype.val = componentFreeEdges X A c := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have ha' : a.val∈A.state.edges := by
        obtain ⟨f,hf,he⟩ := a.2
        exact A.state.closed f (terminalFaceLabels_subset X c hf) _ he
      have hd := (mem_filter.mp ha).2
      rw [componentSupport_degreeIn X A c a] at hd
      exact mem_inter.mpr ⟨(componentSupport_edge_mem X A c a.1 hc).mpr a.2,
        (degreeIn_eq_one_iff_free X A _ ha').mp hd⟩
    · intro he
      obtain ⟨he,hf⟩ := mem_inter.mp he
      let a : X.SupportEdge (componentSupport X A c) := ⟨e,(componentSupport_edge_mem X A c e hc).mp he⟩
      have hed : e∈A.state.edges := by
        have hh : e∈A.state.edges ∧ ∃ f, FreeFor A.state f e := by simpa only [freeEdges,mem_filter] using hf
        exact hh.1
      have hd : Z.degree a=1 := (componentSupport_degreeIn X A c a).trans ((degreeIn_eq_one_iff_free X A e hed).mpr hf)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  exact (card_image_of_injective Z.freeEdges Subtype.val_injective).symm.trans (congrArg Finset.card heq)

#print axioms componentSupport_free_count
end
end RandomThresholds.Pruning

import RandomThresholds.PruningActiveComponents

/-! Convert normalized-vertex near-surface margins into actual face
mass. Rational H2-free pure components have no more faces than edges;
local sparsity e≤4q therefore gives f≤4q. Small no-free components
produce genuine frozen groups. The only remaining geometric supply
is a disjoint family of actual clean capped leaf disks with the
componentwise good-leaf counts. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F] [Fintype V]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M)

noncomputable local instance : Finite (ActiveY X A).NormalVertex :=
  Finite.of_surjective (Quotient.mk (ActiveY X A).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Finite (ActiveComponent X A) :=
  Finite.of_surjective (ActiveY X A).normalize.componentVertex (by
    intro c
    obtain ⟨v⟩ := (ActiveY X A).normalize.component_nonempty c
    exact ⟨v.1,v.2⟩)
noncomputable local instance : Fintype (ActiveComponent X A) := Fintype.ofFinite _

noncomputable def componentVertices (c : ActiveComponent X A) : ℕ :=
  Nat.card ((ActiveY X A).normalize.ComponentV c)

noncomputable def componentEdges (c : ActiveComponent X A) : ℕ :=
  Nat.card ((ActiveY X A).normalize.ComponentE c)

theorem component_face_le_edge (c : ActiveComponent X A) :
    (terminalFaceLabels X c).card ≤ componentEdges X A c := by
  classical
  let Y := ActiveY X A
  let Z := Y.NormComponent c
  let : Fintype (Y.normalize.ComponentE c) := Fintype.ofFinite _
  let : Fintype (Y.normalize.ComponentF c) := Fintype.ofFinite _
  have hk := Y.normComponent_boundary2_ker c (state_rational_free X A.state A.independent)
  have hr := LinearMap.finrank_range_add_finrank_ker (Z.boundary2 (K := ℚ))
  change (Z.boundary2 (K := ℚ)).ker = ⊥ at hk
  rw [hk,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at hr
  have h := Submodule.finrank_le (Z.boundary2 (K := ℚ)).range
  rw [Module.finrank_fintype_fun_eq_card,hr] at h
  rw [terminalFaceLabels_card,componentEdges]
  simp only [← Nat.card_eq_fintype_card] at h
  exact h

theorem componentFace_mass_bound (c : ActiveComponent X A)
    (hs : componentEdges X A c ≤ 4*componentVertices X A c) :
    (terminalFaceLabels X c).card ≤ 4*componentVertices X A c :=
  (component_face_le_edge X A c).trans hs

theorem componentEdgeLabels_mem_of_incident (c : ActiveComponent X A)
    {f : F} (hf : f ∈ terminalFaceLabels X c) (e : E) (hi : X.incident e f) :
    e ∈ componentEdgeLabels X A c := by
  classical
  obtain ⟨hfs,hc⟩ := (terminalFaceLabels_mem X A c f).mp hf
  obtain ⟨i,hi⟩ := hi
  let k : StateEdge X A.state := ⟨e,A.state.closed f hfs e ⟨i,hi⟩⟩
  have he : (ActiveY X A).normalize.componentEdge k = c := by
    have H : ((ActiveY X A).boundary ⟨f,hfs⟩ i).1 = k := Subtype.ext hi
    rw [← H]
    exact ((ActiveY X A).normalize.component_side ⟨f,hfs⟩ i).trans hc
  exact Finset.mem_image.mpr ⟨⟨k,he⟩,Finset.mem_univ _,rfl⟩

/-- Absence of genuine free edges in a pure normalized component means
its actual face-label set is closed: every incident edge has another
distinct coface in that same component. -/
theorem component_closed_of_noFree (c : ActiveComponent X A)
    (hn : componentFreeEdges X A c = ∅) :
    ∀ f ∈ terminalFaceLabels X c, ∀ e, X.incident e f →
      ∃ g ∈ terminalFaceLabels X c, g ≠ f ∧ X.incident e g := by
  classical
  intro f hf e he
  by_contra H
  push Not at H
  have hfs := terminalFaceLabels_subset X c hf
  have hfree : e ∈ freeEdges A.state := by
    simp only [freeEdges,Finset.mem_filter]
    refine ⟨A.state.closed f hfs _ he, f,hfs,he,?_⟩
    intro g hg hig
    have hgc := terminalFaceLabels_adjacency X A c hf hg ⟨e,he,hig⟩
    by_contra hne
    exact H g hgc hne hig
  have hh : e ∈ componentFreeEdges X A c :=
    Finset.mem_inter.mpr ⟨componentEdgeLabels_mem_of_incident X A c hf e he,hfree⟩
  rw [hn] at hh
  exact Finset.notMem_empty _ hh

noncomputable def smallClosedComponents : Finset (ActiveComponent X A) := by
  classical
  exact (activeComponents X A).filter fun c =>
    (terminalFaceLabels X c).card ≤ M ∧ componentFreeEdges X A c = ∅

/-- Actual canonical freeze groups from all sufficiently small closed
active normalized components. -/
noncomputable def smallFreezeGroups : FreezeGroups (I := ActiveComponent X A) X A.frozen M where
  groups := smallClosedComponents X A
  faces := terminalFaceLabels X
  active c hc := by
    have ha := ((activeComponents_mem X A c).mp (Finset.mem_filter.mp hc).1).2
    intro f hf
    exact Finset.mem_sdiff.mpr ⟨terminalFaceLabels_subset X c hf,
      fun h => Finset.disjoint_left.mp ha hf h⟩
  disjoint _ _ _ _ h := terminalFaceLabels_disjoint X A _ _ h
  closed c hc := component_closed_of_noFree X A c (Finset.mem_filter.mp hc).2.2
  small c hc := (Finset.mem_filter.mp hc).2.1
  whole c _ _ hf _ hg h := terminalFaceLabels_adjacency X A c hf hg h
  noOldAdj c hc f hf g hg h := by
    have ha := ((activeComponents_mem X A c).mp (Finset.mem_filter.mp hc).1).2
    exact Finset.disjoint_left.mp ha hf
      (A.isolated g hg f (terminalFaceLabels_subset X c hf) (FaceAdj.symm (X := X) _ _ h))
  noCrossAdj c _ d _ h f hf g hg hadj :=
    Finset.disjoint_left.mp (terminalFaceLabels_disjoint X A c d h)
      (terminalFaceLabels_adjacency X A c hf (terminalFaceLabels_subset X d hg) hadj) hg

variable [Nonempty E]

/-- Precise remaining geometric input: true local normalized-vertex
sparsity, and a family of clean disjoint good-leaf disks with a
componentwise margin whenever a component is not already a small
closed one. The numeric margin may be taken r≈C log² n. -/
structure GeometricComponentMargin (L r : ℕ) where
  leaves : Option (GoodLeafFamily X A L)
  leafCount : ActiveComponent X A → ℕ
  leafTotal : ∑ c ∈ activeComponents X A, leafCount c ≤ GoodLeafFamily.count X A leaves
  localSparsity : ∀ c ∈ activeComponents X A, componentEdges X A c ≤ 4*componentVertices X A c
  nearSurface : ∀ c ∈ activeComponents X A, c ∉ smallClosedComponents X A →
    componentVertices X A c ≤ r*(componentFreeEdges X A c).card ∨
    componentVertices X A c ≤ r*leafCount c

variable {L r : ℕ} (G : GeometricComponentMargin X A L r)

/-- Actual geometric margin implies the componentwise face supply
used by the verified global selector, with explicit factor four. -/
noncomputable def GeometricComponentMargin.supply (hr : 1 ≤ r) :
    ComponentSupply (I := ActiveComponent X A) X A L (4*r) := by
  classical
  let freeze : ActiveComponent X A → ℕ := fun c =>
    if c ∈ smallClosedComponents X A then (terminalFaceLabels X c).card else 0
  refine ⟨activeComponents X A,fun c => (terminalFaceLabels X c).card,
    freeze,fun c => (componentFreeEdges X A c).card,G.leafCount,
    (activeComponents_mass X A).le,?_,smallFreezeGroups X A,?_,
    componentFreeEdges X A,?_,?_,?_,G.leaves,G.leafTotal⟩
  · intro c hc
    by_cases hs : c ∈ smallClosedComponents X A
    · have hfr : freeze c = (terminalFaceLabels X c).card := by simp [freeze,hs]
      rw [hfr]
      calc
        _ ≤ 1*((terminalFaceLabels X c).card + (componentFreeEdges X A c).card + G.leafCount c) := by simp; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have hmass := componentFace_mass_bound X A c (G.localSparsity c hc)
      rcases G.nearSurface c hc hs with h|h
      · calc
          _ ≤ 4*(r*(componentFreeEdges X A c).card) := hmass.trans (Nat.mul_le_mul_left _ h)
          _ = 4*r*(componentFreeEdges X A c).card := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      · calc
          _ ≤ 4*(r*G.leafCount c) := hmass.trans (Nat.mul_le_mul_left _ h)
          _ = 4*r*G.leafCount c := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · change (∑ c ∈ activeComponents X A, freeze c) ≤
      ∑ c ∈ smallClosedComponents X A, (terminalFaceLabels X c).card
    have hsub : smallClosedComponents X A ⊆ activeComponents X A := Finset.filter_subset _ _
    rw [show (∑ c ∈ activeComponents X A, freeze c) =
      ∑ c ∈ smallClosedComponents X A, (terminalFaceLabels X c).card by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro c hc
        simp [freeze,hc]
      · intro c _ hc
        simp [freeze,hc]]
  · intro c _ d _ h
    exact componentFreeEdges_disjoint X A c d h
  · intro c _
    exact Finset.inter_subset_right
  · intro c _
    exact le_rfl

include G in
/-- Thus K=36r is a sufficient exact global phase margin. -/
theorem GeometricComponentMargin.select (hr : 1 ≤ r) (hpos : 0 < A.active X) :
    Nonempty (PhaseAlternative X A L (36*r)) := by
  have H := (G.supply X A hr).select X A hpos
  have h : 9*(4*r) = 36*r := by ring
  rw [h] at H
  exact H

#print axioms component_face_le_edge
#print axioms smallFreezeGroups
#print axioms GeometricComponentMargin.select
end RandomThresholds.Pruning

import RandomThresholds.PruningShorteningChain

/-! The active faces of an isolated frozen state partition into the
actual normalized pure dual components. Their free-edge sets are also
disjoint. This connects componentwise probabilistic margins to actual
global phase mass, without assuming a partition of labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M)

abbrev ActiveY := stateComplex X A.state
abbrev ActiveComponent := (ActiveY X A).normalize.GraphComponent

noncomputable local instance : Finite (ActiveY X A).NormalVertex :=
  Finite.of_surjective (Quotient.mk (ActiveY X A).linkSetoid) Quotient.mk_surjective

noncomputable local instance : Finite (ActiveComponent X A) :=
  Finite.of_surjective (ActiveY X A).normalize.componentVertex (by
    intro c
    obtain ⟨v⟩ := (ActiveY X A).normalize.component_nonempty c
    exact ⟨v.1,v.2⟩)

noncomputable local instance : Fintype (ActiveComponent X A) := Fintype.ofFinite _

/-- Face-label membership exactly recovers the actual normalized
component, with no ignored faces or vertex identifications. -/
theorem terminalFaceLabels_mem (c : ActiveComponent X A) (f : F) :
    f ∈ terminalFaceLabels X c ↔ ∃ h : f ∈ A.state.faces,
      (ActiveY X A).normalize.componentFace ⟨f,h⟩ = c := by
  classical
  constructor
  · intro hf
    obtain ⟨g,_,hgf⟩ := Finset.mem_image.mp hf
    exact ⟨hgf ▸ g.1.2,by subst f; exact g.2⟩
  · rintro ⟨hf,hc⟩
    exact Finset.mem_image.mpr ⟨⟨⟨f,hf⟩,hc⟩,Finset.mem_univ _,rfl⟩

theorem terminalFaceLabels_disjoint (c d : ActiveComponent X A) (h : c ≠ d) :
    Disjoint (terminalFaceLabels X c) (terminalFaceLabels X d) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨hfc,hc⟩ := (terminalFaceLabels_mem X A c f).mp hf
  obtain ⟨hfd,hd⟩ := (terminalFaceLabels_mem X A d f).mp hg
  exact h (hc.symm.trans hd)

theorem terminalFaceLabels_adjacency (c : ActiveComponent X A) {f g : F}
    (hf : f ∈ terminalFaceLabels X c) (hg : g ∈ A.state.faces)
    (hadj : X.FaceAdj f g) : g ∈ terminalFaceLabels X c := by
  obtain ⟨hfc,hc⟩ := (terminalFaceLabels_mem X A c f).mp hf
  obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := hadj
  have he : e ∈ A.state.edges := A.state.closed f hfc e ⟨i,hi⟩
  have h : (ActiveY X A).FaceAdj (⟨f,hfc⟩ : StateFace X A.state) ⟨g,hg⟩ :=
    ⟨⟨e,he⟩,⟨i,Subtype.ext hi⟩,⟨j,Subtype.ext hj⟩⟩
  exact (terminalFaceLabels_mem X A c g).mpr ⟨hg,
    ((ActiveY X A).normalized_faceReach_sameComponent _ _ (.rel _ _ h)).symm.trans hc⟩

theorem terminalFaceLabels_nonempty (c : ActiveComponent X A) (h : (terminalFaceLabels X c).Nonempty) :
    Nonempty ((ActiveY X A).normalize.ComponentF c) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hfc,hc⟩ := (terminalFaceLabels_mem X A c f).mp hf
  exact ⟨⟨⟨f,hfc⟩,hc⟩⟩

theorem terminalFaceLabels_frozen_all_or_none (c : ActiveComponent X A) :
    terminalFaceLabels X c ⊆ A.frozen.faces ∨
      Disjoint (terminalFaceLabels X c) A.frozen.faces := by
  classical
  by_cases h : Disjoint (terminalFaceLabels X c) A.frozen.faces
  · exact Or.inr h
  · left
    obtain ⟨f,hfc,hff⟩ := Finset.not_disjoint_iff.mp h
    have hne := terminalFaceLabels_nonempty X A c ⟨f,hfc⟩
    intro g hg
    have H := terminalFaceLabelMap_dual X c hne ⟨f,hfc⟩ ⟨g,hg⟩
    have p (u v : {f : F // f ∈ terminalFaceLabels X c})
        (h : Relation.EqvGen (fun f g : {f : F // f ∈ terminalFaceLabels X c} => X.FaceAdj f.1 g.1) u v) :
        u.1 ∈ A.frozen.faces ↔ v.1 ∈ A.frozen.faces := by
      induction h with
      | refl _ => rfl
      | rel u v h =>
        exact ⟨fun hu => A.isolated u.1 hu v.1 (terminalFaceLabels_subset X c v.2) h,
          fun hv => A.isolated v.1 hv u.1 (terminalFaceLabels_subset X c u.2) (FaceAdj.symm (X := X) _ _ h)⟩
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (p ⟨f,hfc⟩ ⟨g,hg⟩ H).mp hff

noncomputable def activeComponents : Finset (ActiveComponent X A) := by
  classical
  exact Finset.univ.filter fun c => (terminalFaceLabels X c).Nonempty ∧
    Disjoint (terminalFaceLabels X c) A.frozen.faces

theorem activeComponents_mem (c : ActiveComponent X A) :
    c ∈ activeComponents X A ↔ (terminalFaceLabels X c).Nonempty ∧
      Disjoint (terminalFaceLabels X c) A.frozen.faces := by
  classical
  simp [activeComponents]

theorem activeComponents_partition :
    (activeComponents X A).biUnion (terminalFaceLabels X) = A.state.faces \ A.frozen.faces := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨c,hc,hfc⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_sdiff.mpr ⟨terminalFaceLabels_subset X c hfc,
      fun h => Finset.disjoint_left.mp ((activeComponents_mem X A c).mp hc).2 hfc h⟩
  · intro hf
    obtain ⟨hfs,hff⟩ := Finset.mem_sdiff.mp hf
    let c := (ActiveY X A).normalize.componentFace ⟨f,hfs⟩
    have hfc := (terminalFaceLabels_mem X A c f).mpr ⟨hfs,rfl⟩
    have hd : Disjoint (terminalFaceLabels X c) A.frozen.faces := by
      rcases terminalFaceLabels_frozen_all_or_none X A c with h|h
      · exact False.elim (hff (h hfc))
      · exact h
    exact Finset.mem_biUnion.mpr ⟨c,(activeComponents_mem X A c).mpr ⟨⟨f,hfc⟩,hd⟩,hfc⟩

theorem activeComponents_mass :
    A.active X = ∑ c ∈ activeComponents X A, (terminalFaceLabels X c).card := by
  classical
  change (A.state.faces \ A.frozen.faces).card = _
  rw [← activeComponents_partition X A,Finset.card_biUnion]
  exact fun c hc d hd h => terminalFaceLabels_disjoint X A c d h

noncomputable def componentEdgeLabels (c : ActiveComponent X A) : Finset E := by
  classical
  exact Finset.univ.image (fun e : (ActiveY X A).normalize.ComponentE c => e.1.1)

theorem componentEdgeLabels_disjoint (c d : ActiveComponent X A) (h : c ≠ d) :
    Disjoint (componentEdgeLabels X A c) (componentEdgeLabels X A d) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hf
  have heq : k.1 = t.1 := Subtype.ext (hk.trans ht.symm)
  exact h (k.2.symm.trans ((congrArg (ActiveY X A).normalize.componentEdge heq).trans t.2))

noncomputable def componentFreeEdges (c : ActiveComponent X A) : Finset E :=
  componentEdgeLabels X A c ∩ freeEdges A.state

theorem componentFreeEdges_disjoint (c d : ActiveComponent X A) (h : c ≠ d) :
    Disjoint (componentFreeEdges X A c) (componentFreeEdges X A d) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Finset.disjoint_left.mp (componentEdgeLabels_disjoint X A c d h)
    (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1

#print axioms activeComponents_partition
#print axioms activeComponents_mass
#print axioms componentFreeEdges_disjoint
end RandomThresholds.Pruning

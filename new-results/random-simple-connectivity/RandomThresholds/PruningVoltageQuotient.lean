import RandomThresholds.PruningVoltageFreeAction

/-! The barycentric simplicial orbit quotient of an actual voltage cover
is canonically the original barycentric complex, not just a space with
isomorphic fundamental group. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Finset AbstractSimplicialComplex

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq G]

theorem cellProject_face {s : Finset (LiftCell (G := G) (V := V) (E := E) (F := F))}
    (hs : s ∈ (X.voltageCover φ hφ).barycentric) :
    s.image cellProject ∈ X.barycentric := by
  obtain ⟨t,ht,hst⟩ := hs.2
  exact ⟨hs.1.image _,⟨t.image cellProject,X.project_flag φ hφ ht,Finset.image_subset_image hst⟩⟩

theorem base_flag_lift {s : Finset (Cell V E F)} (hs : X.flagGenerator s) :
    ∃ t : Finset (LiftCell (G := G) (V := V) (E := E) (F := F)),
      (X.voltageCover φ hφ).flagGenerator t ∧ t.image cellProject = s := by
  rcases hs with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,j,b,rfl⟩
  · obtain ⟨z,hz⟩ := cellProject_surj (G := G) c
    exact ⟨{z},Or.inl ⟨z,rfl⟩,by simp [hz]⟩
  · refine ⟨{Cell.vertex ((X.voltageCover φ hφ).endpoint (1,e) b),Cell.edge (1,e)},Or.inr (Or.inl ⟨(1,e),b,rfl⟩),?_⟩
    cases b <;> simp [cellProject,voltageCover,voltageEndpoint]
  · refine ⟨{Cell.vertex ((X.voltageCover φ hφ).endpoint
        ((X.voltageCover φ hφ).boundary (1,f) j).1 b),
      Cell.edge ((X.voltageCover φ hφ).boundary (1,f) j).1,Cell.face (1,f)},
      Or.inr (Or.inr ⟨(1,f),j,b,rfl⟩),?_⟩
    cases b <;> simp [cellProject,voltageCover,voltageEndpoint,voltageBoundary,liftDart]

/-- Every original barycentric simplex has an actual lifted simplex. -/
theorem base_simplex_lift {s : Finset (Cell V E F)} (hs : s ∈ X.barycentric) :
    ∃ t : Finset (LiftCell (G := G) (V := V) (E := E) (F := F)),
      t ∈ (X.voltageCover φ hφ).barycentric ∧ t.image cellProject = s := by
  obtain ⟨w,hw,hsw⟩ := hs.2
  obtain ⟨v,hv,hvw⟩ := X.base_flag_lift φ hφ hw
  let t := v.filter (fun c => cellProject c ∈ s)
  have heq : t.image cellProject = s := by
    ext c
    simp only [t,mem_image,mem_filter]
    constructor
    · rintro ⟨z,⟨hz,hs⟩,rfl⟩
      exact hs
    · intro hc
      have hm : c ∈ v.image cellProject := hvw.symm ▸ hsw hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
      exact ⟨z,⟨hz,hc⟩,rfl⟩
  have hn : t.Nonempty := by
    obtain ⟨c,hc⟩ := hs.1
    have hm : c ∈ t.image cellProject := heq.symm ▸ hc
    obtain ⟨z,hz,_⟩ := mem_image.mp hm
    exact ⟨z,hz⟩
  exact ⟨t,⟨hn,⟨v,hv,Finset.filter_subset _ _⟩⟩,heq⟩

noncomputable section
local instance : DecidableEq (DeckOrbit (G := G) (V := V) (E := E) (F := F)) := Classical.decEq _

/-- Exact simplex comparison under the genuine orbit-cell equivalence. -/
theorem deckOrbit_simplex_iff {s : Finset (DeckOrbit (G := G) (V := V) (E := E) (F := F))} :
    s ∈ (X.voltageCover φ hφ).barycentric.quotient G ↔
      s.map (deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).toEmbedding ∈ X.barycentric := by
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩ := mem_quotient_iff_image.mp hs
    subst s
    have heq : (t.image (orbitQuotMk G)).map (deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).toEmbedding =
        t.image cellProject := by
      ext c
      simp only [mem_map,mem_image,Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨q,⟨d,hd,hq⟩,hc⟩
        exact ⟨d,hd,(congrArg deckOrbitEquiv hq).trans hc⟩
      · rintro ⟨d,hd,hc⟩
        exact ⟨orbitQuotMk G d,⟨d,hd,rfl⟩,hc⟩
    rw [heq]
    exact X.cellProject_face φ hφ ht
  · intro hs
    obtain ⟨t,ht,he⟩ := X.base_simplex_lift φ hφ hs
    apply mem_quotient_iff_image.mpr
    refine ⟨t,ht,?_⟩
    apply Finset.map_injective (deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).toEmbedding
    rw [← he]
    ext c
    simp only [mem_map,mem_image,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨q,⟨d,hd,hq⟩,hc⟩
      exact ⟨d,hd,(congrArg deckOrbitEquiv hq).trans hc⟩
    · rintro ⟨d,hd,hc⟩
      exact ⟨orbitQuotMk G d,⟨d,hd,rfl⟩,hc⟩

#print axioms base_simplex_lift
#print axioms deckOrbit_simplex_iff

end
end RandomThresholds.TriComplex

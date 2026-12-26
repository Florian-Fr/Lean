module

public import TopComb.CircleBoundaryIndex.OpenGluing
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless

@[expose] public section

/-!
# Unions of two open submanifolds

* `TopComb.FramedSurgery.exists_openUnion`: the Hausdorff space `X₁ ∪_φ X₂` for a homeomorphism `φ`
  of an open subset of `X₁` onto an open subset of `X₂` such that the preimages of compact sets
  under `φ` and `φ⁻¹` are closed;
* `TopComb.FramedSurgery.secondCountableTopology_of_cover`: it is second countable if `X₁` and `X₂`
  are;
* `TopComb.FramedSurgery.exists_vectorModel`: a manifold without boundary has a smooth structure
  modelled on any vector space of the same dimension.
-/

noncomputable section

open Set Function Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb.FramedSurgery

section Topology

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- **Gluing along open subsets.** Let `φ` be a homeomorphism of an open subset of `X₁` onto an open
subset of `X₂` such that the preimages of compact sets under `φ` and `φ⁻¹` are closed. Then
`X₁ ∪_φ X₂` is a Hausdorff space `Y` that contains `X₁` and `X₂` as open subspaces. -/
theorem exists_openUnion [T2Space X₁] [T2Space X₂] [LocallyCompactSpace X₁]
    [LocallyCompactSpace X₂] (φ : OpenPartialHomeomorph X₁ X₂)
    (h₁ : ∀ K : Set X₂, IsCompact K → IsClosed (φ.source ∩ φ ⁻¹' K))
    (h₂ : ∀ K : Set X₁, IsCompact K → IsClosed (φ.target ∩ φ.symm ⁻¹' K)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (s₁ : X₁ → Y) (s₂ : X₂ → Y), T2Space Y ∧
      IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧
      (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧ ∀ x y, s₁ x = s₂ y ↔ x ∈ φ.source ∧ φ x = y := by
  let f₁ : X₁ → OnePoint X₁ × OnePoint X₂ := fun x ↦ (x, extendInfty φ x)
  let f₂ : X₂ → OnePoint X₁ × OnePoint X₂ := fun y ↦ (extendInfty φ.symm y, y)
  have hf₁ : Continuous f₁ := OnePoint.continuous_coe.prodMk (continuous_extendInfty φ h₁)
  have hf₂ : Continuous f₂ :=
    (continuous_extendInfty φ.symm h₂).prodMk OnePoint.continuous_coe
  have e₁ : ∀ x ∈ φ.source, f₁ x = f₂ (φ x) := fun x hx ↦ by
    refine Prod.ext ?_ (extendInfty_of_mem φ hx)
    refine Eq.symm ((extendInfty_of_mem φ.symm (φ.map_source hx)).trans ?_)
    exact congrArg _ (φ.left_inv hx)
  have e₂ : ∀ y ∈ φ.target, f₂ y = f₁ (φ.symm y) := fun y hy ↦ by
    rw [e₁ _ (φ.map_target hy), φ.right_inv hy]
  let S : Set (OnePoint X₁ × OnePoint X₂) := range f₁ ∪ range f₂
  let s₁ : X₁ → S := fun x ↦ ⟨f₁ x, .inl (mem_range_self x)⟩
  let s₂ : X₂ → S := fun y ↦ ⟨f₂ y, .inr (mem_range_self y)⟩
  have hs₁ : Continuous s₁ := hf₁.subtype_mk _
  have hs₂ : Continuous s₂ := hf₂.subtype_mk _
  have r₁ : range s₁ = {p | p.1.1 ≠ OnePoint.infty} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact OnePoint.coe_ne_infty x
    · intro hp
      obtain ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩ := p
      · exact ⟨x, rfl⟩
      · by_cases hy : y ∈ φ.target
        · exact ⟨φ.symm y, Subtype.ext (e₂ y hy).symm⟩
        · exact absurd (extendInfty_of_notMem φ.symm hy) hp
  have r₂ : range s₂ = {p | p.1.2 ≠ OnePoint.infty} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact OnePoint.coe_ne_infty x
    · intro hp
      obtain ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩ := p
      · by_cases hx : x ∈ φ.source
        · exact ⟨φ x, Subtype.ext (e₁ x hx).symm⟩
        · exact absurd (extendInfty_of_notMem φ hx) hp
      · exact ⟨y, rfl⟩
  refine ⟨S, inferInstance, s₁, s₂, inferInstance, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_,
    fun x y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact IsEmbedding.of_comp hs₁ (continuous_fst.comp continuous_subtype_val)
      OnePoint.isOpenEmbedding_coe.isEmbedding
  · rw [r₁]
    exact (isOpen_compl_singleton (x := (OnePoint.infty : OnePoint X₁))).preimage
      (continuous_fst.comp continuous_subtype_val)
  · exact IsEmbedding.of_comp hs₂ (continuous_snd.comp continuous_subtype_val)
      OnePoint.isOpenEmbedding_coe.isEmbedding
  · rw [r₂]
    exact (isOpen_compl_singleton (x := (OnePoint.infty : OnePoint X₂))).preimage
      (continuous_snd.comp continuous_subtype_val)
  · rintro ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · have h' : extendInfty φ x = y := congrArg (fun p : S ↦ p.1.2) h
    by_cases hx : x ∈ φ.source
    · exact ⟨hx, OnePoint.coe_injective ((extendInfty_of_mem φ hx).symm.trans h')⟩
    · exact absurd ((extendInfty_of_notMem φ hx).symm.trans h').symm (OnePoint.coe_ne_infty y)
  · rintro ⟨hx, rfl⟩
    exact Subtype.ext (e₁ x hx)

/-- A union of two open subspaces that are second countable is second countable. -/
theorem secondCountableTopology_of_cover {Y : Type} [TopologicalSpace Y]
    [SecondCountableTopology X₁] [SecondCountableTopology X₂] {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (h₁ : IsOpenEmbedding s₁) (h₂ : IsOpenEmbedding s₂) (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂) :
    SecondCountableTopology Y := by
  let U : Bool → Set Y := fun b ↦ cond b (range s₁) (range s₂)
  have hU : ∀ b, SecondCountableTopology (U b) := by
    rintro (_ | _)
    · exact h₂.isEmbedding.toHomeomorph.symm.secondCountableTopology
    · exact h₁.isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) ?_ ?_
  · rintro (_ | _)
    exacts [h₂.isOpen_range, h₁.isOpen_range]
  · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
    exact (hc z).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩

end Topology

section Model

variable {E E' H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E' H') [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M]

/-- **Change of the model space.** A manifold `M` without boundary has a smooth structure modelled
on a given vector space of the dimension of `M`, for which the identity is a diffeomorphism. -/
theorem exists_vectorModel (h : Module.finrank ℝ E' = Module.finrank ℝ E) :
    ∃ (_ : ChartedSpace E M) (_ : IsManifold 𝓘(ℝ, E) ∞ M) (d : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ M),
      ⇑d = id ∧ ⇑d.symm = id := by
  let e : E' ≃L[ℝ] E := .ofFinrankEq h
  let J := I.transContinuousLinearEquiv e
  have : J.Boundaryless := ⟨by
    rw [I.transContinuousLinearEquiv_range, I.range_eq_univ, image_univ, e.surjective.range_eq]⟩
  let _ : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel J M))
  have h1 : IsManifold 𝓘(ℝ, E) ∞ (BoundarylessModel J M) := inferInstance
  let D := BoundarylessModel.diffeomorph J (M := M) ∞
  let d : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ M :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).trans D
  have hd : ⇑d = id := funext fun x ↦
    (congrFun (BoundarylessModel.coe_diffeomorph (I := J) (M := M) ∞) x).trans
      (BoundarylessModel.homeomorph_apply J M x)
  exact ⟨_, h1, d, hd, funext fun x ↦ (congrArg d.symm (congrFun hd x)).symm.trans
    (d.symm_apply_apply x)⟩

end Model

end TopComb.FramedSurgery

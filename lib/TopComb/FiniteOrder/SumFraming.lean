module

public import TopComb.FiniteOrder.RemovingPoints
public import TopComb.FiniteOrder.SumCollar
public import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumFramings
public import TauCeti.Geometry.Manifold.ConnectedSum.Map

@[expose] public section

/-!
# Framings of connected sums with almost framed manifolds

* `TopComb.FiniteOrder.exists_ball_subset`: balls in open sets;
* `TopComb.FiniteOrder.hasFraming_connectedSum_of_finite_compl`: if `M # N` has a smooth open collar
  over a nonempty manifold, then a framing of `M` and a framing of the complement of a finite subset
  of `N` define a framing of `M # N`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace TauCeti.ConnectedSum

open scoped ContDiff Manifold

namespace TopComb.FiniteOrder

variable {E M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Balls in open sets.** -/
theorem exists_ball_subset (U : Opens M) (x : U) : ∃ e : E → U, e 0 = x ∧ IsOpenEmbedding e ∧
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e ∧ IsOpenEmbedding (((↑) : U → M) ∘ e) ∧
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (((↑) : U → M) ∘ e) := by
  obtain ⟨e, h0, he, de⟩ := exists_isOpenEmbedding_isLocalDiffeomorph (F := E) (n := ⊤) x
  exact ⟨e, h0, he, de, U.isOpenEmbedding'.comp he, fun v ↦
    (de v).comp (hg := isLocalDiffeomorph_subtype_val (e v))⟩

variable {K F H S W₁ W₂ : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S]

/-- **Framings of connected sums with almost framed manifolds.** -/
theorem hasFraming_connectedSum_of_finite_compl [ConnectedSpace M] [ConnectedSpace N] [Nonempty S]
    (hE : 1 < Module.rank ℝ E) {U : Opens N} (hU : ((U : Set N)ᶜ).Finite)
    (hM : HasFraming 𝓘(ℝ, E) M (ℝ × K) W₁) (hN : HasFraming 𝓘(ℝ, E) U (ℝ × K) W₂)
    {e₁ : E → M} {e : E → U} (h₁ : IsOpenEmbedding e₁) (he : IsOpenEmbedding e)
    (h₂ : IsOpenEmbedding (((↑) : U → N) ∘ e)) (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁)
    (de : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (((↑) : U → N) ∘ e)) :
    letI := chartedSpace (H := E) h₁ h₂
    haveI : IsManifold 𝓘(ℝ, E) ∞ (ConnectedSum e₁ (((↑) : U → N) ∘ e)) :=
      isManifold (n := ⊤) h₁ h₂ d₁ d₂
    ∀ (c : OpenCollar (ConnectedSum e₁ (((↑) : U → N) ∘ e)) S), c.IsSmooth (E := E) J →
      HasFraming 𝓘(ℝ, E) (ConnectedSum e₁ (((↑) : U → N) ∘ e)) (ℝ × K) (E × (ℝ × K)) := by
  let i₁ := chartedSpace (H := E) h₁ he
  let i₂ := chartedSpace (H := E) h₁ h₂
  have m₁ : IsManifold 𝓘(ℝ, E) ∞ (ConnectedSum e₁ e) := isManifold (n := ⊤) h₁ he d₁ de
  have m₂ : IsManifold 𝓘(ℝ, E) ∞ (ConnectedSum e₁ (((↑) : U → N) ∘ e)) :=
    isManifold (n := ⊤) h₁ h₂ d₁ d₂
  intro c hc
  have : T2Space (ConnectedSum e₁ (((↑) : U → N) ∘ e)) := t2Space h₁ h₂
  have : ConnectedSpace (ConnectedSum e₁ (((↑) : U → N) ∘ e)) := connectedSpace hE h₁ h₂
  have h := hasFraming_connectedSum hM hN h₁ he d₁ de
  let j : ConnectedSum e₁ e → ConnectedSum e₁ (((↑) : U → N) ∘ e) :=
    ConnectedSum.map id (↑) injective_id Subtype.val_injective rfl rfl
  have hj : IsOpenEmbedding j := isOpenEmbedding_map _ _ _ _ .id U.isOpenEmbedding' h₁ he
  have dj : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j :=
    isLocalDiffeomorph_map (n := ⊤) _ _ _ _ (Diffeomorph.refl _ _ _).isLocalDiffeomorph
      isLocalDiffeomorph_subtype_val h₁ he h₁ h₂ d₁ de
  let O : Opens (ConnectedSum e₁ (((↑) : U → N) ∘ e)) := ⟨range j, hj.isOpen_range⟩
  refine OpenCollar.hasFraming_of_finite_compl hc (U := O) ?_ ?_
  · -- the points outside of the range come from the finite set
    refine ((hU.preimage (f := ((↑) : puncture (((↑) : U → N) ∘ e) → N))
      Subtype.val_injective.injOn).image (inr e₁ (((↑) : U → N) ∘ e))).subset fun z hz ↦ ?_
    have hz' : z ∉ range j := hz
    rw [show range j = _ from range_map _ _ _ _] at hz'
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
    · exact absurd (.inl ⟨x, ⟨x, rfl⟩, rfl⟩) hz'
    · exact ⟨y, fun hy ↦ hz' (.inr ⟨y, ⟨⟨y, hy⟩, rfl⟩, rfl⟩), rfl⟩
  · let f : O → ConnectedSum e₁ e := fun z ↦ hj.toHomeomorph.symm z
    have hf : ∀ x, f ⟨j x, mem_range_self x⟩ = x := fun x ↦ hj.toHomeomorph.symm_apply_apply x
    refine h.of_isLocalDiffeomorph (f := f) ?_
    rintro ⟨_, x, rfl⟩
    let jO : ConnectedSum e₁ e → O := fun x ↦ ⟨j x, mem_range_self x⟩
    have dj' : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ jO x :=
      IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : O → _)) (dj x)
        (isLocalDiffeomorph_subtype_val _) (hj.continuous.subtype_mk _).continuousAt
    have hc : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f ∘ jO) x := by
      rw [show f ∘ jO = id from funext hf]
      exact (Diffeomorph.refl 𝓘(ℝ, E) (ConnectedSum e₁ e) ∞).isLocalDiffeomorph x
    exact IsLocalDiffeomorphAt.of_comp_right hc dj'

end TopComb.FiniteOrder

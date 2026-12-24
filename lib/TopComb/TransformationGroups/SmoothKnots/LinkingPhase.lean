module

public import TopComb.TransformationGroups.SmoothKnots.Pairs
public import TopComb.Index.BoundaryDegree
public import TopComb.Cohomology.AlexanderDuality.LinkingCircle
public import TopComb.TransformationGroups.KnotSpaceBoundary

/-!
# Maps of the complement of a codimension two submanifold to the circle

Let `X` be a compact contractible smooth manifold with boundary of dimension `k + 3`, `k ≥ 1`, and
`Σ ⊆ ∂X` a closed oriented submanifold of codimension two.

* `TopComb.exists_boundaryData`: a collar of `∂X`, charts of `X - ∂X` and an orientation of `∂X`.
* `TopComb.IsKnotPair.exists_linkingPhase`: there is a map `∂X - Σ → S¹` of degree `±1` on all small
  circles around `Σ`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module TauCeti

open TopComb.Cech TopComb.AlexanderDuality TopComb.BoundaryDegree

open scoped ContDiff Manifold

namespace TopComb

/-- The boundary orientation, for a boundary given as a set. -/
theorem exists_orientation_of_compl_range {X M E G : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {m : ℕ} (o : HomologicalOrientation M E (m + 1 + 1))
    (hE : finrank ℝ E = m + 1 + 1) {ι : M → X} (hι : IsOpenEmbedding ι)
    {S : Set X} (hS : (range ι)ᶜ = S) (hf : IsCollared (Subtype.val : S → X)) [ChartedSpace G S] :
    Nonempty (HomologicalOrientation S G (m + 1)) := by
  subst hS
  obtain ⟨oB, -⟩ := exists_boundaryOrientation (G := G) o hE hι hf
  exact ⟨oB⟩

variable {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]

/-- A compact manifold with boundary is second countable. -/
theorem secondCountableTopology_of_chartedSpace (k : ℕ) (X : Type) [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] :
    SecondCountableTopology X := by
  have := (𝓡∂ (k + 2 + 1)).secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (k + 2 + 1)) X

/-- **The boundary of a compact contractible manifold**: a collar, charts of the interior and an
orientation of the boundary. -/
theorem exists_boundaryData [ContractibleSpace X] :
    ∃ c : BoundaryCollar ((𝓡∂ (k + 2 + 1)).boundary X) X,
      c.bottom = ⟨Subtype.val, continuous_subtype_val⟩ ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ) ∧
      Nonempty (HomologicalOrientation ((𝓡∂ (k + 2 + 1)).boundary X)
        (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) := by
  have hX : IsManifoldWithBoundaryOfDim X (k + 2) :=
    isManifoldWithBoundaryOfDim_of_chartedSpace
  have h1 : ∀ S : Set X, manifoldBoundary X (k + 2) = S → ∃ c : BoundaryCollar S X,
      c.bottom = ⟨Subtype.val, continuous_subtype_val⟩ ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ) := by
    rintro S rfl
    exact hX.exists_collar_and_charts
  obtain ⟨c, hc, ⟨i1⟩⟩ := h1 _ (manifoldBoundary_eq_boundary (X := X))
  refine ⟨c, hc, ⟨i1⟩, ?_⟩
  have : ContractibleSpace ↥(range c.bottom)ᶜ := c.contractibleSpace_interior
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := ↥(range c.bottom)ᶜ) (E := EuclideanSpace ℝ (Fin (k + 3))) (d := k + 3)
    finrank_euclideanSpace_fin
  have hcl : IsClosed (range c.bottom) := c.isClosed_range_bottom
  refine exists_orientation_of_compl_range (m := k + 1) o finrank_euclideanSpace_fin
    hcl.isOpen_compl.isOpenEmbedding_subtypeVal ?_
    isCollared_subtypeVal_boundary_of_compactSpace
  rw [Subtype.range_coe, compl_compl, hc]
  exact Subtype.range_coe

/-- **The phase of a knot pair**: a map `∂X - Σ → S¹` that has degree `±1` on the circles
`z ↦ e(0, z)` for all open embeddings `e : ℝᵏ × ℂ → ∂X` with `e⁻¹(Σ) = ℝᵏ × 0`. -/
theorem IsKnotPair.exists_linkingPhase (hk : k ≠ 0)
    {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} (h : IsKnotPair Z) :
    ∃ f : C(complOpens h.isClosed, Circle),
      ∀ (e : C(EuclideanSpace ℝ (Fin k) × ℂ, (𝓡∂ (k + 2 + 1)).boundary X)),
        IsOpenEmbedding e → ∀ heA : ∀ p, e p ∈ Z ↔ p.2 = 0,
          IsUnit (f.comp (linkingCircle h.isClosed e heA 0)).circleDegree := by
  have := h.contractible
  obtain ⟨c, hc, ⟨i1⟩, ⟨oB⟩⟩ := exists_boundaryData (k := k) (X := X)
  obtain ⟨i2, ⟨oA⟩⟩ := h.orientable
  have : SecondCountableTopology X :=
    secondCountableTopology_of_chartedSpace k X
  have hcl : IsClosed ((𝓡∂ (k + 2 + 1)).boundary X) :=
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
  have : CompactSpace ((𝓡∂ (k + 2 + 1)).boundary X) := isCompact_iff_compactSpace.1 hcl.isCompact
  have := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  obtain ⟨f, hf⟩ := c.exists_meridian_values oB h.isClosed oA hk (LocallyConstant.const _ 1)
  refine ⟨f, fun e he heA ↦ ?_⟩
  let a : Z := ⟨e (0, 0), (heA _).2 rfl⟩
  obtain ⟨g, hg, hgm⟩ := exists_meridian_eq oB finrank_euclideanSpace_fin h.isClosed oA
    finrank_euclideanSpace_fin rfl he heA 0 (a := a) rfl
  obtain ⟨u, hu⟩ := exists_circlePairing_generator hg
  have h₁ : (1 : ℤ) = u * (f.comp (linkingCircle h.isClosed e heA 0)).circleDegree :=
    (hf a).symm.trans ((congrArg (circlePairing f) hgm).trans
      ((circlePairing_map _ _ _).trans (hu _)))
  exact .of_mul_eq_one _ (by rw [mul_comm]; exact h₁.symm)

end TopComb

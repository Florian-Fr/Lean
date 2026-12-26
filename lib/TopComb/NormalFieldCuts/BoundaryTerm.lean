module

public import TopComb.InvolutionInvariant.EndEvaluation
public import TopComb.NormalFieldCuts.IndexDecomposition

/-!
# The boundary term of the index of an involution

Let `T` be an involution of a compact manifold `W` of dimension `4n` with boundary `M`, and `w` the
invariant fundamental class with `∂w = i_*u` for `u ∈ H₄ₙ₋₁(M; ℤ)`. By
`TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum` the index of `T` is the sum of
the contributions of the zero set of a transverse normal field and of a term given by the end of the
interior of `W`. This term is the index of the connecting form of a sublevel set `{g < ε}` of `M`
with the functional `z ↦ ⟨z, u⟩`
(`TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum_add`). It is given by `M`, `τ`,
`g` and `u`, and does not depend on `W`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module Function TauCeti
open TopComb.OddFunctionTubes TopComb.InvolutionSignature TopComb.FramedManifolds
open TopComb.OrientationCovers TopComb.InvolutionInvariant

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

variable {l : ℕ} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (l + 1 + 1)) W] [IsManifold (𝓡∂ (l + 1 + 1)) ∞ W]
  [CompactSpace W] [T2Space W]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) X]
  [IsManifold (𝓡 (l + 1 + 1)) ∞ X] [T2Space X] [Nonempty X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1))) M]
  [IsManifold (𝓡 (l + 1)) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : C(W, W)} {S : X → X} {e : X → W} {τ : C(M, M)} {i : M → W} {c : ClosedCollar W M}
  {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (l + 1 + 1)) x} {g : M → ℝ}
  {w : PairHomology W ((𝓡∂ (l + 1 + 1)).boundary W) (l + 1 + 1)}

/-- **The index of an involution as a sum over the zero set and a term of the boundary.** Let
`dim W = 4n`, let the involution `T` of `W` preserve the fundamental class `w`, and let
`∂w = i_*u`. For `p = 0, …, n` let `Yₚ` be the part of rank `2n - 2p` of the zero set of the
transverse normal field `ξ₁`. There are a radius `ρ` and classes `Ωₚ` of the tubes `Nₚ` of `ν ⊕ ν`
over `Yₚ`, locally of the form `Θ_u ⌣ Θ_w`, such that for all small `ε > 0` the index of `T` is the
sum of the indices of the manifolds `Yₚ` with respect to the functionals `z ↦ ⟨π^*z ⌣ Ωₚ, [Nₚ]⟩` and
of the index of the connecting form of the sublevel set `{g < ε}` of `M` with the functional
`z ↦ ⟨z, u⟩`. -/
theorem AdaptedTube.exists_involutionIndex_eq_sum_add {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (h : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1)
    (D : AdaptedTube T S e c ξ₁ g) (hX : IsInterior (l + 1) T S e)
    (hT : ContMDiff (𝓡∂ (l + 1 + 1)) (𝓡∂ (l + 1 + 1)) ∞ T)
    (hc : IsSmoothCollar (𝓡∂ (l + 1 + 1)) (𝓡 (l + 1)) T τ i c)
    (hi : IsSmoothEmbedding (𝓡 (l + 1)) (𝓡∂ (l + 1 + 1)) ∞ i)
    (hib : range i = (𝓡∂ (l + 1 + 1)).boundary W)
    (hTb : MapsTo T ((𝓡∂ (l + 1 + 1)).boundary W) ((𝓡∂ (l + 1 + 1)).boundary W))
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (l + 1 + 1))) (l + 1 + 1)}
    (ho : IsRestrictedOrientation hX.isOpenEmbedding hX.notMem_boundary w o)
    (hS : IsOpenEmbedding S) (hoS : o.comap hS = o)
    (ht : IsTransverseField (𝓡∂ (l + 1 + 1)) T ξ₁) (hτ : Function.Involutive τ)
    (hg : ContMDiff (𝓡 (l + 1)) 𝓘(ℝ, ℝ) ∞ g) (hgτ : ∀ y, g (τ y) = -g y)
    (hgr : HasRegularZeros (𝓡 (l + 1)) g) {u : AbsHomology M (l + 1)}
    (hu : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (l + 1 + 1)).boundary W)).singularHomologyδ
      intObj (l + 1 + 1) (l + 1) rfl w = SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
        (⟨fun y => ⟨i y, hib ▸ mem_range_self y⟩, hi.isEmbedding.continuous.subtype_mk _⟩ :
          C(M, (𝓡∂ (l + 1 + 1)).boundary W)))) intObj (l + 1) u) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (_ : 4 * ρ ^ 2 ≤ D.ρ ^ 2)
      (h₂ : ∀ p : Fin (n + 1), (2 * (p : ℕ) + 2 * p) +
        (finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2 * p))) +
          finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2 * p)))) = l + 1 + 1)
      (Ω : ∀ p : Fin (n + 1), PairH ℝ (D.rankTube (2 * n - 2 * p) ρ) (tubeCompl _ ρ)
        (finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2 * p))) +
          finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2 * p)))))
      (ι : ∀ p : Fin (n + 1), C(D.rankTube (2 * n - 2 * p) ρ, X))
      (hι : ∀ p, IsOpenEmbedding (ι p))
      (_ : ∀ p : Fin (n + 1), CompactSpace (D.rankPart (2 * n - 2 * p))),
      (∀ p : Fin (n + 1), IsLocalSquare (EuclideanSpace ℝ (Fin (2 * n - 2 * p))) (Ω p)) ∧
      (∀ p z, ι p z = D.tube (partPoint D.continuousOn (D.rankPart_subset _) z)) ∧
      ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
        ∃ (hL : IsOpen {y | g y < ε}) (hLτ : {y | g y < ε} ∪ τ ⁻¹' {y | g y < ε} = univ),
        ∀ [∀ p : Fin (n + 1), ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1)))
            (D.rankTube (2 * n - 2 * p) ρ)],
          involutionIndex h T hTb w =
            ∑ p : Fin (n + 1), cupIndex rfl (orientedFunctional (o.comap (hι p))
              finrank_euclideanSpace_fin hρ (Ω p) (h₂ p)) +
            quadIndex (LinearMap.BilinMap.toQuadraticMap
              (connectingForm τ hL hLτ h' (absEval (k := ℝ) u))) := by
  have hr := hX.range_eq_dist hc hib
  obtain ⟨ρ, hρ, hρD, R, hR, h₂, Ω, ι, hι, hK, hΩ, hιt, ε₀, hε₀, H⟩ :=
    D.exists_involutionIndex_eq_sum h' hjn h hX hT hc hi hib hr hTb ho hS hoS ht hτ hg hgτ hgr
  refine ⟨ρ, hρ, hρD, h₂, Ω, ι, hι, hK, hΩ, hιt, ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨hL, hLτ, R₁, R₂, h₀, h₁, h₃⟩ := H ε hε hεε
  refine ⟨hL, hLτ, ?_⟩
  intro _
  let d := c.interior hX.isOpenEmbedding hr
  obtain ⟨hκ, _⟩ := isOpenEmbedding_endOfCollar d hR
  let N : TopologicalSpace.Opens X := ⟨range (endOfCollar d hR), hκ.isOpen_range⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) (M × Ioi R) :=
    chartedSpaceOfIsOpenEmbedding (U := fun _ : Unit => N)
      (fun _ => hκ.isEmbedding.toHomeomorph.symm.isOpenEmbedding)
      fun z => ⟨(), hκ.isEmbedding.toHomeomorph z, Homeomorph.symm_apply_apply _ z⟩
  rw [h₃]
  have hR₀ : 0 < R := (inv_pos.2 d.size_pos).trans_le hR
  have h₄ : endEval (k := ℝ) (o.comap hκ) finrank_euclideanSpace_fin h₀ h₁ = absEval u :=
    endEval_eq_absEval finrank_euclideanSpace_fin hX.isOpenEmbedding c hr (hc.boundary_eq hib) ho
      (i := ⟨fun y => ⟨i y, hib ▸ mem_range_self y⟩, hi.isEmbedding.continuous.subtype_mk _⟩)
      (fun y => hc.param_zero y) hu hR₀ (inv_le_of_inv_le₀ c.size_pos hR) h₀ h₁ hκ fun z => by
        have h₅ := inv_mem_collar d hR z.2.2
        exact invFun_eq (c.exists_param_eq hr z.1 h₅.1 h₅.2)
  exact congrArg (fun μ => _ + quadIndex (LinearMap.BilinMap.toQuadraticMap
    (connectingForm τ hL hLτ h' μ))) h₄

end TopComb.NormalFieldCuts

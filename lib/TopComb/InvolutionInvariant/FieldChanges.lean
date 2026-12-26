module

public import TopComb.InvolutionInvariant.Fillings
public import TopComb.InvolutionInvariant.CollarStrata
public import TopComb.InvolutionInvariant.ZeroSetParts

@[expose] public section

/-!
# Change of the normal field

Let `W` be a filling of the closed manifold `M` with an involution, and let `ξ` and `ξ'` be normal
fields on `M` without zeros on the fixed set. If the fixed set of `M` has no middle cohomology, then
the parts of the zero sets of transverse extensions of `ξ` and of `ξ'` have the same index
(`TopComb.InvolutionInvariant.IsInvolutionFilling.exists_cupIndex_eq`), and the invariants of `ξ`
and of `ξ'` agree (`TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_eq_of_rat`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

section Interior

variable {m : ℕ} {W M X : Type} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W]
  [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {T : C(W, W)} {τ : M → M}
  {S : X → X} {i : M → W} {c : ClosedCollar W M} {e : X → W} {q d k : ℕ}
  {ζ ζ' : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {η η' : ∀ x : X, TangentSpace (𝓡 (m + 1)) x}

/-- **The index for two fields that agree outside of a collar.** Let the normal field `ζ'` agree
with `ζ` at the distance `≥ s` from the boundary, and let the zeros of `ζ` have a distance `> s`.
Let `Hᵈ(F; ℝ) = 0` for the part `F` of the fixed set of the boundary with normal spaces of
dimension `q`. The index of the zeros of `ζ'` on the part of rank `q` is the index of the zeros of
`ζ`, for a functional with the signs of the orientation induced by `w`. -/
theorem HasFamilySigns.exists_cupIndex_eq (hX : IsInterior m T S e)
    (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ζ (e x))
    (hr' : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η' x) = ζ' (e x))
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hζ : IsNormalField (𝓡∂ (m + 1)) T ζ)
    (hζ' : IsNormalField (𝓡∂ (m + 1)) T ζ') (hη : IsNormalField (𝓡 (m + 1)) S η)
    (hη' : IsNormalField (𝓡 (m + 1)) S η') (ht' : IsTransverseField (𝓡∂ (m + 1)) T ζ')
    (hT : Involutive T) (hτ : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hce : range e = {x | 0 < c.dist x}) {s : ℝ}
    (hs : 0 < s) (hsc : s < c.size) (hζζ' : ∀ x, s ≤ c.dist x → ζ' x = ζ x)
    (hsζ : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ζ, s < c.dist x)
    (hYc : CompactSpace (e ⁻¹' zeroPart T ζ' q : Set X))
    [C : ChartedSpace (EuclideanSpace ℝ (Fin d)) (e ⁻¹' zeroPart T ζ' q : Set X)]
    (hF : Subsingleton (AbsH ℝ (stratum (𝓡 m) τ q) d)) (hk : k + k = d) (hk₂ : Even k)
    (hq : Even q) {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    (ho : IsRestrictedOrientation hX.isOpenEmbedding hX.notMem_boundary w o)
    {h : d + (q + q) = m + 1} {φ : AbsH ℝ (e ⁻¹' zeroPart T ζ' q : Set X) d →ₗ[ℝ] ℝ}
    (hφ : HasFamilySigns S η' (pointFunctional o finrank_euclideanSpace_fin) h φ) :
    ∃ ψ : AbsH ℝ (zeroPart T ζ q) d →ₗ[ℝ] ℝ, HasInducedSigns T ζ w h ψ ∧
      cupIndex hk ψ = cupIndex hk φ := by
  let Y : Set X := e ⁻¹' zeroPart T ζ' q
  have hdc : Continuous fun x : X ↦ c.dist (e x) :=
    c.continuous_dist.comp hX.isOpenEmbedding.continuous
  -- no zero has the distance `s`
  have hne (x) (hx : x ∈ Y) (h₁ : s ≤ c.dist (e x)) : s < c.dist (e x) ∧ e x ∈ zeroPart T ζ q := by
    have h₂ : e x ∈ zeroSet (𝓡∂ (m + 1)) T ζ := ⟨hx.1.1, (hζζ' _ h₁).symm.trans hx.1.2⟩
    exact ⟨hsζ _ h₂, h₂, hx.2⟩
  let A : Fin 2 → Set X := ![e ⁻¹' zeroPart T ζ q, Y ∩ {x | c.dist (e x) < s}]
  have hA₀ : e ⁻¹' zeroPart T ζ q = Y ∩ {x | s < c.dist (e x)} := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ (hne x hx.1 (le_of_lt hx.2)).2
    have h₁ := hsζ _ hx.1
    exact ⟨⟨⟨hx.1.1, (hζζ' _ h₁.le).trans hx.1.2⟩, hx.2⟩, h₁⟩
  have hN₀ : IsOpen {x : X | s < c.dist (e x)} := isOpen_lt continuous_const hdc
  have hN₁ : IsOpen {x : X | c.dist (e x) < s} := isOpen_lt hdc continuous_const
  have hAY : ∀ i, A i ⊆ Y := by
    intro i
    fin_cases i
    exacts [hA₀.subset.trans inter_subset_left, inter_subset_left]
  have hAo : ∀ i, ∃ N, IsOpen N ∧ A i = Y ∩ N := by
    intro i
    fin_cases i
    exacts [⟨_, hN₀, hA₀⟩, ⟨_, hN₁, rfl⟩]
  have hfin : FiniteDimensional ℝ (AbsH ℝ Y k) :=
    finiteDimensional_absH ℝ Y (EuclideanSpace ℝ (Fin d)) k
  obtain ⟨ψ, hψ, hi⟩ := exists_split_functional hAY hAo
    (disjoint_left.2 fun x hx hx' ↦ (show s < c.dist (e x) from (hA₀.subset hx).2).not_gt hx'.2)
    (fun x hx ↦ (lt_or_ge (c.dist (e x)) s).elim (fun h₁ ↦ .inr ⟨hx, h₁⟩)
      fun h₁ ↦ .inl (hne x hx h₁).2) hk φ
  -- the zeros of `ζ`
  have h₀ : HasFamilySigns S η (pointFunctional o finrank_euclideanSpace_fin) h (ψ 0) :=
    hφ.of_part hN₀ hA₀ (hAY 0) (fun y hy ↦ by
      filter_upwards [hN₀.mem_nhds (hA₀.subset hy).2] with x hx
      refine (hX.bijective_mfderiv x).1 ((hr x).trans ((hζζ' _ (le_of_lt hx)).symm.trans
        (hr' x).symm))) (hψ 0)
  have hYe : zeroPart T ζ q ⊆ range e := fun x hx ↦ hce.symm.subset (hs.trans (hsζ x hx.1))
  refine ⟨_, h₀.hasInducedSigns hX hr hsm hζ hη hYe inter_subset_left ho,
    (cupIndex_comp_absPull hk _ (bijective_absPull_homeomorph _ _) _).trans ?_⟩
  -- the zeros in the collar
  have h₁ : HasFamilySigns S η' (pointFunctional o finrank_euclideanSpace_fin) h (ψ 1) :=
    hφ.of_part hN₁ rfl (hAY 1) (fun y _ ↦ .of_forall fun _ ↦ rfl) (hψ 1)
  have hYz : A 1 ⊆ zeroSet (𝓡 (m + 1)) S η' := fun x hx ↦
    (zeroSet_interior hX hr').symm.subset hx.1.1
  let U : TopologicalSpace.Opens Y := ⟨Subtype.val ⁻¹' {x | c.dist (e x) < s},
    hN₁.preimage continuous_subtype_val⟩
  let eU : A 1 ≃ₜ U :=
    { toFun := fun x ↦ ⟨⟨x, x.2.1⟩, x.2.2⟩
      invFun := fun x ↦ ⟨x, x.1.2, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (A 1) := chartedSpaceOfHomeomorph _ eU
  have hAc : IsCompact (A 1) := by
    have h₂ : A 1 = Y ∩ {x | c.dist (e x) ≤ s} := by
      refine Subset.antisymm (fun x hx ↦ ⟨hx.1, ?_⟩) fun x hx ↦ ⟨hx.1, ?_⟩
      · exact le_of_lt (show c.dist (e x) < s from hx.2)
      · exact lt_of_not_ge fun h₂ ↦ (hne x hx.1 h₂).1.not_ge hx.2
    rw [h₂]
    exact (isCompact_iff_compactSpace.2 hYc).inter_right (isClosed_le hdc continuous_const)
  have hK := subsingleton_absH_collar hc hsm hτ hX.isOpenEmbedding hce hF hs hsc
  have h₂ := h₁.cupIndex_eq_zero_of_subset (N₁ := {x | c.dist (e x) < s})
    (K := {x : X | e x ∈ stratum (𝓡∂ (m + 1)) T q ∧ c.dist (e x) < s}) hX hr' hsm hζ' hη' ht' hT hAc
    hYz (fun x hx ↦ (stratum_interior hX hsm).symm.subset hx.1) hN₁ (fun x hx ↦ hx.2)
    (fun x hx ↦ ⟨(stratum_interior hX hsm).subset hx.2, hx.1⟩)
    (fun x hx ↦ (stratum_interior hX hsm).symm.subset hx.1.2)
    (fun y hy hy' ↦ ⟨⟨(zeroSet_interior hX hr').subset hy', hy.1⟩, hy.2⟩) hK hk hk₂ hq
  rw [hi, h₂, add_zero]

end Interior

section Fillings

variable {l : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1))) M]
  [IsManifold (𝓡 (l + 1)) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (l + 1 + 1)) W]
  [IsManifold (𝓡∂ (l + 1 + 1)) ∞ W] [CompactSpace W] [T2Space W] {τ : C(M, M)}
  {u : AbsHomology M (l + 1)} {T : C(W, W)} {i : M → W}
  {w : PairHomology W ((𝓡∂ (l + 1 + 1)).boundary W) (l + 1 + 1)}
  {ξ ξ' : ∀ y : M, TangentSpace (𝓡 (l + 1)) y}

/-- **Change of the normal field.** Let `H₄ₚ(Fₚ; ℚ) = 0` for the parts `Fₚ` of dimension
`2n + 2p - 1` of the fixed set of `τ`, `dim W = 4n`. The normal fields `ξ` and `ξ'` without zeros on
the fixed set have transverse extensions `ζ` and `ζ'` to `W` whose zero sets have parts with the
same indices, for functionals with the signs of the induced orientations. -/
theorem IsInvolutionFilling.exists_cupIndex_eq {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (hW : IsInvolutionFilling τ u T i w) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (hξ : IsNormalField (𝓡 (l + 1)) τ ξ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (hξ' : IsNormalField (𝓡 (l + 1)) τ ξ')
    (h₀' : ∀ y, τ y = y → ξ' y ≠ 0)
    (h₂ : ∀ p : Fin (n + 1), (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) =
      l + 1 + 1)
    (hF : ∀ p : Fin (n + 1), Subsingleton (((singularChains ℚ).obj
      (TopCat.of (stratum (𝓡 (l + 1)) τ (2 * n - 2 * p)))).homology (2 * (p : ℕ) + 2 * p))) :
    ∃ ζ ζ' : ∀ x : W, TangentSpace (𝓡∂ (l + 1 + 1)) x, IsTransverseExtension τ T i ξ ζ ∧
      IsTransverseExtension τ T i ξ' ζ' ∧ ∀ p : Fin (n + 1),
        ∃ (φ : AbsH ℝ (zeroPart T ζ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ)
          (φ' : AbsH ℝ (zeroPart T ζ' (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ),
          HasInducedSigns T ζ w (h₂ p) φ ∧ HasInducedSigns T ζ' w (h₂ p) φ' ∧
            cupIndex rfl φ = cupIndex rfl φ' := by
  obtain ⟨c, hc⟩ := exists_isSmoothCollar hW.involutive hW.contMDiff hτ hτs
    hW.isSmoothEmbedding hW.range_eq hW.map_invol
  obtain ⟨s, hs, hsc, ζ, ζ', ⟨hζ, ht, he⟩, ⟨hζ', ht', he'⟩, hζζ', hsζ⟩ :=
    exists_joined_extensions hW.involutive hW.contMDiff hτ hτs hW.isSmoothEmbedding hW.range_eq
      hW.map_invol hc hξ h₀ hξ' h₀'
  have h₁ : IsTransverseExtension τ T i ξ ζ := ⟨hζ, ht, he⟩
  have h₁' : IsTransverseExtension τ T i ξ' ζ' := ⟨hζ', ht', he'⟩
  refine ⟨ζ, ζ', h₁, h₁', fun p ↦ ?_⟩
  obtain ⟨g, hg, hgr⟩ := exists_isAdapted_filling hτ hτs hξ' h₀'
  obtain ⟨X, _, _, S, e, c', _, _, _, hX, hc', ⟨D⟩⟩ := hW.exists_adaptedTube hτ hτs h₀' h₁' hg hgr
  obtain ⟨o, ho, hoS⟩ := hX.exists_orientation hc' hW.range_eq hW.involutive
    hW.isRelFundamentalClass hW.mapsTo (hW.pairPush_eq _)
  have hS : IsOpenEmbedding S := (Homeomorph.mk ⟨S, S, hX.invol, hX.invol⟩
    hX.contMDiff_invol.continuous hX.contMDiff_invol.continuous).isOpenEmbedding
  obtain ⟨η, hη, hr⟩ := hX.exists_isNormalField hW.contMDiff hW.involutive hζ
  obtain ⟨η', hη', hr'⟩ := hX.exists_isNormalField hW.contMDiff hW.involutive hζ'
  have hYe : zeroSet (𝓡∂ (l + 1 + 1)) T ζ' ⊆ range e := hX.range_eq ▸ h₁'.zeroSet_subset hW h₀'
  obtain ⟨ρ, hρ, hρD, h₃, Ω, ι, hι, hK, hΩ, hιt, -⟩ :=
    D.exists_involutionIndex_eq_sum_add h' hjn (by omega) hX hW.contMDiff hc' hW.isSmoothEmbedding
      hW.range_eq hW.mapsTo ho hS (hoS hS) ht' hτ hg.contMDiff hg.odd hgr hW.boundary_eq
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) (D.rankTube (2 * n - 2 * p) ρ) :=
    let N : TopologicalSpace.Opens X := ⟨range (ι p), (hι p).isOpen_range⟩
    chartedSpaceOfHomeomorph (B := N) _ (hι p).isEmbedding.toHomeomorph
  obtain ⟨_, -, -, ⟨φX, hφX⟩, -⟩ := exists_hasInducedSigns_rankTube hX hr' hW.contMDiff hζ' hη' ht'
    hW.involutive hc' (hX.range_eq_dist hc' hW.range_eq) D hρ hρD hYe (hΩ p) (hι p) (hιt p) ho
    (h₃ p) (h₂ p)
  obtain ⟨_, hC⟩ := hW.compactSpace_zeroPart hτ hτs hξ' h₀' h₁' (2 * n - 2 * p)
  obtain ⟨_⟩ := hC _ (h₂ p)
  have hY : zeroPart T ζ' (2 * n - 2 * p) ⊆ range e := inter_subset_left.trans hYe
  let eY := interiorHomeomorph hX.isOpenEmbedding hY
  let _ := chartedSpaceOfHomeomorph (EuclideanSpace ℝ (Fin (2 * (p : ℕ) + 2 * p))) eY
  obtain ⟨φ, hφ, h₄⟩ := hφX.exists_cupIndex_eq hX hr hr' hW.contMDiff hζ hζ' hη hη' ht'
    hW.involutive hτs hc (hX.range_eq_dist hc hW.range_eq) hs hsc hζζ' hsζ eY.symm.compactSpace
    (subsingleton_absH_of_rat (hF p)) rfl (even_two_mul _) ⟨n - p, by omega⟩ ho
  exact ⟨φ, _, hφ, hφX.hasInducedSigns hX hr' hW.contMDiff hζ' hη' hY inter_subset_left ho,
    h₄.trans (cupIndex_comp_absPull rfl _ (bijective_absPull_homeomorph eY _) _).symm⟩

/-- **The index does not depend on the normal field.** Let `H₄ₚ(Fₚ; ℚ) = 0` for the parts `Fₚ` of
dimension `2n + 2p - 1` of the fixed set of `τ`, `dim W = 4n`. The sum of the indices of the parts
of the zero set is the same for all transverse extensions to `W` of all normal fields on `M` without
zeros on the fixed set. -/
theorem IsInvolutionFilling.sum_cupIndex_eq_of_rat {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (hW : IsInvolutionFilling τ u T i w) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (hξ : IsNormalField (𝓡 (l + 1)) τ ξ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (hξ' : IsNormalField (𝓡 (l + 1)) τ ξ')
    (h₀' : ∀ y, τ y = y → ξ' y ≠ 0) {ξ₁ ξ₁' : ∀ x : W, TangentSpace (𝓡∂ (l + 1 + 1)) x}
    (h₁ : IsTransverseExtension τ T i ξ ξ₁) (h₁' : IsTransverseExtension τ T i ξ' ξ₁')
    (h₂ : ∀ p : Fin (n + 1), (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) =
      l + 1 + 1)
    (hF : ∀ p : Fin (n + 1), Subsingleton (((singularChains ℚ).obj
      (TopCat.of (stratum (𝓡 (l + 1)) τ (2 * n - 2 * p)))).homology (2 * (p : ℕ) + 2 * p)))
    {φ : ∀ p : Fin (n + 1), AbsH ℝ (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ}
    {φ' : ∀ p : Fin (n + 1),
      AbsH ℝ (zeroPart T ξ₁' (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ}
    (hφ : ∀ p, HasInducedSigns T ξ₁ w (h₂ p) (φ p))
    (hφ' : ∀ p, HasInducedSigns T ξ₁' w (h₂ p) (φ' p)) :
    ∑ p : Fin (n + 1), cupIndex rfl (φ p) = ∑ p : Fin (n + 1), cupIndex rfl (φ' p) := by
  obtain ⟨ζ, ζ', hζ, hζ', H⟩ := hW.exists_cupIndex_eq h' hjn hτ hτs hξ h₀ hξ' h₀' h₂ hF
  choose ψ ψ' hψ hψ' H using H
  have h₃ := hW.sum_cupIndex_sub_eq h' hjn (by omega) hW hτ hτs hξ h₀ h₁ hζ h₂ hφ hψ
  have h₄ := hW.sum_cupIndex_sub_eq h' hjn (by omega) hW hτ hτs hξ' h₀' h₁' hζ' h₂ hφ' hψ'
  rw [Finset.sum_congr rfl fun p _ ↦ H p] at h₃
  exact sub_left_injective (h₃.trans h₄.symm)

end Fillings

end TopComb.InvolutionInvariant

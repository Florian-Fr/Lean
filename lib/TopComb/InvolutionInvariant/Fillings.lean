module

public import TopComb.InvolutionInvariant.ZeroSetFunctionals
public import TopComb.InvolutionInvariant.IntegralClasses
public import TopComb.NormalFieldCuts.CollarFields

@[expose] public section

/-!
# Fillings of an involution and the index formula

A filling of a closed manifold `M` with an involution `τ` is a compact manifold `W` with `∂W = M`
and with an involution `T` that extends `τ`. For a normal field `ξ` on `M` without zeros on the
fixed set and a transverse extension `ξ₁` to `W`, the index of `T` is the sum of the indices of the
parts of the zero set of `ξ₁` and of a term that depends only on `M`, `τ` and `ξ`
(`TopComb.InvolutionInvariant.IsInvolutionFilling.exists_index_formula`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

section Definitions

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- **Fillings of an involution.** The compact manifold `W` with the involution `T` and the
fundamental class `w` of `(W, ∂W)` is a filling of the closed manifold `M` with the involution `τ`
and the class `u ∈ H_m(M; ℤ)`: the map `i : M → W` is an equivariant smooth embedding onto `∂W`, `T`
is smooth and preserves `w`, and `∂w = i_*u`. -/
structure IsInvolutionFilling (τ : M → M) (u : AbsHomology M m) (T : C(W, W)) (i : M → W)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : Prop where
  involutive : Involutive T
  contMDiff : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i
  range_eq : range i = (𝓡∂ (m + 1)).boundary W
  map_invol : ∀ y, i (τ y) = T (i y)
  isRelFundamentalClass : IsRelFundamentalClass w
  pairPush_eq : ∀ h : MapsTo T ((𝓡∂ (m + 1)).boundary W) ((𝓡∂ (m + 1)).boundary W),
    pairPush T h (m + 1) w = w
  boundary_eq : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ
      intObj (m + 1) m rfl w = SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
        (⟨fun y ↦ ⟨i y, range_eq ▸ mem_range_self y⟩,
          isSmoothEmbedding.isEmbedding.continuous.subtype_mk _⟩ :
            C(M, (𝓡∂ (m + 1)).boundary W)))) intObj m u

theorem IsInvolutionFilling.mapsTo {τ : M → M} {u : AbsHomology M m} {T : C(W, W)} {i : M → W}
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hW : IsInvolutionFilling τ u T i w) :
    MapsTo T ((𝓡∂ (m + 1)).boundary W) ((𝓡∂ (m + 1)).boundary W) := by
  rw [← hW.range_eq]
  rintro _ ⟨y, rfl⟩
  exact ⟨τ y, hW.map_invol y⟩

variable [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **Transverse extensions** of a normal field `ξ` on `M` to the filling `W`: the field `ξ₁` on `W`
is normal and transverse to the zero section on the fixed set, and it is `ξ` on the fixed set of
`M`. -/
structure IsTransverseExtension (τ : M → M) (T : W → W) (i : M → W)
    (ξ : ∀ y : M, TangentSpace (𝓡 m) y) (ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x) : Prop where
  isNormalField : IsNormalField (𝓡∂ (m + 1)) T ξ₁
  isTransverseField : IsTransverseField (𝓡∂ (m + 1)) T ξ₁
  extends_field : ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ξ₁ (i y)

/-- **The part of rank** `q` **of the zero set** of the normal field `ξ₁` on the fixed set of `T`:
the zeros at which the normal space of the fixed set has the dimension `q`. -/
abbrev zeroPart (T : W → W) (ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x) (q : ℕ) : Set W :=
  zeroSet (𝓡∂ (m + 1)) T ξ₁ ∩ stratum (𝓡∂ (m + 1)) T q

/-- The zeros of a transverse extension of a field without zeros are interior points. -/
theorem IsTransverseExtension.zeroSet_subset {τ : M → M} {u : AbsHomology M m} {T : C(W, W)}
    {i : M → W} {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}
    {ξ : ∀ y : M, TangentSpace (𝓡 m) y} {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x}
    (hW : IsInvolutionFilling τ u T i w) (h₁ : IsTransverseExtension τ T i ξ ξ₁)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) :
    zeroSet (𝓡∂ (m + 1)) T ξ₁ ⊆ (𝓡∂ (m + 1)).interior W := by
  rintro x ⟨hx, hx₀⟩
  rw [← ModelWithCorners.compl_boundary, ← hW.range_eq]
  rintro ⟨y, rfl⟩
  have hy : τ y = y := hW.isSmoothEmbedding.isEmbedding.injective ((hW.map_invol y).trans hx)
  refine h₀ y hy (hW.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y ?_)
  exact (h₁.extends_field y hy).trans (hx₀.trans (map_zero _).symm)

end Definitions

section Formula

variable {l : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1))) M]
  [IsManifold (𝓡 (l + 1)) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (l + 1 + 1)) W]
  [IsManifold (𝓡∂ (l + 1 + 1)) ∞ W] [CompactSpace W] [T2Space W] {τ : C(M, M)}
  {u : AbsHomology M (l + 1)} {T : C(W, W)} {i : M → W}
  {w : PairHomology W ((𝓡∂ (l + 1 + 1)).boundary W) (l + 1 + 1)}
  {ξ : ∀ y : M, TangentSpace (𝓡 (l + 1)) y} {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (l + 1 + 1)) x}

/-- The interior of a filling, a collar, and an adapted function with a tube of the zero set. -/
theorem IsInvolutionFilling.exists_adaptedTube (hW : IsInvolutionFilling τ u T i w)
    (hτ : Involutive τ) (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (h₁ : IsTransverseExtension τ T i ξ ξ₁) {g : M → ℝ}
    (hg : IsAdapted (𝓡 (l + 1)) τ ξ g) (hgr : HasRegularZeros (𝓡 (l + 1)) g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) X)
      (S : X → X) (e : X → W) (c : ClosedCollar W M), Nonempty X ∧ T2Space X ∧
        IsManifold (𝓡 (l + 1 + 1)) ∞ X ∧ IsInterior (l + 1) T S e ∧
        IsSmoothCollar (𝓡∂ (l + 1 + 1)) (𝓡 (l + 1)) T τ i c ∧
        Nonempty (AdaptedTube T S e c ξ₁ g) := by
  obtain ⟨X, _, _, S, e, h₂, h₃, _, h₄, hX⟩ := exists_isInterior hW.involutive hW.contMDiff hτ hτs
    hW.isSmoothEmbedding hW.range_eq hW.map_invol
  obtain ⟨c, hc⟩ := exists_isSmoothCollar hW.involutive hW.contMDiff hτ hτs
    hW.isSmoothEmbedding hW.range_eq hW.map_invol
  exact ⟨X, _, _, S, e, c, h₂, h₃, h₄, hX, hc, nonempty_adaptedTube hX hW.involutive hW.contMDiff hc
    (hX.range_eq_dist hc hW.range_eq) h₁.isNormalField h₁.isTransverseField h₁.extends_field h₀ hg
    hgr⟩

omit [Nonempty M] in
/-- An adapted function on the closed manifold `M`. -/
theorem exists_isAdapted_filling (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (hξ : IsNormalField (𝓡 (l + 1)) τ ξ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) :
    ∃ g : M → ℝ, IsAdapted (𝓡 (l + 1)) τ ξ g ∧ HasRegularZeros (𝓡 (l + 1)) g := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin (l + 1))) M
  exact exists_isAdapted hτ hτs hξ h₀

/-- **The parts of the zero set are closed manifolds** of the dimension `d = dim W - 2q`. -/
theorem IsInvolutionFilling.compactSpace_zeroPart (hW : IsInvolutionFilling τ u T i w)
    (hτ : Involutive τ) (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ)
    (hξ : IsNormalField (𝓡 (l + 1)) τ ξ) (h₀ : ∀ y, τ y = y → ξ y ≠ 0)
    (h₁ : IsTransverseExtension τ T i ξ ξ₁) (q : ℕ) :
    CompactSpace (zeroPart T ξ₁ q) ∧ ∀ d, d + (q + q) = l + 1 + 1 →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroPart T ξ₁ q)) := by
  obtain ⟨g, hg, hgr⟩ := exists_isAdapted_filling hτ hτs hξ h₀
  obtain ⟨X, _, _, S, e, c, _, _, _, hX, -, ⟨D⟩⟩ := hW.exists_adaptedTube hτ hτs h₀ h₁ hg hgr
  exact InvolutionInvariant.compactSpace_zeroPart hX hW.contMDiff D q
    (hX.range_eq ▸ h₁.zeroSet_subset hW h₀)

/-- **The zero set is the union of the parts** `Yₚ` of the ranks `2n - 2p`, `dim W = 4n`. -/
theorem IsInvolutionFilling.zeroSet_eq_iUnion {n : ℕ} (hn : l + 1 + 1 = 4 * n)
    (hW : IsInvolutionFilling τ u T i w) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (hξ : IsNormalField (𝓡 (l + 1)) τ ξ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (h₁ : IsTransverseExtension τ T i ξ ξ₁) :
    zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ = ⋃ p : Fin (n + 1), zeroPart T ξ₁ (2 * n - 2 * p) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun p ↦ inter_subset_left)
  obtain ⟨g, hg, hgr⟩ := exists_isAdapted_filling hτ hτs hξ h₀
  obtain ⟨X, _, _, S, e, c, _, _, _, hX, hc, ⟨D⟩⟩ := hW.exists_adaptedTube hτ hτs h₀ h₁ hg hgr
  obtain ⟨o, -, ho⟩ := hX.exists_orientation hc hW.range_eq hW.involutive
    hW.isRelFundamentalClass hW.mapsTo (hW.pairPush_eq _)
  obtain ⟨z, rfl⟩ : x ∈ range e := hX.range_eq ▸ h₁.zeroSet_subset hW h₀ hx
  obtain ⟨p, z', hz, h⟩ := mem_iUnion.1 ((D.iUnion_rankPart hX hn hW.contMDiff h₁.isTransverseField
    _ (ho (Homeomorph.mk ⟨S, S, hX.invol, hX.invol⟩ hX.contMDiff_invol.continuous
      hX.contMDiff_invol.continuous).isOpenEmbedding)).symm.subset ⟨z, hx, rfl⟩)
  rw [D.isSmoothEmbedding.isEmbedding.injective h] at hz
  exact mem_iUnion.2 ⟨p, hx, (stratum_interior hX hW.contMDiff).subset hz.2⟩

/-- The zeros of a transverse extension satisfy the conditions of `IsRegularZeroSet`. -/
theorem IsInvolutionFilling.isRegularZeroSet (hW : IsInvolutionFilling τ u T i w)
    (hτ : Involutive τ) (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (h₁ : IsTransverseExtension τ T i ξ ξ₁) {Y : Set W}
    (hY : Y ⊆ zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁) : IsRegularZeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ Y where
  isTransverse := h₁.isTransverseField
  subset := hY
  isInteriorPoint _ hy := h₁.zeroSet_subset hW h₀ (hY hy)
  mfderiv_mfderiv _ hy := mfderiv_mfderiv_invol hW.involutive hW.contMDiff (hY hy).1
  mfderiv_fieldDeriv y hy _ hv := by
    obtain ⟨X, _, _, S, e, _, _, _, _, hX⟩ := exists_isInterior hW.involutive hW.contMDiff hτ hτs
      hW.isSmoothEmbedding hW.range_eq hW.map_invol
    exact hX.mfderiv_fieldDeriv hW.contMDiff hW.involutive h₁.isNormalField (hY hy)
      (hX.range_eq ▸ h₁.zeroSet_subset hW h₀ (hY hy)) hv

/-- **The index of a part of the zero set** is the same for all functionals with the signs of the
induced orientation. -/
theorem IsInvolutionFilling.cupIndex_eq (hW : IsInvolutionFilling τ u T i w) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (hξ : IsNormalField (𝓡 (l + 1)) τ ξ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (h₁ : IsTransverseExtension τ T i ξ ξ₁) {q d k : ℕ}
    (h : d + (q + q) = l + 1 + 1) (hk : k + k = d) {φ φ' : AbsH ℝ (zeroPart T ξ₁ q) d →ₗ[ℝ] ℝ}
    (hφ : HasInducedSigns T ξ₁ w h φ) (hφ' : HasInducedSigns T ξ₁ w h φ') :
    cupIndex hk φ = cupIndex hk φ' := by
  obtain ⟨_, hC⟩ := hW.compactSpace_zeroPart hτ hτs hξ h₀ h₁ q
  obtain ⟨_⟩ := hC d h
  exact hφ'.cupIndex_eq (EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin hk hφ
    (hW.isRegularZeroSet hτ hτs h₀ h₁ inter_subset_left)

/-- **The index formula of a filling.** Let `dim W = 4n`, let `ξ` be a normal field on `M` without
zeros on the fixed set and `ξ₁` a transverse extension to `W`, and let `g` be a function on `M`
adapted to `ξ` with regular zeros. On the parts `Yₚ` of the zero set of `ξ₁` there are functionals
`φₚ` with the signs of the induced orientation, not zero on the nonzero classes of the points. The
index of `Yₚ` with respect to `φₚ` is zero if
`H⁴ᵖ(Fₚ; ℝ) = 0` for the part `Fₚ` of dimension `2n + 2p` of the fixed set. For all small `ε > 0`
the index of `T` is the sum of the indices of the manifolds `Yₚ` and of a term that depends only on
`M`, `τ`, `u`, `g` and `ε`. -/
theorem IsInvolutionFilling.exists_index_formula {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (h : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1)
    (hW : IsInvolutionFilling τ u T i w) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (h₀ : ∀ y, τ y = y → ξ y ≠ 0)
    (h₁ : IsTransverseExtension τ T i ξ ξ₁) {g : M → ℝ} (hg : IsAdapted (𝓡 (l + 1)) τ ξ g)
    (hgr : HasRegularZeros (𝓡 (l + 1)) g)
    (h₂ : ∀ p : Fin (n + 1), (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) =
      l + 1 + 1) :
    ∃ φ : ∀ p : Fin (n + 1), AbsH ℝ (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ,
      (∀ p, HasInducedSigns T ξ₁ w (h₂ p) (φ p)) ∧
      (∀ p y, ∀ α : PairH ℝ _ {y}ᶜ _, α ≠ 0 → φ p (toAbs _ _ α) ≠ 0) ∧
      (∀ p : Fin (n + 1), Subsingleton
        (AbsH ℝ (stratum (𝓡∂ (l + 1 + 1)) T (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p)) →
          cupIndex rfl (φ p) = 0) ∧ ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
        ∃ (hL : IsOpen {y | g y < ε}) (hLτ : {y | g y < ε} ∪ τ ⁻¹' {y | g y < ε} = univ),
          involutionIndex h T hW.mapsTo w = ∑ p : Fin (n + 1), cupIndex rfl (φ p) +
            quadIndex (LinearMap.BilinMap.toQuadraticMap
              (connectingForm τ hL hLτ h' (absEval (k := ℝ) u))) := by
  obtain ⟨X, _, _, S, e, c, _, _, _, hX, hc, ⟨D⟩⟩ := hW.exists_adaptedTube hτ hτs h₀ h₁ hg hgr
  obtain ⟨o, ho, hoS⟩ := hX.exists_orientation hc hW.range_eq hW.involutive
    hW.isRelFundamentalClass hW.mapsTo (hW.pairPush_eq _)
  have hS : IsOpenEmbedding S := (Homeomorph.mk ⟨S, S, hX.invol, hX.invol⟩
    hX.contMDiff_invol.continuous hX.contMDiff_invol.continuous).isOpenEmbedding
  obtain ⟨η, hη, hr⟩ := hX.exists_isNormalField hW.contMDiff hW.involutive h₁.isNormalField
  have hYe : zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ⊆ range e :=
    hX.range_eq ▸ h₁.zeroSet_subset hW h₀
  obtain ⟨ρ, hρ, hρD, h₃, Ω, ι, hι, hK, hΩ, hιt, ε₀, hε₀, H⟩ :=
    D.exists_involutionIndex_eq_sum_add h' hjn h hX hW.contMDiff hc hW.isSmoothEmbedding hW.range_eq
      hW.mapsTo ho hS (hoS hS) h₁.isTransverseField hτ hg.contMDiff hg.odd hgr hW.boundary_eq
  let _ (p : Fin (n + 1)) : ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1)))
      (D.rankTube (2 * n - 2 * p) ρ) :=
    let N : TopologicalSpace.Opens X := ⟨range (ι p), (hι p).isOpen_range⟩
    chartedSpaceOfHomeomorph (B := N) _ (hι p).isEmbedding.toHomeomorph
  choose φ hφ hφ' using fun p ↦ exists_hasInducedSigns_rankTube hX hr hW.contMDiff h₁.isNormalField
    hη h₁.isTransverseField hW.involutive hc (hX.range_eq_dist hc hW.range_eq) D hρ hρD hYe (hΩ p)
    (hι p) (hιt p) ho (h₃ p) (h₂ p)
  refine ⟨φ, hφ, fun p ↦ (hφ' p).1 (by omega) (by omega),
    fun p hp ↦ ((hφ' p).2.2 rfl).2 hp (even_two_mul _) ⟨n - p, by omega⟩, ε₀, hε₀,
    fun ε hε hε' ↦ ?_⟩
  obtain ⟨hL, hLτ, H⟩ := H ε hε hε'
  refine ⟨hL, hLτ, H.trans ?_⟩
  exact congrArg (· + _) (Finset.sum_congr rfl fun p _ ↦ ((hφ' p).2.2 rfl).1.symm)

/-- **Existence of the induced orientation.** The part `Yₚ` of dimension `4p` of the zero set of a
transverse extension has a class `u ∈ H₄ₚ(Yₚ; ℤ)` that is the orientation induced by `w`, and only
one. -/
theorem IsInvolutionFilling.existsUnique_isInducedOrientation {j n : ℕ}
    (h' : (j + 1) + (j + 1) = l) (hjn : j + 1 + 1 = 2 * n) (hW : IsInvolutionFilling τ u T i w)
    (hτ : Involutive τ) (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ)
    (hξ : IsNormalField (𝓡 (l + 1)) τ ξ) (h₀ : ∀ y, τ y = y → ξ y ≠ 0)
    (h₁ : IsTransverseExtension τ T i ξ ξ₁) (p : Fin (n + 1))
    (h₂ : (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) = l + 1 + 1) :
    ∃! v : AbsHomology (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p),
      IsInducedOrientation T ξ₁ w h₂ v := by
  obtain ⟨g, hg, hgr⟩ := exists_isAdapted_filling hτ hτs hξ h₀
  obtain ⟨φ, hφ, hφ₀, -⟩ := hW.exists_index_formula h' hjn (by omega) hτ hτs h₀ h₁ hg hgr
    fun p ↦ by omega
  obtain ⟨_, hC⟩ := hW.compactSpace_zeroPart hτ hτs hξ h₀ h₁ (2 * n - 2 * p)
  obtain ⟨_⟩ := hC _ h₂
  let G := EuclideanSpace ℝ (Fin (2 * (p : ℕ) + 2 * p))
  obtain ⟨v, hv⟩ := (hφ p).exists_isInducedOrientation G finrank_euclideanSpace_fin (hφ₀ p)
  exact ⟨v, hv, fun v' hv' ↦ hv'.unique G finrank_euclideanSpace_fin hv
    (hW.isRegularZeroSet hτ hτs h₀ h₁ inter_subset_left)⟩

/-- **The claim of p. 344.** Let `W` and `W'` be fillings of `M`, let `ξ₁` and `ξ₁'` be transverse
extensions of the normal field `ξ` without zeros on the fixed set. The difference of the sum of the
indices of the parts of the zero set and of the index of the involution is the same for `W` and
`W'`. -/
theorem IsInvolutionFilling.sum_cupIndex_sub_eq {W' : Type} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace (l + 1 + 1)) W'] [IsManifold (𝓡∂ (l + 1 + 1)) ∞ W']
    [CompactSpace W'] [T2Space W'] {T' : C(W', W')} {i' : M → W'}
    {w' : PairHomology W' ((𝓡∂ (l + 1 + 1)).boundary W') (l + 1 + 1)}
    {ξ₁' : ∀ x : W', TangentSpace (𝓡∂ (l + 1 + 1)) x} {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (h : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1)
    (hW : IsInvolutionFilling τ u T i w) (hW' : IsInvolutionFilling τ u T' i' w')
    (hτ : Involutive τ) (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ)
    (hξ : IsNormalField (𝓡 (l + 1)) τ ξ) (h₀ : ∀ y, τ y = y → ξ y ≠ 0)
    (h₁ : IsTransverseExtension τ T i ξ ξ₁) (h₁' : IsTransverseExtension τ T' i' ξ ξ₁')
    (h₂ : ∀ p : Fin (n + 1), (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) =
      l + 1 + 1)
    {φ : ∀ p : Fin (n + 1), AbsH ℝ (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ}
    {φ' : ∀ p : Fin (n + 1),
      AbsH ℝ (zeroPart T' ξ₁' (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ}
    (hφ : ∀ p, HasInducedSigns T ξ₁ w (h₂ p) (φ p))
    (hφ' : ∀ p, HasInducedSigns T' ξ₁' w' (h₂ p) (φ' p)) :
    ∑ p : Fin (n + 1), cupIndex rfl (φ p) - involutionIndex h T hW.mapsTo w =
      ∑ p : Fin (n + 1), cupIndex rfl (φ' p) - involutionIndex h T' hW'.mapsTo w' := by
  obtain ⟨g, hg, hgr⟩ := exists_isAdapted_filling hτ hτs hξ h₀
  obtain ⟨ψ, hψ, -, -, ε₀, hε₀, H⟩ := hW.exists_index_formula h' hjn h hτ hτs h₀ h₁ hg hgr h₂
  obtain ⟨ψ', hψ', -, -, ε₀', hε₀', H'⟩ := hW'.exists_index_formula h' hjn h hτ hτs h₀ h₁' hg hgr h₂
  obtain ⟨hL, hLτ, H⟩ := H (min ε₀ ε₀') (lt_min hε₀ hε₀') (min_le_left _ _)
  obtain ⟨hL', hLτ', H'⟩ := H' (min ε₀ ε₀') (lt_min hε₀ hε₀') (min_le_right _ _)
  rw [H, H', Finset.sum_congr rfl fun p _ ↦
      hW.cupIndex_eq hτ hτs hξ h₀ h₁ (h₂ p) rfl (hφ p) (hψ p),
    Finset.sum_congr rfl fun p _ ↦
      hW'.cupIndex_eq hτ hτs hξ h₀ h₁' (h₂ p) rfl (hφ' p) (hψ' p)]
  ring

/-- **The parts of the zero set over parts of the fixed set without middle cohomology have the index
zero.** Let `Fₚ` be the part of dimension `2n + 2p` of the fixed set of `T`, `dim W = 4n`. If
`H₄ₚ(Fₚ; ℚ) = 0`, then the zero set `Yₚ` of `ξ₁` on `Fₚ`, a closed manifold of dimension `4p`, has
the index zero. -/
theorem IsInvolutionFilling.cupIndex_eq_zero_of_rat {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (hW : IsInvolutionFilling τ u T i w) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 (l + 1)) (𝓡 (l + 1)) ∞ τ) (hξ : IsNormalField (𝓡 (l + 1)) τ ξ)
    (h₀ : ∀ y, τ y = y → ξ y ≠ 0) (h₁ : IsTransverseExtension τ T i ξ ξ₁) (p : Fin (n + 1))
    (h₂ : (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) = l + 1 + 1)
    (hF : Subsingleton (((singularChains ℚ).obj
      (TopCat.of (stratum (𝓡∂ (l + 1 + 1)) T (2 * n - 2 * p)))).homology (2 * (p : ℕ) + 2 * p)))
    {φ : AbsH ℝ (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p) →ₗ[ℝ] ℝ}
    (hφ : HasInducedSigns T ξ₁ w h₂ φ) : cupIndex rfl φ = 0 := by
  obtain ⟨g, hg, hgr⟩ := exists_isAdapted_filling hτ hτs hξ h₀
  obtain ⟨ψ, hψ, -, H, -⟩ := hW.exists_index_formula h' hjn (by omega) hτ hτs h₀ h₁ hg hgr
    fun p ↦ by omega
  exact (hW.cupIndex_eq hτ hτs hξ h₀ h₁ h₂ rfl hφ (hψ p)).trans
    (H p (subsingleton_absH_of_rat hF))

end Formula

end TopComb.InvolutionInvariant

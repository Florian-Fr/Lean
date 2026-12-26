module

public import TopComb.NormalFieldCuts.InvolutionIndex
public import TopComb.NormalFieldCuts.NormalRanks
public import TopComb.NormalFieldCuts.PieceSums
public import TopComb.NormalFieldCuts.SublevelSets
public import TopComb.NormalFieldCuts.TubeIndex

/-!
# The index of an involution as a sum over the zero set and the boundary

Let `T` be an involution of a compact manifold `W` of dimension `4n` with boundary `M` that
preserves the fundamental class, `ξ₁` a transverse normal field on the fixed set without zeros on
`M`, and `g` a function on `M` adapted to the restriction of `ξ₁`. The zero set `Y` of `ξ₁` is the
disjoint union of closed manifolds `Y₀, …, Yₙ`, where `Yₚ` is the part on which the normal bundle
`ν` of the fixed set has the rank `2n - 2p`; its dimension is `4p`.

The main result is `TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum`: the index of
`T` is the sum of the indices of the manifolds `Yₚ` with respect to the functionals
`z ↦ ⟨π^*z ⌣ Ωₚ, [Nₚ]⟩`, where `Nₚ` is the tube of `ν ⊕ ν` over `Yₚ` in `W`, and of the index of the
connecting form of the sublevel set `{g < ε}` of `M`, for all small `ε > 0`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module Function TauCeti
open TopComb.OddFunctionTubes TopComb.InvolutionSignature TopComb.FramedManifolds
open TopComb.OrientationCovers

open scoped ContDiff InnerProductSpace

/-- Models of tubes restrict to compact parts of the critical set that are open in it. -/
theorem TopComb.OddFunctionTubes.TubeModel.restrict {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {σ : V →L[ℝ] V} {R : V → V} {g : V → ℝ}
    {Y Z : Set V} (M : TubeModel σ R g Y) (hZ : IsCompact Z) {G : Set V} (hG : IsOpen G)
    (hZG : Z = Y ∩ G) : TubeModel σ R g Z where
  invol := M.invol
  isometry := M.isometry
  isCompact := hZ
  contDiffAt_retr y hy := M.contDiffAt_retr y (hZG.subset hy).1
  retr_retr y hy := M.retr_retr y (hZG.subset hy).1
  retr_invol y hy := M.retr_invol y (hZG.subset hy).1
  symm y hy := M.symm y (hZG.subset hy).1
  contDiff := M.contDiff
  odd := M.odd
  retr y hy := M.retr y (hZG.subset hy).1
  mem_iff y hy := by
    filter_upwards [M.mem_iff y (hZG.subset hy).1, hG.mem_nhds (hZG.subset hy).2] with v h1 h2
    rw [← h1, hZG]
    exact and_iff_left h2
  nondegenerate y hy := M.nondegenerate y (hZG.subset hy).1

namespace TopComb.NormalFieldCuts

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
  {M : Type} [TopologicalSpace M] {T : W → W} {S : X → X} {e : X → W}

/-- **The normal spaces of the fixed set in the interior.** -/
theorem IsInterior.finrank_normalSpace (hX : IsInterior m T S e)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) {x : X} (hx : S x = x) :
    finrank ℝ (normalSpace (𝓡 (m + 1)) S x) =
      finrank ℝ (normalSpace (𝓡∂ (m + 1)) T (e x)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let L : E →L[ℝ] E := mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x
  have hL : Function.Bijective L := hX.bijective_mfderiv x
  let A : Submodule ℝ E := normalSpace (𝓡 (m + 1)) S x
  let B : Submodule ℝ E := normalSpace (𝓡∂ (m + 1)) T (e x)
  let a : E →L[ℝ] E := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) S x
  let b : E →L[ℝ] E := mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T (e x)
  have h1 : ∀ v, L (a v) = b (L v) := hX.mfderiv_invol hsm hx
  have h2 : A.map (L : E →ₗ[ℝ] E) = B := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h3 : a u = -u := hu
      change b (L u) = -L u
      rw [← h1, h3, map_neg]
    · intro hv
      obtain ⟨u, rfl⟩ := hL.2 v
      have h3 : b (L u) = -L u := hv
      refine ⟨u, hL.1 ?_, rfl⟩
      exact (h1 u).trans (h3.trans (map_neg L u).symm)
  change finrank ℝ A = finrank ℝ B
  rw [← h2]
  exact (Submodule.equivMapOfInjective _ hL.1 _).finrank_eq

variable {c : ClosedCollar W M} [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {g : M → ℝ}

/-- **The part of the zero set of rank** `q`: the image in the Euclidean space of the zeros of `ξ₁`
at which the normal space of the fixed set has the dimension `q`. -/
def AdaptedTube.rankPart (D : AdaptedTube T S e c ξ₁ g) (q : ℕ) : Set (DoubleSpace D.n) :=
  D.θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁ ∩ stratum (𝓡 (m + 1)) S q)

section RankPart

variable (D : AdaptedTube T S e c ξ₁ g)

theorem AdaptedTube.rankPart_subset (q : ℕ) :
    D.rankPart q ⊆ D.θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁) := image_mono inter_subset_left

theorem AdaptedTube.disjoint_rankPart {q q' : ℕ} (h : q ≠ q') :
    Disjoint (D.rankPart q) (D.rankPart q') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h'⟩
  obtain rfl := D.isSmoothEmbedding.isEmbedding.injective h'
  exact h (hx.2.2.symm.trans hx'.2.2)

variable [IsManifold (𝓡 (m + 1)) ∞ X] (hX : IsInterior m T S e)
include hX

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 (m + 1)) ∞ X] in
theorem IsInterior.invol_eq_of_mem {x : X} (hx : e x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁) : S x = x :=
  hX.isOpenEmbedding.injective ((hX.apply_invol x).trans hx.1)

theorem AdaptedTube.exists_isOpen_rankPart (q : ℕ) : ∃ G, IsOpen G ∧
    D.rankPart q = D.θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁) ∩ G := by
  obtain ⟨U, hU, hUq⟩ := isOpen_induced_iff.1
    (isClopen_stratum hX.invol hX.contMDiff_invol q).isOpen
  obtain ⟨G, hG, hGU⟩ := D.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 hU
  refine ⟨G, hG, ?_⟩
  have key : ∀ x, e x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁ → (x ∈ stratum (𝓡 (m + 1)) S q ↔ D.θ x ∈ G) :=
    fun x hx => by
      have h1 := Set.ext_iff.1 hUq ⟨x, hX.invol_eq_of_mem hx⟩
      have h2 := Set.ext_iff.1 hGU x
      exact h1.symm.trans h2.symm
  ext v
  constructor
  · rintro ⟨x, ⟨hx, hxq⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (key x hx).1 hxq⟩
  · rintro ⟨⟨x, hx, rfl⟩, hv⟩
    exact ⟨x, ⟨hx, (key x hx).2 hv⟩, rfl⟩

theorem AdaptedTube.isCompact_rankPart (q : ℕ) : IsCompact (D.rankPart q) := by
  have hYc := D.isCompact.image D.isSmoothEmbedding.contMDiff.continuous
  obtain ⟨U, hU, hUq⟩ := isClosed_induced_iff.1
    (isClopen_stratum hX.invol hX.contMDiff_invol q).isClosed
  have h1 : e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁ ∩ stratum (𝓡 (m + 1)) S q =
      e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁ ∩ U := by
    ext x
    refine and_congr_right fun hx => ?_
    exact (Set.ext_iff.1 hUq ⟨x, hX.invol_eq_of_mem hx⟩).symm
  unfold AdaptedTube.rankPart
  rw [h1]
  exact (D.isCompact.inter_right hU).image D.isSmoothEmbedding.contMDiff.continuous

omit [IsManifold (𝓡 (m + 1)) ∞ X] hX in
theorem AdaptedTube.injective_mvfderiv (x : X) :
    Function.Injective (mvfderiv (𝓡 (m + 1)) D.θ x) := fun _ _ h =>
  D.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x h

omit [IsManifold (𝓡 (m + 1)) ∞ X] hX in
theorem AdaptedTube.exchange_exchange (v : DoubleSpace D.n) :
    exchange D.n (exchange D.n v) = v := by
  obtain ⟨_, K, -⟩ := D.exists_model
  exact K.invol v

omit [IsManifold (𝓡 (m + 1)) ∞ X] in
/-- The projections onto the bundle `ν` over the zero set are idempotent, and their images have the
dimension of the normal space of the fixed set. -/
theorem AdaptedTube.normalProj_rankPart {q : ℕ} {y : DoubleSpace D.n} (hy : y ∈ D.rankPart q) :
    IsIdempotentElem (OddFunctionTubes.normalProj (exchange D.n) (D.θ ∘ D.r) y) ∧
      finrank ℝ (OddFunctionTubes.normalProj (exchange D.n) (D.θ ∘ D.r) y :
        DoubleSpace D.n →ₗ[ℝ] DoubleSpace D.n).range = q := by
  obtain ⟨x, ⟨hx, hxq⟩, rfl⟩ := hy
  have hxS := hX.invol_eq_of_mem hx
  have h1 := D.isRetraction.normalProj_idem D.isSmoothEmbedding.contMDiff D.embedding_invol
    D.exchange_exchange hxS
  refine ⟨ContinuousLinearMap.ext h1, ?_⟩
  rw [range_eq_fixedVectors h1, D.isRetraction.finrank_fixedVectors_normalProj
    D.isSmoothEmbedding.contMDiff D.embedding_invol D.exchange_exchange hX.contMDiff_invol
    D.injective_mvfderiv hxS]
  exact hxq.2

/-- **The parts of the zero set are closed manifolds**: the part of rank `q` has the dimension
`dim W - 2q`. -/
theorem AdaptedTube.exists_isSubsetParam_rankPart {q d : ℕ} (hd : d + 2 * q = m + 1) :
    ∀ y ∈ D.rankPart q, ∃ P : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (D.rankPart q),
      IsSubsetParam (D.rankPart q) y P := by
  intro y hy
  obtain ⟨_, K, -⟩ := D.exists_model
  obtain ⟨G, hG, hGq⟩ := D.exists_isOpen_rankPart hX q
  have h1 := D.normalProj_rankPart hX hy
  refine (K.restrict (D.isCompact_rankPart hX q) hG hGq).exists_isSubsetParam_euclidean hy (r := q)
    ?_ ?_
  · rw [← range_eq_fixedVectors fun a => DFunLike.congr_fun h1.1 a]
    exact h1.2
  · obtain ⟨x, -, rfl⟩ := hy
    rw [D.isRetraction.finrank_fixedVectors_retr D.isSmoothEmbedding.contMDiff
      D.injective_mvfderiv, finrank_euclideanSpace_fin, hd]

/-- **The ranks at the zeros**: let `dim W = 4n`, let `T` preserve an orientation of the interior,
and let `ξ₁` be transverse. Then the zero set is the union of the parts of the ranks `2n - 2p`,
`p = 0, …, n`. -/
theorem AdaptedTube.iUnion_rankPart [T2Space X] {n : ℕ} (hn : m + 1 = 4 * n)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁)
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    (hS : IsOpenEmbedding S) (hoS : o.comap hS = o) :
    ⋃ p : Fin (n + 1), D.rankPart (2 * n - 2 * p) =
      D.θ '' (e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁) := by
  refine (iUnion_subset fun p => D.rankPart_subset _).antisymm ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxS := hX.invol_eq_of_mem hx
  obtain ⟨a, ha⟩ := even_finrank_normalSpace hX.invol hX.contMDiff_invol hS hoS hxS
  have h1 := ht.two_mul_finrank_le hx
  rw [← hX.finrank_normalSpace hsm hxS, finrank_euclideanSpace_fin] at h1
  refine mem_iUnion.2 ⟨⟨n - a, by omega⟩, x, ⟨hx, hxS, ?_⟩, rfl⟩
  change finrank ℝ (normalSpace (𝓡 (m + 1)) S x) = 2 * n - 2 * (n - a)
  omega

end RankPart

section General

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Set V} {Q : V → V →L[ℝ] V} (hQ : ContinuousOn Q Y) {X : Type} [TopologicalSpace X]
  [T2Space X] {T : X → X} {f : X → ℝ} {S : ℝ} {e : totalSpace Y Q → X}
  (ht : IsTubeOf T f fstSq sndSq shrinkTotal swapTotal e S)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {d : OpenCollar X M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  {j l : ℕ} (o : HomologicalOrientation X E (l + 1 + 1)) (hn : finrank ℝ E = l + 1 + 1)

/-- **The index as a sum over closed manifolds and the end.** Let the critical set `Y` be the
disjoint union of closed manifolds `Zᵢ` of the dimensions `2 pᵢ`, on which the bundle `ν` of the
images of `Q` has the rank `qᵢ`, where `pᵢ` and `qᵢ` are even. There are classes `Ωᵢ` of the tubes
`Nᵢ` over `Zᵢ`, locally of the form `Θ_u ⌣ Θ_w`, such that for all collars and all small `δ` the
index of the form of the cut data is the sum of the indices of `Zᵢ` with respect to the functionals
`z ↦ ⟨π^*z ⌣ Ωᵢ, [Nᵢ]⟩` and of the index of the connecting form of `{g < δ}`. -/
theorem exists_quadIndex_eq_sum_cupIndex {I : Type} [Fintype I] {Z : I → Set V}
    (hZ : ∀ i, Z i ⊆ Y) (hZo : ∀ i, ∃ G, IsOpen G ∧ Z i = Y ∩ G) (hZc : ⋃ i, Z i = Y)
    (hZd : Pairwise (Disjoint on Z)) [∀ i, CompactSpace (Z i)] {p q : I → ℕ}
    (hp : ∀ i, Even (p i)) (hq : ∀ i, Even (q i))
    (hZs : ∀ i, ∀ y ∈ Z i, ∃ P : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (p i + p i))) (Z i),
      IsSubsetParam (Z i) y P)
    (hQi : ∀ i, ∀ y ∈ Z i, IsIdempotentElem (Q y))
    (hQr : ∀ i, ∀ y ∈ Z i, finrank ℝ (Q y : V →ₗ[ℝ] V).range = q i)
    (hpq : ∀ i, p i + q i = j + 1 + 1)
    (h₂ : ∀ i, (p i + p i) + (finrank ℝ (EuclideanSpace ℝ (Fin (q i))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (q i)))) = l + 1 + 1)
    (h : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1) (hj : Even j) (h' : (j + 1) + (j + 1) = l) :
    ∃ Ω : ∀ i, PairH ℝ (doubleTube (restrictProj hQ (hZ i)) (√S)) (tubeCompl _ _)
        (finrank ℝ (EuclideanSpace ℝ (Fin (q i))) + finrank ℝ (EuclideanSpace ℝ (Fin (q i)))),
      (∀ i, IsLocalSquare (EuclideanSpace ℝ (Fin (q i))) (Ω i)) ∧
      ∀ {a δ : ℝ}
        (hcol : IsCollarOf T f (fun x => (d.dist x)⁻¹) a (fun x q => d.param (q⁻¹, d.proj x)))
        (_ : ∀ p, fstSq p + sndSq p < 4 * S → (d.dist (e p))⁻¹ < a) (_ : d.size⁻¹ ≤ a)
        (hδ : 0 < δ) (hδS : 8 * δ < S) {τ : C(M, M)}
        (_ : ∀ x, d.dist x < d.size → d.proj (T x) = τ (d.proj x)) {g : M → ℝ}
        (_ : Continuous g) (_ : ∀ y, g (τ y) = -g y)
        (_ : ∀ x, a ≤ (d.dist x)⁻¹ → f x = g (d.proj x)) (hT : IsOpenEmbedding T)
        (_ : o.comap hT = o) (_ : (ht.cut hcol hδ hδS).Detects ℝ (j + 1 + 1))
        [FiniteDimensional ℝ (PairH ℝ X (ht.cut hcol hδ hδS).fin (j + 1 + 1))]
        [FiniteDimensional ℝ (AbsH ℝ {y | g y < δ} (j + 1))],
        ∃ (hL : IsOpen {y | g y < δ}) (hLτ : {y | g y < δ} ∪ τ ⁻¹' {y | g y < δ} = univ)
          (hda : d.size⁻¹ ≤ a + 2) (h₀ : a + 2 < a + 3) (h₁ : a + 3 < a + 4),
        ∀ [∀ i, ChartedSpace E (doubleTube (restrictProj hQ (hZ i)) (√S))]
          [ChartedSpace E (M × Ioi (a + 2))],
          quadIndex (LinearMap.BilinMap.toQuadraticMap ((ht.cut hcol hδ hδS).totalForm h
            (endFunctional o hn (ht.isCompact_compl_fin hcol hδ hδS)))) =
          ∑ i, cupIndex rfl (orientedFunctional (o.comap (isOpenEmbedding_partEmbedding hQ (hZ i) ht
            (hZo i).choose_spec.1 (hZo i).choose_spec.2)) hn (Real.sqrt_pos.2 ht.pos)
              (Ω i) (h₂ i)) +
          quadIndex (LinearMap.BilinMap.toQuadraticMap (connectingForm τ hL hLτ h'
            (endEval (o.comap (isOpenEmbedding_endOfCollar d hda).1) hn h₀ h₁))) := by
  have hF (i : I) : finrank ℝ (EuclideanSpace ℝ (Fin (q i))) = q i := finrank_euclideanSpace_fin
  have key (i : I) := exists_quadIndex_form_tube_eq_cupIndex
    (EuclideanSpace ℝ (Fin (q i))) (hZs i) (Q := restrictProj hQ (hZ i))
    (fun y => hQi i y y.2) (fun y => (hQr i y y.2).trans (hF i).symm)
    ((hF i).symm ▸ hq i) (Real.sqrt_pos.2 ht.pos) (hp i) finrank_euclideanSpace_fin
  choose Ω hΩ H using key
  refine ⟨Ω, hΩ, ?_⟩
  intro a δ hcol hr hda hδ hδS τ hτ g hgc hgτ hg hT ho hdet _ _
  have hfd : ∀ i, ∀ U : Set (doubleTube (restrictProj hQ (hZ i)) (√S)),
      InvolutionSignature.IsLowerSet U → FiniteDimensional ℝ (PairH ℝ _ U (j + 1 + 1)) :=
    fun i U hU => by
      have hm : q i ≤ j + 1 + 1 := by
        have := hpq i
        omega
      exact finiteDimensional_pairH_tube (Q := restrictProj hQ (hZ i)) (hZs i)
        (Real.sqrt_pos.2 ht.pos) (fun y => hQi i y y.2) (hq i) (fun y => hQr i y y.2) hU hm
  obtain ⟨P, hP, hL, hLτ, hda', h₀, h₁, hsum⟩ := exists_quadIndex_eq_sum hQ ht hcol o hn hr hda
    hδ hδS hτ hgc hgτ hg hZ hZo hZc hZd hT ho h hj h' hdet hfd
  refine ⟨hL, hLτ, hda', h₀, h₁, ?_⟩
  intro _ _
  rw [hsum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  exact H i _ hn (P i) (hP i).1 (hP i).2 (by rw [hF]; exact hpq i) h (h₂ i)

end General

section Index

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

/-- **The tube over the part of rank** `q` with the radius `ρ`. -/
abbrev AdaptedTube.rankTube (D : AdaptedTube T S e c ξ₁ g) (q : ℕ) (ρ : ℝ) :
    Set (D.rankPart q × DoubleSpace D.n × DoubleSpace D.n) :=
  doubleTube (restrictProj D.continuousOn (D.rankPart_subset q)) ρ

/-- **The index of an involution as a sum over the zero set and the boundary.** Let `dim W = 4n`,
and let the involution `T` of `W` preserve the fundamental class. For `p = 0, …, n` let `Yₚ` be the
part of rank `2n - 2p` of the zero set of the transverse normal field `ξ₁`. There are a radius `ρ`
and classes `Ωₚ` of the tubes `Nₚ` of `ν ⊕ ν` over `Yₚ`, locally of the form `Θ_u ⌣ Θ_w`, such that
for all small `ε > 0` the index of `T` is the sum of the indices of the manifolds `Yₚ` with respect
to the functionals `z ↦ ⟨π^*z ⌣ Ωₚ, [Nₚ]⟩` and of the index of the connecting form of the sublevel
set `{g < ε}` of the boundary, with the functional of the end. -/
theorem AdaptedTube.exists_involutionIndex_eq_sum {j n : ℕ} (h' : (j + 1) + (j + 1) = l)
    (hjn : j + 1 + 1 = 2 * n) (h : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1)
    (D : AdaptedTube T S e c ξ₁ g) (hX : IsInterior (l + 1) T S e)
    (hT : ContMDiff (𝓡∂ (l + 1 + 1)) (𝓡∂ (l + 1 + 1)) ∞ T)
    (hc : IsSmoothCollar (𝓡∂ (l + 1 + 1)) (𝓡 (l + 1)) T τ i c)
    (hi : IsSmoothEmbedding (𝓡 (l + 1)) (𝓡∂ (l + 1 + 1)) ∞ i)
    (hib : range i = (𝓡∂ (l + 1 + 1)).boundary W) (hr : range e = {x | 0 < c.dist x})
    (hTb : MapsTo T ((𝓡∂ (l + 1 + 1)).boundary W) ((𝓡∂ (l + 1 + 1)).boundary W))
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (l + 1 + 1))) (l + 1 + 1)}
    (ho : IsRestrictedOrientation hX.isOpenEmbedding hX.notMem_boundary w o)
    (hS : IsOpenEmbedding S) (hoS : o.comap hS = o)
    (ht : IsTransverseField (𝓡∂ (l + 1 + 1)) T ξ₁) (hτ : Function.Involutive τ)
    (hg : ContMDiff (𝓡 (l + 1)) 𝓘(ℝ, ℝ) ∞ g) (hgτ : ∀ y, g (τ y) = -g y)
    (hgr : HasRegularZeros (𝓡 (l + 1)) g) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (_ : 4 * ρ ^ 2 ≤ D.ρ ^ 2) (R : ℝ)
      (hR : (c.interior hX.isOpenEmbedding hr).size⁻¹ ≤ R)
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
        ∃ (hL : IsOpen {y | g y < ε}) (hLτ : {y | g y < ε} ∪ τ ⁻¹' {y | g y < ε} = univ)
          (R₁ R₂ : ℝ) (h₀ : R < R₁) (h₁ : R₁ < R₂),
        ∀ [∀ p : Fin (n + 1), ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1)))
            (D.rankTube (2 * n - 2 * p) ρ)]
          [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) (M × Ioi R)],
          involutionIndex h T hTb w =
            ∑ p : Fin (n + 1), cupIndex rfl (orientedFunctional (o.comap (hι p))
              finrank_euclideanSpace_fin hρ (Ω p) (h₂ p)) +
            quadIndex (LinearMap.BilinMap.toQuadraticMap (connectingForm τ hL hLτ h'
              (endEval (o.comap (isOpenEmbedding_endOfCollar _ hR).1) finrank_euclideanSpace_fin
                h₀ h₁))) := by
  have hN : l + 1 + 1 = 4 * n := by omega
  have hj : Even j := ⟨n - 1, by omega⟩
  obtain ⟨s, a, δ₀, htube, hcol, ha, hsρ, hta, hδ₀, hδs, hdet⟩ := D.exists_detects hX hc hr
  obtain ⟨δ₁, hδ₁, hfin⟩ := exists_finiteDimensional_sublevel τ.continuous hτ hg hgτ hgr
  have hs := htube.pos
  have hρ : 0 < √s := Real.sqrt_pos.2 hs
  let d := c.interior hX.isOpenEmbedding hr
  have ha₀ : 0 < a := (inv_pos.2 D.pos).trans ha
  have hda : d.size⁻¹ ≤ a := ((inv_lt_inv₀ d.size_pos D.pos).2 D.lt_size).le.trans ha.le
  have hcol' : IsCollarOf S (D.f ∘ e) (fun x => (d.dist x)⁻¹) a
    (fun x q => d.param (q⁻¹, d.proj x)) := hcol
  -- the parts of the zero set
  let Z (p : Fin (n + 1)) := D.rankPart (2 * n - 2 * p)
  have hZ (p) : Z p ⊆ _ := D.rankPart_subset _
  have hZo (p : Fin (n + 1)) := D.exists_isOpen_rankPart hX (2 * n - 2 * p)
  have hZc : ⋃ p, Z p = _ := D.iUnion_rankPart hX hN hT ht hS hoS
  have hZd : Pairwise (Disjoint on Z) := fun p p' hp => D.disjoint_rankPart (by
    have := p.2
    have := p'.2
    have := Fin.val_ne_iff.2 hp
    omega)
  have hZK (p) : CompactSpace (Z p) := isCompact_iff_compactSpace.1 (D.isCompact_rankPart hX _)
  have hZs (p : Fin (n + 1)) := D.exists_isSubsetParam_rankPart hX (q := 2 * n - 2 * p)
    (d := 2 * p + 2 * p) (by have := p.2; omega)
  have h₂ (p : Fin (n + 1)) : (2 * (p : ℕ) + 2 * p) +
      (finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2 * p))) +
        finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2 * p)))) = l + 1 + 1 := by
    rw [finrank_euclideanSpace_fin]
    have := p.2
    omega
  obtain ⟨Ω, hΩ, H⟩ := exists_quadIndex_eq_sum_cupIndex (d := d) D.continuousOn htube o
    finrank_euclideanSpace_fin hZ hZo hZc hZd (p := fun p : Fin (n + 1) => 2 * (p : ℕ))
    (q := fun p : Fin (n + 1) => 2 * n - 2 * (p : ℕ)) (fun p => even_two_mul _)
    (fun p => ⟨n - p, by omega⟩) hZs (fun p y hy => (D.normalProj_rankPart hX hy).1)
    (fun p y hy => (D.normalProj_rankPart hX hy).2) (fun p => by have := p.2; omega) h₂ h hj h'
  refine ⟨√s, hρ, by rwa [Real.sq_sqrt hs.le], a + 2, hda.trans (by linarith), h₂, Ω,
    fun p => partEmbedding D.continuousOn (hZ p) htube,
    fun p => isOpenEmbedding_partEmbedding D.continuousOn (hZ p) htube (hZo p).choose_spec.1
      (hZo p).choose_spec.2, hZK, hΩ, fun _ _ => rfl, min (min δ₀ δ₁) (s / 16),
    lt_min (lt_min hδ₀ hδ₁) (by linarith), fun ε hε hε₀ => ?_⟩
  have hε₁ : ε ≤ δ₀ := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε ≤ δ₁ := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs : 8 * ε < s := by linarith [hε₀.trans (min_le_right _ _)]
  have hfL := hfin ε hε hε₂ ℝ (j + 1)
  -- the index of `T` as the index of the form of the cut data
  have ha' : 0 < a + 4 := by linarith
  have hmem : ∀ x, x ∈ (htube.cut hcol' hε hεs).fin ↔ c.dist (e x) < (a + 4)⁻¹ := fun x =>
    lt_inv_comm₀ ha' (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x})
  have hac : (a + 4)⁻¹ ≤ c.size := ((inv_le_of_inv_le₀ D.pos (by linarith)).trans_lt D.lt_size).le
  have h1 := finiteDimensional_pairH_boundary (k := ℝ) hi hib (j + 1)
  have hfE : FiniteDimensional ℝ (PairH ℝ X (htube.cut hcol' hε hεs).fin (j + 1 + 1)) :=
    finiteDimensional_pairH_interior hr hX.isOpenEmbedding (hc.boundary_eq hib) (inv_pos.2 ha') hac
      hmem (j + 1 + 1)
  have hI := ho.quadIndex_totalForm hr (hc.boundary_eq hib) finrank_euclideanSpace_fin h hTb
    hc.dist_invol hc.proj_invol (htube.cut hcol' hε hεs) (htube.isCompact_compl_fin hcol' hε hεs)
    hX.apply_invol (inv_pos.2 ha') hac hmem
  -- the sum
  obtain ⟨hL, hLτ, _, h₀, h₁, hsum⟩ := H hcol' hta hda hε hεs (τ := τ)
    (fun x hx => (congrArg c.proj (hX.apply_invol x)).trans (hc.proj_invol _ hx)) hg.continuous hgτ
    (fun x hx => D.apply_eq _ ((le_inv_comm₀ ha₀ (d.dist_pos x)).1 hx |>.trans
      (inv_le_of_inv_le₀ D.pos ha.le))) hS hoS (hdet ε hε hεs hε₁ ℝ _)
  refine ⟨hL, hLτ, a + 3, a + 4, h₀, h₁, ?_⟩
  intro _ _
  exact hI.symm.trans hsum

end Index

end TopComb.NormalFieldCuts

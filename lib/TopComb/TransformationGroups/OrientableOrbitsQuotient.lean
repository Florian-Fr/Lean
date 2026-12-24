module

public import TopComb.Cech.DoubleCoverBoundary
public import TopComb.Cech.DoubleCoverCohomology
public import TopComb.Cech.DoubleCoverStrata
public import TopComb.TransformationGroups.OrientableOrbitsStrata

@[expose] public section

/-!
# The first cohomology of the manifold part of the orbit space

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.4.4 (p. 188). Let a compact Lie
group `G` act locally smoothly on `M`, locally Euclidean of dimension `n`, with `M/G` connected and
connected orbits, let `d` be the dimension of the principal orbits and let `C* ⊆ M/G` be the union
of the components of dimension at most `n - d - 3` of the strata
(`TopComb.lowDimComponents G M (d + 3) n`).

If `M` has only trivial double covers (`Ȟ¹(M; ℤ₂) = 0`), then so has `M/G - C*`
(`TopComb.trivialDoubleCoversOn_compl_lowDimComponents`), and `M/G - C*`, a manifold with boundary
by Theorem IV.4.3, is orientable (`TopComb.isOrientable_interior_compl_lowDimComponents`).

The preimage `C` of `C*` is locally a union of strata of codimension at least three in `M`; in a
chart adapted to the strata, it contains the linear subspace of the points of the type of the
centre (`TopComb.conicalCharts_preimage_lowDimComponents`). So `M - C` has only trivial double
covers (`TopComb.Cech.ConicalCharts.trivialDoubleCoversOn_diff`), and this passes to `M/G - C*`
along the open map `M - C → M/G - C*` with connected fibres.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff

namespace TopComb

universe u

/-- Charts adapted to the strata are conical charts for a set `C` that contains, with a point
`z`, the points of the same type near `z` in the stratum of `z`, if the strata in `C` have
codimension at least `k`. -/
theorem conicalCharts_of_forall_isStrataChart {G M : Type*} [Group G]
    [TopologicalSpace M] [MulAction G M] {n k : ℕ}
    (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) {C : Set M}
    (hC : ∀ z ∈ C, k ≤ stratumCodim G n z ∧ ∀ e F, IsStrataChart G n z e F → ∀ a ∈ F, e a ∈ C) :
    Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n) C k := by
  intro z N hN
  obtain ⟨e₀, F, h₀⟩ := hch z
  obtain ⟨e, h, hr⟩ := h₀.exists_subset hN
  refine ⟨e, F, h.isOpenEmbedding, h.apply_zero, hr, fun hz => ⟨(hC z hz).2 e F h, ?_⟩,
    h.codim_lt⟩
  have h1 := h.finrank_add
  have h2 := (hC z hz).1
  rw [finrank_euclideanSpace_fin]
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **`C` is conical of codimension at least three**: the preimage `C` in `M` of the union `C*` of
the components of dimension at most `n - d - 3` of the strata of `M/G` has conical charts of
codimension at least three. -/
theorem conicalCharts_preimage_lowDimComponents (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) :
    Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n)
      (Quotient.mk (orbitRel G M) ⁻¹' lowDimComponents G M (d + 3) n) 3 := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  refine conicalCharts_of_forall_isStrataChart (exists_strataChart I hM hMn) fun z hz => ?_
  obtain ⟨c, b, hc, hb, hcb, hn⟩ := exists_stratumDim_eq_add I hM hMn z
  rw [mem_preimage, mk_mem_lowDimComponents_iff, hb] at hz
  have hz' : b + (d + 3) ≤ n := by exact_mod_cast hz
  have := hG.isTopologicalGroup
  have hcd : c ≤ d := by
    have := coveringDim_orbit_le_of_isPrincipalIsotropy hG hK z
    rw [coveringDim_orbit, hc, hd] at this
    exact_mod_cast this
  refine ⟨by rw [stratumCodim, hcb]; omega, fun e F h a ha => ?_⟩
  obtain ⟨c', b', hc', hb', hcb', hn'⟩ := exists_stratumDim_eq_add I hM hMn (e a)
  have h1 := h.stratumCodim_eq_of_mem ha
  rw [stratumCodim, stratumCodim, hcb, hcb'] at h1
  have h2 : c' = c := by
    have := coveringDim_quotient_eq_of_mk_eq (h.orbitType_eq_of_mem ha)
    rw [hc, hc'] at this
    exact_mod_cast this
  rw [mem_preimage, mk_mem_lowDimComponents_iff, hb']
  exact_mod_cast (by omega : b' + (d + 3) ≤ n)

/-- **Double covers of `M/G - C*`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.4.4, p. 188): if all orbits are connected and `M` has only trivial double covers, then
`M/G - C*` has only trivial double covers. -/
theorem trivialDoubleCoversOn_compl_lowDimComponents (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Cech.TrivialDoubleCoversOn (univ : Set ↥(lowDimComponents G M (d + 3) n)ᶜ) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  have hCc := isClosed_lowDimComponents hG hM (d + 3) n
  have h1 := (conicalCharts_preimage_lowDimComponents I hM hMn hK hd).trivialDoubleCoversOn_diff
    (hCc.preimage hq.continuous) isOpen_univ hT
  rw [univ_inter] at h1
  refine .of_image hCc.isOpen_compl.isOpenEmbedding_subtypeVal ?_
  rw [image_univ, Subtype.range_coe]
  refine .of_isOpenQuotientMap hq hCc.isOpen_compl (fun q _ => ?_) h1
  induction q using Quotient.inductionOn with | h x => ?_
  rw [preimage_quotient_mk_singleton]
  exact horb x

/-- The Čech form of the hypothesis: if `Ȟ¹(M; ℤ₂) = 0`, then `M` has only trivial double
covers. -/
theorem trivialDoubleCoversOn_univ_of_isLocallySmooth (hM : IsLocallySmooth G M)
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    Cech.TrivialDoubleCoversOn (univ : Set M) := by
  have := hM.metrizableSpace (isFiniteDimRealLieGroup_of_lieGroup I G)
  have : ParacompactSpace M := by
    let _ := TopologicalSpace.metrizableSpaceMetric M
    infer_instance
  exact Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one hH1

/-- **The first cohomology of `M/G - C*`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.4.4, p. 188): if all orbits are connected and `Ȟ¹(M; ℤ₂) = 0`, then
`Ȟ¹(M/G - C*; ℤ₂) = 0`. -/
theorem subsingleton_cohomology_compl_lowDimComponents (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    Subsingleton (Cech.cohomology PUnit.{1} ↥(lowDimComponents G M (d + 3) n)ᶜ ∅
      (Smith.fieldCoeff.{0, u} (ZMod 2)) 1) :=
  (trivialDoubleCoversOn_compl_lowDimComponents I hM hMn hK hd horb
    (trivialDoubleCoversOn_univ_of_isLocallySmooth I hM hH1)).subsingleton_cohomology_one

/-- `M/G - C*` is a manifold with boundary of dimension `n - d = k + 1` (Theorem IV.4.3). -/
theorem isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq (hM : IsLocallySmooth G M)
    {n : ℕ} (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    [Nonempty M] {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ}
    (hd : coveringDim (G ⧸ K) = d) {k : ℕ} (hk : n = d + k + 1) :
    IsManifoldWithBoundaryOfDim ↥(lowDimComponents G M (d + 3) n)ᶜ k := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn) hK hd
  rw [show n - d = k + 1 by omega] at hD
  exact isManifoldWithBoundaryOfDim_compl_lowDimComponents hG hM hD (by omega)

/-- **`M/G - C*` is orientable** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.4.4, p. 188): if all orbits are connected, `M` has only trivial double covers and
`n - d = k + 1`, then the interior of the manifold with boundary `M/G - C*` is orientable. -/
theorem isOrientable_interior_compl_lowDimComponents (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {k : ℕ} (hk : n = d + k + 1) :
    Cech.IsOrientable ℤ (k + 1)
      ((manifoldBoundary ↥(lowDimComponents G M (d + 3) n)ᶜ k)ᶜ : Set _) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  obtain ⟨x, -⟩ := hK.1
  have : Nonempty M := ⟨x⟩
  exact (trivialDoubleCoversOn_compl_lowDimComponents I hM hMn hK hd horb
    hT).isOrientable_compl_manifoldBoundary
      (isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq I hM hMn hK hd hk)

end TopComb

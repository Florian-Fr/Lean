module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.OrientableOrbitsColouring
public import TopComb.TransformationGroups.PrincipalOrbitOrientation

@[expose] public section

/-!
# The principal orbits of an action with connected orbits

Let a compact Lie group `G` act locally smoothly on `M`, locally Euclidean of dimension `n`, with
`M/G` connected and connected orbits.

* `TopComb.isPrincipalOrbit_iff_stratumCodim_eq_zero`: `G(y)` is principal exactly when its stratum
  has codimension zero. So the set of the principal orbits is connected
  (`TopComb.isPreconnected_setOf_stratumCodim_eq_zero`).
* `TopComb.stratumCodim_ne_one_of_trivialDoubleCovers`: if `M` has only trivial double covers, then
  no stratum has codimension one. So there are no special exceptional orbits
  (`TopComb.not_isSpecialExceptionalOrbit_of_trivialDoubleCovers`; Bredon, *Introduction to Compact
  Transformation Groups*, Theorem IV.3.12, p. 185, under this hypothesis), and the principal orbits
  that meet a linear slice form a connected subset of it
  (`TopComb.isPreconnected_setOf_isPrincipalOrbit_slice`).
* `TopComb.isOrientable_principalOrbits`: if `M` has only trivial double covers, then the space of
  principal orbits is an orientable manifold.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff

namespace TopComb

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)]

include I

omit [SecondCountableTopology M] in
/-- **Principal orbits have strata of codimension zero.** -/
theorem isPrincipalOrbit_iff_stratumCodim_eq_zero (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (y : M) :
    IsPrincipalOrbit G y ↔ stratumCodim G n y = 0 := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM y
  have h1 := finrank_orthogonalFixed_add_stratumCodim I hM hMn hS hψ
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ ψ hG hM hS hρ hψ]
  constructor
  · intro h
    have : orthogonalFixed ρ = ⊤ :=
      Submodule.eq_top_iff'.2 fun v => mem_orthogonalFixed.2 fun k => h k v
    rw [this, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  · intro h k v
    have : orthogonalFixed ρ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
    exact mem_orthogonalFixed.1 (this ▸ Submodule.mem_top : v ∈ orthogonalFixed ρ) k

omit [SecondCountableTopology M] in
/-- **The principal part is connected** if all orbits are connected. -/
theorem isPreconnected_setOf_stratumCodim_eq_zero (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ x : M, IsPreconnected (orbit G x)) :
    IsPreconnected {y : M | stratumCodim G n y = 0} := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain hMe | hMne := isEmpty_or_nonempty M
  · exact Set.subsingleton_of_subsingleton.isPreconnected
  obtain ⟨K, hK, hKo, -, hKc⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  have h1 : {y : M | stratumCodim G n y = 0} = pointsOfType G K := by
    ext y
    rw [mem_ofPred_eq, ← isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn,
      isPrincipalOrbit_iff_mem_pointsOfType hK]
  rw [h1]
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  refine isPreconnected_of_isOpenMap hq.isOpenMap hKo (fun a ha => ?_) hKc.isPreconnected
  rw [preimage_quotient_mk_singleton (G := G) a]
  refine ⟨horb a, ?_⟩
  rintro _ ⟨g, rfl⟩
  change orbitTypeOf G (g • a) = _
  rw [orbitTypeOf_smul]
  exact ha

/-- **No strata of codimension one**: if all orbits are connected and `M` has only trivial double
covers, then no stratum has codimension one. -/
theorem stratumCodim_ne_one_of_trivialDoubleCovers (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) (y : M) : stratumCodim G n y ≠ 1 :=
  stratumCodim_ne_one (exists_strataChart I hM hMn) hT
    (isPreconnected_setOf_stratumCodim_eq_zero I hM hMn horb) y

/-- **No special exceptional orbits** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.3.12, p. 185, for spaces with only trivial double covers): if all orbits are connected
and `M` has only trivial double covers, then there are no special exceptional orbits. -/
theorem not_isSpecialExceptionalOrbit_of_trivialDoubleCovers (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) (y : M) :
    ¬IsSpecialExceptionalOrbit G y := by
  rintro ⟨-, S, m, ρ, ψ, hS, hρ, hψ, hF⟩
  have h1 := finrank_orthogonalFixed_add_stratumCodim I hM hMn hS hψ
  exact stratumCodim_ne_one_of_trivialDoubleCovers I hM hMn horb hT y (by omega)

/-- **The principal part of a slice is connected**, if all orbits are connected and `M` has only
trivial double covers: in the product of a cell of `G/G_x` with the slice, the points that are not
principal form a closed set of codimension at least two. -/
theorem isPreconnected_setOf_isPrincipalOrbit_slice (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {x : M} {S : Set M} (hS : IsSlice G x S)
    {m : ℕ} (ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)) :
    IsPreconnected {v | IsPrincipalOrbit G (ψ.symm v : M)} := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hch := exists_strataChart I hM hMn
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  obtain ⟨τ, -, hτ⟩ := hS.exists_tubeChart I hc
  let j : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin m) → M :=
    fun p => τ p.1 • (ψ.symm p.2 : M)
  have hj : IsOpenEmbedding j :=
    hτ.comp ((Homeomorph.refl _).isOpenEmbedding.prodMap ψ.symm.isOpenEmbedding)
  have hC : IsClosed {y : M | stratumCodim G n y ≤ 0}ᶜ :=
    (isOpen_stratumCodim_le hch 0).isClosed_compl
  have hcon : Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n)
      {y : M | stratumCodim G n y ≤ 0}ᶜ 2 := by
    refine conicalCharts_of_forall_isStrataChart hch fun z hz => ?_
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    have := stratumCodim_ne_one_of_trivialDoubleCovers I hM hMn horb hT z
    refine ⟨by omega, fun e F he a ha => ?_⟩
    rw [mem_compl_iff, mem_ofPred_eq, he.stratumCodim_eq_of_mem ha]
    omega
  have h1 := hcon.isPreconnected_diff hC hj.isOpen_range (isPreconnected_range hj.continuous)
  have h2 : range j ∩ {y : M | stratumCodim G n y ≤ 0}ᶜᶜ =
      j '' {p | IsPrincipalOrbit G (ψ.symm p.2 : M)} := by
    ext y
    rw [compl_compl]
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      refine ⟨p, ?_, rfl⟩
      have hp' : stratumDim G (ψ.symm p.2 : M) = stratumDim G (j p) :=
        (stratumDim_smul (τ p.1) _).symm
      rw [mem_ofPred_eq, isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn, stratumCodim, hp']
      exact Nat.le_zero.1 hp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      have hp' : stratumDim G (j p) = stratumDim G (ψ.symm p.2 : M) := stratumDim_smul (τ p.1) _
      rw [mem_ofPred_eq, isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn] at hp
      rw [mem_ofPred_eq, stratumCodim, hp']
      exact hp.le
  rw [h2, hj.isInducing.isPreconnected_image] at h1
  have h3 := h1.image Prod.snd continuous_snd.continuousOn
  convert h3 using 1
  ext v
  exact ⟨fun hv => ⟨(0, v), hv, rfl⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩

variable (G M) in
omit I [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)] in
/-- **The space of principal orbits**, as a subset of `M/G`. -/
def principalOrbits : Set (orbitRel.Quotient G M) :=
  Quotient.mk (orbitRel G M) '' {y | IsPrincipalOrbit G y}

/-- **The space of principal orbits** is locally Euclidean of dimension `n - d`, where `d` is the
dimension of the principal orbits. -/
theorem isLocallyEuclidean_principalOrbits (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ}
    (hd : coveringDim (G ⧸ K) = d) :
    IsOpen (principalOrbits G M) ∧
      ∀ q ∈ principalOrbits G M, IsLocallyEuclideanAt q (n - d) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  constructor
  · refine hq.isOpenMap _ ?_
    have := isOpen_stratumCodim_le (exists_strataChart I hM hMn) 0
    convert this using 1
    ext y
    rw [mem_ofPred_eq, mem_ofPred_eq, isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn,
      Nat.le_zero]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM y
    obtain ⟨c, hcd, hc⟩ := exists_coveringDim_quotient_eq hG
      (TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const))
    have hmc := add_eq_of_isSlice I hMn hS ψ hc
    have hdc : c = d := by
      have h1 := coveringDim_quotient_eq_of_mk_eq (IsPrincipalIsotropy.mk_eq hy hK)
      rw [hcd, hd] at h1
      exact_mod_cast h1
    have h2 := isLocallyEuclideanAt_mk_of_isPrincipalOrbit hy ⟨hS, ρ, ψ, hρ, hψ⟩
    rwa [show n - d = m by omega]

/-- **The space of principal orbits is orientable**, if all orbits are connected and `M` has only
trivial double covers: it is an open subset of the interior of `M/G - C*` (Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.4.4, p. 188). -/
theorem isOrientable_principalOrbits (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ}
    (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {k : ℕ} (hk : n = d + k + 1) :
    Cech.IsLocallyEuclidean (k + 1) (principalOrbits G M) ∧
      Cech.IsOrientable ℤ (k + 1) (principalOrbits G M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  obtain ⟨hPo, hPe⟩ := isLocallyEuclidean_principalOrbits I hM hMn hK hd
  rw [show n - d = k + 1 by omega] at hPe
  have hP : ∀ q : principalOrbits G M, IsLocallyEuclideanAt q (k + 1) := fun q =>
    .of_map hPo.isOpenEmbedding_subtypeVal (hPe q q.2)
  refine ⟨Cech.isLocallyEuclidean_iff.2 hP, ?_⟩
  have hCc := isClosed_lowDimComponents hG hM (d + 3) n
  have hsub : ∀ q ∈ principalOrbits G M, q ∈ (lowDimComponents G M (d + 3) n)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hC
    obtain ⟨c, b, hc, hb, hcb, hn⟩ := exists_stratumDim_eq_add I hM hMn y
    rw [mk_mem_lowDimComponents_iff, hb] at hC
    have hC' : b + (d + 3) ≤ n := by exact_mod_cast hC
    have h0 := (isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn y).1 hy
    rw [stratumCodim, hcb] at h0
    have h1 := coveringDim_quotient_eq_of_mk_eq (IsPrincipalIsotropy.mk_eq hy hK)
    rw [hc, hd] at h1
    have h1' : c = d := by exact_mod_cast h1
    omega
  let i : principalOrbits G M → ↥(lowDimComponents G M (d + 3) n)ᶜ := fun q => ⟨q, hsub q q.2⟩
  have hi : IsOpenEmbedding i :=
    .of_comp i hCc.isOpen_compl.isOpenEmbedding_subtypeVal hPo.isOpenEmbedding_subtypeVal
  have hi' : ∀ q, i q ∈ (manifoldBoundary ↥(lowDimComponents G M (d + 3) n)ᶜ k)ᶜ := fun q => by
    rw [mem_compl_iff, mem_manifoldBoundary_iff_of_isOpenEmbedding hi]
    exact (hP q).notMem_manifoldBoundary
  obtain ⟨x, -⟩ := hK.1
  have : Nonempty M := ⟨x⟩
  have hB := isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq I hM hMn hK hd hk
  let j : principalOrbits G M →
      ((manifoldBoundary ↥(lowDimComponents G M (d + 3) n)ᶜ k)ᶜ : Set _) := fun q => ⟨i q, hi' q⟩
  have hj : IsOpenEmbedding j :=
    .of_comp j (isClosed_manifoldBoundary hB).isOpen_compl.isOpenEmbedding_subtypeVal hi
  have hO := isOrientable_interior_compl_lowDimComponents I hM hMn hK hd horb hT hk
  have := (Cech.isLocallyEuclidean_compl_manifoldBoundary hB).locallyCompactSpace
  exact (hO.subtype hj.isOpen_range).of_homeomorph hj.isEmbedding.toHomeomorph

end TopComb

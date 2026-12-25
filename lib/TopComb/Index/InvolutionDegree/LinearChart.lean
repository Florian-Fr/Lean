module

public import TopComb.Index.InvolutionDegree.SphereTransfer
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.FixedSetComponents
public import TopComb.EquivariantHomotopy.DegreeCongruences.PoleProjection
public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch
public import TopComb.Dimension.ManifoldDimension

/-!
# The collapse of a manifold at a fixed point of a smooth involution

Let `t` be a smooth involution of a closed manifold `M` of dimension `n ≥ 1`, and let `x` be a fixed
point. There is an equivariant open embedding of a Euclidean space with a linear isometric
involution whose image contains `x` (`exists_linearChart`). The complement of the image is collapsed
to a point. This gives an equivariant map of `M` to the unit sphere of `V ⊕ ℝ` that is a
homeomorphism near `x` and maps no other point to the image of `x` (`exists_collapse`).

As a consequence, the component of degree `m` of the transfer of the fundamental class of `M` is
not zero on the component of the fixed set through `x`, where `m` is the dimension of the fixed set
at `x`. The statement is `TopComb.InvolutionDegree.IsTransfer.ne_sum`: this class is not a sum of
classes that come from spaces mapped to the complement of `x`.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti Metric Module AlgebraicTopology Topology
open scoped Manifold

namespace TopComb.InvolutionDegree

noncomputable section

/-! ### A map that is a homeomorphism near a point -/

/-- Let `M` be a closed connected manifold of dimension `n` and let `q` be a map that is an open
embedding on an open neighborhood of `x` and maps no other point to `q x`. Then `q` does not kill
the nonzero class of degree `n`. -/
theorem hmap_ne_zero_of_isOpenEmbedding {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M V S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace E M] [TopologicalSpace V] [TopologicalSpace S] [T1Space S]
    {n : ℕ} (hn : finrank ℝ E = n) (q : C(M, S)) {e : C(V, M)} (he : IsOpenEmbedding e)
    (hqe : IsOpenEmbedding (q.comp e)) {v : V} (hq : ∀ y, q y = q (e v) → y = e v) {μ : H M n}
    (hμ : μ ≠ 0) : hmap q n μ ≠ 0 := by
  have h1 : (e : V → M) ⁻¹' {e v} = {v} := by
    ext y
    exact he.injective.eq_iff
  have h2 : (q : M → S) ⁻¹' {q (e v)} = {e v} := Subset.antisymm (fun y hy => hq y hy)
    (singleton_subset_iff.2 rfl)
  have h3 : (q.comp e : V → S) ⁻¹' {q (e v)} = {v} := by
    ext y
    exact hqe.injective.eq_iff (b := v)
  have h4 := isIso_localHomologyMap coeffTwo e he h1 isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self v)) n
  have h5 := isIso_localHomologyMap coeffTwo (q.comp e) hqe h3 isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self v)) n
  have h6 : localHomologyMap coeffTwo e h1.subset n ≫ localHomologyMap coeffTwo q h2.subset n =
      localHomologyMap coeffTwo (q.comp e) h3.subset n := localHomologyMap_comp _ _ _ _ _ _
  have h7 : IsIso (localHomologyMap coeffTwo q h2.subset n) := by
    rw [← h6] at h5
    exact IsIso.of_isIso_comp_left (localHomologyMap coeffTwo e h1.subset n) _
  intro h
  refine hμ (singularHomologyToLocalHomology_injective (E := E) coeffTwo hn (e v)
    (((ModuleCat.mono_iff_injective (localHomologyMap coeffTwo q h2.subset n)).1 inferInstance
      (Eq.trans ?_ (map_zero _).symm)).trans (map_zero _).symm))
  refine (congrArg (localHomologyMap coeffTwo q h2.subset n).hom
    (singularHomologyToLocalHomology_eq_singularHomologyπ coeffTwo (e v) μ)).trans ?_
  have h8 := TopPair.singularHomologyπ_naturality (R := coeffTwo)
    (f := TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of S) (B := ({e v}ᶜ : Set M))
      (B' := ({q (e v)}ᶜ : Set S)) (TopCat.ofHom q)
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h2.subset))) n
  rw [TopPair.ofSubsetMap_fst] at h8
  have h9 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h8) μ
  have h10 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (localHomologyMap_def coeffTwo q h2.subset n))
    (((TopPair.ofSubset ({e v}ᶜ : Set (TopCat.of M))).singularHomologyπ coeffTwo n).hom μ)
  refine h10.trans (h9.symm.trans ?_)
  let π := (TopPair.ofSubset ({q (e v)}ᶜ : Set (TopCat.of S))).singularHomologyπ coeffTwo n
  exact (congrArg π.hom h).trans (map_zero π.hom)

/-! ### Linear charts -/

section Chart

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {t : C(M, M)} (ht : ∀ x, t (t x) = x) {n : ℕ}

include ht in
/-- A smooth involution is linear and isometric in a neighborhood of a fixed point. -/
theorem exists_linearChart (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) (hn : finrank ℝ E = n) {x : M}
    (hx : t x = x) :
    ∃ (T : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (e : C(EuclideanSpace ℝ (Fin n), M)), (∀ v, T (T v) = v) ∧ IsOpenEmbedding e ∧
        x ∈ range e ∧ ∀ v, e (T v) = t (e v) := by
  let _ : MulAction ℤˣ M := MulAction.compHom M (involutionHom t ht)
  have h1 : ∀ y : M, (-1 : ℤˣ) • y = t y := involutionHom_neg_one t ht
  have : ContMDiffConstSMul 𝓘(ℝ, E) ∞ ℤˣ M := ⟨fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [one_smul]
      exact contMDiff_id
    · exact hs.congr h1⟩
  have : SecondCountableTopology M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      fun y : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) y⟩).2
  let _ : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ ℤˣ := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ ℤˣ :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have : ContMDiffSMul (𝓡 0) 𝓘(ℝ, E) ∞ ℤˣ M := ⟨fun p => by
    refine (((contMDiff_const_smul (I := 𝓘(ℝ, E)) (n := ∞) p.1).comp
      contMDiff_snd) p).congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : ℤˣ × M in 𝓝 p, q.1 = p.1 :=
      continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
    exact h.mono fun q hq => by simp [hq]⟩
  obtain ⟨S, hS, m, ρ, e, -, he⟩ := isLocallySmooth_of_contMDiffSMul (𝓡 0) 𝓘(ℝ, E) ℤˣ M x
  have hfix : x ∈ MulAction.fixedPoints ℤˣ M := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul _ x
    · rw [h1, hx]
  have hSo : IsOpen S := hS.isOpen_of_mem_fixedPoints hfix
  let j : C(EuclideanSpace ℝ (Fin m), M) :=
    ⟨fun v => e.symm v, continuous_subtype_val.comp e.symm.continuous⟩
  have hj : IsOpenEmbedding j := hSo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hxj : x ∈ range j := ⟨e ⟨x, hS.1⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hS.1⟩)⟩
  obtain rfl : m = n := by
    rw [← hn]
    exact IsLocallyEuclideanAt.eq ⟨j, hj, hxj⟩ (isLocallyEuclideanAt_of_chartedSpace (E := E) x)
  let g : MulAction.stabilizer ℤˣ x := ⟨-1, hfix (-1)⟩
  let T : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨(orthogonalOp ρ g).toLinearMap,
      ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ g)⟩
  refine ⟨T, j, fun v => ?_, hj, hxj, fun v => (he g v).trans (h1 _)⟩
  change orthogonalOp ρ g (orthogonalOp ρ g v) = v
  have hg : g * g = 1 := Subtype.ext (by simp [g])
  rw [← orthogonalOp_mul_apply, hg, orthogonalOp_one]
  rfl

end Chart

/-! ### The collapse -/

section Collapse

open scoped OnePoint

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem norm_isometryCone (T : V →ₗᵢ[ℝ] V) (p : WithLp 2 (V × ℝ)) : ‖isometryCone T p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine (WithLp.prod_norm_sq_eq_of_L2 (isometryCone T p)).trans
    (Eq.trans ?_ (WithLp.prod_norm_sq_eq_of_L2 p).symm)
  change ‖T p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 = _
  rw [T.norm_map]

/-- The sum of a linear isometry and the identity of `ℝ`. -/
def coneIsometry (T : V →ₗᵢ[ℝ] V) : WithLp 2 (V × ℝ) →ₗᵢ[ℝ] WithLp 2 (V × ℝ) where
  toFun := isometryCone T
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (map_add T _ _) rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext (map_smul T _ _) rfl)
  norm_map' := norm_isometryCone T

omit [FiniteDimensional ℝ V] in
theorem coneIsometry_coneIsometry {T : V →ₗᵢ[ℝ] V} (hT : ∀ v, T (T v) = v)
    (p : WithLp 2 (V × ℝ)) : coneIsometry T (coneIsometry T p) = p :=
  WithLp.ofLp_injective 2 (Prod.ext (hT _) rfl)

/-- The fixed vectors of the sum with `ℝ`. -/
def fixedVectorsConeEquiv (T : V →ₗᵢ[ℝ] V) :
    fixedVectors (coneIsometry T) ≃ₗ[ℝ] fixedVectors T × ℝ where
  toFun p := (⟨(p : WithLp 2 (V × ℝ)).fst,
    congrArg WithLp.fst (show coneIsometry T p = p from p.2)⟩,
    (p : WithLp 2 (V × ℝ)).snd)
  invFun p := ⟨WithLp.toLp 2 ((p.1 : V), p.2),
    WithLp.ofLp_injective 2 (Prod.ext (show T p.1 = p.1 from p.1.2) rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_fixedVectors_coneIsometry (T : V →ₗᵢ[ℝ] V) :
    finrank ℝ (fixedVectors (coneIsometry T)) = finrank ℝ (fixedVectors T) + 1 := by
  rw [(fixedVectorsConeEquiv T).finrank_eq, finrank_prod, finrank_self]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {t : C(M, M)}

/-- **The collapse.** An equivariant open embedding `e : V → M` of a representation of positive
dimension in a compact space with an involution defines an equivariant map of `M` to the unit sphere
of `V ⊕ ℝ`. It is an open embedding on the image of `e`, and maps no other point to the image of a
point `e v`. -/
theorem exists_collapse [Nontrivial V] (ht : ∀ x, t (t x) = x) {T : V →ₗᵢ[ℝ] V} {e : C(V, M)}
    (he : IsOpenEmbedding e) (heT : ∀ v, e (T v) = t (e v)) :
    ∃ q : C(M, sphere (0 : WithLp 2 (V × ℝ)) 1),
      (∀ y, q (t y) = sphereMap (coneIsometry T) (q y)) ∧ IsOpenEmbedding (q.comp e) ∧
        ∀ v y, q y = q (e v) → y = e v := by
  classical
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let g : M → OnePoint V := fun y => if h : ∃ v, e v = y then (h.choose : OnePoint V) else ∞
  have h1 : ∀ v, g (e v) = v := fun v => by
    have h : ∃ u, e u = e v := ⟨v, rfl⟩
    change (if h : ∃ u, e u = e v then (h.choose : OnePoint V) else ∞) = v
    rw [dite_eq_left h, he.injective h.choose_spec]
  have h2 : ∀ y, y ∉ range e → g y = ∞ := fun y hy => dite_eq_right (c := ∃ v, e v = y) hy
  have hU : (range e)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h
    have h3 : CompactSpace V := by
      have : CompactSpace (range e) := isCompact_iff_compactSpace.1 (h ▸ isCompact_univ)
      exact he.isEmbedding.toHomeomorph.symm.compactSpace
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace V) h3
  have h3 : Continuous g := (isCollapse_onePoint he.isOpen_range hU he.isEmbedding.toHomeomorph.symm
    (fun y => by
      obtain ⟨_, v, rfl⟩ := y
      rw [h1]
      congr 1
      exact (he.isEmbedding.toHomeomorph.symm_apply_apply v).symm) h2).isQuotientMap.continuous
  have h4 : ∀ y, g (t y) = OnePoint.map T (g y) := fun y => by
    by_cases hy : y ∈ range e
    · obtain ⟨v, rfl⟩ := hy
      rw [← heT, h1, h1]
      rfl
    · have hy' : t y ∉ range e := by
        rintro ⟨v, hv⟩
        exact hy ⟨T v, by rw [heT, hv, ht]⟩
      rw [h2 y hy, h2 _ hy']
      rfl
  have h5 : (poleHomeomorph V ∘ g) ∘ e = poleHomeomorph V ∘ ((↑) : V → OnePoint V) :=
    funext fun v => congrArg (poleHomeomorph V) (h1 v)
  refine ⟨⟨poleHomeomorph V ∘ g, (poleHomeomorph V).continuous.comp h3⟩, fun y => ?_, ?_,
    fun v y hy => ?_⟩
  · refine Subtype.ext ?_
    change poleFun (g (t y)) = isometryCone T (poleFun (g y))
    rw [h4]
    exact poleFun_map T _
  · change IsOpenEmbedding ((poleHomeomorph V ∘ g) ∘ e)
    rw [h5]
    exact (poleHomeomorph V).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  · have h6 : g y = g (e v) := (poleHomeomorph V).injective hy
    rw [h1] at h6
    by_cases hy' : y ∈ range e
    · obtain ⟨u, rfl⟩ := hy'
      rw [h1] at h6
      rw [OnePoint.coe_injective h6]
    · rw [h2 y hy'] at h6
      exact (OnePoint.infty_ne_coe v h6).elim

end Collapse

/-! ### The dimension of the fixed set -/

/-- At a point of a linear chart, the dimension of the fixed set is the dimension of the space of
fixed vectors. -/
theorem isLocallyEuclideanAt_fix {V M : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace M] {t : C(M, M)} {T : V →ₗᵢ[ℝ] V} {e : C(V, M)}
    (he : IsOpenEmbedding e) (heT : ∀ v, e (T v) = t (e v)) {x : Fix t} (hx : (x : M) ∈ range e) :
    IsLocallyEuclideanAt x (finrank ℝ (fixedVectors T)) := by
  have h1 : ∀ v, e v ∈ Fix t ↔ v ∈ fixedVectors T := fun v => by
    change t (e v) = e v ↔ T v = v
    rw [← heT, he.injective.eq_iff]
  let j : fixedVectors T → Fix t := fun v => ⟨e v, (h1 v).2 v.2⟩
  have hj : IsEmbedding j := by
    refine IsEmbedding.of_comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val ?_
    exact he.isEmbedding.comp IsEmbedding.subtypeVal
  have hj' : range j = Subtype.val ⁻¹' range e := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, hv⟩
      exact ⟨⟨v, (h1 v).1 (hv ▸ y.2)⟩, Subtype.ext hv⟩
  have hjo : IsOpenEmbedding j :=
    ⟨hj, hj' ▸ he.isOpen_range.preimage continuous_subtype_val⟩
  obtain ⟨v, rfl⟩ : x ∈ range j := hj' ▸ hx
  exact (isLocallyEuclideanAt_finiteDimensional v).map hjo

/-! ### The transfer of the fundamental class near a fixed point -/

section Main

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {t : C(M, M)} {ht : ∀ x, t (t x) = x} {n m : ℕ}

/-- **The transfer of the fundamental class at a fixed point.** Let `t` be a smooth involution of a
closed connected manifold `M` of dimension `n ≥ 1`, let `x` be a fixed point at which the fixed set
has dimension `m`, and let `w` be a transfer of the nonzero class of degree `n`. Then `w m` is not a
sum of classes that come from spaces mapped to the complement of `x`. -/
theorem IsTransfer.ne_sum (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) (hn : finrank ℝ E = n)
    (hn1 : 1 ≤ n) {μ : H M n} (hμ : μ ≠ 0) {w : ∀ j, H (Fix t) j} (hw : IsTransfer ht μ w)
    {x : Fix t} (hm : IsLocallyEuclideanAt x m) {ι : Type*} (s : Finset ι) (Z : ι → Type)
    [∀ i, TopologicalSpace (Z i)] (g : ∀ i, C(Z i, Fix t)) (hg : ∀ i ∈ s, ∀ z, g i z ≠ x)
    (a : ∀ i, H (Z i) m) : w m ≠ ∑ i ∈ s, hmap (g i) m (a i) := by
  intro hsum
  obtain ⟨T, e, hT, he, ⟨v, hv⟩, heT⟩ := exists_linearChart ht hs hn (show t x.1 = x.1 from x.2)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace_fin]
    exact hn1
  obtain ⟨q, hq, hqe, hqv⟩ := exists_collapse ht he heT
  have hfm : finrank ℝ (fixedVectors T) = m :=
    (isLocallyEuclideanAt_fix he heT ⟨v, hv⟩).eq hm
  have hW : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq, finrank_prod,
      finrank_self, finrank_euclideanSpace_fin]
  have hT' := coneIsometry_coneIsometry hT
  have hν : hmap q n μ ≠ 0 := hmap_ne_zero_of_isOpenEmbedding hn q he hqe (hqv v) hμ
  have hmn : m ≤ n := by
    have := (fixedVectors T).finrank_le
    rwa [finrank_euclideanSpace_fin, hfm] at this
  obtain ⟨w', hw', h1, h2⟩ := exists_isTransfer_sphere (coneIsometry T) hW hn1 hT'
    ((finrank_fixedVectors_coneIsometry T).trans (by rw [hfm])) hν
  have h3 : hmap (fixMap q hq) m (w m) = w' m :=
    (hw.map (ht' := sphereMap_sphereMap _ hT') q hq).unique (vanishes_sphere _ hW hT') hw' hmn
  have := contractibleSpace_compl_fixSphere (coneIsometry T) (fixMap q hq x)
  obtain ⟨p, hp⟩ := exists_hmap_eq_ptMap (fixMap q hq x)
  have h4 : w' m = ptMap p m (∑ i ∈ s, aug (Z i) m (a i)) := by
    rw [← h3, hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hmap_hmap]
    refine hp (Z i) _ (fun z hz => hg i hi z (Subtype.ext ?_)) m (a i)
    have h5 : q (g i z) = q (e v) := (congrArg Subtype.val hz).trans (congrArg q hv.symm)
    rw [hqv v _ h5, hv]
  have h6 : ∀ b : H PUnit m, aug _ m (ptMap p m b) = b := fun b =>
    (aug_hmap _ _ _).trans (hmap_id b)
  rw [h4, h6] at h2
  rw [h4, h2, map_zero] at h1
  exact h1 rfl

end Main

end

end TopComb.InvolutionDegree

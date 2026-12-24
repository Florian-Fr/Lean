module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.GeometricModels

/-!
# Strata with infinite Weyl groups

Let `G` be a compact Lie group and `K` a closed subgroup such that `WK = NK/K` is infinite. The
group `WK` acts freely on the points with the isotropy group `K`, and the dimension of the orbit
space of these points is smaller than the dimension of the fixed set of `K`. For this reason only
the subgroups with finite Weyl groups matter in the equivariant Hopf theorem (T. tom Dieck,
*Transformation Groups*, II.4).

* `TopComb.hasCoveringDimLE_quotient_of_infinite`: the orbit space of a manifold with orbits `G/K`,
  infinite;
* `TopComb.hasCoveringDimLE_image_of_infinite`: the statement for the points of orbit type `G/K`
  with infinite `WK`;
* `TopComb.HomotopyRep.CellModel.hasExtensionLifting`: homotopy extension and lifting for a space
  with a cell model, in terms of its dimension function `d`: the map `f^K` should have the disk
  lifting property in dimensions at most `d(K) - 1` for finite `WK`, and in dimensions at most
  `d(K) - 2` for infinite `WK`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped Pointwise

namespace TopComb

section Dimension

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The points of an infinite homogeneous space of a compact group are not open. -/
theorem not_isOpen_singleton_quotient [IsTopologicalGroup G] {K : Subgroup G} [Infinite (G ⧸ K)]
    (q : G ⧸ K) : ¬ IsOpen {q} := fun h => by
  have : DiscreteTopology (G ⧸ K) := discreteTopology_iff_isOpen_singleton.mpr fun q' => by
    obtain ⟨g, rfl⟩ := exists_smul_eq G q' q
    convert h.preimage (continuous_const_smul g) using 1
    ext z
    exact (smul_left_cancel_iff g).symm
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := G ⧸ K))

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- The orbit space of an `(n + 1)`-manifold with infinite orbits of one type `G/K` has dimension at
most `n`. -/
theorem hasCoveringDimLE_quotient_of_infinite_of_dim {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X] {K : Subgroup G} [Infinite (G ⧸ K)]
    (hK : ∀ x : X, orbitTypeOf G x = OrbitType.mk K) {n : ℕ}
    (hX : ∀ x : X, IsLocallyEuclideanAt x (n + 1)) :
    HasCoveringDimLE (orbitRel.Quotient G X) n := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  refine hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_
  obtain ⟨φ, hq⟩ := exists_bundleChart_orbitRel_of_oneType hG
    (fun x => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp (hK x)) q
  refine ⟨φ.base, φ.isOpen_base, hq, ?_⟩
  have he : IsOpenEmbedding (fun z : (G ⧸ K) × φ.base => φ z) :=
    (φ.isOpen_base.preimage continuous_quotient_mk').isOpenEmbedding_subtypeVal.comp
      φ.toHomeomorph.isOpenEmbedding
  have := he.isEmbedding.metrizableSpace
  have h1 : IsEmbedding fun z : G ⧸ K => (z, (⟨q, hq⟩ : φ.base)) := isEmbedding_prodMkLeft _
  have := h1.metrizableSpace
  let q₀ : G ⧸ K := (1 : G)
  have hi : interior ({q₀} : Set (G ⧸ K)) = ∅ := by
    refine (subset_singleton_iff_eq.mp interior_subset).resolve_right fun h => ?_
    exact not_isOpen_singleton_quotient q₀ (interior_eq_iff_isOpen.mp h)
  let S := (Prod.fst : (G ⧸ K) × φ.base → G ⧸ K) ⁻¹' {q₀}
  have hs : interior S = ∅ := interior_eq_empty_iff_dense_compl.mpr
    ((interior_eq_empty_iff_dense_compl.mp hi).preimage isOpenMap_fst)
  have hd := hasCoveringDimLE_of_interior_eq_empty
    (fun z => (hX (φ z)).of_map he) (isClosed_singleton.preimage continuous_fst) hs
  exact ((isEmbedding_prodMkRight q₀).codRestrict S fun _ => rfl).hasCoveringDimLE hd

/-- **The orbit space of a manifold with infinite orbits of one type.** The components of the
manifold `X` may have different dimensions `≤ a`. The dimension of `X/G` is at most `a - 1`. -/
theorem hasCoveringDimLE_quotient_of_infinite {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X] {K : Subgroup G} [Infinite (G ⧸ K)]
    (hK : ∀ x : X, orbitTypeOf G x = OrbitType.mk K) {a : ℕ}
    (hX : ∀ x : X, ∃ n, IsLocallyEuclideanAt x n) (ha : HasCoveringDimLE X a) :
    (Nonempty X → 0 < a) ∧ HasCoveringDimLE (orbitRel.Quotient G X) (a - 1) := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  -- there are no isolated points
  have h0 (x : X) : ¬ IsLocallyEuclideanAt x 0 := fun h => by
    obtain ⟨φ, hq⟩ := exists_bundleChart_orbitRel_of_oneType hG
      (fun x => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp (hK x)) (Quotient.mk _ x)
    have he : IsOpenEmbedding (fun z : (G ⧸ K) × φ.base => φ z) :=
      (φ.isOpen_base.preimage continuous_quotient_mk').isOpenEmbedding_subtypeVal.comp
        φ.toHomeomorph.isOpenEmbedding
    let z := φ.inv x hq
    have hz : φ z = x := φ.apply_inv x hq
    have h1 : IsOpen {z} := by
      convert h.isOpen_singleton.preimage he.continuous using 1
      ext z'
      exact ⟨fun h => h.symm ▸ hz, fun h => he.injective (Eq.trans h hz.symm)⟩
    have h2 := isOpenMap_fst _ h1
    rw [image_singleton] at h2
    exact not_isOpen_singleton_quotient _ h2
  have hle (x : X) {n : ℕ} (h : IsLocallyEuclideanAt x n) : n ≤ a := by
    exact_mod_cast h.le_coveringDim.trans (coveringDim_le_iff.mpr ha)
  refine ⟨fun ⟨x⟩ => ?_, hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_⟩
  · obtain ⟨n, hn⟩ := hX x
    refine lt_of_lt_of_le (Nat.pos_of_ne_zero ?_) (hle x hn)
    rintro rfl
    exact h0 x hn
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨n, hn⟩ := hX x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact h0 x hn)
  let S : SubMulAction G X := ⟨{y | IsLocallyEuclideanAt y (m + 1)}, fun g y hy =>
    hy.map (Homeomorph.smul g).isOpenEmbedding⟩
  have hSo : IsOpen (S : Set X) := isOpen_setOf_isLocallyEuclideanAt _
  have : MetrizableSpace S := IsEmbedding.subtypeVal.metrizableSpace
  have h1 := hasCoveringDimLE_quotient_of_infinite_of_dim hG (X := S) (K := K) (n := m)
    (fun y => (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).trans (hK y))
    fun y => y.2.of_map hSo.isOpenEmbedding_subtypeVal
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := S)
  have h2 := isEmbedding_orbitSpaceMap_subtype S
  refine ⟨Quotient.mk _ '' (S : Set X), isOpenMap_quotient_mk'_mul _ hSo, ⟨x, hn, rfl⟩, ?_⟩
  have h3 : Quotient.mk (orbitRel G X) '' (S : Set X) =
      range (orbitSpaceMap ((↑) : S → X) fun g s => SubMulAction.val_smul g s) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Quotient.mk _ ⟨y, hy⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with | h y => exact ⟨y, y.2, rfl⟩
  rw [h3]
  refine (h2.toHomeomorph.symm.isEmbedding.hasCoveringDimLE h1).mono ?_
  have := hle x hn
  omega

/-- **The dimension of the orbit space of a stratum with infinite Weyl group.** Let `K` be a closed
subgroup with infinite `WK` and `P` a compact metrizable `G`-space such that the points with the
isotropy group `K` are locally Euclidean in `P^K`, of dimensions `≤ a`. The set of orbits of type
`G/K` in `P/G` has dimension at most `a - 1`. -/
theorem hasCoveringDimLE_image_of_infinite {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MetrizableSpace P] [MulAction G P] [ContinuousSMul G P] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hW : Infinite (NormalizerQuotient K)) {a : ℕ}
    (ha : HasCoveringDimLE (fixedPoints K P) a)
    (hP : ∀ x : fixedPoints K P, ∃ n, IsLocallyEuclideanAt x n) :
    ((∃ x : P, stabilizer G x = K) → 0 < a) ∧
      HasCoveringDimLE (Quotient.mk (orbitRel G P) '' TopComb.pointsOfType G K :
        Set (orbitRel.Quotient G P)) (a - 1) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  let N := Subgroup.normalizer (K : Set G)
  have hN : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hK
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hN
  let F := fixedSubMulAction K P
  have : MetrizableSpace F := IsEmbedding.subtypeVal.metrizableSpace
  have hFe : (F : Set P) = fixedPoints K P := by
    ext x
    exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  let S : SubMulAction N F := ⟨{y | stabilizer G (y : P) = K}, fun n y (hy : _ = K) => by
    change stabilizer G ((n : G) • (y : P)) = K
    rw [stabilizer_smul_eq_stabilizer_map_conj, hy]
    exact map_conj_eq_of_mem_normalizer n.2⟩
  have : MetrizableSpace S := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := N) (X := S)
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := N) (X := F)
  have hSo : IsOpen (S : Set F) := by
    rw [isOpen_iff_forall_mem_open]
    intro z (hz : _ = K)
    obtain ⟨V, hV⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG (z : P)
    refine ⟨Subtype.val ⁻¹' ((univ : Set G) • V), fun y hy => ?_,
      ((isSlice_iff hV.mem).1 hV).2.1.preimage continuous_subtype_val,
      subset_saturation _ hV.mem⟩
    have h1 := orbitTypeOf_le_of_mem_isSlice hV hy
    have h2 : orbitTypeOf G (z : P) = OrbitType.mk K := congrArg OrbitType.mk hz
    rw [h2] at h1
    by_contra hne
    exact ((mk_lt_orbitTypeOf_iff hK (x := (y : P)) y.2).mpr hne).not_ge h1
  have : Infinite (N ⧸ K.subgroupOf N) := hW
  have key := hasCoveringDimLE_quotient_of_infinite hNL (X := S) (K := K.subgroupOf N) (a := a)
    (fun y => congrArg OrbitType.mk ((SubMulAction.stabilizer_of_subMul y).trans
      (stabilizer_fixedSubMulAction y.1 y.2))) (fun y => ?_)
    (IsEmbedding.subtypeVal.hasCoveringDimLE
      ((Homeomorph.setCongr hFe).isEmbedding.hasCoveringDimLE ha))
  swap
  · obtain ⟨n, hn⟩ := hP ⟨y.1.1, hFe.le y.1.2⟩
    exact ⟨n, (hn.of_map (Homeomorph.setCongr hFe).isOpenEmbedding (x := y.1)).of_map
      hSo.isOpenEmbedding_subtypeVal⟩
  refine ⟨fun ⟨x, hx⟩ => key.1 ⟨⟨⟨x, fun k hk => hx.ge hk⟩, hx⟩⟩,
    hasCoveringDimLE_image_of_fixedSubMulAction hG hK subset_rfl ?_⟩
  have h2 := isEmbedding_orbitSpaceMap_subtype S
  refine (IsEmbedding.inclusion ?_).hasCoveringDimLE
    (h2.toHomeomorph.symm.isEmbedding.hasCoveringDimLE key.2)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨Quotient.mk _ ⟨y, hy⟩, rfl⟩

end Dimension

/-! ### Extension and lifting for cell models -/

section Models

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The fixed sets `(Γ/Λ)^K` of a compact group `K` which acts through a homomorphism to `Γ` are
locally Euclidean. -/
theorem OrbitRes.exists_isLocallyEuclideanAt {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [CompactSpace Γ] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {φ : G →* Γ}
    (hφ : Continuous φ) {Λ : Subgroup Γ} (hΛ : IsClosed (Λ : Set Γ)) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (x : fixedPoints K (OrbitRes φ Λ)) :
    ∃ n, IsLocallyEuclideanAt x n := by
  have := hΓ.t2Space
  have hc : IsClosed ((K.map φ : Subgroup Γ) : Set Γ) := (hK.isCompact.image hφ).isClosed
  have he : fixedPoints K (OrbitRes φ Λ) = (fixedPoints (K.map φ) (Γ ⧸ Λ) : Set (Γ ⧸ Λ)) := by
    ext y
    constructor
    · rintro hy ⟨_, k, hk, rfl⟩
      exact hy ⟨k, hk⟩
    · exact fun hy k => hy ⟨_, k, k.2, rfl⟩
  obtain ⟨n, hn⟩ := exists_isLocallyEuclideanAt_orbit hΓ hΛ hc ⟨x.1, he.le x.2⟩
  exact ⟨n, hn.of_map (f := fun y : fixedPoints K (OrbitRes φ Λ) =>
    (⟨y.1, he.le y.2⟩ : fixedPoints (K.map φ) (Γ ⧸ Λ))) (Homeomorph.setCongr he).isOpenEmbedding⟩

/-- **Homotopy extension and lifting for cell models.** Let `T` be a space with a cell model with
the dimension function `d` and `Φ` an upper set of orbit types. Let `f : Y → Z` be a `G`-map such
that for the isotropy groups `K` of `T` with type not in `Φ` the map `f^K` has the disk lifting
property in the dimensions `q < d(K)`, and only in the dimensions `q < d(K) - 1` if `WK` is
infinite. Then the pair of `T` and the set of points with orbit type in `Φ` has the homotopy
extension and lifting property for `f`. -/
theorem HomotopyRep.CellModel.hasExtensionLifting {T : Type} [TopologicalSpace T] [MulAction G T]
    {d : Subgroup G → ℕ} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (M : CellModel G T d)
    {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ) {Y Z : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ x : T, orbitTypeOf G x ∉ Φ → ∀ q < d (stabilizer G x),
      (Infinite (NormalizerQuotient (stabilizer G x)) → q + 1 < d (stabilizer G x)) →
        HasDiskLifting (fixedSetMap f hfG (stabilizer G x)) q) :
    HasExtensionLifting G (univ : Set T) {x : T | orbitTypeOf G x ∈ Φ} f := by
  have := hG.isTopologicalGroup
  have := M.isLie.isTopologicalGroup
  refine M.complex.hasExtensionLifting_types_of_orbits hG M.isLie M.continuous_hom M.smul_eq
    M.skeletonLT_bound M.orbitTypes hΦ f hfG fun n j m hm => ?_
  have hΛ := (M.complex.cells n).isClosed_isotropy j
  have hP := OrbitRes.isGENR (φ := M.hom) M.isLie M.continuous_hom hΛ
  have := hP.isENR.metrizableSpace
  have := hP.continuousSMul
  -- the isotropy group occurs in `T`
  obtain ⟨x, hx⟩ : ∃ x : T, stabilizer G x = stabilizer G m := by
    have h0 : (show FixedDisk G n from CubeDisk.center n).radius ≠ 1 := by
      change ‖((CubeDisk.center n : CubeDisk n) : Fin n → ℝ)‖ ≠ 1
      rw [CubeDisk.norm_center]
      exact zero_ne_one
    refine ⟨(M.complex.cells n).orbitMap M.hom j (m, CubeDisk.center n), ?_⟩
    rw [stabilizer_eq_comap M.smul_eq, (M.complex.cells n).stabilizer_orbitMap j _ h0,
      OrbitRes.stabilizer_eq]
  have hf' := hf x (by rwa [orbitTypeOf, hx])
  have hKc : IsClosed (stabilizer G m : Set G) := isClosed_stabilizer_of_continuousSMul m
  rw [hx] at hf'
  obtain ⟨a, ha, hlt⟩ := M.orbitBound n j (stabilizer G m) ⟨m, fun g => g.2⟩
  by_cases hW : Finite (NormalizerQuotient (stabilizer G m))
  · refine ⟨a, hasCoveringDimLE_image_pointsOfType hG hKc subset_rfl ha, fun q hq => ?_⟩
    exact hf' q (by omega) fun h => (not_finite_iff_infinite.mpr h hW).elim
  · rw [not_finite_iff_infinite] at hW
    obtain ⟨h1, h2⟩ := hasCoveringDimLE_image_of_infinite hG hKc hW ha
      (OrbitRes.exists_isLocallyEuclideanAt M.isLie M.continuous_hom hΛ hKc)
    have h3 := h1 ⟨m, rfl⟩
    exact ⟨a - 1, h2, fun q hq => hf' q (by omega) fun _ => by omega⟩

end Models

end TopComb

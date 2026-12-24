module

public import TopComb.TransformationGroups.OneOrbitTypeSphereLocal
public import TopComb.TransformationGroups.StrataEstimates

/-!
# Points with precisely two orbit types nearby

Let a compact Lie group `G` act locally smoothly on `X` with connected orbit space.

* `TopComb.HasTwoOrbitTypesNear`: there are precisely two types of orbits in all sufficiently small
  neighbourhoods of `G(x)`.
* `TopComb.hasTwoOrbitTypesNear_iff`: this means that `G(x)` is not principal and that all orbits
  near `G(x)` are principal or of the type of `G(x)`.
* `TopComb.hasTwoOrbitTypesNear_cases`: the two possibilities for the linear slice at such a point.
* `TopComb.isOpen_dense_hasTwoOrbitTypesNear`: such points are open and dense in the set of all
  points on nonprincipal orbits.

This is Corollary IV.6.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 200.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction TopComb.Cech TopComb.RankOne Metric Module

open scoped Pointwise Quaternion Manifold ContDiff

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

variable (G) in
/-- **Precisely two types of orbits near `G(x)`** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary IV.6.3 (p. 200)). There is a neighbourhood `U` of the orbit `G(x)` such that
precisely two orbit types occur in every neighbourhood `V ⊆ U` of `G(x)`. -/
def HasTwoOrbitTypesNear (x : X) : Prop :=
  ∃ U ∈ 𝓝ˢ (orbit G x), ∀ V ∈ 𝓝ˢ (orbit G x), V ⊆ U → (orbitTypeOf G '' V).ncard = 2

variable [CompactSpace G] [ContinuousSMul G X] [T2Space X]

/-- **Points with two orbit types nearby.** Let `X/G` be connected. There are precisely two orbit
types near `G(x)` iff `G(x)` is not principal and all orbits near `G(x)` are principal or of the
type of `G(x)`. -/
theorem hasTwoOrbitTypesNear_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {x : X} :
    HasTwoOrbitTypesNear G x ↔
      ¬IsPrincipalOrbit G x ∧
        ∀ᶠ y in 𝓝 x, IsPrincipalOrbit G y ∨ orbitTypeOf G y = orbitTypeOf G x := by
  have := hG.isTopologicalGroup
  have : Nonempty X := ⟨x⟩
  obtain ⟨H, hH, hHo, hHd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
  have hP : ∀ y : X, IsPrincipalOrbit G y ↔ orbitTypeOf G y = OrbitType.mk H := fun y =>
    isPrincipalOrbit_iff_mem_pointsOfType hH
  -- every neighbourhood of `G(x)` contains a principal orbit
  have hmeet : ∀ V ∈ 𝓝ˢ (orbit G x), OrbitType.mk H ∈ orbitTypeOf G '' V := by
    intro V hV
    obtain ⟨z, hzV, hz⟩ := hHd.inter_open_nonempty _ isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hV x (mem_orbit_self x))⟩
    exact ⟨z, interior_subset hzV, hz⟩
  have hself : ∀ V ∈ 𝓝ˢ (orbit G x), orbitTypeOf G x ∈ orbitTypeOf G '' V := fun V hV =>
    ⟨x, subset_of_mem_nhdsSet hV (mem_orbit_self x), rfl⟩
  constructor
  · rintro ⟨U, hU, hU2⟩
    have hnp : ¬IsPrincipalOrbit G x := by
      intro hx
      have hV : U ∩ pointsOfType G H ∈ 𝓝ˢ (orbit G x) := by
        refine Filter.inter_mem hU (hHo.mem_nhdsSet.2 ?_)
        rintro _ ⟨g, rfl⟩
        exact smul_mem_pointsOfType g ((hP x).1 hx)
      have h1 : orbitTypeOf G '' (U ∩ pointsOfType G H) ⊆ {OrbitType.mk H} := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy.2
      have h2 := hU2 _ hV inter_subset_left
      have h3 := ncard_le_ncard h1 (finite_singleton _)
      rw [h2, ncard_singleton] at h3
      omega
    refine ⟨hnp, ?_⟩
    have hne : OrbitType.mk H ≠ orbitTypeOf G x := fun h => hnp ((hP x).2 h.symm)
    have hsub : {OrbitType.mk H, orbitTypeOf G x} ⊆ orbitTypeOf G '' U :=
      insert_subset (hmeet U hU) (singleton_subset_iff.2 (hself U hU))
    have hcard := hU2 U hU subset_rfl
    have heq := eq_of_subset_of_ncard_le hsub (by rw [hcard, ncard_pair hne])
      (finite_of_ncard_ne_zero (by omega))
    filter_upwards [mem_nhdsSet_iff_forall.1 hU x (mem_orbit_self x)] with y hy
    have : orbitTypeOf G y ∈ ({OrbitType.mk H, orbitTypeOf G x} : Set (OrbitType G)) :=
      heq ▸ mem_image_of_mem _ hy
    exact this.imp (hP y).2 id
  · rintro ⟨hnp, hev⟩
    have hne : OrbitType.mk H ≠ orbitTypeOf G x := fun h => hnp ((hP x).2 h.symm)
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hev
    refine ⟨(univ : Set G) • O, (hOo.smul_left (s := univ)).mem_nhdsSet.2 ?_, fun V hV hVU => ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨g, mem_univ g, x, hxO, rfl⟩
    · rw [← ncard_pair hne]
      congr 1
      refine Subset.antisymm ?_
        (insert_subset (hmeet V hV) (singleton_subset_iff.2 (hself V hV)))
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨g, -, z, hz, rfl⟩ := hVU hy
      change orbitTypeOf G (g • z) ∈ _
      rw [orbitTypeOf_smul]
      exact (hO hz).imp (hP z).1 id

section Slice

variable {x : X} {S : Set X} {m : ℕ} (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
  (e : S ≃ₜ EuclideanSpace ℝ (Fin m))

/-- **Two orbit types on a linear slice.** Let there be precisely two orbit types near `G(x)`, and
let `ρ` be the representation of `K = G_x` on a linear slice at `x`. A vector is not fixed by `K`
iff its orbit is principal for `K`. -/
theorem isPrincipalOrbit_iff_notMem_orthogonalFixed
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X))
    (h2 : HasTwoOrbitTypesNear G x) :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m),
      IsPrincipalOrbit (stabilizer G x) v ↔ v ∉ orthogonalFixed ρ := by
  let _ := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  obtain ⟨hnp, hev⟩ := (hasTwoOrbitTypesNear_iff hG hX).1 h2
  intro v
  have hfix : v ∈ orthogonalFixed ρ ↔ stabilizer (stabilizer G x) v = ⊤ := by
    rw [mem_orthogonalFixed, eq_top_iff]
    exact ⟨fun h k _ => h k, fun h k => h (Subgroup.mem_top k)⟩
  constructor
  · intro hv hvf
    refine hnp ((isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS hρ he).2 fun k w => ?_)
    obtain ⟨g, hg⟩ := hv.2 w
    have : k ∈ (stabilizer (stabilizer G x) v).map (MulAut.conj g).toMonoidHom := by
      rw [hfix.1 hvf]
      exact ⟨g⁻¹ * k * g, Subgroup.mem_top _, by simp [mul_assoc]⟩
    exact hg this
  · intro hv
    -- a small multiple of `v`, relative to the coordinate `v₀` of `x`
    set v₀ := e ⟨x, hS.mem⟩ with hv₀
    have hfix₀ : ∀ k, orthogonalOp ρ k v₀ = v₀ := IsLinearSlice.orthogonalOp_apply_self he hS.mem
    have hc : Continuous fun t : ℝ => (e.symm (v₀ + t • (v - v₀)) : X) :=
      continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have h0 : (e.symm (v₀ + (0 : ℝ) • (v - v₀)) : X) = x := by
      rw [zero_smul, add_zero, hv₀, e.symm_apply_apply]
    have hev' := (hc.tendsto' 0 x h0).eventually hev
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, (IsPrincipalOrbit G (e.symm (v₀ + t • (v - v₀)) : X) ∨
        orbitTypeOf G (e.symm (v₀ + t • (v - v₀)) : X) = orbitTypeOf G x) ∧ 0 < t :=
      ((hev'.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hst : stabilizer (stabilizer G x) (v₀ + t • (v - v₀)) = stabilizer (stabilizer G x) v := by
      ext k
      rw [mem_stabilizer_iff, mem_stabilizer_iff, orthogonalMulAction_smul,
        orthogonalMulAction_smul, map_add, map_smul, map_sub, hfix₀, add_right_inj]
      exact ⟨fun h => sub_left_injective (smul_right_injective _ ht0.ne' h), fun h => by rw [h]⟩
    have hP : IsPrincipalOrbit (stabilizer G x) v ↔
        IsPrincipalOrbit (stabilizer G x) (v₀ + t • (v - v₀)) := by
      unfold IsPrincipalOrbit
      rw [hst]
    rw [hP, isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he]
    refine ht.resolve_right fun hx => hv ?_
    rw [hfix, ← hst]
    -- an isotropy group in the slice conjugate to `G_x` is `G_x`
    have hle : stabilizer G (e.symm (v₀ + t • (v - v₀)) : X) ≤ stabilizer G x := by
      rw [stabilizer_coe_symm e hS he]
      exact Subgroup.map_subtype_le _
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hx.symm
    have heq := eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul _) hle ha
    rw [stabilizer_coe_symm e hS he] at heq
    refine Subgroup.map_injective (stabilizer G x).subtype_injective (heq.symm.trans ?_)
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- **The two possibilities at a point with precisely two orbit types nearby** (Bredon,
*Introduction to Compact Transformation Groups*, Corollary IV.6.3 (p. 200)). Let a compact Lie group
`G` act locally smoothly on `X` with connected orbit space, let there be precisely two orbit types
near `G(x)`, and let `V ≅ ℝᵐ` be a linear slice at `x` with the orthogonal representation `ρ` of
`K = G_x`. Let `y` be a point of `V` on a principal orbit, and `H = G_y`. Then one of the following
holds.

* `K` is transitive on the unit sphere of the orthogonal complement of `V^K` in `V`, this sphere is
  homeomorphic to `K/H`, and `x*` has an open neighbourhood in `X/G` which is a manifold with
  boundary whose boundary consists of the orbits of type `G/K`.
* `H` is normal in `K` and is the kernel of `ρ`, and `K/H` is finite or isomorphic to `S¹`, to the
  normalizer of `S¹` in `S³` or to `S³`. -/
theorem hasTwoOrbitTypesNear_cases (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] (hS : IsSlice G x S)
    (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X))
    (h2 : HasTwoOrbitTypesNear G x) {y : X} (hy : y ∈ S) (hyp : IsPrincipalOrbit G y) :
    ((∀ u ∈ (orthogonalFixed ρ)ᗮ, ∀ w ∈ (orthogonalFixed ρ)ᗮ, ‖u‖ = 1 → ‖w‖ = 1 →
        ∃ k : stabilizer G x, orthogonalOp ρ k u = w) ∧
      Nonempty (stabilizer G x ⧸ (stabilizer G y).subgroupOf (stabilizer G x) ≃ₜ
        {w : EuclideanSpace ℝ (Fin m) | w ∈ (orthogonalFixed ρ)ᗮ ∧ ‖w‖ = 1}) ∧
      ∃ O : Set (orbitRel.Quotient G X), IsOpen O ∧ Quotient.mk _ x ∈ O ∧
        IsManifoldWithBoundaryOfDim O (finrank ℝ (orthogonalFixed ρ)) ∧
        ∀ q : O, q ∈ manifoldBoundary O (finrank ℝ (orthogonalFixed ρ)) ↔
          (q : orbitRel.Quotient G X) ∈ quotientPointsOfType G (stabilizer G x)) ∨
    ∃ _ : ((stabilizer G y).subgroupOf (stabilizer G x)).Normal,
      (∀ k : stabilizer G x, k ∈ (stabilizer G y).subgroupOf (stabilizer G x) ↔
        ∀ v, orthogonalOp ρ k v = v) ∧
      (Finite (stabilizer G x ⧸ (stabilizer G y).subgroupOf (stabilizer G x)) ∨
        Nonempty (stabilizer G x ⧸ (stabilizer G y).subgroupOf (stabilizer G x) ≃ₜ*
          circleSubgroup) ∨
        Nonempty (stabilizer G x ⧸ (stabilizer G y).subgroupOf (stabilizer G x) ≃ₜ*
          normalizerCircle) ∨
        Nonempty (stabilizer G x ⧸ (stabilizer G y).subgroupOf (stabilizer G x) ≃ₜ*
          unitary ℍ[ℝ])) := by
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hσ := continuous_orthogonalFixedComplRep ρ hρ
  have hP := isPrincipalOrbit_iff_notMem_orthogonalFixed ρ e hG hX hS hρ he h2
  -- the isotropy groups of `W` in coordinates
  have hsplit : ∀ u, stabilizer (stabilizer G x) (orthogonalFixedSplit ρ (u, 0)) =
      stabilizer (stabilizer G x) u := fun u =>
    Subgroup.ext fun k => orthogonalOp_orthogonalFixedSplit_eq_iff ρ k (u, 0)
  have hone : ∀ u v : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), ‖u‖ = 1 →
      ‖v‖ = 1 → orbitTypeOf (stabilizer G x) u = orbitTypeOf (stabilizer G x) v := by
    have hprin : ∀ u : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), ‖u‖ = 1 →
        IsPrincipalOrbit (stabilizer G x) (orthogonalFixedSplit ρ (u, 0)) := by
      intro u hu
      refine (hP _).2 fun hfix => ?_
      have : u = 0 := eq_zero_of_forall_orthogonalOp_complRep_eq ρ fun k =>
        (orthogonalOp_orthogonalFixedSplit_eq_iff ρ k (u, 0)).1 (mem_orthogonalFixed.1 hfix k)
      rw [this, norm_zero] at hu
      exact zero_ne_one hu
    intro u v hu hv
    change OrbitType.mk _ = OrbitType.mk _
    rw [← hsplit u, ← hsplit v]
    exact (hprin u hu).mk_eq (hprin v hv)
  -- the point `y` in coordinates
  set v := e ⟨y, hy⟩ with hv
  have hyv : (e.symm v : X) = y := by rw [hv, e.symm_apply_apply]
  have hvP : IsPrincipalOrbit (stabilizer G x) v := by
    rw [isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he, hyv]
    exact hyp
  set u := ((orthogonalFixedSplit ρ).symm v).1 with hu
  have hvu : stabilizer (stabilizer G x) v = stabilizer (stabilizer G x) u := by
    ext k
    have := orthogonalOp_orthogonalFixedSplit_eq_iff ρ k ((orthogonalFixedSplit ρ).symm v)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  have hu0 : u ≠ 0 := by
    intro h0
    refine (hP v).1 hvP (mem_orthogonalFixed.2 fun k => ?_)
    have : k ∈ stabilizer (stabilizer G x) v := by
      rw [hvu, h0, mem_stabilizer_iff, orthogonalMulAction_smul, map_zero]
    exact this
  have hH : (stabilizer G y).subgroupOf (stabilizer G x) = stabilizer (stabilizer G x) u := by
    rw [← hyv, stabilizer_coe_symm e hS he, hvu]
    exact Subgroup.comap_map_eq_self_of_injective (stabilizer G x).subtype_injective _
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu0
  rw [hH]
  rcases forall_exists_orthogonalOp_eq_or_stabilizer_eq_ker (orthogonalFixedComplRep ρ) hσ hone
    with htr | ⟨hker, hlist⟩
  · refine Or.inl ⟨fun a ha b hb ha1 hb1 => ?_, ?_, ?_⟩
    · set T := (stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr with hT
      obtain ⟨k, hk⟩ := htr (T ⟨a, ha⟩) (T ⟨b, hb⟩) ((T.norm_map _).trans ha1)
        ((T.norm_map _).trans hb1)
      refine ⟨k, ?_⟩
      have := orthogonalOp_repr_symm ρ k (T ⟨a, ha⟩)
      rw [hk, ← hT, T.symm_apply_apply, T.symm_apply_apply] at this
      exact this
    · rw [← stabilizer_inv_norm_smul (orthogonalFixedComplRep ρ) hu0]
      obtain ⟨f, -⟩ := exists_homeomorph_sphere_of_transitive (orthogonalFixedComplRep ρ) hσ htr hu1
      exact ⟨f.trans (submoduleSphereHomeomorph
        (stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr)⟩
    · obtain ⟨E, hE⟩ := exists_homeomorph_euclideanHalfSpace_of_transitive ρ hρ hu1 htr
      obtain ⟨f, hf, hfs⟩ := hS.exists_isOpenEmbedding_orbitSpace e he
      have hM : IsManifoldWithBoundaryOfDim (orbitRel.Quotient (stabilizer G x)
          (EuclideanSpace ℝ (Fin m))) (finrank ℝ (orthogonalFixed ρ)) :=
        (isManifoldWithBoundaryOfDim_congr E).2 isManifoldWithBoundaryOfDim_euclideanHalfSpace
      set F := hf.isEmbedding.toHomeomorph
      refine ⟨range f, hf.isOpen_range, ⟨_, hfs ⟨x, hS.mem⟩⟩,
        (isManifoldWithBoundaryOfDim_congr F).1 hM, fun q => ?_⟩
      obtain ⟨p, rfl⟩ := F.surjective q
      induction p using Quotient.inductionOn with | h w => ?_
      rw [← mem_preimage, preimage_manifoldBoundary_of_homeomorph F,
        ← preimage_manifoldBoundary_of_homeomorph E, mem_preimage,
        mem_manifoldBoundary_euclideanHalfSpace, hE]
      have hFw : ((F (Quotient.mk _ w) : range f) : orbitRel.Quotient G X) =
          Quotient.mk _ (e.symm w : X) := by
        change f (Quotient.mk _ w) = _
        rw [← hfs (e.symm w), e.apply_symm_apply]
      have hmem : Quotient.mk (orbitRel G X) (e.symm w : X) ∈
          quotientPointsOfType G (stabilizer G x) ↔
            orbitTypeOf G (e.symm w : X) = orbitTypeOf G x := by
        rw [← mem_preimage, preimage_quotientPointsOfType]
        rfl
      rw [hFw, hmem]
      constructor
      · intro hw
        change OrbitType.mk _ = OrbitType.mk _
        have : stabilizer (stabilizer G x) w = ⊤ :=
          eq_top_iff.2 fun k _ => mem_orthogonalFixed.1 hw k
        rw [stabilizer_coe_symm e hS he, this, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      · intro hw
        by_contra hwf
        have h3 := (isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he w).1 ((hP w).2 hwf)
        refine ((hasTwoOrbitTypesNear_iff hG hX).1 h2).1 ?_
        have : Nonempty X := ⟨x⟩
        obtain ⟨H, hH', -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth (X := X) hG hX
        rw [isPrincipalOrbit_iff_mem_pointsOfType hH'] at h3 ⊢
        exact hw.symm.trans h3
  · right
    rw [hker u hu0]
    refine ⟨inferInstance, fun k => ?_, hlist⟩
    rw [mem_ker_iff_forall_orthogonalOp_eq]
    constructor
    · intro h w
      rw [← (orthogonalFixedSplit ρ).apply_symm_apply w, orthogonalOp_orthogonalFixedSplit, h]
    · intro h w
      exact (orthogonalOp_orthogonalFixedSplit_eq_iff ρ k (w, 0)).1 (h _)

end Slice

/-- **Density of the points with two orbit types nearby** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary IV.6.3 (p. 200)). Let `X/G` be connected. The points `x` with
precisely two orbit types near `G(x)` lie on nonprincipal orbits, and they form an open and dense
subset of the set of all points on nonprincipal orbits. -/
theorem isOpen_dense_hasTwoOrbitTypesNear (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] :
    (∃ O : Set X, IsOpen O ∧
      {x : X | HasTwoOrbitTypesNear G x} = O ∩ {x | ¬IsPrincipalOrbit G x}) ∧
    {x : X | ¬IsPrincipalOrbit G x} ⊆ closure {x | HasTwoOrbitTypesNear G x} := by
  have := hG.isTopologicalGroup
  simp only [hasTwoOrbitTypesNear_iff hG hX]
  constructor
  · refine ⟨interior {x : X | ∃ t : OrbitType G, ∀ᶠ y in 𝓝 x, IsPrincipalOrbit G y ∨
      orbitTypeOf G y = t}, isOpen_interior, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx, hev⟩
      refine ⟨mem_interior_iff_mem_nhds.2 ?_, hx⟩
      filter_upwards [hev.eventually_nhds] with y hy using ⟨_, hy⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨t, ht⟩ := interior_subset hx
      refine ⟨hx', ?_⟩
      obtain rfl := ht.self_of_nhds.resolve_left hx'
      exact ht
  · intro x hx
    refine mem_closure_iff.2 fun O hO hxO => ?_
    obtain ⟨S, hS⟩ := hX x
    -- a nonprincipal orbit near `x` of minimal type
    set A : Set X := {y | y ∈ O ∩ (univ : Set G) • S ∧ ¬IsPrincipalOrbit G y}
    have hfin : (orbitTypeOf G '' A).Finite := (hS.finite_image_orbitTypeOf hG).subset
      (image_mono fun y hy => hy.1.2)
    have hxA : x ∈ A := ⟨⟨hxO, subset_saturation _ hS.1.mem⟩, hx⟩
    obtain ⟨t, ⟨⟨z, hzA, rfl⟩, hmin⟩⟩ := hfin.exists_minimal ⟨_, x, hxA, rfl⟩
    obtain ⟨T, hT⟩ := hX z
    refine ⟨z, hzA.1.1, hzA.2, ?_⟩
    have hn : O ∩ (univ : Set G) • S ∩ (univ : Set G) • T ∈ 𝓝 z :=
      ((hO.inter (hS.1.isOpen_smul isOpen_univ)).inter (hT.1.isOpen_smul isOpen_univ)).mem_nhds
        ⟨hzA.1, subset_saturation _ hT.1.mem⟩
    filter_upwards [hn] with y hy
    by_cases hyp : IsPrincipalOrbit G y
    · exact Or.inl hyp
    · have h1 := orbitTypeOf_le_of_mem_isSlice hT.1 hy.2
      exact Or.inr (orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul y) h1
        (hmin ⟨y, ⟨hy.1, hyp⟩, rfl⟩ h1))

end TopComb

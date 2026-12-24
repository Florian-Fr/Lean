module

public import TopComb.TransformationGroups.OneOrbitTypeSphereComponents
public import TopComb.TransformationGroups.OneOrbitTypeSphereTwoTypes
public import TopComb.TransformationGroups.OrientableOrbitsStrata
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold

/-!
# Singular orbits in compact components of the set of nonprincipal orbits

Let a compact Lie group `G` act locally smoothly on an acyclic `n`-manifold `M`, let `C` be a
compact component of the union of the nonprincipal orbits, let `x ∈ C`, and let `d` be the dimension
of the principal orbits.

* `TopComb.isPrincipalOrbit_coe_symm_of_ne_zero`: in a linear slice `V` at `x`, all points other
  than `x` lie on principal orbits.
* `TopComb.hasTwoOrbitTypesNear_of_isCompact`: there are precisely two orbit types near `G(x)`.
* `TopComb.exists_normal_of_isSingularOrbit`: if `G(x)` is singular and `d < n - 1`, a principal
  isotropy group `H ⊆ G_x` is normal in `G_x`, and `G_x/H` is isomorphic to `S¹`, to the normalizer
  of `S¹` in `S³` or to `S³`.

These are steps of the proof of Theorem IV.7.3 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 203.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie TopComb.RankOne Metric Module

open scoped Pointwise Quaternion Manifold ContDiff

namespace TopComb

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x₀ : M}
  (hC : IsCompact (connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀))
include hG hM n hacyc hC

/-- **Slices at the points of a compact component** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem IV.7.3 (p. 203)). Let `x` be a point of a compact component of the union
of the nonprincipal orbits, and let `V` be a linear slice at `x`. All points `v ≠ 0` of `V` lie on
principal orbits: otherwise the points `t v`, `0 ≤ t ≤ 1`, would join `v` to `x` in the
component. -/
theorem isPrincipalOrbit_coe_symm_of_ne_zero {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) {S : Set M}
    (hS : IsSlice G x S) {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : M) = (k : G) • (e.symm v : M))
    (h0 : (e.symm 0 : M) = x) {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    IsPrincipalOrbit G (e.symm v : M) := by
  let _ := orthogonalMulAction ρ
  by_contra hnp
  have hst : ∀ t : ℝ, t ≠ 0 → stabilizer G (e.symm (t • v) : M) = stabilizer G (e.symm v : M) := by
    intro t ht
    rw [stabilizer_coe_symm e hS he, stabilizer_coe_symm e hS he]
    congr 1
    ext k
    change orthogonalOp ρ k (t • v) = t • v ↔ orthogonalOp ρ k v = v
    rw [map_smul]
    exact (smul_right_injective _ ht).eq_iff
  -- the segment from `x` to `v`
  have hseg : (fun t : ℝ => (e.symm (t • v) : M)) '' Icc 0 1 ⊆
      connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ := by
    rw [connectedComponentIn_eq hx]
    refine (isPreconnected_Icc.image _ (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_id.smul continuous_const))).continuousOn
        ).subset_connectedComponentIn ⟨0, by simp, by simp [h0]⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht
    · simpa [h0] using connectedComponentIn_subset _ _ hx
    · change ¬IsPrincipalIsotropy G M (stabilizer G (e.symm (t • v) : M))
      rw [hst t ht]
      exact hnp
  have hvC : (e.symm v : M) ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ :=
    hseg ⟨1, by simp, by simp⟩
  have horb := (connectedComponentIn_nonprincipal_subset_orbit hG hM (n := n) hacyc hC hx).1
  have hvx := eq_of_smul_mem_connectedComponentIn hG hM (n := n) hacyc hC hx
    (fun z hz _ => by
      obtain ⟨g, rfl⟩ := horb hz
      exact (orbitTypeOf_smul G g x).ge) hS (g := 1) (e.symm v).2 (by rwa [one_smul])
  exact hv (e.symm.injective (Subtype.ext (hvx.trans h0.symm)))

/-- **Precisely two orbit types** occur near the points of a compact component of the union of the
nonprincipal orbits (Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem
IV.7.3 (p. 203)). -/
theorem hasTwoOrbitTypesNear_of_isCompact {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) :
    HasTwoOrbitTypesNear G x := by
  have := hG.isTopologicalGroup
  have := Fact.mk Nat.prime_two
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  obtain ⟨S, hS⟩ := hM x
  obtain ⟨m, ρ, e, -, he, h0⟩ := hS.exists_zero
  have h0' : (e.symm 0 : M) = x := by rw [← h0, e.symm_apply_apply]
  refine (hasTwoOrbitTypesNear_iff hG hM).2 ⟨connectedComponentIn_subset _ _ hx, ?_⟩
  filter_upwards [(hS.1.isOpen_smul (U := (univ : Set G)) isOpen_univ).mem_nhds
    ⟨1, mem_univ _, x, hS.1.mem, one_smul _ _⟩] with y hy
  obtain ⟨g, -, s, hs, rfl⟩ := hy
  change IsPrincipalOrbit G (g • s) ∨ orbitTypeOf G (g • s) = _
  rw [isPrincipalOrbit_smul_iff, orbitTypeOf_smul]
  have hs' : (e.symm (e ⟨s, hs⟩) : M) = s := by rw [e.symm_apply_apply]
  by_cases hv : e ⟨s, hs⟩ = 0
  · exact Or.inr (by rw [← hs', hv, h0'])
  · exact Or.inl (hs' ▸ isPrincipalOrbit_coe_symm_of_ne_zero hG hM (n := n) hacyc hC hx hS.1 he h0'
      hv)

/-- **The isotropy group at a singular orbit** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem IV.7.3 (p. 203)). Let the principal orbits have dimension `d < n - 1`, and
let `G(x)` be a singular orbit in a compact component of the union of the nonprincipal orbits. Some
principal isotropy group `H` is a normal subgroup of infinite index of `G_x`, and `G_x/H` is
isomorphic to `S¹`, to the normalizer of `S¹` in `S³` or to `S³`. -/
theorem exists_normal_of_isSingularOrbit {H₀ : Subgroup G} (hH₀ : IsPrincipalIsotropy G M H₀)
    {d : ℕ} (hd : coveringDim (G ⧸ H₀) = d) (hdn : d + 1 < n) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hs : IsSingularOrbit G x) :
    ∃ H : Subgroup G, IsPrincipalIsotropy G M H ∧ H ≤ stabilizer G x ∧
      ¬(H.subgroupOf (stabilizer G x)).FiniteIndex ∧
      ∃ _ : (H.subgroupOf (stabilizer G x)).Normal,
        Nonempty (stabilizer G x ⧸ H.subgroupOf (stabilizer G x) ≃ₜ* circleSubgroup) ∨
        Nonempty (stabilizer G x ⧸ H.subgroupOf (stabilizer G x) ≃ₜ* normalizerCircle) ∨
        Nonempty (stabilizer G x ⧸ H.subgroupOf (stabilizer G x) ≃ₜ* unitary ℍ[ℝ]) := by
  have := hG.isTopologicalGroup
  have := Fact.mk Nat.prime_two
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  have hMe : ∀ y : M, IsLocallyEuclideanAt y n :=
    Cech.isLocallyEuclidean_iff.1 Cech.isLocallyEuclidean_of_chartedSpace
  have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  obtain ⟨S, hS⟩ := hM x
  obtain ⟨m, ρ, e, hρ, he, h0⟩ := hS.exists_zero
  have h0' : (e.symm 0 : M) = x := by rw [← h0, e.symm_apply_apply]
  have hnp : ¬IsPrincipalOrbit G x := connectedComponentIn_subset _ _ hx
  -- a principal point `y` of the slice
  obtain ⟨y, hyS, hyp⟩ : ∃ y ∈ S, IsPrincipalOrbit G y := by
    obtain ⟨-, hHd⟩ := hH₀.isOpen_dense_pointsOfType hG hM
    obtain ⟨_, ⟨g, -, s, hsS, rfl⟩, hz⟩ := hHd.inter_open_nonempty _
      (hS.1.isOpen_smul (U := (univ : Set G)) isOpen_univ)
      ⟨x, 1, mem_univ _, x, hS.1.mem, one_smul _ _⟩
    exact ⟨s, hsS, (isPrincipalOrbit_smul_iff g).1
      ((isPrincipalOrbit_iff_mem_pointsOfType hH₀).2 hz)⟩
  have hle : stabilizer G y ≤ stabilizer G x := fun k hk =>
    hS.1.mem_stabilizer hyS (by rw [show k • y = y from hk]; exact hyS)
  have hyc : IsClosed (stabilizer G y : Set G) := isClosed_stabilizer_of_continuousSMul y
  have hdy : coveringDim (G ⧸ stabilizer G y) = d := by
    rw [coveringDim_quotient_eq_of_mk_eq (hyp.mk_eq hH₀), hd]
  -- the index is infinite, since `G(x)` is singular
  have hinf : ¬((stabilizer G y).subgroupOf (stabilizer G x)).FiniteIndex := by
    obtain ⟨H', hH', hH'x, hinf⟩ := hs
    intro hfin
    have h1 := (finite_quotient_iff_coveringDim_eq hG hyc hKc hle).1.1
      (Subgroup.finite_quotient_of_finiteIndex)
    rw [coveringDim_quotient_eq_of_mk_eq (hyp.mk_eq hH')] at h1
    have h2 := (finite_quotient_iff_coveringDim_eq hG hH'.isClosed hKc hH'x).1.2 h1
    exact hinf Subgroup.finiteIndex_of_finite_quotient
  -- `K` fixes only `0` in the slice
  have hfix : orthogonalFixed ρ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    by_contra hv0
    have hvp := isPrincipalOrbit_coe_symm_of_ne_zero hG hM (n := n) hacyc hC hx hS.1 he h0' hv0
    have hKv : stabilizer G (e.symm v : M) = stabilizer G x := by
      let _ := orthogonalMulAction ρ
      rw [stabilizer_coe_symm e hS.1 he, show stabilizer (stabilizer G x) v = ⊤ from
        eq_top_iff.2 fun k _ => mem_orthogonalFixed.1 hv k, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    exact hnp (show IsPrincipalIsotropy G M (stabilizer G x) from hKv ▸ hvp)
  refine ⟨stabilizer G y, hyp, hle, hinf, ?_⟩
  rcases hasTwoOrbitTypesNear_cases ρ e hG hM hS.1 hρ he
    (hasTwoOrbitTypesNear_of_isCompact hG hM (n := n) hacyc hC hx) hyS hyp with
    ⟨-, ⟨φ⟩, -⟩ | ⟨hN, -, hlist⟩
  · -- `K/H` is a sphere of dimension `dim V - 1`, so that `d = n - 1`
    exfalso
    obtain ⟨b, c, hb, -, hbc, hc⟩ := exists_coveringDim_quotient_eq_add hG hyc hKc hle
    obtain ⟨b', hb', hb'e⟩ := exists_coveringDim_quotient_eq hG hKc
    obtain rfl : b = b' := by exact_mod_cast hb.symm.trans hb'
    have hbm : b + m = n := by
      obtain ⟨_, k, _, hL⟩ := id hG
      have : LieGroup (𝓡 k) ∞ G := hL
      obtain ⟨τ, -, hτ⟩ := hS.1.exists_tubeChart (𝓡 k) hb'e
      have h1 : IsLocallyEuclideanAt (⟨x, hS.1.mem⟩ : S) m :=
        (isLocallyEuclideanAt_euclideanSpace (e ⟨x, hS.1.mem⟩)).of_map e.isOpenEmbedding
      exact (((isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin b))).prod h1).map
        hτ).eq (hMe _)
    have hm : finrank ℝ (orthogonalFixed ρ)ᗮ = m := by
      rw [hfix, Submodule.bot_orthogonal_eq_top, finrank_top, finrank_euclideanSpace_fin]
    have ψ := φ.trans (submoduleSphereHomeomorph
      (stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr).symm
    rw [hm] at ψ
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
      refine ⟨m - 1, ?_⟩
      have h1 := norm_eq_of_mem_sphere (ψ (QuotientGroup.mk 1))
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [Subsingleton.elim (ψ (QuotientGroup.mk 1) : EuclideanSpace ℝ (Fin 0)) 0,
          norm_zero] at h1
        exact absurd h1 zero_ne_one
      · omega
    have hcm : c = m := (hc (QuotientGroup.mk 1)).eq
      ((Cech.isLocallyEuclidean_iff.1 (SigmaSpace.isLocallyEuclidean_sphere m) _).of_map
        ψ.isOpenEmbedding)
    rw [hdy] at hbc
    have : d = b + c := by exact_mod_cast hbc
    omega
  · refine ⟨hN, hlist.resolve_left fun h => hinf Subgroup.finiteIndex_of_finite_quotient⟩

end TopComb

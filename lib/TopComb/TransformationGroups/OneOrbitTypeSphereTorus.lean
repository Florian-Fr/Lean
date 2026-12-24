module

public import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.OneOrbitTypeSphereComponents
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylTori

/-!
# Tori at the points of a compact component of the set of nonprincipal orbits

Let a compact Lie group `G` act effectively and locally smoothly on an acyclic manifold `M`, let `C`
be a compact component of the union of the nonprincipal orbits, let `x ∈ C`, and suppose that a
principal isotropy group `H` is a normal subgroup of infinite index of `G_x`.

* `TopComb.finiteIndex_of_isMaximalTorus_le`: a normal subgroup of a compact Lie group which
  contains a maximal torus has finite index.
* `TopComb.exists_mem_forall_orthogonalOp_eq`: for a torus `T` acting orthogonally on a Euclidean
  space, each nonzero invariant subspace contains a nonzero vector fixed by a torus of dimension at
  least `dim T - 1`.
* `TopComb.lieRank_eq_zero_of_normal`: in the situation above `H` is finite and `G` has rank at
  most one.

These are steps of the proof of Theorem IV.7.3 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 203.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie Module

open scoped Pointwise Manifold ContDiff

namespace TopComb

universe u

section Group

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]

/-- **Normal subgroups containing a maximal torus.** A normal subgroup `N` of a compact Lie group
which contains a maximal torus contains the identity component, and so has finite index. -/
theorem finiteIndex_of_isMaximalTorus_le (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    {N T : Subgroup K} [hN : N.Normal] (hT : IsMaximalTorus T) (hTN : T ≤ N) : N.FiniteIndex := by
  have := hK.isTopologicalGroup
  obtain ⟨_, k, _, hL⟩ := id hK
  have : LieGroup (𝓡 k) ∞ K := hL
  have hle : Subgroup.connectedComponentOfOne K ≤ N := fun a ha => by
    obtain ⟨A, hA, haA⟩ := exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne (𝓡 k) ha
    obtain ⟨g, -, hg⟩ := (isMaximalTorusOf_top_iff.2 hT).exists_mem_map_conj_le hK
      (Subgroup.coe_top (G := K) ▸ isClosed_univ) hA.isTorus le_top
    have h1 : g * a * g⁻¹ ∈ N := hTN (hg ⟨a, haA, rfl⟩)
    have h2 := hN.conj_mem _ h1 g⁻¹
    rwa [show g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a by group] at h2
  exact ⟨fun h => index_connectedComponentOfOne_ne_zero (𝓡 k) (G := K)
    (Nat.zero_dvd.1 (h ▸ Subgroup.index_dvd_of_le hle))⟩

/-- **Vectors fixed by large subtori.** Let a compact Lie group `K` act on `ℝᵐ` through a continuous
orthogonal representation `τ`, let `T` be a torus in `K`, and let `W ≠ 0` be a `K`-invariant
subspace. Some torus of dimension at least `dim T - 1` in `K` fixes a nonzero vector of `W`. -/
theorem exists_mem_forall_orthogonalOp_eq (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) {m : ℕ}
    {τ : K →* Matrix.orthogonalGroup (Fin m) ℝ} (hτ : Continuous τ) {T : Subgroup K}
    (hT : IsTorus T) {W : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hW : ∀ k : K, ∀ w ∈ W, orthogonalOp τ k w ∈ W) (hW0 : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ S : Subgroup K, IsTorus S ∧ (∀ s ∈ S, orthogonalOp τ s v = v) ∧
      coveringDim T ≤ coveringDim S + 1 := by
  let _ := orthogonalMulAction τ
  have := continuousSMul_orthogonalMulAction τ hτ
  have hW' : ∀ k : K, ∀ w ∈ W, k • w ∈ W := hW
  set σ := subspaceRep (isLinearIsometricAction_orthogonalMulAction τ)
    (orthogonalMulAction_smul_add τ) W hW' with hσ
  have hσc : Continuous σ := continuous_subspaceRep _ _ _ _
  have hpos : 0 < finrank ℝ W := by
    have := Submodule.nontrivial_iff_ne_bot.2 hW0
    exact finrank_pos
  obtain ⟨u, hu, hdim⟩ := exists_ne_zero_coveringDim_le_lieRank_add_one σ hK hσc hT hpos
  let _ := orthogonalMulAction σ
  obtain ⟨S, hS, hSu, hSdim⟩ := exists_isTorus_coveringDim_eq_lieRank hK (stabilizer K u)
  refine ⟨(stdOrthonormalBasis ℝ W).repr.symm u, Submodule.coe_mem _, fun h => hu ?_, S, hS,
    fun s hs => ?_, ?_⟩
  · have h1 := (Submodule.coe_eq_zero (x := (stdOrthonormalBasis ℝ W).repr.symm u)).1 h
    exact (map_eq_zero_iff _ (stdOrthonormalBasis ℝ W).repr.symm.injective).1 h1
  · have h1 : orthogonalOp σ s u = u := hSu hs
    rw [hσ, orthogonalOp_subspaceRep, subspaceRepIsometry_apply] at h1
    have h2 := congrArg (stdOrthonormalBasis ℝ W).repr.symm h1
    rw [LinearIsometryEquiv.symm_apply_apply] at h2
    exact congrArg Subtype.val h2
  · rw [hSdim]
    exact hdim.trans (by push_cast; rfl)

end Group

section Action

variable {G : Type*} [Group G] {M : Type u} [MulAction G M]

/-- If `x` is the only fixed point of `S`, the normalizer of `S` fixes `x`. -/
theorem smul_eq_of_fixedPoints_eq_singleton {S : Subgroup G} {x : M}
    (h : fixedPoints S M = {x}) {g : G} (hg : g ∈ Subgroup.normalizer (S : Set G)) : g • x = x := by
  have hx : x ∈ fixedPoints S M := h.symm.subset rfl
  refine h.subset fun s => ?_
  have h1 : (g⁻¹ * s * g) • x = x := hx ⟨_, by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) s).1 s.2
    rwa [inv_inv] at this⟩
  change (s : G) • g • x = g • x
  rw [smul_smul, show (s : G) * g = g * (g⁻¹ * s * g) by group, mul_smul, h1]

variable [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x₀ : M}
  (hC : IsCompact (connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀))
include hG hM n hacyc hC

/-- **Tori at the points of a compact component**: a torus in `G_x`, for `x` in a compact component
of the union of the nonprincipal orbits, is conjugate into the principal isotropy group `H` or has
`x` as its only fixed point. -/
theorem fixedPoints_eq_singleton_or_exists_map_conj_le {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {S : Subgroup G} (hS : IsTorus S) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hSx : S ≤ stabilizer G x) :
    fixedPoints S M = {x} ∨ ∃ g : G, S.map (MulAut.conj g).toMonoidHom ≤ H := by
  by_cases h : ∃ g : G, S.map (MulAut.conj g).toMonoidHom ≤ H
  · exact Or.inr h
  · push Not at h
    exact Or.inl ((isTorusByPGroup_self (p := 2) hS).fixedPoints_eq_singleton_of_mem hG hM (n := n)
      hacyc hC hH Nat.prime_two h hx hSx)

/-- **The principal isotropy group is finite and `G` has rank one** (Bredon, *Introduction to
Compact Transformation Groups*, proof of Theorem IV.7.3 (p. 203)). Let `G` act effectively, let `x`
be a point of a compact component of the union of the nonprincipal orbits, and let the principal
isotropy group `H` be normal and of infinite index in `G_x`. Then `H` has rank zero and `G` has rank
at most one. Indeed let `T` and `T'` be maximal tori of `H` and `G_x`, with `T ⊆ T'`. A subtorus
`T₁` of `T'` of dimension at least `dim T' - 1` with a fixed point other than `x` is equal to `T`.
Hence `T` acts trivially near `x`. -/
theorem lieRank_eq_zero_of_normal [FaithfulSMul G M] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hHx : H ≤ stabilizer G x) (hN : (H.subgroupOf (stabilizer G x)).Normal)
    (hinf : ¬(H.subgroupOf (stabilizer G x)).FiniteIndex) :
    lieRank H = 0 ∧ lieRank (⊤ : Subgroup G) ≤ 1 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := Fact.mk Nat.prime_two
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have hHc := hH.isClosed
  have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hKc.isCompact
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hKc
  have hnp : ¬IsPrincipalOrbit G x := connectedComponentIn_subset _ _ hx
  have hconj : ∀ k ∈ stabilizer G x, ∀ h ∈ H, k * h * k⁻¹ ∈ H := fun k hk h hh =>
    hN.conj_mem ⟨h, hHx hh⟩ hh ⟨k, hk⟩
  -- a maximal torus `T'` of `G`, whose only fixed point is `x`
  obtain ⟨T', hT', hT'x⟩ := exists_isMaximalTorus_le_stabilizer hG hM (n := n) hacyc hC hx
  have hfix' : fixedPoints T' M = {x} := by
    refine (fixedPoints_eq_singleton_or_exists_map_conj_le hG hM (n := n) hacyc hC hH hT'.isTorus hx
      hT'x).resolve_right fun ⟨g, hg⟩ => hinf ?_
    have h1 := (isMaximalTorusOf_of_isMaximalTorus hG hKc (hT'.map_conj g) (hg.trans hHx)).1.2
    exact finiteIndex_of_isMaximalTorus_le hKL h1 fun a ha => hg ha
  have hT'dim := (isMaximalTorusOf_top_iff.2 hT').coveringDim_eq_lieRank hG
    (Subgroup.coe_top (G := G) ▸ isClosed_univ)
  have hNT' : ∀ k ∈ Subgroup.normalizer (T' : Set G), k ∈ stabilizer G x := fun k hk =>
    smul_eq_of_fixedPoints_eq_singleton hfix' hk
  -- a maximal torus `T` of `H` in `T'`
  obtain ⟨T, hTm, hTT'⟩ : ∃ T : Subgroup G, IsMaximalTorusOf H T ∧ T ≤ T' := by
    obtain ⟨T₀, hT₀, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG hHc isTorus_bot bot_le
    obtain ⟨k, hk, hkT⟩ := (isMaximalTorusOf_of_isMaximalTorus hG hKc hT'
      hT'x).1.exists_mem_map_conj_le hG hKc hT₀.isTorus (hT₀.le.trans hHx)
    refine ⟨_, ?_, hkT⟩
    have h1 := hT₀.map_conj k
    rwa [show H.map (MulAut.conj k).toMonoidHom = H from ?_] at h1
    refine le_antisymm ?_ fun h hh => ⟨k⁻¹ * h * k, ?_, ?_⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact hconj k hk h hh
    · simpa using hconj k⁻¹ (inv_mem hk) h hh
    · change k * (k⁻¹ * h * k) * k⁻¹ = h
      group
  have hTdim := hTm.coveringDim_eq_lieRank hG hHc
  have hne : ∃ y : M, stabilizer G y = H ∧ y ≠ x := by
    obtain ⟨y, hy⟩ := hH.1
    refine ⟨y, hy, ?_⟩
    rintro rfl
    exact hnp (show IsPrincipalIsotropy G M _ from hy.symm ▸ hH)
  have hlt : lieRank H < lieRank (⊤ : Subgroup G) := by
    refine lt_of_le_of_ne (lieRank_mono hG le_top) fun h => ?_
    have h1 := eq_of_le_of_coveringDim_eq_of_isTorus hG hTm.isTorus hT'.isTorus hTT'
      (by rw [hTdim, hT'dim, h])
    obtain ⟨y, hy, hyx⟩ := hne
    exact hyx (hfix'.subset (mem_fixedPoints_subgroup_iff.2 (by rw [hy, ← h1]; exact hTm.le)))
  -- large subtori of `T'` with a second fixed point are equal to `T`
  have hkey : ∀ T₁ : Subgroup G, IsTorus T₁ → T₁ ≤ T' → coveringDim T' ≤ coveringDim T₁ + 1 →
      fixedPoints T₁ M ≠ {x} → T₁ = T ∧ lieRank (⊤ : Subgroup G) ≤ lieRank H + 1 := by
    intro T₁ hT₁ hT₁T' hdim hfix
    obtain ⟨g, hg⟩ := (fixedPoints_eq_singleton_or_exists_map_conj_le hG hM (n := n) hacyc hC hH hT₁
      hx (hT₁T'.trans hT'x)).resolve_left hfix
    obtain ⟨h, hh, hhT⟩ := hTm.exists_mem_map_conj_le hG hHc
      (hT₁.map _ (continuous_conj_toMonoidHom g)) hg
    rw [map_conj_map_conj] at hhT
    obtain ⟨N, hNdim⟩ := exists_coveringDim_eq_le hG
    obtain ⟨j, -, hj⟩ := hNdim T₁ hT₁.isClosed
    have h1 : coveringDim T₁ ≤ coveringDim T := by
      rw [← coveringDim_map_conj hG T₁ (h * g)]
      exact coveringDim_le_of_le hG hhT
    rw [hT'dim, hj] at hdim
    rw [hTdim, hj] at h1
    have h1' : j ≤ lieRank H := by exact_mod_cast h1
    have hdim' : lieRank (⊤ : Subgroup G) ≤ j + 1 := by exact_mod_cast hdim
    refine ⟨?_, by omega⟩
    -- `T₁` is conjugate to a subgroup of `T` by an element of `N(T') ⊆ G_x`
    obtain ⟨_, k, _, hL⟩ := id hG
    have : LieGroup (𝓡 k) ∞ G := hL
    obtain ⟨c, hc, hcT⟩ :=
      Lie.IsMaximalTorus.exists_mem_normalizer_forall_conj_eq (𝓡 k) hT' (A := (T₁ : Set G))
        hT₁T' (g := h * g) fun a ha => hTT' (hhT ⟨a, ha, rfl⟩)
    have hT₁H : T₁ ≤ H := fun a ha => by
      have h2 : c * a * c⁻¹ ∈ H := by
        rw [hcT a ha]
        exact hTm.le (hhT ⟨a, ha, rfl⟩)
      have h3 := hconj c⁻¹ (inv_mem (hNT' c hc)) _ h2
      rwa [show c⁻¹ * (c * a * c⁻¹) * c⁻¹⁻¹ = a by group] at h3
    have hcomm := hT'.isTorus.isMulCommutative
    have hsup : IsTorus (T₁ ⊔ T) := isTorus_sup_of_le_centralizer hT₁ hTm.isTorus fun a ha =>
      Subgroup.mem_centralizer_iff.2 fun b hb =>
        congrArg Subtype.val (hcomm.is_comm.comm (⟨b, hTT' hb⟩ : T') ⟨a, hT₁T' ha⟩)
    have hle : T₁ ≤ T := le_sup_left.trans
      (hTm.eq_of_le hsup le_sup_right (sup_le hT₁H hTm.le)).le
    refine eq_of_le_of_coveringDim_eq_of_isTorus hG hT₁ hTm.isTorus hle ?_
    rw [hj, hTdim]
    congr 1
    exact_mod_cast (show j = lieRank H by omega)
  -- a chart at `x` in which `T'` acts orthogonally
  have hT'c := hT'.isTorus.isClosed
  have : CompactSpace T' := isCompact_iff_compactSpace.1 hT'c.isCompact
  have hT'L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T' hT'c
  have : ConnectedSpace T' := isConnected_iff_connectedSpace.1 hT'.isTorus.isConnected
  have hcomm := hT'.isTorus.isMulCommutative
  obtain ⟨U, m, τ, f, hU, hτ, hf, ⟨hxU, hfx⟩, -⟩ :=
    (hM.subgroup hG T' hT'c).exists_fixedPoints_chart (fun t => hT'x t.2)
  have hf0 : (f.symm 0 : M) = x := by rw [← hfx, f.symm_apply_apply]
  have hclaim : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
      (∀ k : T', ∀ w ∈ W, orthogonalOp τ k w ∈ W) → W ≠ ⊥ → ∃ v ∈ W, v ≠ 0 ∧
        (∀ t : T', (t : G) ∈ T → orthogonalOp τ t v = v) ∧
          lieRank (⊤ : Subgroup G) ≤ lieRank H + 1 := by
    intro W hW hW0
    obtain ⟨v, hvW, hv0, S, hS, hSv, hSdim⟩ := exists_mem_forall_orthogonalOp_eq hT'L hτ
      (isTorus_top (G := T')) hW hW0
    have hvS : (f.symm v : M) ∈ fixedPoints (S.map T'.subtype) M := by
      rintro ⟨_, s, hs, rfl⟩
      exact (hf s v).symm.trans (by rw [hSv s hs])
    obtain ⟨h1, h2⟩ := hkey (S.map T'.subtype) (hS.map _ continuous_subtype_val)
      (Subgroup.map_subtype_le S) (by
        rw [coveringDim_map_subtype]
        refine le_trans (le_of_eq ?_) hSdim
        rw [← coveringDim_map_subtype, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
      fun h => hv0 (f.symm.injective (Subtype.ext (Eq.trans (h.subset hvS) hf0.symm)))
    refine ⟨v, hvW, hv0, fun t ht => ?_, h2⟩
    rw [← h1] at ht
    obtain ⟨s, hs, hst⟩ := ht
    rw [← Subtype.ext hst]
    exact hSv s hs
  -- `T` acts trivially on the chart
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    orthogonalFixed (τ.comp (T.subgroupOf T').subtype) with hWdef
  have hWmem : ∀ v, v ∈ W ↔ ∀ t : T', (t : G) ∈ T → orthogonalOp τ t v = v := fun v =>
    mem_orthogonalFixed.trans ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.1 t.2⟩
  have hWinv : ∀ k : T', ∀ w ∈ W, orthogonalOp τ k w ∈ W := fun k w hw => by
    refine (hWmem _).2 fun t ht => ?_
    rw [← orthogonalOp_mul_apply, mul_comm' t k, orthogonalOp_mul_apply, (hWmem w).1 hw t ht]
  have hWperp : Wᗮ = ⊥ := by
    by_contra h
    have hinv : ∀ k : T', ∀ w ∈ Wᗮ, orthogonalOp τ k w ∈ Wᗮ := fun k w hw => by
      refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
      have h1 := inner_orthogonalOp_apply τ k (orthogonalOp τ k⁻¹ u) w
      rw [orthogonalOp_apply_inv_apply] at h1
      rw [h1]
      exact hw _ (hWinv k⁻¹ u hu)
    obtain ⟨v, hv, hv0, hvT, -⟩ := hclaim Wᗮ hinv h
    exact hv0 (inner_self_eq_zero.1 (hv v ((hWmem v).2 hvT)))
  have hWtop : W = ⊤ := Submodule.orthogonal_eq_bot_iff.1 hWperp
  -- hence on `M`, so that `T` is trivial
  have hTall : ∀ z : M, z ∈ fixedPoints T M := by
    have h1 := connectedComponentIn_fixedPoints_subset_of_eventually hG hM (K₁ := T)
      (K₂ := (⊥ : Subgroup G)) (fixedPoints_subgroup_antitone bot_le)
      (mem_fixedPoints_subgroup_iff.2 (hTT'.trans hT'x)) (x := x) (by
        filter_upwards [hU.mem_nhds hxU] with z hz _ t
        have h2 := (hWmem (f ⟨z, hz⟩)).1 (hWtop ▸ Submodule.mem_top) ⟨t, hTT' t.2⟩ t.2
        have h3 := hf ⟨t, hTT' t.2⟩ (f ⟨z, hz⟩)
        rw [h2, f.symm_apply_apply] at h3
        exact h3.symm)
    have h2 : fixedPoints (⊥ : Subgroup G) M = univ := eq_univ_of_forall fun z =>
      mem_fixedPoints_subgroup_iff.2 bot_le
    rw [h2, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h1
    exact fun z => h1 (mem_univ z)
  have hTbot : T = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun t ht =>
    eq_of_smul_eq_smul (α := M) fun z => (hTall z ⟨t, ht⟩).trans (one_smul G z).symm
  have hH0 : lieRank H = 0 := by
    have h1 := coveringDim_le_lieRank hG hTm.isTorus hTbot.le
    rw [hTdim, lieRank_bot hG] at h1
    exact Nat.le_zero.1 (by exact_mod_cast h1)
  refine ⟨hH0, ?_⟩
  -- the chart has positive dimension
  have hm : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) ≠ ⊥ := by
    intro h
    obtain ⟨y, -, hyx⟩ := hne
    have hUx : U = {x} := by
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 hxU)
      have h1 : f ⟨z, hz⟩ = 0 := (Submodule.mem_bot ℝ).1 (h ▸ Submodule.mem_top)
      exact congrArg Subtype.val (f.injective (h1.trans hfx.symm))
    have h2 : ({x} : Set M) = univ := (IsClopen.eq_univ ⟨isClosed_singleton, hUx ▸ hU⟩
      (singleton_nonempty x))
    exact hyx (h2.symm.subset (mem_univ y))
  obtain ⟨-, -, -, -, h⟩ := hclaim ⊤ (fun _ _ _ => Submodule.mem_top) hm
  omega

end Action

end TopComb

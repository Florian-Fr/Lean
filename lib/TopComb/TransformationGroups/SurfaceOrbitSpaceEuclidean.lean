module

public import TopComb.TransformationGroups.CodimensionOneNoncompact
public import TopComb.TransformationGroups.CodimensionTwoCorners
public import TopComb.TransformationGroups.FixedPrincipalOrbits
public import TopComb.TransformationGroups.StrataDimension
public import TopComb.TransformationGroups.SurfaceOrbitSpaceAcyclic
public import TopComb.TransformationGroups.SurfaceOrbitSpaceConical

@[expose] public section

/-!
# Actions on acyclic manifolds with orbits of codimension two

Theorem IV.8.5 (p. 208) of G. E. Bredon, *Introduction to Compact Transformation Groups*: an action
of a compact Lie group on an acyclic `n`-manifold with principal orbits of dimension `n - 2` is
equivalent to an orthogonal action on `ℝⁿ`.

* `TopComb.isPrincipalOrbit_of_fixed_line`: an orthogonal action with orbits of codimension two and
  a fixed line has only principal orbits off this line.
* `TopComb.isSurfaceLabelling_orbitStructure`: the orbit types label `M/G` as in
  `TopComb.IsSurfaceLabelling`.
* `TopComb.eq_top_of_retract_of_isModCohomologyDisk`: `G/K` is not a retract of an acyclic space
  unless `K = G`.
* `TopComb.exists_homeomorph_euclideanSpace_of_isModCohomologyDisk`: Theorem IV.8.5. The orbit space
  has no separation (`TopComb.hasNoSeparation_orbitStructure`), hence is conical
  (`TopComb.HasNoSeparation.exists_isConical`), so that `M ≅ G ×_K ℝᵐ` for the isotropy group `K` of
  an orbit over the vertex, by Corollary II.8.5. Then `G/K` is a retract of `M` and `K = G`.
-/

noncomputable section

open Set Filter Topology MulAction Function Module

namespace TopComb

universe u

/-! ### The orbit types near an orbit -/

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

omit [TopologicalSpace K] [CompactSpace K] in
/-- **Principal orbits of the sphere** of an orthogonal action are principal in `ℝᵐ`. -/
theorem isPrincipalOrbit_of_sphereProj :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 → ∀ _ : Nonempty
      (isLinearIsometricAction_orthogonalMulAction ρ).sphere,
      IsPrincipalOrbit K ((isLinearIsometricAction_orthogonalMulAction ρ).sphereProj v) →
        IsPrincipalOrbit K v := by
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro v hv _ hp
  obtain ⟨-, h2⟩ := isPrincipalIsotropy_iff.1 hp
  rw [h.stabilizer_sphereProj hv] at h2
  refine isPrincipalIsotropy_iff.2 ⟨⟨v, rfl⟩, fun w => ?_⟩
  by_cases hw : w = 0
  · have h3 : stabilizer K w = ⊤ := eq_top_iff.2 fun k _ => by
      rw [hw]
      exact map_zero (orthogonalOp ρ k)
    rw [orbitTypeOf, h3]
    exact orbitType_mk_le_mk_iff.2 ⟨1, fun k _ => by simp⟩
  · have := h2 (h.sphereProj w)
    rwa [orbitTypeOf, h.stabilizer_sphereProj hw] at this

/-- **Points off a fixed line are principal**: an orthogonal action with orbits of codimension two
and a fixed vector `w ≠ 0`, but not trivial, has only principal orbits off the line `ℝw`. -/
theorem isPrincipalOrbit_of_fixed_line (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → (∀ l, orthogonalOp ρ l w = w) →
        (∃ l v, orthogonalOp ρ l v ≠ v) → ∀ u : EuclideanSpace ℝ (Fin m),
          (∀ c : ℝ, u ≠ c • w) → IsPrincipalOrbit K u := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro hD w hw0 hw hnt u hu
  obtain ⟨-, htr⟩ := orthogonal_fixed_line ρ hK hρ hD w hw0 hw hnt
  obtain ⟨H, hH, hHd⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  have hcl : IsClosed (Submodule.span ℝ {w} : Set (EuclideanSpace ℝ (Fin m))) :=
    Submodule.isClosed_of_finiteDimensional _
  obtain ⟨u₀, hu₀, hu₀H⟩ := hHd.inter_open_nonempty _ hcl.isOpen_compl
    ⟨u, fun h => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact hu c hc.symm⟩
  replace hu₀ : ∀ c : ℝ, u₀ ≠ c • w := fun c hc =>
    hu₀ (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩)
  have hww : inner ℝ w w ≠ 0 := inner_self_ne_zero.2 hw0
  let c : EuclideanSpace ℝ (Fin m) → ℝ := fun v => inner ℝ w v / inner ℝ w w
  have hc : ∀ v, inner ℝ w (v - c v • w) = 0 := fun v => by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hww, sub_self]
  set z := u - c u • w
  set z₀ := u₀ - c u₀ • w
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hu _))
  have hz₀ : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hu₀ _))
  set t : ℝ := ‖z₀‖ / ‖z‖
  have ht : t ≠ 0 := div_ne_zero hz₀ hz
  obtain ⟨l, hl⟩ := htr (t • z) z₀ (by rw [inner_smul_right, hc u, mul_zero]) (hc u₀) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz])
  have h1 : l • (c u₀ • w + t • z) = u₀ := by
    change orthogonalOp ρ l _ = _
    rw [map_add, map_smul, hw, hl]
    exact add_sub_cancel _ _
  have h2 := (isPrincipalOrbit_iff_mem_pointsOfType hH).2 hu₀H
  rw [← h1, isPrincipalOrbit_smul_iff] at h2
  have h3 : ∀ (a b : ℝ), b ≠ 0 → stabilizer K (a • w + b • z) = stabilizer K z := fun a b hb => by
    ext k
    change orthogonalOp ρ k (a • w + b • z) = _ ↔ orthogonalOp ρ k z = z
    rw [map_add, map_smul, map_smul, hw, add_right_inj]
    exact (smul_right_injective _ hb).eq_iff
  have h4 : u = c u • w + (1 : ℝ) • z := by rw [one_smul]; exact (add_sub_cancel _ _).symm
  unfold IsPrincipalOrbit at h2 ⊢
  rwa [h4, h3 _ _ one_ne_zero, ← h3 (c u₀) t ht]

end Orthogonal

section Labelling

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [PreconnectedSpace (orbitRel.Quotient G X)]

/-- **The orbit types label the orbit space** in codimension two as in
`TopComb.IsSurfaceLabelling`: the interior nonprincipal points are isolated, and the type of the
points of the boundary is locally constant up to isolated points `q`, near which no other boundary
point has the type of `q`. -/
theorem isSurfaceLabelling_orbitStructure (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 2}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) :
    IsSurfaceLabelling (orbitStructure G : orbitRel.Quotient G X → OrbitType G)
      (OrbitType.mk H) := by
  have hprin : ∀ x : X, IsPrincipalOrbit G x →
      Quotient.mk (orbitRel G X) x ∉ manifoldBoundary (orbitRel.Quotient G X) 1 :=
    fun x hx => mk_notMem_manifoldBoundary_of_isPrincipalOrbit hG hX hD hx
  -- the linear slices
  have key : ∀ x : X, ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
      (F : EuclideanSpace ℝ (Fin m) → X), Continuous ρ ∧
      letI := orthogonalMulAction ρ
      ∃ f : orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m)) →
          orbitRel.Quotient G X, IsOpenEmbedding f ∧
        (∀ v, f (Quotient.mk _ v) = Quotient.mk _ (F v)) ∧ F 0 = x ∧
        (∀ v, IsPrincipalOrbit (stabilizer G x) v ↔ IsPrincipalOrbit G (F v)) ∧
        ∀ v, orbitTypeOf G (F v) = orbitTypeOf G x ↔ ∀ k, orthogonalOp ρ k v = v := fun x => by
    obtain ⟨S, hS⟩ := hX x
    obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
    let _ := orthogonalMulAction ρ
    have := compactSpace_stabilizer (G := G) x
    obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
    refine ⟨m, ρ, fun v => e.symm v, hρ, f, hf, fun v => ?_, ?_,
      isPrincipalOrbit_coe_symm_iff ρ e hG hX hS.1 hρ he, fun v => ?_⟩
    · rw [← hfs, e.apply_symm_apply]
    · change (e.symm 0 : X) = x
      rw [← hx0, e.symm_apply_apply]
    · have h1 := mem_pointsOfType_iff_mem_orthogonalFixed (ρ := ρ) (ψ := e) hS.1 he (e.symm v)
      rw [e.apply_symm_apply, mem_orthogonalFixed] at h1
      exact h1
  refine ⟨fun q hq => ?_, fun q => ?_, fun q hq => ?_⟩
  · induction q using Quotient.inductionOn with | h x => ?_
    exact fun h => hprin x ((isPrincipalOrbit_iff_mem_pointsOfType hH).2 h) hq
  · induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨m, ρ, F, hρ, f, hf, hfF, hF0, hFp, -⟩ := key x
    let _ := orthogonalMulAction ρ
    have := compactSpace_stabilizer (G := G) x
    have hK := isFiniteDimRealLieGroup_stabilizer hG x
    have hA := (orthogonal_codimTwo_boundary ρ hK hρ
      (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf)).1
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [hf.isOpen_range.mem_nhds ⟨Quotient.mk _ 0, by rw [hfF, hF0]⟩]
    rintro _ ⟨q', rfl⟩ hne hnb
    induction q' using Quotient.inductionOn with | h v => ?_
    have hv : v ≠ 0 := by
      rintro rfl
      exact hne (by rw [hfF, hF0]; rfl)
    set h := isLinearIsometricAction_orthogonalMulAction ρ
    have hs : Nonempty h.sphere := ⟨⟨‖v‖⁻¹ • v, h.inv_norm_smul_mem_sphere hv⟩⟩
    have h1 : IsPrincipalOrbit (stabilizer G x) (h.sphereProj v) := by
      by_contra hc
      have h2 := hA _ hc ‖v‖ (norm_pos_iff.2 hv)
      rw [h.norm_smul_sphereProj] at h2
      exact hnb ((mem_manifoldBoundary_iff_of_isOpenEmbedding hf _).2 h2)
    rw [hfF, orbitStructure_mk]
    exact (isPrincipalOrbit_iff_mem_pointsOfType hH).1
      ((hFp v).1 (isPrincipalOrbit_of_sphereProj ρ v hv hs h1))
  · obtain ⟨U, hU, hUC⟩ := exists_mem_nhds_inter_orbitTypeCorners_subset hG hX hD q
    have hcon : ∀ q' ∈ interior U, q' ≠ q → q' ∈ manifoldBoundary (orbitRel.Quotient G X) 1 →
        ∀ᶠ q'' in 𝓝 q', q'' ∈ manifoldBoundary (orbitRel.Quotient G X) 1 →
          orbitStructure G q'' = orbitStructure G q' := fun q' hq' hne hb => by
      by_contra hc
      refine hne (hUC ⟨interior_subset hq', hb, ?_⟩)
      refine (not_eventually.1 hc).mono fun q'' h' => ?_
      exact Classical.not_imp.1 h'
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨m, ρ, F, hρ, f, hf, hfF, hF0, hFp, hFτ⟩ := key x
    let _ := orthogonalMulAction ρ
    have := compactSpace_stabilizer (G := G) x
    have hK := isFiniteDimRealLieGroup_stabilizer hG x
    have hrange : range f ∈ 𝓝 (Quotient.mk (orbitRel G X) x) :=
      hf.isOpen_range.mem_nhds ⟨Quotient.mk _ 0, by rw [hfF, hF0]⟩
    by_cases hv : ∃ v, v ≠ 0 ∧ ∀ k, orthogonalOp ρ k v = v
    · left
      obtain ⟨w, hw0, hw⟩ := hv
      have hnt : ∃ l v, orthogonalOp ρ l v ≠ v := by
        by_contra! hc
        obtain ⟨H', hH', hle⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
        have := continuousSMul_orthogonalMulAction ρ hρ
        obtain ⟨y, hy⟩ := hle.nonempty
        refine hprin x (hF0 ▸ (hFp 0).1 ?_) hq
        have h1 : ∀ v : EuclideanSpace ℝ (Fin m), stabilizer (stabilizer G x) v = ⊤ :=
          fun v => eq_top_iff.2 fun k _ => hc k v
        have h2 := (isPrincipalOrbit_iff_mem_pointsOfType hH').2 hy
        unfold IsPrincipalOrbit at h2 ⊢
        rwa [h1, ← h1 y]
      filter_upwards [hrange]
      rintro _ ⟨q', rfl⟩ hb
      induction q' using Quotient.inductionOn with | h v => ?_
      rw [hfF] at hb ⊢
      rw [orbitStructure_mk, orbitStructure_mk, hFτ]
      by_contra hc
      refine hprin _ ((hFp v).1 (isPrincipalOrbit_of_fixed_line ρ hK hρ
        (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf) w hw0 hw hnt v fun c hcv => ?_)) hb
      exact hc fun k => by rw [hcv, map_smul, hw]
    · right
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hrange, interior_mem_nhds.2 hU] with q' hq' hq'U hne hb
      refine ⟨?_, hcon q' hq'U hne hb⟩
      obtain ⟨q'', rfl⟩ := hq'
      induction q'' using Quotient.inductionOn with | h v => ?_
      rw [hfF, orbitStructure_mk, orbitStructure_mk, Ne, hFτ]
      refine fun hc => hv ⟨v, ?_, hc⟩
      rintro rfl
      exact hne (by rw [hfF, hF0]; rfl)

end Labelling

/-! ### Actions on acyclic manifolds -/

/-- **Top classes of compact manifolds**: a nonempty compact Hausdorff space that is locally
Euclidean of dimension `k` has `Ȟᵏ(X; ℤ₂) ≠ 0`. -/
theorem Cech.IsLocallyEuclidean.nontrivial_cohomology_zmod_two {X : Type u}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X] {k : ℕ}
    (hX : Cech.IsLocallyEuclidean k X) :
    Nontrivial (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) k) := by
  have : SecondCountableTopology X :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      fun x => ⟨k, Cech.isLocallyEuclidean_iff.1 hX x⟩).2
  obtain ⟨V, hV, -⟩ := hX (Classical.arbitrary X)
  have h := Cech.nontrivial_cohomology_zmod_two_of_isProperMap k hX (C := X)
    isProperMap_id hV hV.1.isOpenEmbedding_subtypeVal (by simp)
  exact (Equiv.ofBijective _ (Cech.bijective_cohomologyMap_coe_onePoint
    (X := X) (Smith.fieldCoeff.{0, u} (ZMod 2)) k)).symm.nontrivial

/-- A space that is acyclic mod `p` has `Ȟᵏ(X; ℤ_p) = 0` for `k ≠ 0`. -/
theorem Cech.IsModCohomologyDisk.subsingleton_cohomology {X : Type u}
    [TopologicalSpace X] {p : ℕ} [Fact p.Prime] (hX : Cech.IsModCohomologyDisk p X ∅ 0) {k : ℕ}
    (hk : k ≠ 0) :
    Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) k) := by
  have h := hX k
  rw [ite_eq_right hk, Nat.cast_zero] at h
  exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)

/-- **Homogeneous spaces that are retracts of acyclic spaces.** Let `K` be a closed subgroup of a
compact Lie group `G`. If `G/K` is a retract of a space that is acyclic mod 2, then `K = G`: `G/K`
is a connected closed manifold whose top class mod 2 vanishes, hence a point. -/
theorem eq_top_of_retract_of_isModCohomologyDisk {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {M : Type u} [TopologicalSpace M]
    (hM : Cech.IsModCohomologyDisk 2 M ∅ 0) (i : C(G ⧸ K, M)) (r : C(M, G ⧸ K))
    (hri : ∀ q, r (i q) = q) : K = ⊤ := by
  have := hG.isTopologicalGroup
  have : IsClosed (K : Set G) := hK
  have := hM.connectedSpace
  have : ConnectedSpace (G ⧸ K) :=
    Surjective.connectedSpace (fun q => ⟨i q, hri q⟩) r.continuous
  obtain ⟨k, -, hloc⟩ := exists_coveringDim_quotient_eq hG hK
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : DiscreteTopology (G ⧸ K) :=
      discreteTopology_iff_isOpen_singleton.2 fun q => (hloc q).isOpen_singleton
    have : Subsingleton (G ⧸ K) :=
      ⟨fun a b => isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b)⟩
    refine eq_top_iff.2 fun g _ => ?_
    simpa using QuotientGroup.eq.1 (Subsingleton.elim ((1 : G) : G ⧸ K) (g : G ⧸ K))
  · have hnt := (Cech.isLocallyEuclidean_iff.2 hloc).nontrivial_cohomology_zmod_two
    have := hM.subsingleton_cohomology hk.ne'
    obtain ⟨u, hu⟩ := exists_ne (0 : Cech.cohomology PUnit.{1} (G ⧸ K) ∅
      (Smith.fieldCoeff.{0, u} (ZMod 2)) k)
    refine (hu ?_).elim
    have h1 := Cech.cohomologyMap_apply_comp i.continuous r.continuous continuous_id hri
      (empty_subset (r ⁻¹' ∅)) (empty_subset (i ⁻¹' ∅)) (empty_subset _) u
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_id continuous_id
        (fun _ _ => rfl) (empty_subset _))) u).symm
    · rw [Subsingleton.elim ((Cech.cohomologyMap _ _ _ r.continuous _ _).hom u) 0, map_zero]

/-- **Actions on acyclic manifolds with orbits of codimension two are orthogonal** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem IV.8.5 (p. 208)). Let a compact Lie group
`G` act locally smoothly on an `n`-manifold `M` that is acyclic mod `p` for all prime numbers `p`,
with principal orbits of dimension `n - 2`. Then `M` is homeomorphic to `ℝⁿ`, and the action is
equivalent to an orthogonal action. -/
theorem exists_homeomorph_euclideanSpace_of_isModCohomologyDisk {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
    [ContinuousSMul G M] (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2) :
    ∃ (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (Ψ : M ≃ₜ EuclideanSpace ℝ (Fin n)),
      Continuous ρ ∧ ∀ g x, Ψ (g • x) = orthogonalOp ρ g (Ψ x) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have h2 := hacyc 2 Nat.prime_two
  have := h2.connectedSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hMn : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_iff.2 fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have : NoncompactSpace M := not_compactSpace_iff.1 fun _ => by
    have h3 := hMn.nontrivial_cohomology_zmod_two
    have := h2.subsingleton_cohomology (k := n) (by omega)
    exact not_subsingleton _ this
  -- the orbit space
  have : TopologicalSpace.MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient
  have : ConnectedSpace (orbitRel.Quotient G M) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  have : NoncompactSpace (orbitRel.Quotient G M) := not_compactSpace_iff.1 fun h =>
    not_compactSpace_iff.2 ‹NoncompactSpace M› ((compactSpace_iff_orbitRel_quotient (G := G)).2 h)
  have hD : Dense {q : orbitRel.Quotient G M | IsLocallyEuclideanAt q 2} := by
    have h3 := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn)
      hK hd
    rwa [hn, Nat.add_sub_cancel_left] at h3
  have hX := isManifoldWithBoundaryOfDim_orbitSpace_codimTwo hG hM hD
  have hT : Cech.TrivialDoubleCoversOn (univ : Set (orbitRel.Quotient G M)) :=
    trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk hG hM (n := n) hacyc Nat.prime_two
  have hs := hasNoSeparation_orbitStructure hG hM h2
    (eventually_coveringDim_lt_or_forall_connectedComponent hG hM hacyc hK hd hn)
  have hl := isSurfaceLabelling_orbitStructure hG hM hD hK
  -- a linear slice at the vertex of the cone
  obtain ⟨B, _, tB, x₀, hcone⟩ : ∃ (B : Type) (_ : TopologicalSpace B) (tB : B → OrbitType G)
      (x₀ : M), IsConical (orbitStructure G) tB (Quotient.mk (orbitRel G M) x₀) := by
    rcases hs.exists_isConical hX hT hl with ⟨tB, y₀, h⟩ | ⟨tB, y₀, h⟩ <;>
    · obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y₀
      exact ⟨_, _, tB, x₀, h⟩
  obtain ⟨S, hS⟩ := hM x₀
  obtain ⟨m, ρ, ψ, hρ, hψ, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x₀
  have := continuousSMul_orthogonalMulAction ρ hρ
  set T := subMulActionOfSMulSubset (stabilizer G x₀) S hS.1.2.1.subset
  let ψ' : EuclideanSpace ℝ (Fin m) ≃ₜ T := ψ.symm
  have hψ' : ∀ (h : stabilizer G x₀) w, ψ' (h • w) = h • ψ' w := fun h w => Subtype.ext (hψ h w)
  obtain ⟨Φ⟩ := nonempty_equivariantHomeomorph_twistedProduct_of_isConical hG hcone T hS.1
    (orthogonalContRep ρ) (continuous_orthogonalContRep hρ) ψ'.symm fun h s => by
      rw [ψ'.symm_apply_eq]
      change h • s = ψ' (h • ψ'.symm s)
      rw [hψ', ψ'.apply_symm_apply]
  let Θ : TwistedProduct (stabilizer G x₀) (EuclideanSpace ℝ (Fin m)) ≃ₜ M :=
    (TwistedProduct.mapHomeomorph ψ' hψ').trans Φ.toHomeomorph
  have hΘ : ∀ (g : G) z, Θ (g • z) = g • Θ z := fun g z => by
    induction z using TwistedProduct.ind with | hp g' w =>
    change Φ.toHomeomorph (TwistedProduct.mapHomeomorph ψ' hψ' (g • TwistedProduct.mk g' w)) =
      g • Φ.toHomeomorph (TwistedProduct.mapHomeomorph ψ' hψ' (TwistedProduct.mk g' w))
    rw [TwistedProduct.smul_mk, TwistedProduct.mapHomeomorph_mk, TwistedProduct.mapHomeomorph_mk,
      ← TwistedProduct.smul_mk, Φ.map_smul']
  -- the isotropy group of the vertex is `G`
  have hKcl : IsClosed (stabilizer G x₀ : Set G) := isClosed_stabilizer_of_continuousSMul x₀
  have h0 : ∀ k : stabilizer G x₀, k • (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
    (isLinearIsometricAction_orthogonalMulAction ρ).smul_zero
  let p : TwistedProduct (stabilizer G x₀) (EuclideanSpace ℝ (Fin m)) → G ⧸ stabilizer G x₀ :=
    TwistedProduct.lift (fun g _ => (g : G ⧸ stabilizer G x₀)) fun g h _ =>
      QuotientGroup.mk_mul_of_mem g h.2
  have hp : Continuous p := TwistedProduct.continuous_lift
    (QuotientGroup.continuous_mk.comp continuous_fst)
  let i : G ⧸ stabilizer G x₀ → TwistedProduct (stabilizer G x₀) (EuclideanSpace ℝ (Fin m)) :=
    fun q => Quotient.liftOn' q (fun g => TwistedProduct.mk g 0) fun g g' hgg' => by
      have : g⁻¹ * g' ∈ stabilizer G x₀ := QuotientGroup.leftRel_apply.1 hgg'
      change TwistedProduct.mk g 0 = TwistedProduct.mk g' 0
      rw [show g' = g * ((⟨g⁻¹ * g', this⟩ : stabilizer G x₀) : G) by simp,
        TwistedProduct.mk_mul_smul, h0]
  have hi : Continuous i := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (TwistedProduct.continuous_mk'.comp (continuous_id.prodMk continuous_const))
  have htop : stabilizer G x₀ = ⊤ := eq_top_of_retract_of_isModCohomologyDisk hG hKcl h2
    ⟨Θ ∘ i, Θ.continuous.comp hi⟩ ⟨p ∘ Θ.symm, hp.comp Θ.symm.continuous⟩ fun q => by
      induction q using QuotientGroup.induction_on with | H g =>
      change p (Θ.symm (Θ (TwistedProduct.mk g 0))) = g
      rw [Θ.symm_apply_apply]
      exact TwistedProduct.lift_mk _ _ g 0
  have hK' : ∀ g : G, g ∈ stabilizer G x₀ := fun g => htop ▸ Subgroup.mem_top g
  let Ψ : M ≃ₜ EuclideanSpace ℝ (Fin m) := Θ.symm.trans (twistedProductTopHomeomorph hK')
  obtain rfl : m = n := by
    have h3 := (isLocallyEuclideanAt_euclideanSpace (Ψ x₀)).map Ψ.symm.isOpenEmbedding
    exact h3.eq (Cech.isLocallyEuclidean_iff.1 hMn _)
  refine ⟨ρ.comp ((MonoidHom.id G).codRestrict _ hK'), Ψ, hρ.comp (continuous_id.subtype_mk _),
    fun g x => ?_⟩
  have h3 : Θ.symm (g • x) = g • Θ.symm x := by
    rw [Θ.symm_apply_eq, hΘ, Θ.apply_symm_apply]
  change twistedProductTopHomeomorph hK' (Θ.symm (g • x)) = _
  rw [h3, twistedProductTopHomeomorph_smul]
  rfl

end TopComb

module

public import TopComb.TransformationGroups.SmoothSpecial.OrbitManifold
public import TopComb.TransformationGroups.ComplementaryDimensionLocal

/-!
# Orbit charts from the topology of the orbit space

Let a compact Lie group `G` act smoothly on `M`, and let `φ : M → X` be an orbit map. The local
structure of a special `G`-manifold (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Section VI.6, p. 326) follows from the isotropy groups and the topology of
`X`:

* `TopComb.IsOrbitMap.exists_isOrbitChart_of_forall_stabilizer_eq`: if the isotropy groups near `x`
  are conjugate to `G_x`, and `X` is a manifold of dimension `m + 1` at `φ(x)`, then `X` has an
  orbit chart at `φ(x)`;
* `TopComb.IsOrbitMap.isRegularOrbitPoint_of_forall_stabilizer_eq`: the point `x` is regular if also
  the orbit types near `x` are constant;
* `TopComb.IsOrbitMap.exists_isOrbitChart_of_boundary`: if the points with isotropy group conjugate
  to `G_x` form near `x` the preimage of a submanifold `B` of dimension `m`, and `X` is a manifold
  of dimension `m + 1` at the other points, then `G_x` is transitive on the spheres normal to the
  fixed vectors of the slice, and `X` has an orbit chart at `φ(x)`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [I.Boundaryless] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {X : Type*} [TopologicalSpace X] {φ : M → X}

section Slice

variable {K : Subgroup G} {hK : IsClosed (K : Set G)} {d : ℕ}
  {ρ : K →* Matrix.orthogonalGroup (Fin d) ℝ} {hρ : Continuous ρ}

omit [ContMDiffSMul I IM ∞ G M] in
/-- **The slice and the orbit space.** For a smooth tube `ψ : G ×_K ℝᵈ → M` the orbit space `ℝᵈ/K`
is an open subset of the orbit space `X` of `M`. -/
theorem IsOrbitMap.exists_isOpenEmbedding_slice (hφ : IsOrbitMap G φ) :
    letI := orthogonalDistribMulAction ρ
    ∀ {ψ : TwistedProduct K (EuclideanSpace ℝ (Fin d)) → M},
      IsSmoothTube I IM (isSmoothSubgroupAction_orthogonal I hK ρ hρ) ψ →
        ∃ Φ : orbitRel.Quotient K (EuclideanSpace ℝ (Fin d)) → X, IsOpenEmbedding Φ ∧
          ∀ v, Φ (Quotient.mk _ v) = φ (ψ (TwistedProduct.mk 1 v)) := by
  let _ := orthogonalDistribMulAction ρ
  intro ψ hψ
  have := topologicalGroup_of_lieGroup I (G := G) ∞
  have : ContinuousSMul K (EuclideanSpace ℝ (Fin d)) := continuousSMul_orthogonalMulAction ρ hρ
  let q : EuclideanSpace ℝ (Fin d) → X := fun v ↦ φ (ψ (TwistedProduct.mk 1 v))
  have hq : ∀ (k : K) v, q (k • v) = q v := fun k v ↦ by
    change φ (ψ (TwistedProduct.mk 1 (k • v))) = _
    rw [← mk_mul_smul, one_mul, hψ.apply_mk, hφ.map_smul]
  have hqc : Continuous q := by
    let _ := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hK ρ hρ)
    exact hφ.continuous.comp (hψ.contMDiff.continuous.comp ((contMDiff_mk' I
      (isSmoothSubgroupAction_orthogonal I hK ρ hρ)).continuous.comp
        (continuous_const.prodMk continuous_id)))
  have hqo : IsOpenMap q := by
    intro U hU
    have h1 := hφ.isOpenQuotientMap.isOpenMap _ (hψ.isOpenEmbedding.isOpenMap _
      ((isOpenQuotientMap_mk' (H := K) (A := EuclideanSpace ℝ (Fin d))).isOpenMap _
        ((isOpen_univ (X := G)).prod hU)))
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨_, ⟨(1, v), ⟨mem_univ _, hv⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨⟨g, v⟩, ⟨-, hv⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨v, hv, ?_⟩
      change _ = φ (ψ (TwistedProduct.mk g v))
      rw [hψ.apply_mk, hφ.map_smul]
  have hqi : ∀ v v', q v = q v' → orbitRel K (EuclideanSpace ℝ (Fin d)) v v' := fun v v' h ↦ by
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq h.symm
    obtain ⟨k, -, hk⟩ := hψ.exists_smul_eq hg
    exact (orbitRel _ _).symm ⟨k, hk⟩
  let Φ : orbitRel.Quotient K (EuclideanSpace ℝ (Fin d)) → X :=
    Quotient.lift q (by rintro _ v ⟨k, rfl⟩; exact hq k v)
  refine ⟨Φ, .of_continuous_injective_isOpenMap (hqc.quotient_lift _) ?_ ?_, fun v ↦ rfl⟩
  · rintro ⟨v⟩ ⟨v'⟩ h
    exact Quotient.sound (hqi v v' h)
  · intro U hU
    have h1 := hqo _ (hU.preimage continuous_quotient_mk')
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨⟨v⟩, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Quotient.mk _ v, hv, rfl⟩

omit [ContMDiffSMul I IM ∞ G M] in
/-- **Product slices from a splitting.** Let `ψ : G ×_K ℝᵈ → M` be a smooth tube and let
`T : V × E ≅ ℝᵈ` be a linear isomorphism that is equivariant for an action of `K` on `V` and the
trivial action on `E`. Then `(v, y) ↦ ψ[e, T(v, y)]` is a product slice. -/
theorem isProductSlice_of_continuousLinearEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction K V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (V × E) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hT : ∀ (k : K) v y, T (k • v, y) = orthogonalOp ρ k (T (v, y))) :
    letI := orthogonalDistribMulAction ρ
    ∀ {ψ : TwistedProduct K (EuclideanSpace ℝ (Fin d)) → M},
      IsSmoothTube I IM (isSmoothSubgroupAction_orthogonal I hK ρ hρ) ψ →
        IsProductSlice I IM K fun q ↦ ψ (TwistedProduct.mk 1 (T q)) := by
  let _ := orthogonalDistribMulAction ρ
  intro ψ hψ
  refine ⟨?_, fun k v y ↦ ?_, fun g q q' h ↦ ?_, fun q ↦ ?_⟩
  · let _ := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hK ρ hρ)
    exact hψ.contMDiff.comp ((contMDiff_mk' I (isSmoothSubgroupAction_orthogonal I hK ρ hρ)).comp
      (contMDiff_const.prodMk T.contDiff.contMDiff))
  · rw [hT, ← hψ.apply_mk]
    exact congrArg ψ ((mk_mul_smul 1 k (T (v, y))).symm.trans (by rw [one_mul]))
  · obtain ⟨k, hk, hkq⟩ := hψ.exists_smul_eq h
    refine ⟨k, hk, T.injective ?_⟩
    rw [hT]
    exact hkq
  · obtain ⟨U, hU, s, hs, hsm, hsec⟩ := hψ.exists_section (T q)
    refine ⟨U, hU, fun p ↦ ((s p).1, T.symm (s p).2), ?_, ?_, fun p hp ↦ ?_⟩
    · change ((s _).1, T.symm (s _).2) = _
      rw [hs, T.symm_apply_apply]
    · exact (contMDiff_fst.comp_contMDiffOn hsm).prodMk
        (T.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hsm))
    · change (s p).1 • ψ (TwistedProduct.mk 1 (T (T.symm (s p).2))) = p
      rw [T.apply_symm_apply]
      exact hsec p hp

end Slice

section Points

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] {m : ℕ} {x : M}

/-- **Tubes at regular orbits.** If every isotropy group that lies in `G_x` is `G_x`, and if `X` is
a manifold of dimension `m + 1` near `φ(x)`, then the orbit of `x` has a smooth tube `G ×_K ℝᵐ⁺¹`
with trivial action of `K = G_x` on `ℝᵐ⁺¹`. -/
theorem IsOrbitMap.exists_isSmoothTube_of_forall_stabilizer_eq (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] (hφ : IsOrbitMap G φ)
    (hx : ∀ y : M, stabilizer G y ≤ stabilizer G x → stabilizer G y = stabilizer G x)
    (hX : IsLocallyEuclideanAt (φ x) (m + 1)) :
    ∃ (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (hρ : Continuous ρ),
      (∀ k v, orthogonalOp ρ k v = v) ∧
      letI := orthogonalDistribMulAction ρ
      ∃ ψ : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin (m + 1))) → M,
        IsSmoothTube I IM (isSmoothSubgroupAction_orthogonal I
          (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ) ψ ∧
        ψ (TwistedProduct.mk 1 0) = x := by
  obtain ⟨d, ρ, hρ, ψ, hψ, hψx⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have htriv : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin d)), k • v = v := fun k v ↦ by
    have h1 := hψ.stabilizer_apply_mk_one v
    have h2 := hx _ (h1.trans_le (Subgroup.map_subtype_le _))
    have h3 : (k : G) ∈ (stabilizer (stabilizer G x) v).map (stabilizer G x).subtype := by
      rw [← h1, h2]
      exact k.2
    obtain ⟨k', hk', hkk'⟩ := h3
    rwa [Subtype.ext hkk'] at hk'
  obtain ⟨Φ, hΦ, hΦv⟩ := hφ.exists_isOpenEmbedding_slice (hρ := hρ) hψ
  have hd : d = m + 1 := by
    have h1 := (isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin d))).map
      (hΦ.comp (homeomorphOrbitRelQuotientOfTrivial htriv).symm.isOpenEmbedding)
    refine h1.eq ?_
    have h2 : (Φ ∘ (homeomorphOrbitRelQuotientOfTrivial htriv).symm) 0 = φ x :=
      (hΦv 0).trans (congrArg φ hψx)
    rwa [h2]
  subst hd
  exact ⟨ρ, hρ, htriv, ψ, hψ, hψx⟩

/-- **Orbit charts at regular orbits.** If every isotropy group that lies in `G_x` is `G_x`, and if
`X` is a manifold of dimension `m + 1` near `φ(x)`, then `X` has an orbit chart at `φ(x)`. -/
theorem IsOrbitMap.exists_isOrbitChart_of_forall_stabilizer_eq (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] (hφ : IsOrbitMap G φ)
    (hx : ∀ y : M, stabilizer G y ≤ stabilizer G x → stabilizer G y = stabilizer G x)
    (hX : IsLocallyEuclideanAt (φ x) (m + 1)) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)),
      φ x ∈ e.source ∧ IsOrbitSpaceChart IM (𝓡∂ (m + 1)) φ e := by
  obtain ⟨ρ, hρ, htriv, ψ, hψ, hψx⟩ :=
    hφ.exists_isSmoothTube_of_forall_stabilizer_eq (IM := IM) I hx hX
  let _ := orthogonalDistribMulAction ρ
  let _ := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
  let T : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearEquiv.uniqueProd ℝ _ _
  have hσ := isProductSlice_of_continuousLinearEquiv (hρ := hρ) T (fun k v y ↦ (htriv k y).symm) hψ
  obtain ⟨e, he, -, heφ⟩ := hσ.isOrbitChart_interior hφ
  refine ⟨e, he ▸ ⟨(0, 0), congrArg φ ?_⟩, heφ⟩
  exact (congrArg (fun v ↦ ψ (TwistedProduct.mk 1 v)) (map_zero T)).trans hψx

/-- **Regular orbits.** If every isotropy group that lies in `G_x` is `G_x`, if the orbits near the
orbit of `x` have the same type, and if `X` is a manifold of dimension `m + 1` near `φ(x)`, then `x`
is a regular point. -/
theorem IsOrbitMap.isRegularOrbitPoint_of_forall_stabilizer_eq (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] (hφ : IsOrbitMap G φ)
    (hx : ∀ y : M, stabilizer G y ≤ stabilizer G x → stabilizer G y = stabilizer G x)
    (hX : IsLocallyEuclideanAt (φ x) (m + 1))
    (ht : ∀ᶠ y in 𝓝 x, orbitTypeOf G y = orbitTypeOf G x) : IsRegularOrbitPoint I G EM m x := by
  obtain ⟨ρ, hρ, -, ψ, hψ, -⟩ :=
    hφ.exists_isSmoothTube_of_forall_stabilizer_eq (IM := IM) I hx hX
  let _ := orthogonalDistribMulAction ρ
  have hK := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hK ρ hρ)
  refine ⟨ht, ?_⟩
  have h1 := (hψ.isLocalDiffeomorph (TwistedProduct.mk 1 0)).finrank_eq (by simp)
  have h2 := finrank_smoothModelSpace_add (ES := EuclideanSpace ℝ (Fin (m + 1))) I hK
  have h3 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)
  omega

/-- **The slice at a boundary point of the orbit space.** Let `B ⊆ X` contain the orbits with
isotropy group `G_x` and no orbit whose isotropy group is a proper subgroup of `G_x`. Let `B` be a
manifold of dimension `m` near `φ(x)`, let `X` be a manifold of dimension `m + 1` near the orbits
whose isotropy group is a proper subgroup of `G_x`, and let `φ(x)` be a limit of points of `X - B`.
Then the action has a product slice `V × ℝᵐ` at `x`, where `G_x` is transitive on the unit sphere of
`V ≠ 0`. -/
theorem IsOrbitMap.exists_isProductSlice_of_boundary (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] (hφ : IsOrbitMap G φ) {B : Set X}
    (h₁ : ∀ y : M, stabilizer G y = stabilizer G x → φ y ∈ B)
    (h₂ : ∀ y : M, stabilizer G y < stabilizer G x →
      φ y ∉ B ∧ IsLocallyEuclideanAt (φ y) (m + 1))
    (h₃ : IsLocallyEuclideanAt (⟨φ x, h₁ x rfl⟩ : B) m) (h₄ : φ x ∈ closure Bᶜ) :
    ∃ (c : ℕ) (σ : stabilizer G x →* Matrix.orthogonalGroup (Fin c) ℝ),
      Continuous σ ∧ 0 < c ∧ IsSphereTransitive σ ∧
      letI := orthogonalDistribMulAction σ
      ∃ s : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin m) → M,
        IsProductSlice I IM (stabilizer G x) s ∧ s (0, 0) = x := by
  have := topologicalGroup_of_lieGroup I (G := G) ∞
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hK := isFiniteDimRealLieGroup_subgroup_of_isClosed (isFiniteDimRealLieGroup_of_lieGroup I G)
    (stabilizer G x) hcl
  obtain ⟨d, ρ, hρ, ψ, hψ, hψx⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  obtain ⟨Φ, hΦ, hΦv⟩ := hφ.exists_isOpenEmbedding_slice (hρ := hρ) hψ
  -- The points over `B` are the fixed vectors.
  have hle : ∀ v, stabilizer G (ψ (TwistedProduct.mk 1 v)) ≤ stabilizer G x := fun v ↦
    (hψ.stabilizer_apply_mk_one v).trans_le (Subgroup.map_subtype_le _)
  have hfix : ∀ v, stabilizer G (ψ (TwistedProduct.mk 1 v)) = stabilizer G x ↔
      v ∈ orthogonalFixed ρ := fun v ↦ by
    rw [mem_orthogonalFixed, hψ.stabilizer_apply_mk_one]
    constructor
    · intro h k
      obtain ⟨k', hk', hkk'⟩ : (k : G) ∈
          (stabilizer (stabilizer G x) v).map (stabilizer G x).subtype := by
        rw [h]
        exact k.2
      rwa [Subtype.ext hkk'] at hk'
    · intro h
      exact le_antisymm (Subgroup.map_subtype_le _) fun g hg ↦ ⟨⟨g, hg⟩, h ⟨g, hg⟩, rfl⟩
  have hB : ∀ v, Φ (Quotient.mk _ v) ∈ B ↔ v ∈ orthogonalFixed ρ := fun v ↦ by
    rw [hΦv, ← hfix]
    exact ⟨fun h ↦ by_contra fun h' ↦ (h₂ _ (lt_of_le_of_ne (hle v) h')).1 h, h₁ _⟩
  have hE : ∀ v ∉ orthogonalFixed ρ, IsLocallyEuclideanAt (Φ (Quotient.mk _ v)) (m + 1) :=
    fun v hv ↦ by
      rw [hΦv]
      exact (h₂ _ (lt_of_le_of_ne (hle v) fun h ↦ hv ((hfix v).1 h))).2
  have hx0 : Φ (Quotient.mk _ 0) = φ x := (hΦv 0).trans (congrArg φ hψx)
  -- The fixed vectors have dimension `m`.
  have hdim : finrank ℝ (orthogonalFixed ρ) = m := by
    let j : orthogonalFixed ρ → B := fun v ↦ ⟨Φ (Quotient.mk _ v.1), (hB v).2 v.2⟩
    have hj : Continuous j := (hΦ.continuous.comp
      (continuous_quotient_mk'.comp continuous_subtype_val)).subtype_mk _
    have hji : Injective j := fun v v' h ↦ by
      obtain ⟨k, hk⟩ := Quotient.exact (hΦ.injective (congrArg Subtype.val h))
      exact Subtype.ext (hk.symm.trans (mem_orthogonalFixed.1 v'.2 k))
    have := continuousSMul_orthogonalMulAction ρ hρ
    have hjo : IsOpenMap j := by
      intro U hU
      obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨Φ '' (Quotient.mk _ '' U'),
        hΦ.isOpenMap _ (isOpenMap_quotient_mk'_mul _ hU'), ?_⟩
      ext z
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, hvz⟩
        exact ⟨⟨v, (hB v).1 (hvz ▸ z.2)⟩, hv, Subtype.ext hvz⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h5 := (isLocallyEuclideanAt_finiteDimensional (0 : orthogonalFixed ρ)).map
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hj hji hjo)
    have h6 : j 0 = ⟨φ x, h₁ x rfl⟩ := Subtype.ext hx0
    exact (h6 ▸ h5).eq h₃
  subst hdim
  -- There are vectors that are not fixed.
  obtain ⟨v₀, hv₀⟩ : ∃ v, v ∉ orthogonalFixed ρ := by
    obtain ⟨_, ⟨⟨v⟩, rfl⟩, hv⟩ := mem_closure_iff.1 h₄ _ hΦ.isOpen_range ⟨_, hx0⟩
    exact ⟨v, fun h ↦ hv ((hB v).2 h)⟩
  have hdense : Dense {z : orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin d)) |
      IsLocallyEuclideanAt z (finrank ℝ (orthogonalFixed ρ) + 1)} := by
    have h5 : Dense ((orthogonalFixed ρ : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
      rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
      intro h
      rw [Submodule.eq_top_of_nonempty_interior' _ h] at hv₀
      exact hv₀ Submodule.mem_top
    refine ((Quotient.mk_surjective.denseRange.dense_image continuous_quotient_mk' h5)).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hE v hv).of_map hΦ
  -- The codimension one model applies to the complement `W` of the fixed vectors.
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have hρW := continuous_orthogonalFixedComplRep ρ hρ
  have := continuousSMul_orthogonalMulAction _ hρW
  have hXW := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK
    (orthogonalFixedComplRep ρ) hρW
  obtain ⟨H', hH', -, hH'd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hK hXW
  have hDW := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod hXW
    (hH'd.mono fun s hs => (isPrincipalOrbit_iff_mem_pointsOfType hH').2 hs)
    (A := EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))))
    (j := finrank ℝ (orthogonalFixed ρ)) isLocallyEuclideanAt_euclideanSpace
    ((orthogonalFixedHomeomorph ρ hρ).isOpenEmbedding.comp
      (Homeomorph.prodComm _ _).isOpenEmbedding) hdense
  have hD1 : Dense {q : orbitRel.Quotient (stabilizer G x)
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) | IsLocallyEuclideanAt q 1} :=
    hDW.mono fun q hq => by
      obtain ⟨e', he', h1⟩ := hq
      obtain rfl : e' = 1 := by omega
      exact he'
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), u ≠ 0 := by
    by_contra h
    push Not at h
    refine hv₀ (mem_orthogonalFixed.2 fun k ↦ ?_)
    rw [← (orthogonalFixedSplit ρ).apply_symm_apply v₀, orthogonalOp_orthogonalFixedSplit_eq_iff,
      h ((orthogonalFixedSplit ρ).symm v₀).1, map_zero]
  obtain ⟨g, hg⟩ : ∃ g : stabilizer G x, g • u ≠ u := by
    by_contra h
    push Not at h
    exact hu (eq_zero_of_forall_orthogonalOp_complRep_eq ρ h)
  have hσ := isProductSlice_of_continuousLinearEquiv (hρ := hρ)
    (V := EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) (orthogonalFixedSplit ρ)
    (fun k v y ↦ (orthogonalOp_orthogonalFixedSplit ρ k (v, y)).symm) hψ
  refine ⟨_, orthogonalFixedComplRep ρ, hρW, Nat.pos_of_ne_zero fun h0 ↦ hu ?_,
    (exists_homeomorph_euclideanHalfSpace_orthogonal _ hK hρW hD1 g u hg).1, _, hσ, ?_⟩
  · have : IsEmpty (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) := by rw [h0]; infer_instance
    exact Subsingleton.elim _ _
  · exact (congrArg (fun v ↦ ψ (TwistedProduct.mk 1 v)) (map_zero _)).trans hψx

/-- **Orbit charts at the boundary.** Under the hypotheses of
`TopComb.IsOrbitMap.exists_isProductSlice_of_boundary` the space `X` has an orbit chart at
`φ(x)`. -/
theorem IsOrbitMap.exists_isOrbitChart_of_boundary (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] (hφ : IsOrbitMap G φ) {B : Set X}
    (h₁ : ∀ y : M, stabilizer G y = stabilizer G x → φ y ∈ B)
    (h₂ : ∀ y : M, stabilizer G y < stabilizer G x →
      φ y ∉ B ∧ IsLocallyEuclideanAt (φ y) (m + 1))
    (h₃ : IsLocallyEuclideanAt (⟨φ x, h₁ x rfl⟩ : B) m) (h₄ : φ x ∈ closure Bᶜ) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)),
      φ x ∈ e.source ∧ IsOrbitSpaceChart IM (𝓡∂ (m + 1)) φ e := by
  obtain ⟨c, σ, -, hc, ht, s, hs, hsx⟩ :=
    hφ.exists_isProductSlice_of_boundary (IM := IM) I h₁ h₂ h₃ h₄
  let _ := orthogonalDistribMulAction σ
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨e, he, -, heφ, -⟩ := hs.isOrbitChart_boundary
    (fun l v ↦ norm_orthogonalOp_apply σ l v) (fun v w hvw ↦ ht.exists_eq hvw) hφ
  exact ⟨e, he ▸ ⟨(0, 0), congrArg φ hsx⟩, heφ⟩

end Points

end TopComb

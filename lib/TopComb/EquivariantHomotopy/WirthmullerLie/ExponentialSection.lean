module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitDifferential
public import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres

/-!
# Tubular neighbourhoods of orbits of compact Lie groups

Let `H` be a closed subgroup of a compact Lie group `G` with Lie algebra `𝔥 ⊂ 𝔤`, let `L` be a
representation of `H` with invariant norm and let `ι : L → 𝔤` be an injective linear map which is
equivariant with respect to the adjoint action and whose image is a complement of `𝔥`. Then the
composite `L → 𝔤 → 𝔤/𝔥` is an isomorphism to the tangent representation of `G/H`.

* `TopComb.isOpen_lieExp_image`: the sets `exp(ι(B)) H` are open for small open balls `B` about `0`.
* `TopComb.exists_orbitTube_lieExp`: let `v` be a point with isotropy group `H` of a representation
  `V` of `G`, and let `j : W → V` be the inclusion of an `H`-complement of the tangent space of the
  orbit `G v` at `v`. For each small `r > 0` the map `l ↦ exp(r ι(l))` is a local section of
  `G → G/H`, and the ball of radius `r` in `W` gives a tubular neighbourhood of the orbit
  (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 148).
* `TopComb.exists_normal_representation`: there is such a representation `W` with invariant norm.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Manifold TauCeti TauCeti.Lie

open scoped ContDiff Manifold

universe u

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G]
  {H : Subgroup G} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [DistribMulAction H L] {ι : L →ₗ[ℝ] LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [DistribMulAction H L] in
/-- **The sets `exp(ι(B)) H` are open** for small balls `B` in `L`, if `ι : L → 𝔤` is an injective
linear map whose image is a complement of the Lie algebra of `H`. -/
theorem isOpen_lieExp_image (hH : IsClosed (H : Set G)) (hinj : Injective ι)
    (hcompl : IsCompl (LinearMap.range ι) (lieSubalgebraOfSubgroup (I := I) H).toSubmodule) :
    ∃ r₁ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ r₁ →
      IsOpen {g : G | ∃ (l : L) (h : H), ‖l‖ < r ∧ g = lieExp (I := I) (ι l) * h} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let q := LinearMap.range ι
  let 𝔥 := (lieSubalgebraOfSubgroup (I := I) H).toSubmodule
  let κ : L ≃L[ℝ] q := (LinearEquiv.ofInjective ι hinj).toContinuousLinearEquiv
  have hκ : ∀ l, ((κ l : q) : LeftInvariantDerivation I G) = ι l := fun l ↦ rfl
  have hloc := Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl (I := I) (G := G)
    q 𝔥 hcompl
  let Λ := hloc.localInverse
  have hΛ : ContinuousOn Λ Λ.source := hloc.contMDiffOn_localInverse.continuousOn
  let a : L → q × 𝔥 := fun l ↦ (κ l, 0)
  have ha : Continuous a := κ.continuous.prodMk continuous_const
  have ha₀ : a 0 = 0 := Prod.ext (map_zero κ) rfl
  have hexp : ∀ l, Submodule.lieExpMulLieExp (I := I) (G := G) q 𝔥 (a l) = lieExp (I := I) (ι l) :=
    fun l ↦ by
      rw [Submodule.lieExpMulLieExp_apply]
      change lieExp (I := I) (ι l) * lieExp (I := I) 0 = _
      rw [lieExp_zero, mul_one]
  obtain ⟨r₁, hr₁, hr⟩ := Metric.isOpen_iff.1 (Λ.open_target.preimage ha) 0 (by
    rw [mem_preimage, ha₀]
    exact hloc.localInverse_mem_target)
  refine ⟨r₁, hr₁, fun r _ hrr ↦ isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨l, h, hl, rfl⟩
  have hal : a l ∈ Λ.target := hr (by rw [mem_ball_zero_iff]; exact hl.trans_le hrr)
  let P : Set G := Λ.source ∩ Λ ⁻¹' {p | ‖κ.symm p.1‖ < r}
  have hP : IsOpen P := hΛ.isOpen_inter_preimage Λ.open_source (isOpen_lt
    (f := fun p : q × 𝔥 ↦ ‖κ.symm p.1‖) (by fun_prop) continuous_const)
  have h1 := hloc.localInverse_left_inv hal
  rw [hexp] at h1
  have h2 : lieExp (I := I) (ι l) ∈ Λ.source := by
    have h3 := Λ.toPartialEquiv.map_target hal
    have h4 : Λ.toPartialEquiv.symm (a l) = lieExp (I := I) (ι l) := by
      rw [← hexp]
      have h5 := hloc.localInverse_right_inv h3
      have h6 : Λ (Λ.toPartialEquiv.symm (a l)) = a l := Λ.toPartialEquiv.right_inv hal
      exact h5.symm.trans (congrArg _ h6)
    rwa [h4] at h3
  refine Filter.mem_of_superset (((Homeomorph.mulRight (h : G)).isOpenMap _ hP).mem_nhds
    (x := lieExp (I := I) (ι l) * h) ⟨lieExp (I := I) (ι l), ⟨h2, ?_⟩, rfl⟩) ?_
  · rw [mem_preimage, h1]
    change ‖κ.symm (κ l)‖ < r
    rwa [κ.symm_apply_apply]
  · rintro _ ⟨y, ⟨hy, hyr⟩, rfl⟩
    refine ⟨κ.symm (Λ y).1, ⟨_, lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH (Λ y).2.2⟩ * h,
      hyr, ?_⟩
    have h3 := hloc.localInverse_right_inv hy
    rw [Submodule.lieExpMulLieExp_apply] at h3
    change y * (h : G) = _
    rw [← hκ, κ.apply_symm_apply, Subgroup.coe_mul, ← mul_assoc]
    exact congrArg (· * (h : G)) h3.symm

variable [SMulCommClass H ℝ L] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] {v : V}

omit [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L] in
/-- The differential of the orbit map is injective on a complement of the Lie algebra of the
isotropy group. -/
theorem injective_orbitDifferential_comp (hinj : Injective ι)
    (hcompl : IsCompl (LinearMap.range ι) (lieSubalgebraOfSubgroup (I := I) H).toSubmodule)
    (hv : ∀ g : G, g • v = v ↔ g ∈ H) : Injective (orbitDifferential I v ∘ₗ ι) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro l hl
  have h1 := (orbitDifferential_eq_zero_iff I hv (ι l)).1 hl
  have h2 := Submodule.disjoint_def.1 hcompl.disjoint (ι l) ⟨l, rfl⟩ h1
  exact hinj (h2.trans (map_zero ι).symm)

omit [FiniteDimensional ℝ L] [SMulCommClass H ℝ L] in
theorem orbitDifferential_comp_smul (hι : ∀ (h : H) l, ι (h • l) = Ad (I := I) (h : G) (ι l))
    (hv : ∀ g : G, g • v = v ↔ g ∈ H) (h : H) (l : L) :
    (orbitDifferential I v ∘ₗ ι) (h • l) = (h : G) • (orbitDifferential I v ∘ₗ ι) l := by
  rw [LinearMap.comp_apply, hι, orbitDifferential_Ad I ((hv h).2 h.2)]
  rfl

/-- **Tubular neighbourhoods of orbits of compact Lie groups.** Let `v ∈ V` be a point with isotropy
group `H`, let `ι : L → 𝔤` be an equivariant isomorphism to a complement of the Lie algebra of `H`
and `j : W → V` an equivariant isomorphism to a complement of the tangent space of the orbit of `v`.
For each sufficiently small `r > 0` the map `l ↦ exp(r ι(l))` is a local section of `G → G/H`, and
the vectors `v + r j(w)`, `‖w‖ ≤ 1`, form the fibre at `v` of a tubular neighbourhood of the orbit.
-/
theorem exists_orbitTube_lieExp [CompactSpace G] (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    (hι : ∀ (h : H) l, ι (h • l) = Ad (I := I) (h : G) (ι l)) (hinj : Injective ι)
    (hcompl : IsCompl (LinearMap.range ι) (lieSubalgebraOfSubgroup (I := I) H).toSubmodule)
    (hv : ∀ g : G, g • v = v ↔ g ∈ H) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W]
    (hW : ∀ (h : H) (w : W), ‖h • w‖ = ‖w‖) (j : W →ₗ[ℝ] V) (hj : Injective j)
    (hjH : ∀ (h : H) w, j (h • w) = (h : G) • j w)
    (hjc : IsCompl (LinearMap.range (orbitDifferential I v ∘ₗ ι)) (LinearMap.range j)) :
    ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ s : LocalSection H L,
      (∀ l, s l = lieExp (I := I) (r • ι l)) ∧ ∃ T : OrbitTube s V W, T.point = v ∧
        ∀ l w, T.sum (l, w) = r • (orbitDifferential I v (ι l) + j w) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hH : IsClosed (H : Set G) := by
    have h : (H : Set G) = {g : G | g • v = v} := Set.ext fun g ↦ (hv g).symm
    rw [h]
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  obtain ⟨r₁, hr₁, hopen⟩ := isOpen_lieExp_image hH hinj hcompl
  let D := orbitDifferential I v ∘ₗ ι
  have hDinj : Injective D := injective_orbitDifferential_comp hinj hcompl hv
  let e₀ : L × W →ₗ[ℝ] V := D.coprod j
  have he₀ : Bijective e₀ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨l, w⟩ h
      have h1 : D l + j w = 0 := h
      have h2 : D l = 0 := Submodule.disjoint_def.1 hjc.disjoint _ ⟨l, rfl⟩
        ⟨-w, by rw [map_neg, eq_neg_of_add_eq_zero_left h1]⟩
      rw [h2, zero_add] at h1
      exact Prod.ext (hDinj (h2.trans (map_zero D).symm)) (hj (h1.trans (map_zero j).symm))
    · intro x
      have hx : x ∈ LinearMap.range D ⊔ LinearMap.range j := by
        rw [hjc.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨_, ⟨l, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      exact ⟨(l, w), rfl⟩
  let e : (L × W) ≃L[ℝ] V := (LinearEquiv.ofBijective e₀ he₀).toContinuousLinearEquiv
  have he : ∀ l w, e (l, w) = D l + j w := fun _ _ ↦ rfl
  let ι' : L →L[ℝ] LeftInvariantDerivation I G := LinearMap.toContinuousLinearMap ι
  let A : L → V →L[ℝ] V := fun l ↦ actionHom G V (lieExp (I := I) (ι' l))
  have hA : ContDiff ℝ ∞ A := (contDiff_actionHom_lieExp I (V := V)).comp ι'.contDiff
  have hA₀ : A 0 = 1 := by
    change actionHom G V (lieExp (I := I) (ι' 0)) = 1
    rw [map_zero, lieExp_zero, map_one]
  have hA' : HasStrictFDerivAt A (fderiv ℝ A 0) 0 := hA.contDiffAt.hasStrictFDerivAt
    (hA.differentiable (by simp)).differentiableAt.hasFDerivAt (by simp)
  have hAv : ∀ l, fderiv ℝ A 0 l v = D l := fun l ↦ by
    have h1 : HasFDerivAt A ((fderiv ℝ (fun X : LeftInvariantDerivation I G ↦
        actionHom G V (lieExp (I := I) X)) (ι' 0)).comp ι') 0 :=
      HasFDerivAt.comp (0 : L) ((contDiff_actionHom_lieExp I (V := V)).differentiable
        (by simp)).differentiableAt.hasFDerivAt ι'.hasFDerivAt
    rw [h1.fderiv, map_zero]
    rfl
  let B : L × W → V := fun p ↦ v + e (0, p.2)
  have hB : HasStrictFDerivAt B ((e : L × W →L[ℝ] V).comp
      ((ContinuousLinearMap.inr ℝ L W).comp (ContinuousLinearMap.snd ℝ L W))) 0 :=
    (((e : L × W →L[ℝ] V).comp ((ContinuousLinearMap.inr ℝ L W).comp
      (ContinuousLinearMap.snd ℝ L W))).hasStrictFDerivAt).const_add v
  have hF : HasStrictFDerivAt (fun p : L × W ↦ lieExp (I := I) (ι p.1) • (v + e (0, p.2)) - v)
      (e : L × W →L[ℝ] V) 0 := by
    have h1 : HasStrictFDerivAt (fun p : L × W ↦ A p.1)
        ((fderiv ℝ A 0).comp (ContinuousLinearMap.fst ℝ L W)) 0 :=
      HasStrictFDerivAt.comp (g := A) (0 : L × W) hA' hasStrictFDerivAt_fst
    refine ((h1.clm_apply hB).sub_const v).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    obtain ⟨l, w⟩ := p
    change A 0 (e (0, w)) + fderiv ℝ A 0 l (v + e (0, 0)) = e (l, w)
    rw [hA₀, Prod.mk_zero_zero, map_zero, add_zero, hAv, he, he, map_zero, zero_add, add_comm]
    rfl
  have heH : ∀ (h : H) (p : L × W), e (h • p) = (h : G) • e p := by
    rintro h ⟨l, w⟩
    change D (h • l) + j (h • w) = (h : G) • (D l + j w)
    rw [hjH, smul_add]
    exact congrArg (· + _) (orbitDifferential_comp_smul hι hv h l)
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_of_hasStrictFDerivAt (H := H)
    (σ := fun l ↦ lieExp (I := I) (ι l)) (contMDiff_lieExp.continuous.comp ι'.continuous)
    (by rw [map_zero, lieExp_zero]) (fun h l ↦ by rw [hι, ← conj_lieExp])
    (fun l ↦ by rw [map_neg, lieExp_neg]) hL hW hr₁ hopen hv e heH hF
  refine ⟨r₀, hr₀, fun r h1 h2 ↦ ?_⟩
  obtain ⟨s, hs, T, hT, hTs⟩ := h r h1 h2
  exact ⟨s, fun l ↦ by rw [hs, map_smul], T, hT, fun l w ↦ hTs (l, w)⟩

omit [FiniteDimensional ℝ L] [SMulCommClass H ℝ L] in
/-- **The normal representation of an orbit.** For a point `v` with isotropy group `H` there are a
representation `W` of `H` with invariant norm and an equivariant isomorphism of `W` to a complement
of the tangent space of the orbit of `v`. -/
theorem exists_normal_representation {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
    {v : V} [CompactSpace G]
    (hι : ∀ (h : H) l, ι (h • l) = Ad (I := I) (h : G) (ι l))
    (hv : ∀ g : G, g • v = v ↔ g ∈ H) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (_ : DistribMulAction H W) (_ : SMulCommClass H ℝ W) (_ : ∀ (h : H) (w : W), ‖h • w‖ = ‖w‖)
      (j : W →ₗ[ℝ] V), Injective j ∧ (∀ (h : H) w, j (h • w) = (h : G) • j w) ∧
        IsCompl (LinearMap.range (orbitDifferential I v ∘ₗ ι)) (LinearMap.range j) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hH : IsClosed (H : Set G) := by
    have h : (H : Set G) = {g : G | g • v = v} := Set.ext fun g ↦ (hv g).symm
    rw [h]
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have : SMulCommClass H ℝ V := ⟨fun h c x ↦ smul_comm (h : G) c x⟩
  obtain ⟨Q, hQ, hQH⟩ := exists_isCompl_of_compactSpace (K := H)
    (LinearMap.range (orbitDifferential I v ∘ₗ ι)) (by
      rintro h _ ⟨l, rfl⟩
      exact ⟨h • l, orbitDifferential_comp_smul hι hv h l⟩)
  let _ : DistribMulAction H Q :=
    { smul := fun h x ↦ ⟨h • (x : V), hQH h x x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul H (x : V))
      mul_smul := fun h h' x ↦ Subtype.ext (mul_smul h h' (x : V))
      smul_zero := fun h ↦ Subtype.ext (smul_zero h)
      smul_add := fun h x y ↦ Subtype.ext (smul_add h (x : V) (y : V)) }
  have hsm : ∀ (h : H) (x : Q), ((h • x : Q) : V) = (h : G) • (x : V) := fun _ _ ↦ rfl
  have : SMulCommClass H ℝ Q := ⟨fun h c x ↦ Subtype.ext (smul_comm h c (x : V))⟩
  have : ContinuousSMul H Q := ⟨by
    refine Continuous.subtype_mk (f := fun p : H × Q ↦ p.1 • (p.2 : V)) ?_ _
    fun_prop⟩
  have hb : HasBoundedOrbits H Q := hasBoundedOrbits_of_compactSpace H Q
  let _ : Norm (InvariantlyNormed H Q) := ⟨InvariantlyNormed.supNorm H (A := Q)⟩
  let _ : NormedAddCommGroup (InvariantlyNormed H Q) :=
    NormedAddCommGroup.ofCore (InvariantlyNormed.core hb)
  let _ : NormedSpace ℝ (InvariantlyNormed H Q) := NormedSpace.ofCore (InvariantlyNormed.core hb)
  let j : InvariantlyNormed H Q →ₗ[ℝ] V := Q.subtype
  have hj : LinearMap.range j = Q := Submodule.range_subtype Q
  refine ⟨InvariantlyNormed H Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun h w ↦ InvariantlyNormed.supNorm_smul (A := Q) h w, j,
    Subtype.val_injective, hsm, ?_⟩
  rw [hj]
  exact hQ

end TopComb

module

public import TopComb.TransformationGroups.UnitaryOverDiskBase
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# `U(n)`-spaces over `D³` are determined by their singular bundle

Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (pp. 251–252), first step
of the classification: a `U(n)`-space `W` over `D³` with orbit type `U(n)/U(n - 1)` over `S²` and
`U(n)/U(n - 2)` over the interior is determined up to equivalence by its singular bundle `σ`, the
part of `W` over `S²`.

The proof follows the book. By the First Classification Theorem V.5.1, `W = W(ρ, σ, ψ)` with
`ρ = U(n)/U(n - 2) × D³₁` trivial (`D³₁` is contractible). Two attaching maps `ψ, ψ'` are
equivariantly homotopic over `S²`: they are given by two sections of the bundle
`σ^{U(n - 2)} → S²` with fibre `(U(n)/U(n - 1))^{U(n - 2)} = S³`, on which `SU(2)` acts simply
transitively; the difference of the two sections is a map `S² → SU(2) = S³`, null-homotopic since
`π₂(S³) = 0` (the book's `H²(S²; π₂(S³)) = 0`).

* `TopComb.homotopic_const_sphereThree`: every map `S² → S³` is homotopic to a constant.
* `TopComb.regularModel m`: the product `U(n)/U(n - 2) × D³₁` over `D³₁`.
* `TopComb.attachingOrbitRel_regularModel`: any two attaching maps are related.
* `TopComb.unitaryOverDisk_equivalent_iff`: `W ≈ W'` over `D³` if and only if their singular
  bundles are equivalent over `S²`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology unitInterval

namespace TopComb

/-! ### Maps `S² → S³` -/

theorem finrank_sphereThree : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace]
  norm_num

instance : PathConnectedSpace SphereThree :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_sphereThree]; norm_num) 0 zero_le_one)

instance : CompactSpace SphereThree :=
  isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

/-- Two constant maps into a path-connected space are homotopic. -/
theorem ContinuousMap.homotopic_const_of_pathConnectedSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (y y' : Y) :
    (ContinuousMap.const X y).Homotopic (ContinuousMap.const X y') :=
  let γ := PathConnectedSpace.somePath y y'
  ⟨{ toFun := fun q => γ q.1
     continuous_toFun := γ.continuous.comp continuous_fst
     map_zero_left := fun _ => γ.source
     map_one_left := fun _ => γ.target }⟩

/-- **Every map `S² → S³` is homotopic to a constant map**, since `π₂(S³) = 0` (TauCeti's
`subsingleton_homotopyGroup_sphere_of_lt`). -/
theorem homotopic_const_sphereThree (f : C(SphereTwo, SphereThree)) :
    f.Homotopic (ContinuousMap.const _ SphereThree.north) := by
  let x := f (TauCeti.sphereNorthPole 2)
  have : Subsingleton (HomotopyGroup (Fin 2) SphereThree x) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt finrank_sphereThree (by simp) x
  let p := (GenLoop.sphereEquiv 2 SphereThree x).symm ⟨f, rfl⟩
  have hp : GenLoop.toSphere p = f := by
    rw [← GenLoop.coe_sphereEquiv_apply]
    exact congrArg Subtype.val ((GenLoop.sphereEquiv 2 SphereThree x).apply_symm_apply ⟨f, rfl⟩)
  have h := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).1
    (Subsingleton.elim (α := HomotopyGroup (Fin 2) SphereThree x) _ _)
  rw [hp] at h
  obtain ⟨y, hy⟩ := h
  exact hy.trans (ContinuousMap.homotopic_const_of_pathConnectedSpace y _)

/-! ### The regular part -/

variable {m : ℕ}

instance : IsClosed (unitaryStabTwo m : Set (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)) :=
  isClosed_unitaryStabTwo

variable (m) in
/-- **The regular bundle `ρ = U(n)/U(n - 2) × D³₁`** over `D³₁ = D³ - c(S² × [0, 1))`. -/
def regularModel :
    SpaceOver (fun x : diskThreeCollar.regular => diskOrbitType m x)
      (ProductOver (unitaryStabTwo m) diskThreeCollar.regular) :=
  productSpaceOverOf (diskOrbitType_regular m)

instance : SMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (topPart diskThreeCollar (regularModel m)) :=
  SubMulAction.smul' _

/-- The section `b ↦ (U(n - 2), c(b, 1))` of `E(ρ|B₁) → S²`. -/
def topSectionModel (b : SphereTwo) : topPart diskThreeCollar (regularModel m) :=
  ⟨ProductOver.mk _ (diskThreeCollar.top b) ((1 : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) :
    unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabTwo m), ⟨b, rfl⟩⟩

theorem continuous_topSectionModel : Continuous (topSectionModel (m := m)) :=
  ((ProductOver.continuous_mk _ _).comp
    (diskThreeCollar.top.continuous.prodMk continuous_const)).subtype_mk _

theorem topBase_topSectionModel (b : SphereTwo) :
    topBase diskThreeCollar (regularModel m) (topSectionModel (m := m) b) = b :=
  topBase_eq rfl

theorem stabilizer_topSectionModel (b : SphereTwo) :
    stabilizer _ (topSectionModel (m := m) b) =
      unitaryStabTwo m := by
  rw [SubMulAction.stabilizer_of_subMul, topSectionModel, stabilizer_productOver_mk]

/-- Every point of `E(ρ|B₁)` is `g (U(n - 2), c(b, 1))`. -/
theorem eq_smul_topSectionModel (a : topPart diskThreeCollar (regularModel m))
    {g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ} (hg : (g : _ ⧸ unitaryStabTwo m) =
      Pullback.snd _ (a : ProductOver (unitaryStabTwo m) diskThreeCollar.regular)) :
    a = g • topSectionModel (topBase diskThreeCollar (regularModel m) a) := by
  refine Subtype.ext (Pullback.ext ?_ ?_)
  · refine Subtype.ext ?_
    exact (onI_topBase a).symm
  · change Pullback.snd _ (a : ProductOver (unitaryStabTwo m) diskThreeCollar.regular) =
      g • ((1 : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) : _ ⧸ unitaryStabTwo m)
    rw [← hg, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-! ### Attaching maps are homotopic -/

variable {F : Type*} [TopologicalSpace F] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F] [T2Space F]
  {s₀ : SpaceOver (fun b => diskOrbitType m (diskThreeCollar.onI (b, 0))) F}

/-- **Any two attaching maps are related** (Bredon, *Introduction to Compact Transformation
Groups*, p. 252): for equivariant maps `ψ, ψ' : E(ρ|B₁) → F` over `S²`, `F` a Hausdorff
`U(n)`-space over `S²` with orbit type `U(n)/U(n - 1)`, there is an equivariant homotopy over
`S²` from `ψ'` to `ψ`. -/
theorem attachingOrbitRel_regularModel
    {ψ ψ' : EquivariantMap (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (topPart diskThreeCollar
      (regularModel m)) F}
    (hψ : ∀ a, diskThreeCollar.onI (s₀.proj (ψ a), 1) = (regularModel m).proj a)
    (hψ' : ∀ a, diskThreeCollar.onI (s₀.proj (ψ' a), 1) = (regularModel m).proj a) :
    AttachingOrbitRel diskThreeCollar (regularModel m) s₀ ψ ψ' := by
  let y : SphereTwo → F := fun b => ψ (topSectionModel b)
  let y' : SphereTwo → F := fun b => ψ' (topSectionModel b)
  have hyc : Continuous y :=
    ψ.toContinuousMap.continuous.comp (continuous_topSectionModel (m := m))
  have hyc' : Continuous y' :=
    ψ'.toContinuousMap.continuous.comp (continuous_topSectionModel (m := m))
  have hproj : ∀ b, s₀.proj (y b) = b := fun b =>
    (proj_apply_eq_topBase hψ _).trans (topBase_topSectionModel b)
  have hproj' : ∀ b, s₀.proj (y' b) = b := fun b =>
    (proj_apply_eq_topBase hψ' _).trans (topBase_topSectionModel b)
  have hfix : ∀ b, unitaryStabTwo m ≤ stabilizer _ (y b) := fun b =>
    (stabilizer_topSectionModel b).symm.le.trans (stabilizer_le_stabilizer_apply ψ.map_smul _)
  have hfix' : ∀ b, unitaryStabTwo m ≤ stabilizer _ (y' b) := fun b =>
    (stabilizer_topSectionModel b).symm.le.trans (stabilizer_le_stabilizer_apply ψ'.map_smul _)
  have horb : ∀ b, y' b ∈ orbit (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (y b) := fun b => by
    have h : Quotient.mk (orbitRel (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F) (y' b) =
        Quotient.mk _ (y b) :=
      s₀.homeo.injective ((hproj' b).trans (hproj b).symm)
    exact orbitRel_apply.1 (Quotient.exact h)
  have htype : ∀ b, orbitTypeOf (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (y b) =
      OrbitType.mk (unitaryStabOne m) := fun b => by
    rw [s₀.orbitTypeOf_eq, diskOrbitType_onI_zero]
  have hex : ∀ b, ∃! p : SphereThree, blockU (m := m) p • y b = y' b := fun b =>
    existsUnique_blockU_smul (htype b) (horb b) (hfix b) (hfix' b)
  choose u hu huu using hex
  have hgraph : Function.graph u =
      {q : SphereTwo × SphereThree | blockU (m := m) q.2 • y q.1 = y' q.1} := by
    ext ⟨b, p⟩
    change u b = p ↔ blockU p • y b = y' b
    exact ⟨fun h => h ▸ hu b, fun h => (huu b p h).symm⟩
  have hucont : Continuous u := by
    refine continuous_of_isClosed_graph ?_
    rw [hgraph]
    exact isClosed_eq ((continuous_blockU.comp continuous_snd).smul (hyc.comp continuous_fst))
      (hyc'.comp continuous_fst)
  obtain ⟨V⟩ := homotopic_const_sphereThree ⟨u, hucont⟩
  let z : I × SphereTwo → F := fun q => blockU (m := m) (V q) • y q.2
  have hzc : Continuous z :=
    (continuous_blockU.comp V.continuous).smul (hyc.comp continuous_snd)
  have hzfix : ∀ q, z q ∈ fixedSubMulAction (unitaryStabTwo m) F := fun q h hh => by
    change h • blockU (V q) • y q.2 = blockU (V q) • y q.2
    rw [smul_smul, commute_blockU hh, mul_smul, mem_stabilizer_iff.1 (hfix q.2 hh)]
  let Γf : I × topPart diskThreeCollar (regularModel m) → F := fun q =>
    cosetSMul (Pullback.snd _ (q.2 : ProductOver (unitaryStabTwo m) diskThreeCollar.regular))
      ⟨z (q.1, topBase diskThreeCollar (regularModel m) q.2), hzfix _⟩
  have hΓc : Continuous Γf := continuous_cosetSMul.comp
    (((Pullback.snd _).continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((hzc.comp (continuous_fst.prodMk ((topBase diskThreeCollar (regularModel m)).continuous.comp
        continuous_snd))).subtype_mk _))
  have hΓg : ∀ t (a : topPart diskThreeCollar (regularModel m))
      {g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ},
      (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabTwo m) =
        Pullback.snd _ (a : ProductOver (unitaryStabTwo m) diskThreeCollar.regular) →
      Γf (t, a) = g • z (t, topBase diskThreeCollar (regularModel m) a) := fun t a g hg => by
    simp only [Γf]
    rw [← hg, cosetSMul_mk]
  have hΓs : ∀ t (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) a, Γf (t, g • a) = g • Γf (t, a) :=
      fun t g a => by
    simp only [Γf, topBase_smul]
    exact cosetSMul_smul g _ _
  have hz0 : ∀ b, z (0, b) = y' b := fun b => by
    simp only [z, ContinuousMap.Homotopy.apply_zero, ContinuousMap.coe_mk]
    exact hu b
  have hz1 : ∀ b, z (1, b) = y b := fun b => by
    simp only [z, ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply, blockU_north,
      one_smul]
  have hzp : ∀ q, s₀.proj (z q) = q.2 := fun q => by
    simp only [z]
    rw [s₀.proj_smul, hproj]
  have h0 : ∀ a, Γf (0, a) = ψ' a := fun a => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (Pullback.snd _ (a : ProductOver (unitaryStabTwo m) diskThreeCollar.regular))
    rw [hΓg 0 a hg, hz0]
    conv_rhs => rw [eq_smul_topSectionModel a hg]
    exact (ψ'.map_smul g _).symm
  have h1 : ∀ a, Γf (1, a) = ψ a := fun a => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (Pullback.snd _ (a : ProductOver (unitaryStabTwo m) diskThreeCollar.regular))
    rw [hΓg 1 a hg, hz1]
    conv_rhs => rw [eq_smul_topSectionModel a hg]
    exact (ψ.map_smul g _).symm
  have hover : ∀ t a, diskThreeCollar.onI (s₀.proj (Γf (t, a)), 1) =
      (regularModel m).proj a := fun t a => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (Pullback.snd _ (a : ProductOver (unitaryStabTwo m) diskThreeCollar.regular))
    rw [hΓg t a hg, s₀.proj_smul, hzp, onI_topBase]
  let Γ : EquivariantHomotopy
      (ψ'.comp (topPartMap (EquivariantHomeomorph.refl (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
        (ProductOver (unitaryStabTwo m) diskThreeCollar.regular)).toEquivariantMap
          fun _ => rfl))
      ((EquivariantHomeomorph.refl (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F).toEquivariantMap.comp ψ) :=
    { toFun := Γf
      continuous_toFun := hΓc
      map_zero_left := h0
      map_one_left := h1
      prop' := hΓs }
  exact ⟨EquivariantHomeomorph.refl _ _, fun _ => rfl, EquivariantHomeomorph.refl _ F,
    fun _ => rfl, Γ, hover⟩

/-! ### The classification step -/

variable {W W' : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W] [TopologicalSpace W']
  [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W']
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W'] [T2Space W']

/-- **The regular part of a `U(n)`-space over `D³` is the product `U(n)/U(n - 2) × D³₁`.** -/
theorem restrict_regular_equivalent (s : SpaceOver (diskOrbitType m) W) :
    (s.restrict diskThreeCollar.regular).Equivalent (regularModel m) :=
  SpaceOver.equivalent_productSpaceOver (isFiniteDimRealLieGroup_unitaryGroup _)
    isClosed_unitaryStabTwo hereditarilyParacompact_diskThree_regular _ (diskOrbitType_regular m)

/-- **`U(n)`-spaces over `D³` are determined by their singular bundle** (Bredon, *Introduction to
Compact Transformation Groups*, Example V.5.2 (pp. 251–252)). Two Hausdorff `U(n)`-spaces over
`D³` with orbit type `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior, `n ≥ 2`,
are equivalent over `D³` if and only if their singular bundles, the parts over `S²`, are
equivalent over `S²`. -/
theorem unitaryOverDisk_equivalent_iff (s : SpaceOver (diskOrbitType m) W)
    (s' : SpaceOver (diskOrbitType m) W') :
    s.Equivalent s' ↔
      (s.singularPart diskThreeCollar).Equivalent (s'.singularPart diskThreeCollar) := by
  refine ⟨fun h => h.restrictAlong diskThreeCollar.isClosedEmbedding_bottom.isEmbedding,
    fun h => ?_⟩
  have hG := isFiniteDimRealLieGroup_unitaryGroup (Fin 2 ⊕ Fin m)
  have hH : ∀ x ∉ range diskThreeCollar.bottom,
      diskOrbitType m x = OrbitType.mk (unitaryStabTwo m) := fun x hx =>
    diskOrbitType_of_notMem m hx
  obtain ⟨ψ, hψ, e⟩ := exists_glueSpaceOver_equivalent hG hereditarilyParacompact_diskThree
    (diskOrbitType_bottom m) hH (restrict_regular_equivalent s)
    (⟨EquivariantHomeomorph.refl _ _, fun _ => rfl⟩ :
      (s.singularPart diskThreeCollar).Equivalent (s.singularPart diskThreeCollar))
  obtain ⟨ψ', hψ', e'⟩ := exists_glueSpaceOver_equivalent hG hereditarilyParacompact_diskThree
    (diskOrbitType_bottom m) hH (restrict_regular_equivalent s') h.symm
  have hψψ' := equivalent_of_attachingOrbitRel hψ hψ'
    (BoundaryCollar.orbitStructure_collar_eq hH) hG hereditarilyParacompact_diskThree
    (attachingOrbitRel_regularModel hψ hψ')
  exact e.symm.trans (hψψ'.trans e')

end TopComb

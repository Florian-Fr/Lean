module

public import TopComb.EulerCharacteristicBundles.OrbitFactor
public import TopComb.EulerCharacteristic.OrbitTypeSum

@[expose] public section

/-!
# The contribution of one orbit type to the Euler characteristics of a product

Let `G` be a compact Lie group, `X` and `Y` compact `G`-ENRs, and `B ⊆ Y` a closed `G`-subspace that
is a `G`-ENR and contains all points of `Y` that are not of orbit type `(H)`. For a closed subgroup
`K` of `G`,

`χ((X × Y)^K/NK, (X × B)^K/NK) = χ((X × G/H)^K/NK) χ(Y/G, B/G)`
(`eulerChar_fixedOrbitSpace_prod_pair`).

With `W = NH/H`, `V = Y^H` and `F = (X × G/H)^K/NK` the map `(v, [x, gH]) ↦ [x, gv]` induces a map
`(V × F)/W → (X × Y)^K/NK` which is a relative homeomorphism modulo the parts over `B`, and `W` acts
freely on `V ∖ B^H`; so the formula is the product formula for bundles with compact structure group
`W` (`eulerChar_orbit_prod`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G]

/-- The part `X × B` of the product `X × Y`, for an invariant subspace `B` of `Y`. -/
def prodRightSubMulAction (X : Type u) [MulAction G X] {Y : Type u} [MulAction G Y]
    (B : SubMulAction G Y) : SubMulAction G (X × Y) where
  carrier := Prod.snd ⁻¹' (B : Set Y)
  smul_mem' g _ hx := B.smul_mem g hx

/-- The space `X × B` as a subspace of `X × Y`. -/
def prodRightHomeomorph (X : Type u) [MulAction G X] [TopologicalSpace X] {Y : Type u}
    [MulAction G Y] [TopologicalSpace Y] (B : SubMulAction G Y) :
    X × B ≃ₜ prodRightSubMulAction X B where
  toFun x := ⟨(x.1, x.2), x.2.2⟩
  invFun x := (x.1.1, ⟨x.1.2, x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- The points of `Y^H` in a `G`-subspace `B`, as a subspace of `Y^H` with the action of `NH/H`. -/
def fixedPointsInQuotient (H : Subgroup G) {Y : Type u} [MulAction G Y] (B : SubMulAction G Y) :
    SubMulAction (NormalizerQuotient H) (fixedSubMulAction H Y) where
  carrier := {y | (y : Y) ∈ B}
  smul_mem' w y hy := by
    induction w using QuotientGroup.induction_on with | H n => ?_
    exact B.smul_mem (n : G) hy

variable [TopologicalSpace G]

/-- `B^H` is an `NH/H`-ENR for a `G`-ENR `B`. -/
theorem IsGENR.isGENR_fixedPointsInQuotient {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {B : SubMulAction G Y} (hB : IsGENR G B) (H : Subgroup G) :
    IsGENR (NormalizerQuotient H) (fixedPointsInQuotient H B) := by
  refine (hB.fixedPoints_normalizerQuotient H).of_homeomorph (fixedPointsInHomeomorph H B)
    fun w y => ?_
  induction w using QuotientGroup.induction_on with | H n => rfl

section Map

variable [IsTopologicalGroup G] {H K : Subgroup G} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- The map `Y^H × (X × G/H)^K/NK → (X × Y)^K/NK` with `(y, [x, gH]) ↦ [x, gy]`. -/
def cosetFixedOrbitProdMap (H K : Subgroup G) (X Y : Type u) [MulAction G X] [MulAction G Y] :
    fixedSubMulAction H Y × FixedOrbitSpace K (X × G ⧸ H) → FixedOrbitSpace K (X × Y) := fun x =>
  Quotient.liftOn x.2 (fun z => Quotient.mk _ (⟨((z : X × G ⧸ H).1,
    cosetSMul (z : X × G ⧸ H).2 x.1), fun k hk =>
      Prod.ext (congrArg Prod.fst (z.2 k hk) : k • (z : X × G ⧸ H).1 = (z : X × G ⧸ H).1) (by
        change k • cosetSMul (z : X × G ⧸ H).2 x.1 = _
        rw [← cosetSMul_smul, show k • (z : X × G ⧸ H).2 = _ from congrArg Prod.snd (z.2 k hk)])⟩ :
        fixedSubMulAction K (X × Y))) (by
      rintro _ z ⟨m, rfl⟩
      exact Quotient.sound ⟨m, Subtype.ext (Prod.ext rfl
        (cosetSMul_smul (m : G) (z : X × G ⧸ H).2 x.1).symm)⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace Y] in
/-- The map `(y, [x, gH]) ↦ [x, gy]` is constant on the orbits of `NH/H`. -/
theorem cosetFixedOrbitProdMap_smul (w : NormalizerQuotient H)
    (x : fixedSubMulAction H Y × FixedOrbitSpace K (X × G ⧸ H)) :
    letI := orbitFactorAction H K X
    cosetFixedOrbitProdMap H K X Y (w • x) = cosetFixedOrbitProdMap H K X Y x := by
  obtain ⟨y, e⟩ := x
  induction e using Quotient.inductionOn with | h z => ?_
  exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl
    (cosetSMul_smul_smul w (z : X × G ⧸ H).2 y)))

/-- The map `(y, [x, gH]) ↦ [x, gy]` is continuous. -/
theorem continuous_cosetFixedOrbitProdMap [ContinuousSMul G X] [ContinuousSMul G Y] :
    Continuous (cosetFixedOrbitProdMap H K X Y) := by
  have hq : IsOpenQuotientMap (Prod.map (id : fixedSubMulAction H Y → fixedSubMulAction H Y)
      (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
        (fixedSubMulAction K (X × G ⧸ H))))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_quotientMk
  refine hq.isQuotientMap.continuous_iff.2 (continuous_quotient_mk'.comp
    (Continuous.subtype_mk ?_ _))
  have h : Continuous fun p : fixedSubMulAction H Y × fixedSubMulAction K (X × G ⧸ H) =>
      (p.2 : X × G ⧸ H) := continuous_subtype_val.comp continuous_snd
  exact (continuous_fst.comp h).prodMk (continuous_cosetSMul.comp
    ((continuous_snd.comp h).prodMk continuous_fst))

end Map

variable [CompactSpace G] {H K : Subgroup G} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [CompactSpace X] [CompactSpace Y]

/-- **The contribution of one orbit type to a product**: let `X` and `Y` be compact `G`-ENRs for a
compact Lie group `G` and `B ⊆ Y` a closed `G`-subspace which is a `G`-ENR, such that all points
outside `B` have orbit type `(H)`. For every closed subgroup `K` of `G`,
`χ((X × Y)^K/NK, (X × B)^K/NK) = χ((X × G/H)^K/NK) χ(Y/G, B/G)`. -/
theorem eulerChar_fixedOrbitSpace_prod_pair (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (h : IsGENR G Y) (B : SubMulAction G Y) (hBc : IsClosed (B : Set Y))
    (hB : IsGENR G B) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk H) :
    Cech.eulerChar (FixedOrbitSpace K (X × Y))
        (Quotient.mk _ '' (fixedPointsIn K (prodRightSubMulAction X B) : Set _)) =
      fixedOrbitEulerChar K (X × G ⧸ H) *
        Cech.eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' (B : Set Y)) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  have : IsClosed (H : Set G) := hH
  -- the points outside `B`
  let S : SubMulAction G Y :=
    { carrier := {y | y ∉ B}
      smul_mem' := fun g y hy hgy => hy (by simpa using B.smul_mem g⁻¹ hgy) }
  have hS : ∀ x : S, IsOrbitOfType (orbit G x) H := fun x => by
    rw [← orbitTypeOf_eq_mk_iff_isOrbitOfType]
    exact (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x)).trans (htype x x.2)
  have hstab : ∀ y ∉ B, y ∈ fixedSubMulAction H Y → stabilizer G y = H := fun y hy hyH => by
    rw [← stabilizer_eq_of_mem_fixedSubMulAction hS (x := ⟨y, hy⟩) fun k hk =>
      Subtype.ext (hyH k hk), SubMulAction.stabilizer_of_subMul]
  have hnorm : ∀ (g : G), ∀ y ∉ B, y ∈ fixedSubMulAction H Y → g • y ∈ fixedSubMulAction H Y →
      g ∈ Subgroup.normalizer (H : Set G) := fun g y hy hyH hgy =>
    mem_normalizer_of_smul_mem hS (x := ⟨y, hy⟩) (fun k hk => Subtype.ext (hyH k hk))
      fun k hk => Subtype.ext (hgy k hk)
  have hmove : ∀ y ∉ B, ∃ g : G, g • y ∈ fixedSubMulAction H Y := fun y hy => by
    obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hS ⟨y, hy⟩
    exact ⟨g, fun k hk => congrArg Subtype.val (hg k hk)⟩
  -- the groups
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have hML := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  have hWc : IsClosed ((H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Subgroup (Subgroup.normalizer (H : Set G))) : Set (Subgroup.normalizer (H : Set G))) :=
    hH.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hWc
  have : CompactSpace (fixedSubMulAction H Y) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := Y)).isCompact
  have : CompactSpace (fixedSubMulAction K (X × Y)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K) (X := X × Y)).isCompact
  -- the bundle
  let _ := orbitFactorAction H K X
  have : ContinuousSMul (NormalizerQuotient H) (FixedOrbitSpace K (X × G ⧸ H)) :=
    continuousSMul_orbitFactorAction
  have hXH : IsGENR G (X × G ⧸ H) := hX.prod hG (isGENR_of_isPretransitive hG)
  obtain ⟨hFE, hFc⟩ := hXH.isENR_fixedOrbitSpace hG hK
  have := hFE.metrizableSpace
  have hV := h.fixedPoints_normalizerQuotient H
  let V₀ := fixedPointsInQuotient H B
  have hV₀ : IsClosed (V₀ : Set (fixedSubMulAction H Y)) := hBc.preimage continuous_subtype_val
  have hV₀E : IsGENR (NormalizerQuotient H) V₀ := hB.isGENR_fixedPointsInQuotient H
  have hVi : ∀ w : NormalizerQuotient H, w • (V₀ : Set (fixedSubMulAction H Y)) ⊆ V₀ := by
    rintro w _ ⟨v, hv, rfl⟩
    exact V₀.smul_mem w hv
  have hfree : ∀ v ∉ (V₀ : Set (fixedSubMulAction H Y)), ∀ w : NormalizerQuotient H,
      w • v = v → w = 1 := by
    intro v hv w hw
    induction w using QuotientGroup.induction_on with | H n => ?_
    refine (QuotientGroup.eq_one_iff n).2 ?_
    exact (hstab v hv v.2).le (mem_stabilizer_iff.2 (congrArg Subtype.val hw))
  have hFG := fun (L : Subgroup (NormalizerQuotient H))
      (hL : IsClosed (L : Set (NormalizerQuotient H))) =>
    hX.cohomologyFG_orbitFactor hG hH hK hV V₀ hV₀ hV₀E hL
  have key := eulerChar_orbit_prod hW hV₀ hVi hfree hFE
    (fun L hL => hV.isENR_orbitSpace_subgroup hW V₀ hV₀E hL)
    (hV.cohomologyFG_orbit_pair hW V₀ hV₀ hV₀E) hFG
    (cohomologyFG_orbit_of_forall_isClosed hFG)
    fun L hL hc => ⟨hV.finite_range_stabilizer hW hL hc,
      hX.finite_range_stabilizer_orbitFactor hG hH hK hL hc⟩
  -- the relative homeomorphism `V/W → Y/G`
  have hYG := (h.isENR_orbitSpace hG).metrizableSpace
  have hVW := (hV.isENR_orbitSpace hW).metrizableSpace
  have hBi : ∀ g : G, g • (B : Set Y) ⊆ B := by
    rintro n _ ⟨v, hv, rfl⟩
    exact B.smul_mem n hv
  have hψ : Cech.eulerChar (orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H Y))
      (Quotient.mk _ '' (V₀ : Set _)) =
      Cech.eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' (B : Set Y)) := by
    let ψ : orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H Y) →
        orbitRel.Quotient G Y := Quotient.lift (fun v => Quotient.mk _ (v : Y)) (by
      rintro _ v ⟨w, rfl⟩
      induction w using QuotientGroup.induction_on with | H n => ?_
      exact Quotient.sound ⟨(n : G), rfl⟩)
    have hψc : Continuous ψ :=
      (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
    have hpre : ψ ⁻¹' (Quotient.mk (orbitRel G Y) '' (B : Set Y)) =
        Quotient.mk _ '' (V₀ : Set _) := by
      ext q
      induction q using Quotient.inductionOn with | h v => ?_
      exact (mk_mem_image_mk_iff hBi).trans (mk_mem_image_mk_iff hVi).symm
    rw [← hpre]
    refine eulerChar_eq_of_relHomeomorph hψc (isClosed_image_mk hBc hBi)
      (eq_univ_of_forall fun q => ?_) fun a ha b hb hab => ?_
    · induction q using Quotient.inductionOn with | h y => ?_
      by_cases hy : y ∈ B
      · exact Or.inr ⟨y, hy, rfl⟩
      · obtain ⟨g, hg⟩ := hmove y hy
        exact Or.inl ⟨Quotient.mk _ ⟨g • y, hg⟩, Quotient.sound ⟨g, rfl⟩⟩
    · induction a using Quotient.inductionOn with | h v => ?_
      induction b using Quotient.inductionOn with | h w => ?_
      have hw : (w : Y) ∉ B := fun hw => hb ⟨w, hw, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (w : Y) = v := Quotient.exact hab
      exact Quotient.sound ⟨((⟨g, hnorm g w hw w.2 (hg ▸ v.2)⟩ :
        Subgroup.normalizer (H : Set G)) : NormalizerQuotient H), Subtype.ext hg⟩
  -- the relative homeomorphism `(V × F)/W → (X × Y)^K/NK`
  let P : SubMulAction (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K (X × Y)) :=
    fixedPointsIn K (prodRightSubMulAction X B)
  have hKi : ∀ n : Subgroup.normalizer (K : Set G),
      n • (P : Set (fixedSubMulAction K (X × Y))) ⊆ P := by
    rintro n _ ⟨v, hv, rfl⟩
    exact P.smul_mem n hv
  have hXY : IsGENR G (X × Y) := hX.prod hG h
  have hTm := ((hXY.fixedPoints K).isENR_orbitSpace hML).metrizableSpace
  let φ : orbitRel.Quotient (NormalizerQuotient H)
      (fixedSubMulAction H Y × FixedOrbitSpace K (X × G ⧸ H)) → FixedOrbitSpace K (X × Y) :=
    Quotient.lift (cosetFixedOrbitProdMap H K X Y) (by
      rintro _ x ⟨w, rfl⟩
      exact cosetFixedOrbitProdMap_smul w x)
  have hφc : Continuous φ := continuous_cosetFixedOrbitProdMap.quotient_lift _
  have hVEi : ∀ w : NormalizerQuotient H, w • (Prod.fst ⁻¹' (V₀ : Set _) :
      Set (fixedSubMulAction H Y × FixedOrbitSpace K (X × G ⧸ H))) ⊆
        Prod.fst ⁻¹' (V₀ : Set _) := by
    rintro w _ ⟨x, hx, rfl⟩
    exact V₀.smul_mem w hx
  have hcos : ∀ (q : G ⧸ H) (v : fixedSubMulAction H Y), cosetSMul q v ∈ B ↔ (v : Y) ∈ B := by
    intro q v
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact ⟨fun hv => by simpa using B.smul_mem g⁻¹ hv, fun hv => B.smul_mem g hv⟩
  have hpre : φ ⁻¹' (Quotient.mk _ '' (P : Set _)) =
      Quotient.mk _ '' (Prod.fst ⁻¹' (V₀ : Set _)) := by
    ext q
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨v, e⟩ := x
    induction e using Quotient.inductionOn with | h z => ?_
    refine (mk_mem_image_mk_iff hKi).trans (Iff.trans ?_ (mk_mem_image_mk_iff hVEi).symm)
    exact hcos _ v
  have hTc : IsClosed (Quotient.mk _ '' (P : Set _) : Set (FixedOrbitSpace K (X × Y))) :=
    isClosed_image_mk ((hBc.preimage continuous_snd).preimage continuous_subtype_val) hKi
  have : T2Space (orbitRel.Quotient (NormalizerQuotient H)
      (fixedSubMulAction H Y × FixedOrbitSpace K (X × G ⧸ H))) := t2Space_orbitRel_quotient
  have hφcov : range φ ∪ Quotient.mk _ '' (P : Set _) = univ := by
    refine eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with | h z => ?_
    obtain ⟨⟨x, y⟩, hz⟩ := z
    by_cases hy : y ∈ B
    · exact Or.inr ⟨⟨(x, y), hz⟩, hy, rfl⟩
    obtain ⟨g, hg⟩ := hmove y hy
    have hgB : g • y ∉ B := fun hgy => hy (by simpa using B.smul_mem g⁻¹ hgy)
    refine Or.inl ⟨Quotient.mk _ (⟨g • y, hg⟩, Quotient.mk _ ⟨(x, ((g⁻¹ : G) : G ⧸ H)), ?_⟩), ?_⟩
    · intro k hk
      refine Prod.ext (congrArg Prod.fst (hz k hk) : k • x = x) ?_
      change ((k * g⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H)
      refine (QuotientGroup.eq.2 ?_).symm
      rw [← hstab _ hgB hg, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, inv_smul_smul,
        show k • y = y from congrArg Prod.snd (hz k hk)]
    · exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (inv_smul_smul g y)))
  have hφinj : InjOn φ (φ ⁻¹' (Quotient.mk _ '' (P : Set _)))ᶜ := by
    rw [hpre]
    intro a ha b hb hab
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h x' => ?_
    obtain ⟨v, e⟩ := x
    obtain ⟨v', e'⟩ := x'
    have hv' : (v' : Y) ∉ B := fun hw => hb ⟨(v', e'), hw, rfl⟩
    induction e using Quotient.inductionOn with | h q => ?_
    induction e' using Quotient.inductionOn with | h q' => ?_
    obtain ⟨⟨x, q⟩, hq⟩ := q
    obtain ⟨⟨x', q'⟩, hq'⟩ := q'
    induction q using QuotientGroup.induction_on with | H g => ?_
    induction q' using QuotientGroup.induction_on with | H g' => ?_
    obtain ⟨m, hm⟩ := Quotient.exact hab
    have hm₁ : (m : G) • x' = x := congrArg (fun z : fixedSubMulAction K (X × Y) => z.1.1) hm
    have hm₂ : (m : G) • g' • (v' : Y) = g • (v : Y) :=
      congrArg (fun z : fixedSubMulAction K (X × Y) => z.1.2) hm
    have hgv : (g⁻¹ * m * g') • (v' : Y) = v := by
      rw [mul_smul, mul_smul, hm₂, inv_smul_smul]
    refine Quotient.sound ⟨((⟨g⁻¹ * m * g', hnorm _ v' hv' v'.2 (hgv ▸ v.2)⟩ :
      Subgroup.normalizer (H : Set G)) : NormalizerQuotient H),
      Prod.ext (Subtype.ext hgv) (Quotient.sound ⟨m⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩)⟩
    · change (((m⁻¹ : Subgroup.normalizer (K : Set G)) : G)) • x = x'
      rw [Subgroup.coe_inv, inv_smul_eq_iff, hm₁]
    · change (((m⁻¹ : Subgroup.normalizer (K : Set G)) : G) * g : G) =
        (((g' * (g⁻¹ * m * g')⁻¹ : G)) : G ⧸ H)
      congr 1
      rw [Subgroup.coe_inv]
      group
  have hφ := eulerChar_eq_of_relHomeomorph hφc hTc hφcov hφinj
  rw [hpre] at hφ
  exact hφ.symm.trans (key.trans ((congrArg (· * _) hψ).trans (mul_comm _ _)))

end TopComb

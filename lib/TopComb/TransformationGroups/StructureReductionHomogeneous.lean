module

public import TopComb.TransformationGroups.StructureReduction

/-!
# Reductions to subgroups of `N(H)/H` and maps of `G/H`-bundles

Theorem V.3.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): for a compact group `G`, a closed subgroup `H`, `T = N(H)/H` (`TopComb.NormalizerQuotient H`,
acting on `G/H` by right translation, read as a left action through inverses) and a closed subgroup
`S ⊆ T`, the `S`-reductions `f : X → Y` of a principal `T`-bundle `Y → B` to a principal
`S`-bundle `X → B` correspond to the `G`-equivariant maps `(G/H) ×_S X → (G/H) ×_T Y` over `B`,
by `f'[gH, x] = [gH, f(x)]`.

* `TopComb.reductionExtension`: the map `f'`.
* `TopComb.reductionOfExtensionFun`: the inverse, by restriction to the fixed points of `H`:
  `[eH, f(x)] = F[eH, x]`.
* `TopComb.bijective_reductionExtension`: Theorem V.3.2.

The book's proof restricts `F` to the fixed sets of `H`, which are `T ×_S X` and `T ×_T Y ≈ Y`;
here the fixed point `F[eH, x]` is written `[eH, y]` with `TopComb.exists_associatedFixedMap_eq`,
and the continuity of `x ↦ y` is checked in the charts of `Y` through the closed embedding
`N(H)/H → G/H`, which takes the place of the compactness of the total space in
`TopComb.associatedFixedHomeomorph`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {S : Subgroup (NormalizerQuotient H)}
  {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [MulAction S X] [MulAction (NormalizerQuotient H) Y] {pX : X → B} {pY : Y → B}

attribute [local instance] balancedProductSMulLeft

/-- The map `f' : (G/H) ×_S X → (G/H) ×_T Y`, `[gH, x] ↦ [gH, f(x)]`, of an `S`-equivariant map
`f : X → Y` (`T = N(H)/H`). -/
def reductionExtension (f : C(X, Y))
    (hf : ∀ (s : S) x, f (s • x) = (s : NormalizerQuotient H) • f x) :
    C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y) where
  toFun := Quotient.lift (fun z : (G ⧸ H) × X => BalancedProduct.mk _ z.1 (f z.2)) fun a b h => by
    obtain ⟨s, rfl⟩ := h
    show BalancedProduct.mk _ ((s : NormalizerQuotient H) • b.1) (f (s • b.2)) = _
    rw [hf, BalancedProduct.mk_smul_left, inv_smul_smul]
  continuous_toFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))

omit [IsTopologicalGroup G] in
theorem reductionExtension_mk (f : C(X, Y))
    (hf : ∀ (s : S) x, f (s • x) = (s : NormalizerQuotient H) • f x) (q : G ⧸ H) (x : X) :
    reductionExtension f hf (BalancedProduct.mk S q x) = BalancedProduct.mk _ q (f x) :=
  rfl

omit [IsTopologicalGroup G] in
/-- The map `f'` is `G`-equivariant. -/
theorem reductionExtension_smul (f : C(X, Y))
    (hf : ∀ (s : S) x, f (s • x) = (s : NormalizerQuotient H) • f x) (g : G)
    (z : BalancedProduct S (G ⧸ H) X) :
    reductionExtension f hf (g • z) = g • reductionExtension f hf z := by
  obtain ⟨⟨q, x⟩, rfl⟩ := Quotient.exists_rep z
  rfl

omit [IsTopologicalGroup G] in
/-- The map `f'` covers the identity of `B` when `f` does. -/
theorem balancedProj_reductionExtension (hX : HasEquivariantCharts S pX)
    (hY : HasEquivariantCharts (NormalizerQuotient H) pY) (f : C(X, Y))
    (hf : ∀ (s : S) x, f (s • x) = (s : NormalizerQuotient H) • f x)
    (hfp : ∀ x, pY (f x) = pX x) (z : BalancedProduct S (G ⧸ H) X) :
    balancedProj _ (G ⧸ H) pY (reductionExtension f hf z) = balancedProj S (G ⧸ H) pX z := by
  obtain ⟨⟨q, x⟩, rfl⟩ := Quotient.exists_rep z
  show balancedProj _ (G ⧸ H) pY (BalancedProduct.mk _ q (f x)) =
    balancedProj S (G ⧸ H) pX (BalancedProduct.mk S q x)
  rw [hY.proj_balancedProj_mk, hX.proj_balancedProj_mk, hfp]

/-! ### The inverse: restriction to the fixed points of `H` -/

variable [CompactSpace G] (hH : IsClosed (H : Set G))
  (hY : HasEquivariantCharts (NormalizerQuotient H) pY)
include hH hY

/-- For a `G`-equivariant map `F`, the point `F[eH, x]` is fixed by `H`, hence of the form
`[eH, y]`. -/
theorem exists_associatedFixedMap_eq_apply
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFG : ∀ (g : G) z, F (g • z) = g • F z) (x : X) :
    ∃ y : Y, associatedFixedMap (G := G) y = F (BalancedProduct.mk S ((1 : G) : G ⧸ H) x) := by
  refine exists_associatedFixedMap_eq hH (fun k y => hY.eq_one_of_smul_eq) fun h hh => ?_
  rw [← hFG, smul_balancedProduct_mk, (smul_one_coe_eq_iff h).2 hh]

/-- The map `f : X → Y` with `[eH, f(x)] = F[eH, x]` defined by a `G`-equivariant map
`F : (G/H) ×_S X → (G/H) ×_T Y`. -/
def reductionOfExtensionFun
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFG : ∀ (g : G) z, F (g • z) = g • F z) (x : X) : Y :=
  (exists_associatedFixedMap_eq_apply hH hY F hFG x).choose

theorem mk_reductionOfExtensionFun
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFG : ∀ (g : G) z, F (g • z) = g • F z) (x : X) :
    BalancedProduct.mk _ ((1 : G) : G ⧸ H) (reductionOfExtensionFun hH hY F hFG x) =
      F (BalancedProduct.mk S ((1 : G) : G ⧸ H) x) :=
  (exists_associatedFixedMap_eq_apply hH hY F hFG x).choose_spec

theorem reductionOfExtensionFun_eq_iff
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFG : ∀ (g : G) z, F (g • z) = g • F z) (x : X) (y : Y) :
    reductionOfExtensionFun hH hY F hFG x = y ↔
      BalancedProduct.mk _ ((1 : G) : G ⧸ H) y = F (BalancedProduct.mk S ((1 : G) : G ⧸ H) x) :=
  ⟨fun h => h ▸ mk_reductionOfExtensionFun hH hY F hFG x, fun h =>
    associatedFixedMap_injective ((mk_reductionOfExtensionFun hH hY F hFG x).trans h.symm)⟩

/-- The map `x ↦ f(x)` with `[eH, f(x)] = F[eH, x]` is continuous: in a chart `ψ` of `Y`,
`F[eH, x] = [q(x), ψ(e, p_X x)]` and `f(x) = k(x) ψ(e, p_X x)` where `q(x) = k(x)⁻¹ eH`
determines `k(x) ∈ N(H)/H` through the closed embedding `N(H)/H → G/H`. -/
theorem continuous_reductionOfExtensionFun (hX : HasEquivariantCharts S pX)
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFp : ∀ z, balancedProj _ (G ⧸ H) pY (F z) = balancedProj S (G ⧸ H) pX z)
    (hFG : ∀ (g : G) z, F (g • z) = g • F z) :
    Continuous (reductionOfExtensionFun hH hY F hFG) := by
  have := hY.continuousSMul
  have hemb := (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding
  refine continuous_of_forall_isOpen fun x₀ => ?_
  obtain ⟨ψ, hψ, hx₀⟩ := hY.exists_chart (pX x₀)
  let χ := hY.balancedChart (F := G ⧸ H) ψ hψ
  let W : Set X := pX ⁻¹' ψ.base
  refine ⟨W, ψ.isOpen_base.preimage hX.continuous_proj, hx₀, ?_⟩
  let z : W → BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y := fun x =>
    F (BalancedProduct.mk S ((1 : G) : G ⧸ H) (x : X))
  have hz : Continuous z := F.continuous.comp (continuous_quotient_mk'.comp
    (continuous_const.prodMk continuous_subtype_val))
  have hzm : ∀ x : W, balancedProj _ (G ⧸ H) pY (z x) ∈ χ.base := fun x => by
    show balancedProj _ (G ⧸ H) pY (F _) ∈ ψ.base
    rw [hFp, hX.proj_balancedProj_mk]
    exact x.2
  let c : W → (G ⧸ H) × ψ.base := fun x => χ.inv (z x) (hzm x)
  have hc : Continuous c := χ.continuous_inv.comp (hz.subtype_mk hzm)
  have hc2 : ∀ x : W, ((c x).2 : B) = pX x := fun x => by
    rw [χ.coe_inv_snd]
    show balancedProj _ (G ⧸ H) pY (F _) = _
    rw [hFp, hX.proj_balancedProj_mk]
  -- `F[eH, x] = [(c x).1, ψ(e, (c x).2)]`
  have hcz : ∀ x : W, z x = BalancedProduct.mk _ (c x).1 (ψ (1, (c x).2)) := fun x =>
    (χ.apply_inv (z x) (hzm x)).symm
  -- the element `k(x)` with `k(x) • (c x).1 = eH` and `f x = k(x) • ψ(e, (c x).2)`
  have hk : ∀ x : W, ∃ k : NormalizerQuotient H, k • (c x).1 = ((1 : G) : G ⧸ H) ∧
      k • ψ (1, (c x).2) = reductionOfExtensionFun hH hY F hFG x := fun x =>
    BalancedProduct.mk_eq_mk_iff.1 ((mk_reductionOfExtensionFun hH hY F hFG x).trans (hcz x))
  have hrt : ∀ (k : NormalizerQuotient H) (q : G ⧸ H), rightTranslate k q = k⁻¹ • q :=
    fun k q => by rw [smul_eq_rightTranslate, inv_inv]
  have hrange : ∀ x : W, (c x).1 ∈ range (normalizerQuotientToCoset (H := H)) := fun x => by
    obtain ⟨k, hk1, -⟩ := hk x
    refine ⟨k, ?_⟩
    rw [normalizerQuotientToCoset, hrt, ← hk1, inv_smul_smul]
  obtain ⟨κ, hκ⟩ := exists_continuous_lift_of_isEmbedding hemb
    (continuous_fst.comp hc) hrange
  have hf : ∀ x : W, reductionOfExtensionFun hH hY F hFG x = κ x • ψ (1, (c x).2) := fun x => by
    obtain ⟨k, hk1, hk2⟩ := hk x
    have : κ x = k := hemb.injective (by
      rw [hκ, normalizerQuotientToCoset, hrt, ← hk1, inv_smul_smul]; rfl)
    rw [this, hk2]
  refine Continuous.congr (κ.continuous.smul (ψ.continuous_apply.comp
    (continuous_const.prodMk (continuous_snd.comp hc)))) fun x => (hf x).symm

/-- The map `f : X → Y` with `[eH, f(x)] = F[eH, x]` is an `S`-reduction. -/
theorem isReduction_reductionOfExtensionFun (hX : HasEquivariantCharts S pX)
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFp : ∀ z, balancedProj _ (G ⧸ H) pY (F z) = balancedProj S (G ⧸ H) pX z)
    (hFG : ∀ (g : G) z, F (g • z) = g • F z) :
    IsReduction S pX pY (reductionOfExtensionFun hH hY F hFG) where
  hasEquivariantCharts := hX
  continuous := continuous_reductionOfExtensionFun hH hY hX F hFp hFG
  proj_apply x := by
    have h := congrArg (balancedProj _ (G ⧸ H) pY) (mk_reductionOfExtensionFun hH hY F hFG x)
    rwa [hY.proj_balancedProj_mk, hFp, hX.proj_balancedProj_mk] at h
  map_smul s x := by
    rw [reductionOfExtensionFun_eq_iff]
    obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (s : NormalizerQuotient H)
    -- `s⁻¹ eH = n eH`
    have hs : ((s : NormalizerQuotient H))⁻¹ • ((1 : G) : G ⧸ H) = (n : G) • ((1 : G) : G ⧸ H) := by
      rw [← hn, ← QuotientGroup.mk_inv, normalizerQuotient_smul_mk, MulAction.Quotient.smul_coe,
        smul_eq_mul, mul_one, one_mul, InvMemClass.coe_inv, inv_inv]
    have h1 : BalancedProduct.mk S ((1 : G) : G ⧸ H) (s • x) =
        (n : G) • BalancedProduct.mk S ((1 : G) : G ⧸ H) x := by
      rw [balancedProduct_mk_smul_right, smul_balancedProduct_mk]
      exact congrArg (BalancedProduct.mk S · x) hs
    rw [h1, hFG, ← mk_reductionOfExtensionFun hH hY F hFG x, smul_balancedProduct_mk, ← hs,
      balancedProduct_mk_smul_right]

/-! ### Theorem V.3.2 -/

/-- **Reductions and maps of `G/H`-bundles** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.3.2 (p. 236)). Let `G` be a compact group, `H` a closed subgroup,
`T = N(H)/H` and `S ⊆ T` a subgroup, and let `X → B` and `Y → B` be principal `S`- and
`T`-bundles. The assignment `f ↦ f'`, `f'[gH, x] = [gH, f(x)]`, is a one-to-one correspondence
between the `S`-reductions `f : X → Y` of `Y` to `X` and the `G`-equivariant maps
`(G/H) ×_S X → (G/H) ×_T Y` over `B` of the associated `G/H`-bundles. -/
theorem bijective_reductionExtension (hX : HasEquivariantCharts S pX) :
    Bijective fun f : {f : C(X, Y) // IsReduction S pX pY f} =>
      (⟨reductionExtension f.1 f.2.map_smul,
        balancedProj_reductionExtension hX hY f.1 f.2.map_smul f.2.proj_apply,
        reductionExtension_smul f.1 f.2.map_smul⟩ :
        {F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y) //
          (∀ z, balancedProj _ (G ⧸ H) pY (F z) = balancedProj S (G ⧸ H) pX z) ∧
            ∀ (g : G) z, F (g • z) = g • F z}) := by
  constructor
  · intro f₁ f₂ h
    refine Subtype.ext (ContinuousMap.ext fun x => associatedFixedMap_injective (G := G) (H := H)
      (E := Y) ?_)
    have := DFunLike.congr_fun (congrArg Subtype.val h)
      (BalancedProduct.mk S ((1 : G) : G ⧸ H) x)
    exact this
  · rintro ⟨F, hFp, hFG⟩
    let hf := isReduction_reductionOfExtensionFun hH hY hX F hFp hFG
    refine ⟨⟨⟨_, hf.continuous⟩, hf⟩, Subtype.ext (ContinuousMap.ext fun z => ?_)⟩
    obtain ⟨⟨q, x⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hq : BalancedProduct.mk S ((g : G) : G ⧸ H) x =
        g • BalancedProduct.mk S ((1 : G) : G ⧸ H) x := by
      rw [smul_balancedProduct_mk, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    show reductionExtension ⟨_, hf.continuous⟩ hf.map_smul
      (BalancedProduct.mk S ((g : G) : G ⧸ H) x) = F (BalancedProduct.mk S ((g : G) : G ⧸ H) x)
    rw [hq, reductionExtension_smul, hFG, reductionExtension_mk]
    exact congrArg (g • ·) (mk_reductionOfExtensionFun hH hY F hFG x)

end TopComb

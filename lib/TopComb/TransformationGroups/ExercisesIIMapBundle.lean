module

public import TopComb.TransformationGroups.BundleMaps
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.ExercisesIOrbitSpaces

/-!
# The bundle of equivariant maps between bundles with one orbit type

Exercise II.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 113. Let `H` and `K` be closed subgroups of the compact group `G`, with `S = N(H)/H`
and `T = N(K)/K` acting on `G/H` and `G/K` by right translation (read as left actions through
inverses). The bundles `ξ` and `η` with fibers `G/H` and `G/K` and structure groups `S` and `T`
are taken as the bundles `(G/H) ×_S P → B` and `(G/K) ×_T Q → B` associated with principal
bundles `P → B` and `Q → B` (given by equivariant charts, `TopComb.HasEquivariantCharts`).

* `fixedCosetEquivariantMapsHomeomorph`: the homeomorphism `(G/K)^H ≅ Map_G(G/H, G/K)`,
  `q ↦ (gH ↦ g q)`, of Exercise I.12;
* `fixedCosetMulAction`: the action of `S × T` on `(G/K)^H` corresponding to the action
  `((s, t) f)(a) = t f(s⁻¹ a)` on `Map_G(G/H, G/K)`; for `s = nH` and `t = mK` it is
  `(s, t) q = t • (n q)`, that is, `g K ↦ n g m⁻¹ K` (`coe_fixedCosetMulAction_smul`);
* `isStructureBundle_mapBundle`: `(G/K)^H ×_{S × T} Δ → B`, for the fibered product `Δ` of
  `P` and `Q`, is a bundle with fiber `(G/K)^H` and structure group `S × T`;
* `mapBundleSectionEquiv`: its cross sections correspond to the `G`-equivariant maps `ξ → η`
  over `B` (Corollary II.2.8 and Exercise I.12).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

namespace TopComb

section FixedCosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H K : Subgroup G)

/-- **Fixed cosets and equivariant maps** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise I.12 (p. 69)): the homeomorphism `(G/K)^H ≅ Map_G(G/H, G/K)`,
`q ↦ (gH ↦ g q)`, onto the subspace of `G`-equivariant maps of `Map(G/H, G/K)` with the action
of `N(H)/H × N(K)/K`. -/
def fixedCosetEquivariantMapsHomeomorph :
    fixedPoints H (G ⧸ K) ≃ₜ equivariantMaps (S := NormalizerQuotient H)
      (T := NormalizerQuotient K) (A := G ⧸ H) (A' := G ⧸ K) G where
  toFun q := ⟨⟨fixedCosetMap H K q⟩, fixedCosetMap_smul H K q⟩
  invFun f := ⟨f.1.toMap ((1 : G) : G ⧸ H), apply_one_mem_fixedPoints H K ⟨f.1.toMap, f.2⟩⟩
  left_inv q := Subtype.ext (one_smul G (q : G ⧸ K))
  right_inv f := by
    refine Subtype.ext (MapST.ext (ContinuousMap.ext fun r => ?_))
    induction r using QuotientGroup.induction_on with | H g =>
    show g • f.1.toMap ((1 : G) : G ⧸ H) = f.1.toMap (g : G ⧸ H)
    rw [← f.2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  continuous_toFun := (MapST.continuous_mk.comp (ContinuousMap.curry ⟨fixedCosetAct H K,
    continuous_fixedCosetAct H K⟩).continuous).subtype_mk _
  continuous_invFun := ((continuous_eval_const _).comp
    (MapST.continuous_toMap.comp continuous_subtype_val)).subtype_mk _

@[simp]
theorem coe_fixedCosetEquivariantMapsHomeomorph_symm
    (f : equivariantMaps (S := NormalizerQuotient H) (T := NormalizerQuotient K) (A := G ⧸ H)
      (A' := G ⧸ K) G) :
    ((fixedCosetEquivariantMapsHomeomorph H K).symm f : G ⧸ K) = f.1.toMap ((1 : G) : G ⧸ H) :=
  rfl

theorem fixedCosetEquivariantMapsHomeomorph_apply (q : fixedPoints H (G ⧸ K)) (g : G) :
    ((fixedCosetEquivariantMapsHomeomorph H K q).1.toMap (g : G ⧸ H)) = g • (q : G ⧸ K) :=
  rfl

/-- The action of `S × T = N(H)/H × N(K)/K` on `(G/K)^H` corresponding to the action
`((s, t) f)(a) = t f(s⁻¹ a)` on `Map_G(G/H, G/K)` under the homeomorphism of Exercise I.12. -/
@[instance_reducible]
def fixedCosetMulAction :
    MulAction (NormalizerQuotient H × NormalizerQuotient K) (fixedPoints H (G ⧸ K)) where
  smul st q := (fixedCosetEquivariantMapsHomeomorph H K).symm
    (st • fixedCosetEquivariantMapsHomeomorph H K q)
  one_smul q := by
    change (fixedCosetEquivariantMapsHomeomorph H K).symm
      ((1 : NormalizerQuotient H × NormalizerQuotient K) • _) = q
    rw [one_smul, Homeomorph.symm_apply_apply]
  mul_smul st st' q := by
    change (fixedCosetEquivariantMapsHomeomorph H K).symm (_ • _) =
      (fixedCosetEquivariantMapsHomeomorph H K).symm (st • fixedCosetEquivariantMapsHomeomorph H K
        ((fixedCosetEquivariantMapsHomeomorph H K).symm _))
    rw [Homeomorph.apply_symm_apply, mul_smul]

attribute [local instance] fixedCosetMulAction

theorem fixedCosetMulAction_smul_def (st : NormalizerQuotient H × NormalizerQuotient K)
    (q : fixedPoints H (G ⧸ K)) :
    st • q = (fixedCosetEquivariantMapsHomeomorph H K).symm
      (st • fixedCosetEquivariantMapsHomeomorph H K q) :=
  rfl

/-- The action of `(n H, m K)` on `(G/K)^H` is `q ↦ m K • (n q)`, that is, `g K ↦ n g m⁻¹ K`. -/
theorem coe_fixedCosetMulAction_smul (n : Subgroup.normalizer (H : Set G))
    (m : Subgroup.normalizer (K : Set G)) (q : fixedPoints H (G ⧸ K)) :
    (((((n : NormalizerQuotient H), (m : NormalizerQuotient K)) • q : fixedPoints H (G ⧸ K)))
      : G ⧸ K) = (m : NormalizerQuotient K) • ((n : G) • (q : G ⧸ K)) := by
  rw [fixedCosetMulAction_smul_def, coe_fixedCosetEquivariantMapsHomeomorph_symm]
  show (m : NormalizerQuotient K) • (fixedCosetEquivariantMapsHomeomorph H K q).1.toMap
    ((n : NormalizerQuotient H)⁻¹ • ((1 : G) : G ⧸ H)) = _
  rw [← QuotientGroup.mk_inv, normalizerQuotient_smul_mk, one_mul, Subgroup.coe_inv, inv_inv,
    fixedCosetEquivariantMapsHomeomorph_apply]

/-- `fixedCosetEquivariantMapsHomeomorph` is `S × T`-equivariant. -/
theorem fixedCosetEquivariantMapsHomeomorph_smul (st : NormalizerQuotient H × NormalizerQuotient K)
    (q : fixedPoints H (G ⧸ K)) :
    fixedCosetEquivariantMapsHomeomorph H K (st • q) =
      st • fixedCosetEquivariantMapsHomeomorph H K q :=
  Homeomorph.apply_symm_apply _ _

theorem fixedCosetEquivariantMapsHomeomorph_symm_smul
    (st : NormalizerQuotient H × NormalizerQuotient K)
    (f : equivariantMaps (S := NormalizerQuotient H) (T := NormalizerQuotient K) (A := G ⧸ H)
      (A' := G ⧸ K) G) :
    (fixedCosetEquivariantMapsHomeomorph H K).symm (st • f) =
      st • (fixedCosetEquivariantMapsHomeomorph H K).symm f := by
  rw [fixedCosetMulAction_smul_def, Homeomorph.apply_symm_apply]

variable [LocallyCompactSpace (G ⧸ H)]

instance continuousSMul_fixedCosetMulAction :
    ContinuousSMul (NormalizerQuotient H × NormalizerQuotient K) (fixedPoints H (G ⧸ K)) := by
  refine ⟨(fixedCosetEquivariantMapsHomeomorph H K).symm.continuous.comp ?_⟩
  exact (continuous_fst.smul (continuous_subtype_val.comp
    ((fixedCosetEquivariantMapsHomeomorph H K).continuous.comp continuous_snd))).subtype_mk _

end FixedCosets

/-! ### The bundle `M_ap^G(ξ, η)` -/

section MapBundle

attribute [local instance] fixedCosetMulAction balancedProductSMulLeft

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  {P Q B : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace B]
  [MulAction (NormalizerQuotient H) P] [MulAction (NormalizerQuotient K) Q]
  {pP : P → B} {pQ : Q → B}

/-- **The bundle `M_ap^G(ξ, η)`.** For principal bundles `P → B` with group `S = N(H)/H` and
`Q → B` with group `T = N(K)/K`, with fibered product `Δ`, the projection
`(G/K)^H ×_{S × T} Δ → B` is a bundle with fiber `(G/K)^H` and structure group `S × T`. -/
theorem isStructureBundle_mapBundle [LocallyCompactSpace (G ⧸ H)]
    (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
    (hQ : HasEquivariantCharts (NormalizerQuotient K) pQ) :
    IsStructureBundle
      (fun (q : fixedPoints H (G ⧸ K)) (st : NormalizerQuotient H × NormalizerQuotient K) =>
        st⁻¹ • q)
      (balancedProj (NormalizerQuotient H × NormalizerQuotient K) (fixedPoints H (G ⧸ K))
        (FiberProd.proj : FiberProd hP hQ → B))
      (HasEquivariantCharts.balancedCharts (K := NormalizerQuotient H × NormalizerQuotient K)
        (p := (FiberProd.proj : FiberProd hP hQ → B)) (fixedPoints H (G ⧸ K))) :=
  (FiberProd.hasEquivariantCharts hP hQ).isStructureBundle_balanced

/-- The `S × T`-equivariant maps `Δ → Map_G(G/H, G/K)` correspond to the `S × T`-equivariant
maps `Δ → (G/K)^H`, through the homeomorphism of Exercise I.12. -/
def equivariantFamilyEquivFixed (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
    (hQ : HasEquivariantCharts (NormalizerQuotient K) pQ) :
    {Ψ : C(FiberProd hP hQ, equivariantMaps (S := NormalizerQuotient H)
        (T := NormalizerQuotient K) (A := G ⧸ H) (A' := G ⧸ K) G) //
        ∀ (st : NormalizerQuotient H × NormalizerQuotient K) δ, Ψ (st • δ) = st • Ψ δ} ≃
      {Ψ : C(FiberProd hP hQ, fixedPoints H (G ⧸ K)) //
        ∀ (st : NormalizerQuotient H × NormalizerQuotient K) δ, Ψ (st • δ) = st • Ψ δ} where
  toFun Ψ := ⟨⟨fun δ => (fixedCosetEquivariantMapsHomeomorph H K).symm (Ψ.1 δ),
      (fixedCosetEquivariantMapsHomeomorph H K).symm.continuous.comp Ψ.1.continuous⟩,
    fun st δ => by
      simp only [ContinuousMap.coe_mk, Ψ.2, fixedCosetEquivariantMapsHomeomorph_symm_smul]⟩
  invFun Ψ := ⟨⟨fun δ => fixedCosetEquivariantMapsHomeomorph H K (Ψ.1 δ),
      (fixedCosetEquivariantMapsHomeomorph H K).continuous.comp Ψ.1.continuous⟩,
    fun st δ => by
      simp only [ContinuousMap.coe_mk, Ψ.2, fixedCosetEquivariantMapsHomeomorph_smul]⟩
  left_inv Ψ := Subtype.ext (ContinuousMap.ext fun δ => by simp)
  right_inv Ψ := Subtype.ext (ContinuousMap.ext fun δ => by simp)

/-- **Exercise II.5** (Bredon, *Introduction to Compact Transformation Groups*, Exercise II.5
(p. 113)). For `ξ = (G/H) ×_S P → B` and `η = (G/K) ×_T Q → B`, the `G`-equivariant maps
`ξ → η` over `B` correspond to the cross sections of the bundle
`M_ap^G(ξ, η) = (G/K)^H ×_{S × T} Δ → B`. -/
def mapBundleSectionEquiv [LocallyCompactSpace (G ⧸ H)]
    (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
    (hQ : HasEquivariantCharts (NormalizerQuotient K) pQ) :
    {φ : C(BalancedProduct (NormalizerQuotient H) (G ⧸ H) P,
        BalancedProduct (NormalizerQuotient K) (G ⧸ K) Q) //
      (∀ z, balancedProj (NormalizerQuotient K) (G ⧸ K) pQ (φ z) =
        balancedProj (NormalizerQuotient H) (G ⧸ H) pP z) ∧
        ∀ (g : G) z, φ (g • z) = g • φ z} ≃
      {s : C(B, BalancedProduct (NormalizerQuotient H × NormalizerQuotient K)
          (fixedPoints H (G ⧸ K)) (FiberProd hP hQ)) //
        ∀ b, balancedProj (NormalizerQuotient H × NormalizerQuotient K) (fixedPoints H (G ⧸ K))
          FiberProd.proj (s b) = b} :=
  ((equivariantMapOverEquivFamily hP hQ G).trans (equivariantFamilyEquivFixed hP hQ)).trans
    ((FiberProd.hasEquivariantCharts hP hQ).equivariantMapEquivSection (fixedPoints H (G ⧸ K)))

/-- The section of `M_ap^G(ξ, η)` of an equivariant map `φ : ξ → η` over `B`: at the image of
`(x, y) ∈ Δ` it is `[q, (x, y)]`, where `φ [eH, x] = [q, y]`. -/
theorem mapBundleSectionEquiv_apply [LocallyCompactSpace (G ⧸ H)]
    (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
    (hQ : HasEquivariantCharts (NormalizerQuotient K) pQ)
    (φ : {φ : C(BalancedProduct (NormalizerQuotient H) (G ⧸ H) P,
        BalancedProduct (NormalizerQuotient K) (G ⧸ K) Q) //
      (∀ z, balancedProj (NormalizerQuotient K) (G ⧸ K) pQ (φ z) =
        balancedProj (NormalizerQuotient H) (G ⧸ H) pP z) ∧
        ∀ (g : G) z, φ (g • z) = g • φ z})
    (δ : FiberProd hP hQ) :
    ∃ q : fixedPoints H (G ⧸ K),
      (mapBundleSectionEquiv hP hQ φ).1 (FiberProd.proj δ) = BalancedProduct.mk _ q δ ∧
        φ.1 (BalancedProduct.mk _ ((1 : G) : G ⧸ H) δ.fst) =
          BalancedProduct.mk _ (q : G ⧸ K) δ.snd := by
  refine ⟨(fixedCosetEquivariantMapsHomeomorph H K).symm
    ((equivariantMapOverEquivFamily hP hQ G φ).1 δ), ?_, ?_⟩
  · exact (FiberProd.hasEquivariantCharts hP hQ).equivariantMapEquivSection_apply _ _ δ
  · exact (mk_familyOfMap hP hQ ⟨φ.1, φ.2.1⟩ δ _).symm

end MapBundle

end TopComb

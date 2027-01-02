import SphericalRips.RipsGrpHomC3
import TopComb.BorelGeneralGroups.SubgroupModels
import TopComb.BorelGeneralGroups.DiscreteComparison
import TopComb.BorelGeneralGroups.TrivialActions
import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Borel constructions of induced spaces and of finite groups

Borel constructions are formed with Milnor's join, `Z_G = EG ×_G Z` (`TopComb.JoinBorel.Space`),
for a topological group `G`. This is the setting of the proof of `prop:sweep` (manuscript,
§`sec:s2hom`) for `G = SO(3)`.

* `borelInducedHomotopyEquiv`: **`(G ×_K Z)_G ≃ Z_K`** for a closed subgroup `K` of a compact Lie
  group `G` and a `K`-space `Z` (T. tom Dieck, *Transformation Groups*, III.(1.9)); the library
  proves it for every `G`-space induced from `Z`.
* `borelInducedHomologyEquiv`: the resulting isomorphism of integral singular homology.
* `borelPointHomologyIsoGroupHomology`: **`H_n(pt_Γ; ℤ) ≅ H_n(Γ; ℤ)`** for a discrete group `Γ`,
  since `EΓ` is contractible and `EΓ → EΓ/Γ` is a covering.
* For `Γ ≅ A₄` and its subgroups of order three: `H₃(BΓ) ≅ ℤ/6`, `H₃(BC) ↪ H₃(BΓ)` with cokernel of
  order two, `H₂(BC) = 0` (`borelHomologyThreeA4`, `injective_borelHomology_subgroup`,
  `nat_card_borelHomologyThree_quotient_range`, `subsingleton_borelHomologyTwo_subgroup`), and the
  same for the Borel constructions `(G/Γ)_G ≃ BΓ` of orbits of a compact Lie group
  (`borelOrbitHomologyEquiv`).
-/

namespace SphericalRips.GrpHom

open CategoryTheory TopComb TauCeti MulAction

/-- Integral singular homology of a space. -/
abbrev intHomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  ((singularChains ℤ).obj (TopCat.of X)).homology n

/-- A homotopy equivalence induces an isomorphism of integral singular homology. -/
noncomputable def homologyEquivOfHomotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    intHomology X n ≃ₗ[ℤ] intHomology Y n :=
  LinearEquiv.ofBijective _ (e.bijective_singularHomologyMap ℤ n)

/-! ### Induced spaces -/

section Induced

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K : Subgroup G} {Z : Type} [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z]

/-- **`(G ×_K Z)_G ≃ Z_K`**: for a closed subgroup `K` of a compact Lie group `G` and a `K`-space
`Z`, the map `[e, z] ↦ [e, [1, z]]` from `EK ×_K Z` to `EG ×_G (G ×_K Z)` is a homotopy
equivalence. -/
theorem borelInducedHomotopyEquiv (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) :
    Nonempty (ContinuousMap.HomotopyEquiv (JoinBorel.Space K Z)
      (JoinBorel.Space G (TwistedProduct K Z))) := by
  obtain ⟨e, -⟩ := (JoinBorel.isInducedSpace_twistedProduct (K := K) (X := Z)).exists_homotopyEquiv
    (JoinBorel.isNumerablePrincipal_subgroup_of_isClosed hG hK)
  exact ⟨e⟩

/-- The isomorphism `H_n(Z_K; ℤ) ≅ H_n((G ×_K Z)_G; ℤ)`. -/
noncomputable def borelInducedHomologyEquiv (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) (n : ℕ) :
    intHomology (JoinBorel.Space K Z) n ≃ₗ[ℤ]
      intHomology (JoinBorel.Space G (TwistedProduct K Z)) n :=
  homologyEquivOfHomotopyEquiv (borelInducedHomotopyEquiv hG hK).some n

end Induced

/-! ### Discrete groups -/

section Discrete

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- `H_n(EΓ/Γ; ℤ) ≅ H_n(Γ; ℤ)` for Milnor's join of a discrete group. -/
noncomputable def milnorBaseHomologyIsoGroupHomology (n : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base Γ))).homology n ≅
      groupHomology (Rep.trivial ℤ Γ ℤ) n :=
  haveI : ContractibleSpace (MilnorJoin Γ) := Lashof.contractible Γ
  IsQuotientCoveringMap.singularHomologyIsoGroupHomology
    (E := TopCat.of (MilnorJoin Γ)) (B := TopCat.of (MilnorJoin.Base Γ))
    (p := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
    JoinBorel.isQuotientCoveringMap_milnorJoin ℤ n

variable {Γ} {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ']

/-- The map `EΓ/Γ → EΓ'/Γ'` induced by a homomorphism of discrete groups. -/
noncomputable def baseMap (φ : Γ →* Γ') : C(MilnorJoin.Base Γ, MilnorJoin.Base Γ') :=
  let ψ : Γ →ₜ* Γ' := ⟨φ, continuous_of_discreteTopology⟩
  ⟨Quotient.lift (fun x => Quotient.mk _ (MilnorJoin.mapHom ψ x)) fun x y ⟨g, hg⟩ =>
      Quotient.sound ⟨φ g, by rw [← hg]; exact (MilnorJoin.mapHom_smul ψ g y).symm⟩,
    continuous_quot_lift _ (continuous_quotient_mk'.comp (MilnorJoin.mapHom ψ).continuous)⟩

/-- **Naturality**: the identifications `H_n(EΓ/Γ) ≅ H_n(Γ)` carry the maps of the bases to the
change-of-group maps. -/
theorem milnorBaseHomologyIsoGroupHomology_naturality (φ : Γ →* Γ') (n : ℕ) :
    HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom (baseMap φ))) n ≫
        (milnorBaseHomologyIsoGroupHomology Γ' n).hom =
      (milnorBaseHomologyIsoGroupHomology Γ n).hom ≫
        groupHomology.map φ (A := Rep.trivial ℤ Γ ℤ) (B := Rep.trivial ℤ Γ' ℤ)
          (𝟙 (Rep.trivial ℤ Γ ℤ)) n := by
  have : ContractibleSpace (MilnorJoin Γ) := Lashof.contractible Γ
  have : ContractibleSpace (MilnorJoin Γ') := Lashof.contractible Γ'
  exact IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_naturality
    (E := TopCat.of (MilnorJoin Γ)) (B := TopCat.of (MilnorJoin.Base Γ))
    (p := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
    JoinBorel.isQuotientCoveringMap_milnorJoin ℤ
    (F := TopCat.of (MilnorJoin Γ')) (C := TopCat.of (MilnorJoin.Base Γ'))
    (q := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
    JoinBorel.isQuotientCoveringMap_milnorJoin
    (TopCat.ofHom (MilnorJoin.mapHom ⟨φ, continuous_of_discreteTopology⟩))
    (fun g x => MilnorJoin.mapHom_smul _ g x) (TopCat.ofHom (baseMap φ)) rfl n

variable (Γ)

/-- The Borel construction of a point is `EΓ/Γ`. -/
noncomputable def pointBorelHomeomorph : JoinBorel.Space Γ PUnit ≃ₜ MilnorJoin.Base Γ :=
  (JoinBorel.trivialHomeomorph (G := Γ) (X := PUnit) fun _ _ => rfl).trans
    (Homeomorph.prodPUnit _)

/-- **`H_n(pt_Γ; ℤ) ≅ H_n(Γ; ℤ)`** for a discrete group `Γ`. -/
noncomputable def borelPointHomologyEquivGroupHomology (n : ℕ) :
    intHomology (JoinBorel.Space Γ PUnit) n ≃ₗ[ℤ] groupHomology (Rep.trivial ℤ Γ ℤ) n :=
  homologyEquivOfHomotopyEquiv (pointBorelHomeomorph Γ).toHomotopyEquiv n ≪≫ₗ
    (milnorBaseHomologyIsoGroupHomology Γ n).toLinearEquiv

end Discrete

/-! ### `A₄` and its subgroups of order three -/

section A4

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] (eΓ : Γ ≃* A4M)

/-- **`H₃(BA₄; ℤ) ≅ ℤ/6`**, for Milnor's classifying space of a discrete group `Γ ≅ A₄`. -/
noncomputable def borelHomologyThreeA4 :
    ((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base Γ))).homology 3 ≃ₗ[ℤ] ZMod 6 :=
  (milnorBaseHomologyIsoGroupHomology Γ 3).toLinearEquiv ≪≫ₗ groupHomologyThreeOfMulEquiv eΓ

/-- The map `BC → BΓ` of a subgroup, on homology. -/
noncomputable abbrev baseSubgroupMap (C : Subgroup Γ) (n : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base C))).homology n →ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base Γ))).homology n :=
  (HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom (baseMap C.subtype)))
    n).hom

lemma baseSubgroupMap_eq (C : Subgroup Γ) (n : ℕ) :
    baseSubgroupMap C n = (milnorBaseHomologyIsoGroupHomology Γ n).toLinearEquiv.symm.toLinearMap ∘ₗ
      (subgroupMap C n).hom ∘ₗ
        (milnorBaseHomologyIsoGroupHomology C n).toLinearEquiv.toLinearMap := by
  have h := milnorBaseHomologyIsoGroupHomology_naturality C.subtype n
  rw [← Iso.eq_comp_inv] at h
  rw [baseSubgroupMap, h]
  rfl

include eΓ in
/-- **`H_n(BC) → H_n(BΓ)` is injective** for a subgroup `C` of order three of `Γ ≅ A₄`. -/
theorem injective_baseSubgroupMap (C : Subgroup Γ) (hC : Nat.card C = 3) (n : ℕ) :
    Function.Injective (baseSubgroupMap C n) := by
  rw [baseSubgroupMap_eq, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp
    ((injective_groupHomology_map_subtype eΓ C hC n).comp (LinearEquiv.injective _))

include eΓ in
/-- `H₂(BC; ℤ) = 0` for a subgroup `C` of order three of `Γ ≅ A₄`. -/
theorem subsingleton_baseHomologyTwo_subgroup (C : Subgroup Γ) (hC : Nat.card C = 3) :
    Subsingleton (((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base C))).homology 2) :=
  haveI := subsingleton_groupHomologyTwo_subgroup eΓ C hC
  (milnorBaseHomologyIsoGroupHomology C 2).toLinearEquiv.toEquiv.subsingleton

include eΓ in
/-- **The cokernel of `H₃(BC; ℤ) → H₃(BΓ; ℤ)` has two elements** for a subgroup `C` of order three
of `Γ ≅ A₄`. -/
theorem nat_card_baseHomologyThree_quotient_range (C : Subgroup Γ) (hC : Nat.card C = 3) :
    Nat.card (((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base Γ))).homology 3 ⧸
      LinearMap.range (baseSubgroupMap C 3)) = 2 := by
  have h6 : Nat.card (((singularChains ℤ).obj (TopCat.of (MilnorJoin.Base Γ))).homology 3) = 6 := by
    rw [Nat.card_congr (borelHomologyThreeA4 eΓ).toEquiv]
    simp
  have h3 : Nat.card (LinearMap.range (baseSubgroupMap C 3)) = 3 := by
    rw [← Nat.card_congr (LinearEquiv.ofInjective _ (injective_baseSubgroupMap eΓ C hC 3)).toEquiv,
      Nat.card_congr (milnorBaseHomologyIsoGroupHomology C 3).toLinearEquiv.toEquiv]
    exact nat_card_groupHomologyThree_subgroup eΓ C hC
  have := Submodule.card_eq_card_quotient_mul_card (LinearMap.range (baseSubgroupMap C 3))
  rw [h6, h3] at this
  omega

end A4

/-! ### Orbits of a compact Lie group -/

/-- **`H_n((G ×_K pt)_G; ℤ) ≅ H_n(K; ℤ)`** for a finite (closed, discrete) subgroup `K` of a compact
Lie group `G`: the Borel construction of the orbit `G ×_K pt = G/K` is `BK`. -/
noncomputable def borelOrbitHomologyEquiv {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {K : Subgroup G} [DiscreteTopology K]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hK : IsClosed (K : Set G)) (n : ℕ) :
    intHomology (JoinBorel.Space G (TwistedProduct K PUnit)) n ≃ₗ[ℤ]
      groupHomology (Rep.trivial ℤ K ℤ) n :=
  (borelInducedHomologyEquiv hG hK n).symm ≪≫ₗ borelPointHomologyEquivGroupHomology K n

end SphericalRips.GrpHom

module

public import TopComb.TransformationGroups.OrientableOrbitsQuotient
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.OrbitCylinderRestrict
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo

@[expose] public section

/-!
# Mod two singular homology in degree one of spaces with only trivial double covers

* `TopComb.Cech.subsingleton_cohomology_one_iff_isZero_singularHomology`: for a Hausdorff, second
  countable, locally Euclidean space `X` one has `Ȟ¹(X; ℤ₂) = 0` if and only if the singular
  homology group `H₁(X; ℤ₂)` is zero.
* `TopComb.isZero_singularHomology_one_orbitRel_quotient`: let a compact Lie group act on a path
  connected Hausdorff space `X` with a connected orbit. If `H₁(X; ℤ₂) = 0`, then
  `H₁(X/G; ℤ₂) = 0`; because `π₁(X) → π₁(X/G)` is onto (Bredon, *Introduction to Compact
  Transformation Groups*, Corollary II.6.3, p. 91).
* `TopComb.isZero_singularHomology_one_compl_lowDimComponents`: the singular form of the first
  statement of Theorem IV.4.4 (p. 188).
-/

noncomputable section

open Set Filter Topology MulAction Function CategoryTheory CategoryTheory.Limits
open scoped ContDiff

namespace TopComb

/-- The linear maps from an `𝔽₂`-vector space `V` to `𝔽₂` vanish only if `V` does. -/
theorem subsingleton_hom_fieldCoeff_iff (V : ModuleCat.{0} (ZMod 2)) :
    Subsingleton (V ⟶ Smith.fieldCoeff.{0, 0} (ZMod 2)) ↔ Subsingleton V := by
  rw [← Module.subsingleton_dual_iff (ZMod 2) (V := V)]
  let e := ULift.moduleEquiv.{0, 0, 0} (R := ZMod 2) (M := ZMod 2)
  constructor <;> intro h <;> refine ⟨fun φ φ' => ?_⟩
  · have h1 : ModuleCat.ofHom (X := V) (Y := ULift (ZMod 2)) (e.symm.toLinearMap ∘ₗ φ) =
        ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ φ') := h.elim _ _
    apply LinearMap.ext
    intro x
    exact congrArg ULift.down (ConcreteCategory.congr_hom h1 x)
  · have h1 : e.toLinearMap ∘ₗ φ.hom = e.toLinearMap ∘ₗ φ'.hom := h.elim _ _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ULift.down_injective (LinearMap.congr_fun h1 x)

/-- **First Čech cohomology and first singular homology modulo two**: for a Hausdorff, second
countable, locally Euclidean space `X`, `Ȟ¹(X; ℤ₂) = 0` if and only if `H₁(X; ℤ₂) = 0` in singular
homology. -/
theorem Cech.subsingleton_cohomology_one_iff_isZero_singularHomology {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}
    (hX : Cech.IsLocallyEuclidean n X) :
    Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) ↔
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) := by
  have := Cech.isIso_cechToSingular_of_isLocallyEuclidean (ZMod 2)
    (Smith.fieldCoeff.{0, 0} (ZMod 2)) hX 1
  rw [(asIso (Cech.cechToSingular (TopCat.of X) (ZMod 2)
    (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1)).toLinearEquiv.toEquiv.subsingleton_congr]
  refine ((TopCat.singularKroneckerEquivOfProjectiveHomology (TopCat.of X)
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Smith.fieldCoeff.{0, 0} (ZMod 2))
    1).toEquiv.subsingleton_congr).trans ?_
  rw [ModuleCat.isZero_iff_subsingleton]
  exact subsingleton_hom_fieldCoeff_iff _

section Orbit

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type}
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

open TauCeti.HurewiczOne in
/-- **The orbit map is onto in first integral homology** when `X` is path connected and some orbit
is connected. -/
theorem singularHomologyMap_orbitMap_surjective_int [PathConnectedSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : ∃ x : X, IsConnected (orbit G x)) :
    Surjective (ContinuousMap.singularHomologyMap ℤ 1 (orbitMap G X)) := by
  have : PathConnectedSpace (orbitRel.Quotient G X) :=
    Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  intro a
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (orbitRel.Quotient G X))
    (orbitMap G X x)).surjective a
  obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective _ b.toMul
  rw [show b = Additive.ofMul (Group.Abelianization.of c) from
    (ofMul_toMul b).symm.trans (congrArg Additive.ofMul hc.symm)]
  obtain ⟨d, rfl⟩ := fundamentalGroup_map_orbitMap_surjective hG h x c
  refine ⟨hurewiczHomologyAddEquiv (X := TopCat.of X) x
    (Additive.ofMul (Group.Abelianization.of d)), ?_⟩
  have h := homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom (orbitMap G X)) (x := x)
    (Additive.ofMul (Group.Abelianization.of d))
  rw [toMul_ofMul, Group.Abelianization.map_of] at h
  exact h

/-- A continuous map that is onto in first integral homology is onto in first homology modulo two,
so that `H₁(Y; ℤ₂) = 0` if `H₁(X; ℤ₂) = 0`. -/
theorem isZero_singularHomology_one_of_surjective {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Surjective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map f))
    (hX : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj X)) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj Y) := by
  have hiso := fun Z : TopCat.{0} => Iso.isZero_iff
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app Z)
  rw [← hiso, ← TopCat.isZero_singularHomology_modTwo_iff, ModuleCat.isZero_iff_subsingleton]
    at hX ⊢
  have hr : Surjective (Y.singularHomologyReductionModTwo 1) :=
    Y.surjective_singularHomologyReductionModTwo_one
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨z, rfl⟩ := hr y
  obtain ⟨x, rfl⟩ := hf z
  have hn := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
    (TauCeti.zmodCoefficientSequence.{0} 2).g).naturality f)
  have h1 := ConcreteCategory.congr_hom hn x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  refine h1.trans ?_
  rw [Subsingleton.elim ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
    (TauCeti.zmodCoefficientSequence.{0} 2).g).app X) x) 0]
  exact map_zero _

/-- **First homology modulo two of orbit spaces**: let a compact Lie group `G` act on a path
connected Hausdorff space `X` with a connected orbit. If `H₁(X; ℤ₂) = 0`, then
`H₁(X/G; ℤ₂) = 0`. -/
theorem isZero_singularHomology_one_orbitRel_quotient [PathConnectedSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : ∃ x : X, IsConnected (orbit G x))
    (hX : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X))) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (orbitRel.Quotient G X))) := by
  refine isZero_singularHomology_one_of_surjective (TopCat.ofHom (orbitMap G X)) ?_ hX
  have h1 := singularHomologyMap_orbitMap_surjective_int hG h
  let c := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  intro y
  obtain ⟨x, hx⟩ := h1 ((c.hom.app _) y)
  refine ⟨(c.inv.app _) x, ?_⟩
  have h2 := ConcreteCategory.congr_hom (c.inv.naturality (TopCat.ofHom (orbitMap G X))) x
  refine h2.symm.trans ((congrArg _ hx).trans ?_)
  exact ConcreteCategory.congr_hom (c.hom_inv_id_app (TopCat.of (orbitRel.Quotient G X))) y

end Orbit

/-- **Locally Euclidean spaces are locally path connected.** -/
theorem Cech.IsLocallyEuclidean.locallyPathConnectedSpace {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hX : Cech.IsLocallyEuclidean n X) : LocallyPathConnectedSpace X where
  path_connected_basis x := by
    refine ⟨fun W => ⟨fun hW => ?_, fun ⟨V, hV, hVW⟩ => mem_of_superset hV.1 hVW⟩⟩
    obtain ⟨φ, hφ, hx, hr⟩ := (Cech.isLocallyEuclidean_iff.1 hX x).exists_subset hW
    exact ⟨range φ, ⟨hφ.isOpen_range.mem_nhds hx, isPathConnected_range hφ.continuous⟩, hr⟩

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)]

include I

/-- **`H₁(M/G - C*; ℤ₂) = 0` in singular homology** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.4.4, p. 188): let a compact Lie group `G` act locally smoothly on `M`,
Hausdorff, second countable and locally Euclidean of dimension `n`, with `M/G` connected and all
orbits connected, let `d` be the dimension of the principal orbits and `C*` the union of the
components of dimension at most `n - d - 3` of the sets `M*_(K)`. If `H₁(M; ℤ₂) = 0`, then
`H₁(M/G - C*; ℤ₂) = 0`. -/
theorem isZero_singularHomology_one_compl_lowDimComponents (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ}
    (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of ↥(lowDimComponents G M (d + 3) n)ᶜ)) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  have hCc := isClosed_lowDimComponents hG hM (d + 3) n
  set C := lowDimComponents G M (d + 3) n
  have hcon := conicalCharts_preimage_lowDimComponents I hM hMn hK hd
  have hPc := hCc.preimage hq.continuous
  have hT := trivialDoubleCoversOn_univ_of_isLocallySmooth I hM
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hMn).2 hH1)
  -- the part `X` of `M` over the complement of `C*`
  let X := Cech.orbitPreimage (X := M) Cᶜ
  have hXo : IsOpen (X : Set M) := hPc.isOpen_compl
  have hXn : Cech.IsLocallyEuclidean n X := hMn.subtype hXo
  have hXT : Cech.TrivialDoubleCoversOn (univ : Set X) := by
    refine .of_image hXo.isOpenEmbedding_subtypeVal ?_
    rw [image_univ, Subtype.range_coe]
    have h1 := hcon.trivialDoubleCoversOn_diff hPc isOpen_univ hT
    rwa [univ_inter] at h1
  have : SecondCountableTopology X :=
    TopologicalSpace.Subtype.secondCountableTopology (X : Set M)
  have : TopologicalSpace.MetrizableSpace X := IsEmbedding.subtypeVal.metrizableSpace
  have : ParacompactSpace X := by
    let _ := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  have hMc : IsPreconnected (univ : Set M) := by
    refine isPreconnected_of_isOpenMap hq.isOpenMap isOpen_univ (fun a _ => ⟨?_, subset_univ _⟩) ?_
    · rw [preimage_quotient_mk_singleton]
      exact horb a
    · rw [image_univ, hq.surjective.range_eq]
      exact isPreconnected_univ
  have hXc : IsPreconnected (X : Set M) := by
    have h1 := (hcon.mono (by norm_num)).isPreconnected_diff hPc isOpen_univ hMc
    rwa [univ_inter] at h1
  obtain ⟨x₀, -⟩ := hK.1
  obtain ⟨V, -, -, -, ⟨x, -, hx⟩, -⟩ :=
    (hcon.mono (by norm_num)).exists_isConnected hPc x₀ univ_mem
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 ⟨⟨x, hx⟩, hXc⟩
  have := hXn.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have horbX : IsConnected (orbit G (⟨x, hx⟩ : X)) := by
    refine ⟨nonempty_orbit _, (IsInducing.subtypeVal.isPreconnected_image).1 ?_⟩
    convert horb x using 1
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • ⟨x, hx⟩, ⟨g, rfl⟩, rfl⟩
  have h2 := isZero_singularHomology_one_orbitRel_quotient hG ⟨_, horbX⟩
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hXn).1
      hXT.subsingleton_cohomology_one)
  exact (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso
      (TopCat.isoOfHomeo (Cech.orbitPreimageQuotientHomeomorph (X := M) Cᶜ))).isZero_iff.1 h2

end Main

end TopComb

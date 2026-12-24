module

public import TopComb.EquivariantHopf.SimpleTargets.PairValue
public import TopComb.Homology.RelativeSuspension

/-!
# The suspension of the fundamental class of a sphere

T. tom Dieck, *Transformation Groups*, II(3.14). Let `N` be the pole of the sphere `Sⁿ`,
`n = d + 2 ≥ 2`, and let `V = ∂I × Sⁿ ∪ I × N`. The class `σ_z(s) ∈ Hₙ₊₁(I × Sⁿ, V)`, where `s` is
the image of the generator of `Hₙ(Sⁿ)`, is the image of the generator of `Hₙ₊₁(Dⁿ⁺¹, Sⁿ)` under a
map of pairs whose restriction to `Sⁿ` is `[i₁] - [i₀]` in `πₙ(V)`; here `i₀, i₁ : Sⁿ → V` are the
two ends (`TopComb.SimpleTarget.exists_disk_suspension_sphere`). Consequently a homomorphism
`Hₙ₊₁(I × W, ∂I × W ∪ I × Q) → πₙ(Z)` which is given on maps of pairs from the disk by a map
`h : ∂I × W ∪ I × Q → Z` has the value `[h ∘ i₁ ∘ α] - [h ∘ i₀ ∘ α]` on the suspension of the class
of a map `α : Sⁿ → W` with a point in `Q`
(`TopComb.SimpleTarget.pairValue_suspension_sphere`).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti unitInterval CategoryTheory Limits
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

variable (d : ℕ)

/-- The unit sphere of `ℝⁿ⁺¹`, `n = d + 2`, as the boundary of the disk. -/
def sphereToBoundary : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1,
    TopCat.diskBoundary.{0} (d + 3)) := ⟨ULift.up, continuous_uliftUp⟩

/-- The pole of the sphere `Sⁿ`, `n = d + 2`. -/
abbrev pole : TopCat.diskBoundary.{0} (d + 3) := sphereToBoundary d (sphereNorthPole (d + 2))

/-- The fundamental loop of the sphere `Sⁿ`, `n = d + 2`. -/
def fundamentalLoop : Ω^ (Fin (d + 2)) (TopCat.diskBoundary.{0} (d + 3)) (pole d) :=
  GenLoop.map (sphereToBoundary d) rfl (sphereGenLoop (d + 2))

/-- The class of the fundamental loop. -/
def fundamentalClass : π_ (d + 2) (TopCat.diskBoundary.{0} (d + 3)) (pole d) :=
  ⟦fundamentalLoop d⟧

/-- The generator of `Hₙ(Sⁿ)`, `n = d + 2`. -/
def sphereClass : (SSet.homology (TopCat.toSSet.obj (TopCat.diskBoundary.{0} (d + 3)))
    (ModuleCat.of ℤ ℤ) (d + 2) : ModuleCat ℤ) :=
  (reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (d + 2)).app (TopCat.diskBoundary.{0} (d + 3))
    ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (d + 2)).inv 1)

theorem toSphere_fundamentalLoop :
    GenLoop.toSphere (fundamentalLoop d) = sphereToBoundary d := by
  rw [fundamentalLoop, GenLoop.toSphere_map]
  ext s : 1
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective (d + 2) s
  rw [ContinuousMap.comp_apply, GenLoop.toSphere_cubeToSphere, sphereGenLoop_apply]

theorem diskBoundaryMap_fundamentalLoop :
    GenLoop.diskBoundaryMap (fundamentalLoop d) = 𝟙 (TopCat.diskBoundary.{0} (d + 3)) := by
  ext s : 1
  rw [GenLoop.diskBoundaryMap_apply, toSphere_fundamentalLoop]
  rfl

/-- The pair `(I × Sⁿ, ∂I × Sⁿ ∪ I × N)`. -/
abbrev polePair : TopPair.{0} := RelativeSuspension.pair ({pole d} : Set _)

/-- The path `I × N` between the poles of the two ends. -/
def polePath : Path (RelativeSuspension.botBase {pole d} (pole d))
    (RelativeSuspension.topBase {pole d} (pole d)) where
  toFun t := ⟨(t, pole d), .inr (.inr rfl)⟩
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The class `[i₀]⁻¹ [i₁]` of the two ends in `πₙ(∂I × Sⁿ ∪ I × N)`. -/
def endsClass : π_ (d + 2) (polePair d).snd (RelativeSuspension.topBase {pole d} (pole d)) :=
  (homotopyGroupTransport (polePath d)
    (HomotopyGroup.mapHom (RelativeSuspension.botBase {pole d}).hom rfl (fundamentalClass d)))⁻¹ *
    HomotopyGroup.mapHom (RelativeSuspension.topBase {pole d}).hom rfl (fundamentalClass d)

theorem map_endsClass :
    HomotopyGroup.mapHom (polePair d).map.hom rfl (endsClass d) = 1 := by
  have h1 (a : π_ (d + 2) (polePair d).snd (RelativeSuspension.botBase {pole d} (pole d))) :
      HomotopyGroup.mapHom (polePair d).map.hom rfl (homotopyGroupTransport (polePath d) a) =
      homotopyGroupTransport ((polePath d).map (polePair d).map.hom.continuous)
        (HomotopyGroup.mapHom (polePair d).map.hom rfl a) := by
    rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply]
    have h2 := map_homotopyGroupTransportQuotient (polePair d).map.hom (.mk (polePath d)) a
    rwa [← Path.Homotopic.Quotient.mk_map, homotopyGroupTransportQuotient_mk,
      homotopyGroupTransportQuotient_mk] at h2
  rw [endsClass, map_mul, map_inv, h1, inv_mul_eq_one]
  let H : (RelativeSuspension.endMap (TopCat.diskBoundary.{0} (d + 3)) 0).hom.Homotopy
      (RelativeSuspension.endMap (TopCat.diskBoundary.{0} (d + 3)) 1).hom :=
    { toFun := id
      continuous_toFun := continuous_id
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply,
    HomotopyGroup.mapHom_apply, HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact homotopyGroupTransport_map H (x := pole d) rfl rfl (fundamentalClass d)

/-- The Hurewicz class of a map `Sⁿ → X`, up to a universal sign. -/
theorem exists_hurewicz_sphereClass : ∃ ε : ℤˣ, ∀ (X : TopCat.{0}) (x : X)
    (p : Ω^ (Fin (d + 2)) X x),
    SSet.homologyMap (TopCat.toSSet.map (GenLoop.diskBoundaryMap p)) (ModuleCat.of ℤ ℤ) (d + 2)
      (sphereClass d) = (ε : ℤ) •
        HomotopyGroup.hurewiczIntHom X x (d + 1) (.ofMul (⟦p⟧ : π_ (d + 2) X x)) := by
  refine (exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz (d + 1)).imp
    fun ε hε X x p ↦ ?_
  · rw [HomotopyGroup.hurewiczIntHom_apply]
    exact (hε X x p).trans (congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ _ ↦
      (ε : ℤ) • f.hom 1) (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) (d + 1) p).symm)

/-- The value of `h` on the class of the two ends is the difference of the values of the ends. -/
theorem sphereValue_endsClass {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
    (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) (h : C((polePair d).snd, Z)) :
    Additive.ofMul (sphereValue hZ z₀ (.mapRight h (HomotopyGroup.toFreeSphere (endsClass d)))) =
      .ofMul (sphereValue hZ z₀ (.mk (h.comp
        ((RelativeSuspension.topBase {pole d}).hom.comp (sphereToBoundary d))))) -
      .ofMul (sphereValue hZ z₀ (.mk (h.comp
        ((RelativeSuspension.botBase {pole d}).hom.comp (sphereToBoundary d))))) := by
  let E : ∀ {v : (polePair d).snd}, π_ (d + 2) (polePair d).snd v →* π_ (d + 2) Z z₀ :=
    fun {v} ↦ (hZ.homotopyGroupMulEquiv (h v) z₀).toMonoidHom.comp (HomotopyGroup.mapHom h rfl)
  have hE {v} (a : π_ (d + 2) (polePair d).snd v) :
      sphereValue hZ z₀ (.mapRight h (HomotopyGroup.toFreeSphere a)) = E a := by
    change _ = hZ.homotopyGroupMulEquiv _ z₀ (HomotopyGroup.mapHom h rfl a)
    rw [← sphereValue_toFreeSphere hZ z₀, HomotopyGroup.mapHom_apply,
      HomotopyGroup.toFreeSphere_map]
  have hT (a) : E (homotopyGroupTransport (polePath d) a) = E a := by
    rw [← hE, ← hE, toFreeSphere_transport]
  have hF (g : C(TopCat.diskBoundary.{0} (d + 3), (polePair d).snd)) :
      E (HomotopyGroup.mapHom g rfl (fundamentalClass d)) =
        sphereValue hZ z₀ (.mk (h.comp (g.comp (sphereToBoundary d)))) := by
    rw [← hE, HomotopyGroup.mapHom_apply, fundamentalClass, HomotopyGroup.map_mk,
      HomotopyGroup.toFreeSphere_mk, GenLoop.toSphere_map, toSphere_fundamentalLoop]
    rfl
  rw [hE, endsClass, map_mul, map_inv, hT, hF, hF, ofMul_mul, ofMul_inv, neg_add_eq_sub]

/-- The connecting morphism `Hₙ₊₁(I × Sⁿ, ∂I × Sⁿ ∪ I × N) → Hₙ(∂I × Sⁿ ∪ I × N)` is injective. -/
theorem injective_polePair_δ : Function.Injective
    ((polePair d).singularHomologyδ (ModuleCat.of ℤ ℤ) (d + 3) (d + 2)) := by
  let R := ModuleCat.of ℤ ℤ
  let S := TopCat.diskBoundary.{0} (d + 3)
  have hS : IsZero (SSet.homology (TopCat.toSSet.obj S) R (d + 3)) :=
    isZero_singularHomologyFunctor_topCatSphere_of_ne R (n := d + 2) (q := d + 2) (by omega)
  let pr : TopCat.of (I × S) ⟶ S := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let H : TopCat.Homotopy (pr ≫ RelativeSuspension.endMap S 0) (𝟙 (TopCat.of (I × S))) :=
    { toFun := fun p ↦ (p.1 * p.2.1, p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ Prod.ext (zero_mul _) rfl
      map_one_left := fun p ↦ Prod.ext (one_mul _) rfl }
  have hZ : IsZero (SSet.homology (TopCat.toSSet.obj (polePair d).fst) R (d + 3)) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have h1 : SSet.homologyMap (TopCat.toSSet.map (pr ≫ RelativeSuspension.endMap S 0)) R (d + 3) =
        SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of (I × S)))) R (d + 3) :=
      H.congr_homologyMap_singularChainComplexFunctor R (d + 3)
    rw [Functor.map_comp, SSet.homologyMap_comp, hS.eq_of_tgt (SSet.homologyMap
      (TopCat.toSSet.map pr) R (d + 3)) 0, zero_comp, CategoryTheory.Functor.map_id,
      SSet.homologyMap_id] at h1
    exact h1.symm
  refine (ModuleCat.mono_iff_injective _).1 ?_
  exact ((polePair d).singularHomology_exact_relative R (d + 3) (d + 2)).mono_g
    (hZ.eq_of_src _ _)

/-- **The suspension of the generator of `Hₙ(Sⁿ)`** in `Hₙ₊₁(I × Sⁿ, ∂I × Sⁿ ∪ I × N)` is the class
of a map of pairs from `(Dⁿ⁺¹, Sⁿ)` whose restriction to `Sⁿ` is the difference of the two ends. -/
theorem exists_disk_suspension_sphere : ∃ ς : diskBoundaryPair.{0} (d + 3) ⟶ polePair d,
    .mk ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2))) =
      HomotopyGroup.toFreeSphere (endsClass d) ∧
    TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3)
      ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1) =
    RelativeSuspension.suspension {pole d} (ModuleCat.of ℤ ℤ) (d + 2)
      ((TopPair.ofSubset {pole d}).singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 2)
        (sphereClass d)) := by
  obtain ⟨r, hr⟩ := Quotient.exists_rep (endsClass d)
  have h1 : (GenLoop.diskBoundaryMap r ≫ (polePair d).map).hom.Nullhomotopic := by
    refine (HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp
      (polePair d).map rfl r).1 ?_
    have h := map_endsClass d
    rwa [← hr] at h
  obtain ⟨F, hF⟩ := (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).1 h1
  let ς : diskBoundaryPair.{0} (d + 3) ⟶ polePair d :=
    TopPair.ofHom F (GenLoop.diskBoundaryMap r) hF.symm
  refine ⟨ς, ?_, injective_polePair_δ d ?_⟩
  · rw [← hr, HomotopyGroup.toFreeSphere_mk]
    refine congrArg ContinuousMap.FreeHomotopySet.mk (ContinuousMap.ext fun x ↦ ?_)
    exact GenLoop.diskBoundaryMap_apply r _
  · let R := ModuleCat.of ℤ ℤ
    obtain ⟨ε, hε⟩ := exists_hurewicz_sphereClass d
    have h2 : (polePair d).singularHomologyδ R (d + 3) (d + 2) rfl
        (TopPair.singularHomologyMap ς R (d + 3)
          ((singularHomologyDiskBoundaryPairIso R (d + 3)).inv 1)) =
        SSet.homologyMap (TopCat.toSSet.map (GenLoop.diskBoundaryMap r)) R (d + 2)
          (sphereClass d) := by
      have h3 := ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality R ς (d + 3)
        (d + 2)) ((singularHomologyDiskBoundaryPairIso R (d + 3)).inv 1)
      have h4 := ConcreteCategory.congr_hom
        (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ R (d + 2)) (1 : ℤ)
      exact h3.symm.trans (congrArg (SSet.homologyMap (TopCat.toSSet.map
        (GenLoop.diskBoundaryMap r)) R (d + 2)) h4)
    have h5 (g : TopCat.diskBoundary.{0} (d + 3) ⟶ (polePair d).snd) :
        SSet.homologyMap (TopCat.toSSet.map g) R (d + 2) (sphereClass d) =
          (ε : ℤ) • HomotopyGroup.hurewiczIntHom (polePair d).snd (g (pole d)) (d + 1)
            (.ofMul (HomotopyGroup.mapHom g.hom rfl (fundamentalClass d))) := by
      have h6 := hε (polePair d).snd (g (pole d)) (GenLoop.map g.hom rfl (fundamentalLoop d))
      rw [GenLoop.diskBoundaryMap_map g rfl, diskBoundaryMap_fundamentalLoop, Category.id_comp]
        at h6
      exact h6
    have h7 := ConcreteCategory.congr_hom
      (RelativeSuspension.singularHomologyπ_suspension_δ {pole d} R (d + 2)) (sphereClass d)
    refine h2.trans (Eq.trans ?_ h7.symm)
    refine (hε _ _ r).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· - ·) (h5 (RelativeSuspension.topBase {pole d}))
      (h5 (RelativeSuspension.botBase {pole d}))).symm
    refine Eq.trans (congrArg ((ε : ℤ) • ·) ?_) (zsmul_sub _ _ (ε : ℤ))
    refine (congrArg (fun a ↦ HomotopyGroup.hurewiczIntHom (polePair d).snd _ (d + 1)
      (Additive.ofMul a)) hr).trans ?_
    rw [endsClass, ofMul_mul, ofMul_inv, map_add, map_neg, neg_add_eq_sub]
    exact congrArg (_ - ·)
      (HomotopyGroup.hurewiczIntHom_homotopyGroupTransport (n := d + 1) (polePath d) _)

/-- **The boundary formula for values on suspensions.** Let `φ : Hₙ₊₁(I × W, V) → πₙ(Z)`,
`V = ∂I × W ∪ I × Q`, be a homomorphism whose value on a map of pairs `ς` from `(Dⁿ⁺¹, Sⁿ)` is the
class of `h ∘ ς`, where `h : V → Z`. For a map `α : Sⁿ → W` with a point in `Q` the value of `φ` on
the suspension of the class of `α` is `[h ∘ i₁ ∘ α] - [h ∘ i₀ ∘ α]`. -/
theorem pairValue_suspension_sphere {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
    (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) {W : TopCat.{0}} {Q : Set W}
    (h : C((RelativeSuspension.pair Q).snd, Z))
    (φ : ((RelativeSuspension.pair Q).singularHomology (ModuleCat.of ℤ ℤ) (d + 3) :
      ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Z z₀))
    (hφ : ∀ ς : diskBoundaryPair.{0} (d + 3) ⟶ RelativeSuspension.pair Q,
      φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3)
        ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
      .ofMul (sphereValue hZ z₀ (.mk (h.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2)))))))
    (α : TopCat.diskBoundary.{0} (d + 3) ⟶ W) (hα : α (pole d) ∈ Q) :
    φ (RelativeSuspension.suspension Q (ModuleCat.of ℤ ℤ) (d + 2)
      ((TopPair.ofSubset Q).singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 2)
        (SSet.homologyMap (TopCat.toSSet.map α) (ModuleCat.of ℤ ℤ) (d + 2) (sphereClass d)))) =
      .ofMul (sphereValue hZ z₀ (.mk (h.comp
        ((RelativeSuspension.topBase Q).hom.comp (α.hom.comp (sphereToBoundary d)))))) -
      .ofMul (sphereValue hZ z₀ (.mk (h.comp
        ((RelativeSuspension.botBase Q).hom.comp (α.hom.comp (sphereToBoundary d)))))) := by
  let R := ModuleCat.of ℤ ℤ
  have hm : MapsTo α {pole d} Q := by rintro _ rfl; exact hα
  let A := RelativeSuspension.pairMap α hm
  obtain ⟨ς, h1, h2⟩ := exists_disk_suspension_sphere d
  have h3 : (TopPair.ofSubset Q).singularHomologyπ R (d + 2)
      (SSet.homologyMap (TopCat.toSSet.map α) R (d + 2) (sphereClass d)) =
      TopPair.singularHomologyMap (RelativeSuspension.subsetMap α hm) R (d + 2)
        ((TopPair.ofSubset {pole d}).singularHomologyπ R (d + 2) (sphereClass d)) :=
    ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
      (RelativeSuspension.subsetMap α hm) R (d + 2)) (sphereClass d)
  have h4 := ConcreteCategory.congr_hom (RelativeSuspension.suspension_naturality R α hm (d + 2))
    ((TopPair.ofSubset {pole d}).singularHomologyπ R (d + 2) (sphereClass d))
  have h5 : φ (TopPair.singularHomologyMap A R (d + 3) (TopPair.singularHomologyMap ς R (d + 3)
      ((singularHomologyDiskBoundaryPairIso R (d + 3)).inv 1))) =
      .ofMul (sphereValue hZ z₀ (.mapRight (h.comp (TopPair.Hom.snd A).hom)
        (HomotopyGroup.toFreeSphere (endsClass d)))) := by
    have h6 := hφ (ς ≫ A)
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h6
    rw [h6, ← h1]
    rfl
  rw [h3]
  refine (congrArg φ h4).trans ?_
  refine (congrArg (fun x ↦ φ (TopPair.singularHomologyMap A R (d + 3) x)) h2.symm).trans ?_
  exact h5.trans (sphereValue_endsClass d hZ z₀ _)

end TopComb.SimpleTarget

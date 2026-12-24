module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
public import TopComb.KTheory.EquivariantThom.ThomIsomorphism

/-!
# The Thom isomorphism for complex representations

A complex representation `V` of a finite group `G` on a normed space has an invariant inner product,
the average of the inner products `⟪g x, g y⟫` for a fixed inner product
(`TopComb.EquivariantThom.UnitaryModel`). The identity is a `G`-homeomorphism between the two
one-point compactifications. This gives the Bott class `b_V ∈ K_G(S^V)`
(`TopComb.EquivariantThom.complexBottK`) and the Thom isomorphism `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)`
(`TopComb.EquivariantThom.complexThom`) for all complex representations. It is the external product
with `b_V` (`TopComb.EquivariantThom.pull_complexThom`), and the restriction of `b_V` to the origin
is `λ₋₁(V)` (`TopComb.EquivariantThom.pull_origin_complexBottK`,
`TopComb.EquivariantThom.reducedKMap_zeroSection_complexThom`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Module

universe u v

namespace TopComb.EquivariantThom

open BurnsideRing PointedGSpace ExteriorCharacters

variable {G : Type u} [Group G]

/-- The space of a complex representation, with a `G`-invariant inner product. -/
def UnitaryModel (V : ComplexRep G) : Type := V

namespace UnitaryModel

variable (V : ComplexRep G)

instance : AddCommGroup (UnitaryModel V) := inferInstanceAs (AddCommGroup V)

instance : Module ℂ (UnitaryModel V) := inferInstanceAs (Module ℂ V)

instance : FiniteDimensional ℂ (UnitaryModel V) := inferInstanceAs (FiniteDimensional ℂ V)

instance : DistribMulAction G (UnitaryModel V) := inferInstanceAs (DistribMulAction G V)

instance : SMulCommClass G ℂ (UnitaryModel V) := inferInstanceAs (SMulCommClass G ℂ V)

variable [Finite G]

attribute [local instance] Fintype.ofFinite

/-- The linear map `x ↦ (g x)_g` into a sum of copies of a hermitian space. -/
def orbitMap : UnitaryModel V →ₗ[ℂ]
    PiLp 2 fun _ : G ↦ EuclideanSpace ℂ (Fin (finrank ℂ (UnitaryModel V))) where
  toFun x := WithLp.toLp 2 fun g ↦
    WithLp.toLp 2 ((finBasis ℂ (UnitaryModel V)).equivFun (g • x))
  map_add' x y := by
    ext g i
    simp
  map_smul' c x := by
    ext g i
    simp [smul_comm g c x]

omit [Finite G] in
theorem orbitMap_apply (x : UnitaryModel V) (g : G) : (orbitMap V x).ofLp g =
    WithLp.toLp 2 ((finBasis ℂ (UnitaryModel V)).equivFun (g • x)) := rfl

omit [Finite G] in
theorem orbitMap_injective : Function.Injective (orbitMap V) := fun x y h ↦ by
  have h1 := congrArg (fun z ↦ (z.ofLp (1 : G)).ofLp) h
  have h2 : (finBasis ℂ (UnitaryModel V)).equivFun ((1 : G) • x) =
      (finBasis ℂ (UnitaryModel V)).equivFun ((1 : G) • y) := h1
  rwa [one_smul, one_smul, (finBasis ℂ (UnitaryModel V)).equivFun.injective.eq_iff] at h2

instance : NormedAddCommGroup (UnitaryModel V) :=
  NormedAddCommGroup.induced _ _ (orbitMap V) (orbitMap_injective V)

instance : InnerProductSpace ℂ (UnitaryModel V) := InnerProductSpace.induced (orbitMap V)

theorem norm_eq (x : UnitaryModel V) : ‖x‖ = ‖orbitMap V x‖ := rfl

theorem norm_smul_rep (g : G) (x : UnitaryModel V) : ‖g • x‖ = ‖x‖ := by
  rw [norm_eq, norm_eq, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  rw [orbitMap_apply, orbitMap_apply, Equiv.coe_mulRight, mul_smul]

instance : IsIsometricSMul G (UnitaryModel V) := ⟨fun g ↦
  AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom (UnitaryModel V) g)
    (norm_smul_rep V g)⟩

/-- The model as a complex representation. -/
def rep : ComplexRep G := ⟨UnitaryModel V⟩

/-- The identity as a linear isomorphism between the representation and its model. -/
def equiv : V ≃ₗ[ℂ] rep V := LinearEquiv.refl ℂ (UnitaryModel V)

theorem equiv_smul (g : G) (x : V) : equiv V (g • x) = g • equiv V x := rfl

/-- The `G`-homeomorphism between the one-point compactifications. -/
def sphereMap : OnePoint V →[G] OnePoint (UnitaryModel V) where
  toFun := OnePoint.map (equiv V)
  map_smul' g x := by
    cases x with
    | infty => rfl
    | coe x => rfl

theorem continuous_sphereMap : Continuous (sphereMap V) :=
  ((equiv V).toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous

end UnitaryModel

variable [Finite G] (V : ComplexRep G)

/-- **The Bott class** `b_V` of a complex representation `V` in `K_G(S^V)`. -/
def complexBottK : ContinuousK G (OnePoint V) :=
  pullContinuousK (UnitaryModel.sphereMap V) (UnitaryModel.continuous_sphereMap V)
    (repBottK G (UnitaryModel V))

/-- The restriction of the Bott class to the point at infinity is zero. -/
theorem pull_infty_complexBottK (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constInfty V X) continuous_const (complexBottK V) = 0 :=
  (pullContinuousK_comp (constInfty V X) continuous_const (UnitaryModel.sphereMap V)
    (UnitaryModel.continuous_sphereMap V) _).symm.trans
      (pull_infty_repBottK (V := UnitaryModel V) X)

/-- **The Euler class.** The restriction of the Bott class `b_V` to the origin is
`λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`. -/
theorem pull_origin_complexBottK (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constZero V X) continuous_const (complexBottK V) =
      productBundleK G X (lambda (FDRep.of (Representation.ofDistribMulAction ℂ G V))) :=
  (pullContinuousK_comp (constZero V X) continuous_const (UnitaryModel.sphereMap V)
    (UnitaryModel.continuous_sphereMap V) _).symm.trans
      (pull_origin_repBottK (V := UnitaryModel V) X)

variable {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)

/-- The isomorphism `K̃_G(S^W ∧ Y) ≅ K̃_G(S^V ∧ Y)` for the unitary model `W` of `V`. -/
def modelK (Y : PointedGSpace.{v} G) :
    reducedContinuousK ((suspension (UnitaryModel V)).obj Y) ≃ₗ[repRing ℂ G]
      reducedContinuousK ((suspension V).obj Y) :=
  reducedKEquiv (suspensionCongr (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) Y)
    (suspensionCongr (UnitaryModel.equiv V).symm (fun _ _ ↦ rfl) Y)
    (Smash.map_ext fun s y ↦ by cases s <;> rfl) (Smash.map_ext fun s y ↦ by cases s <;> rfl)

/-- **The Thom isomorphism** `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` for a complex representation `V` of a finite
group `G` and a pointed compact Hausdorff `G`-space `Y`. -/
def complexThom : reducedContinuousK Y ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension V).obj Y) :=
  (thomEquiv (UnitaryModel V) hY).trans (modelK V Y)

/-- The Thom isomorphism is the external product with the Bott class: the pullback of the image of
`y` to `Y × S^V` is `y × b_V`. -/
theorem pull_complexThom (y : reducedContinuousK Y) :
    pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (complexThom V hY y).1 =
      pullContinuousK (baseFst G Y (OnePoint V)) continuous_baseFst y.1 *
        pullContinuousK (baseSnd G Y (OnePoint V)) continuous_baseSnd (complexBottK V) := by
  let k : Y × OnePoint V →[G] Y × OnePoint (UnitaryModel V) :=
    ⟨fun p ↦ (p.1, UnitaryModel.sphereMap V p.2),
      fun g p ↦ Prod.ext rfl ((UnitaryModel.sphereMap V).map_smul g p.2)⟩
  have hk : Continuous k :=
    continuous_fst.prodMk ((UnitaryModel.continuous_sphereMap V).comp continuous_snd)
  let c := suspensionCongr (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) Y
  have h1 : (underlyingHom c).comp (repQuot V Y) = (repQuot (UnitaryModel V) Y).comp k :=
    MulActionHom.ext fun p ↦ rfl
  have h2 := congrArg (pullContinuousK k hk) (pull_thomEquiv (UnitaryModel V) hY y)
  rw [← pullContinuousK_comp, thomProd_apply, map_mul] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · refine (pullContinuousK_comp (repQuot V Y) (continuous_repQuot V Y) (underlyingHom c)
      (continuous_underlyingHom c) _).symm.trans ?_
    simp only [h1]
    rfl
  · congr 1
    · exact (pullContinuousK_comp k hk (baseFst G Y (OnePoint (UnitaryModel V)))
        continuous_baseFst y.1).symm
    · refine (pullContinuousK_comp k hk (baseSnd G Y (OnePoint (UnitaryModel V)))
        continuous_baseSnd _).symm.trans ?_
      exact pullContinuousK_comp (baseSnd G Y (OnePoint V)) continuous_baseSnd
        (UnitaryModel.sphereMap V) (UnitaryModel.continuous_sphereMap V) _

/-- The Thom isomorphisms are natural. -/
theorem complexThom_natural {Y' : PointedGSpace.{v} G} (hY' : IsCompactT2 Y') (f : Y ⟶ Y')
    (y : reducedContinuousK Y') : complexThom V hY (reducedKMap f y) =
      reducedKMap ((suspension V).map f) (complexThom V hY' y) := by
  have h : suspensionCongr (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) Y ≫
      (suspension (UnitaryModel V)).map f = (suspension V).map f ≫
        suspensionCongr (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) Y' :=
    Smash.map_ext fun _ _ ↦ rfl
  have h1 := congrArg (modelK V Y) (thomEquiv_natural (UnitaryModel V) hY hY' f y)
  refine h1.trans ((LinearMap.congr_fun (reducedKMap_comp _ _) _).symm.trans ?_)
  exact (congrArg (reducedKMap · _) h).trans (LinearMap.congr_fun (reducedKMap_comp _ _) _)

include hY in
variable {V} in
/-- The pullback `K̃_G(S^V ∧ Y) → K_G(Y × S^V)` is injective. -/
theorem pull_repQuot_complex_injective {z z' : reducedContinuousK ((suspension V).obj Y)}
    (h : pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 =
      pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z'.1) : z = z' :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := ⟨fun g ↦
    (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩
  pull_repQuot_injective hY h

/-- **The Euler class.** The composition of the Thom isomorphism with the restriction along the
inclusion `Y → S^V ∧ Y`, `y ↦ 0 ∧ y`, is the multiplication with `λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`. -/
theorem reducedKMap_zeroSection_complexThom (y : reducedContinuousK Y) :
    reducedKMap (zeroSection V Y) (complexThom V hY y) =
      lambda (FDRep.of (Representation.ofDistribMulAction ℂ G V)) • y := by
  have h : zeroSection V Y ≫ suspensionCongr (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) Y =
      zeroSection (UnitaryModel V) Y := Subtype.ext (EquivariantMap.ext fun _ ↦ rfl)
  refine (LinearMap.congr_fun (reducedKMap_comp _ _) _).symm.trans ?_
  exact (congrArg (reducedKMap · _) h).trans
    (reducedKMap_zeroSection_thomEquiv (UnitaryModel V) hY y)

end TopComb.EquivariantThom

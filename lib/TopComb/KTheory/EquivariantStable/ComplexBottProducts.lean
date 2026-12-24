module

public import TopComb.KTheory.EquivariantStable.BottProducts
public import TopComb.KTheory.EquivariantThom.ComplexRepresentations
public import TopComb.KTheory.EquivariantThom.DegreeThom

/-!
# Composition of the Thom isomorphisms

Let `V` be a complex representation of a finite group `G`, and let `Y` be a pointed compact
Hausdorff `G`-space. The Thom isomorphism `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` is
`TopComb.EquivariantThom.complexThom`.

* `TopComb.EquivariantStable.pull_linSphereHom_complexBottK`: `e^* b_V = b_U` for a linear
  isomorphism `e : U → V` of representations.
* `TopComb.EquivariantStable.resK_complexBottK`: `b_V` is compatible with homomorphisms of groups.
* `TopComb.EquivariantStable.pull_sphereSumHom_complexBottK`: `b_{U ⊕ V} = b_V × b_U` on
  `S^V × S^U`.
* `TopComb.EquivariantStable.complexThom_congr`: the Thom isomorphisms of `U` and `V` correspond to
  each other under the homeomorphism `S^U ∧ Y ≅ S^V ∧ Y`.
* `TopComb.EquivariantStable.complexThom_prod`: the composite of the Thom isomorphisms of `V` and of
  `U` is the Thom isomorphism of `U ⊕ V` under the homeomorphism `S^U ∧ S^V ∧ Y ≅ S^{U ⊕ V} ∧ Y`.

These are the properties of the suspension isomorphisms of a stable equivariant theory; see T. tom
Dieck, *Transformation Groups*, de Gruyter 1987, II (6.8), pp. 144–145, and IV, Section 10, p. 291.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Module
open scoped OnePoint

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

universe u u' v

variable {G : Type u} [Group G]

/-! ### The Bott classes of complex representations -/

section Bott

variable [Finite G]

theorem complexBottK_eq (V : ComplexRep G) : complexBottK V =
    pullContinuousK (linSphereHom (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V))
      (continuous_linSphereHom _ _) (repBottK G (UnitaryModel V)) := rfl

/-- **Naturality of the Bott classes for linear isomorphisms** `e : U → V` of complex
representations: `e^* b_V = b_U`. -/
theorem pull_linSphereHom_complexBottK {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) :
    pullContinuousK (linSphereHom e he) (continuous_linSphereHom e he) (complexBottK V) =
      complexBottK U := by
  let e' : UnitaryModel U ≃ₗ[ℂ] UnitaryModel V := e
  have he' : ∀ (g : G) u, e' (g • u) = g • e' u := he
  rw [complexBottK_eq, complexBottK_eq, ← pull_linSphereHom_repBottK e' he']
  exact pull_square (fun x ↦ by cases x <;> rfl) _

/-- **The Bott classes are multiplicative**: the pullback of `b_{U ⊕ V}` to `S^V × S^U` is
`b_V × b_U`. -/
theorem pull_sphereSumHom_complexBottK (U V : ComplexRep G) :
    pullContinuousK (sphereSumHom (G := G) (LinearEquiv.refl ℂ (U × V)) fun _ _ ↦ rfl)
      (continuous_sphereSumHom _ _) (complexBottK (U.prod V)) =
        pullContinuousK (baseFst G (OnePoint V) (OnePoint U)) continuous_baseFst (complexBottK V) *
          pullContinuousK (baseSnd G (OnePoint V) (OnePoint U)) continuous_baseSnd
            (complexBottK U) := by
  let φ : (UnitaryModel U × UnitaryModel V) ≃ₗ[ℂ] UnitaryModel (U.prod V) :=
    LinearEquiv.refl ℂ (U × V)
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  let i : OnePoint V × OnePoint U →[G] OnePoint (UnitaryModel V) × OnePoint (UnitaryModel U) :=
    ⟨fun p ↦ (UnitaryModel.sphereMap V p.1, UnitaryModel.sphereMap U p.2), fun g p ↦
      Prod.ext ((UnitaryModel.sphereMap V).map_smul g p.1)
        ((UnitaryModel.sphereMap U).map_smul g p.2)⟩
  have hi : Continuous i := ((UnitaryModel.continuous_sphereMap V).comp continuous_fst).prodMk
    ((UnitaryModel.continuous_sphereMap U).comp continuous_snd)
  have h := congrArg (pullContinuousK i hi) (pull_sphereSumHom_repBottK φ hφ)
  rw [map_mul] at h
  refine Eq.trans ?_ (h.trans (congrArg₂ (· * ·) ?_ ?_))
  · refine pull_square (Z := OnePoint (UnitaryModel (U.prod V))) (fun p ↦ ?_) _
    obtain ⟨p, q⟩ := p
    cases p <;> cases q <;> rfl
  · exact pull_square (by exact fun _ ↦ rfl) _
  · exact pull_square (by exact fun _ ↦ rfl) _

end Bott

/-! ### Homomorphisms of groups -/

section Restriction

variable {H : Type u'} [Group H] (φ : H →* G)

/-- A complex representation of `G` as a representation of `H` along a homomorphism `H → G`. -/
def resRep (V : ComplexRep G) : ComplexRep H :=
  letI : DistribMulAction H V := DistribMulAction.compHom V φ
  haveI : SMulCommClass H ℂ V := ⟨fun h c v ↦ smul_comm (φ h) c v⟩
  ⟨V⟩

/-- The identity of `S^V` as a map which is equivariant along `H → G`. -/
def resSphereHom (V : ComplexRep G) : OnePoint (resRep φ V) →ₑ[φ] OnePoint V :=
  ⟨fun x ↦ x, fun _ _ ↦ rfl⟩

theorem continuous_resSphereHom (V : ComplexRep G) : Continuous (resSphereHom φ V) := continuous_id

/-- The unitary model of a representation of `G`, as a unitary representation of `H`. -/
def ResModel (V : ComplexRep G) (_φ : H →* G) : Type := UnitaryModel V

variable [Finite G] [Finite H]

namespace ResModel

variable (V : ComplexRep G)

instance : NormedAddCommGroup (ResModel V φ) :=
  inferInstanceAs (NormedAddCommGroup (UnitaryModel V))

instance : InnerProductSpace ℂ (ResModel V φ) :=
  inferInstanceAs (InnerProductSpace ℂ (UnitaryModel V))

instance : FiniteDimensional ℂ (ResModel V φ) :=
  inferInstanceAs (FiniteDimensional ℂ (UnitaryModel V))

instance : DistribMulAction H (ResModel V φ) := DistribMulAction.compHom (UnitaryModel V) φ

instance : SMulCommClass H ℂ (ResModel V φ) :=
  ⟨fun h c v ↦ smul_comm (α := UnitaryModel V) (φ h) c v⟩

instance : IsIsometricSMul H (ResModel V φ) := ⟨fun h ↦ isometry_smul (UnitaryModel V) (φ h)⟩

end ResModel

/-- **The Bott classes are compatible with homomorphisms of groups** `H → G`. For a subgroup `H` of
`G` this is the restriction from `G` to `H`. -/
theorem resK_complexBottK (V : ComplexRep G) :
    resK (resSphereHom φ V) (continuous_resSphereHom φ V) (complexBottK V) =
      complexBottK (resRep φ V) := by
  let e : ResModel V φ ≃ₗᵢ[ℂ] UnitaryModel V := LinearIsometryEquiv.refl ℂ (UnitaryModel V)
  have he : ∀ (h : H) v, e (h • v) = φ h • e v := fun _ _ ↦ rfl
  let e' : UnitaryModel (resRep φ V) ≃ₗ[ℂ] ResModel V φ := LinearEquiv.refl ℂ V
  have he' : ∀ (h : H) v, e' (h • v) = h • e' v := fun _ _ ↦ rfl
  let k : OnePoint (resRep φ V) →ₑ[φ] OnePoint (UnitaryModel V) :=
    ⟨fun x ↦ UnitaryModel.sphereMap V (resSphereHom φ V x), fun h x ↦ by
      rw [map_smulₛₗ, map_smul]⟩
  have hk : Continuous k := UnitaryModel.continuous_sphereMap V
  let j : OnePoint (UnitaryModel (resRep φ V)) →ₑ[φ] OnePoint (UnitaryModel V) :=
    ⟨fun x ↦ isoSphereHom e he (linSphereHom e' he' x), fun h x ↦ by rw [map_smul, map_smulₛₗ]⟩
  have hj : Continuous j := (continuous_isoSphereMap e).comp (continuous_linSphereHom e' he')
  refine (resK_pullContinuousK (resSphereHom φ V) (continuous_resSphereHom φ V)
    (UnitaryModel.sphereMap V) (UnitaryModel.continuous_sphereMap V) k hk (fun _ ↦ rfl) _).trans ?_
  have h1 := pullContinuousK_resK (isoSphereHom e he) (continuous_isoSphereMap e)
    (linSphereHom e' he') (continuous_linSphereHom e' he') j hj (fun _ ↦ rfl)
    (repBottK G (UnitaryModel V))
  rw [resK_repBottK, pull_linSphereHom_repBottK] at h1
  rw [complexBottK, h1]
  exact (pullContinuousK_resK j hj (UnitaryModel.sphereMap (resRep φ V))
    (UnitaryModel.continuous_sphereMap (resRep φ V)) k hk (fun x ↦ by cases x <;> rfl) _).symm

end Restriction

/-! ### External products with the Bott classes -/

section Product

variable [Finite G]

/-- The external product `a ↦ a × b_V`, `K_G(X) → K_G(X × S^V)`, for a complex representation. -/
def complexProd (V : ComplexRep G) (X : Type v) [TopologicalSpace X] [MulAction G X]
    (a : ContinuousK G X) : ContinuousK G (X × OnePoint V) :=
  pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a *
    pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd (complexBottK V)

variable (V : ComplexRep G) {X : Type v} [TopologicalSpace X] [MulAction G X]

theorem complexProd_injective [CompactSpace X] : Function.Injective (complexProd V X) := by
  let i : X × OnePoint (UnitaryModel V) →[G] X × OnePoint V :=
    ⟨fun p ↦ (p.1, linSphereHom (UnitaryModel.equiv V).symm (fun _ _ ↦ rfl) p.2), fun g p ↦
      Prod.ext rfl ((linSphereHom (UnitaryModel.equiv V).symm _).map_smul g p.2)⟩
  have hi : Continuous i :=
    continuous_fst.prodMk ((continuous_linSphereHom _ _).comp continuous_snd)
  have h (a : ContinuousK G X) :
      pullContinuousK i hi (complexProd V X a) = thomProd G (UnitaryModel V) X a := by
    rw [complexProd, map_mul, thomProd_apply]
    refine congrArg₂ (· * ·) (pull_pull (by exact fun _ ↦ rfl) _) ?_
    refine (pullContinuousK_comp _ _ _ _ _).symm.trans (pull_pull (fun p ↦ ?_) _)
    obtain ⟨p, q⟩ := p
    cases q <;> rfl
  intro a a' haa'
  exact thomProd_injective (UnitaryModel V) ((h a).symm.trans ((congrArg _ haa').trans (h a')))

/-- The external product is natural. -/
theorem pull_prodMap_complexProd {X' : Type*} [TopologicalSpace X'] [MulAction G X'] (f : X' →[G] X)
    (hf : Continuous f) (a : ContinuousK G X) :
    pullContinuousK (prodMap (OnePoint V) f) (continuous_prodMap f hf) (complexProd V X a) =
      complexProd V X' (pullContinuousK f hf a) := by
  rw [complexProd, complexProd, map_mul]
  exact congrArg₂ (· * ·) (pull_square (by exact fun _ ↦ rfl) _)
    (pull_pull (by exact fun _ ↦ rfl) _)

end Product

/-! ### The Thom isomorphisms -/

section Thom

variable {Y : PointedGSpace.{v} G}

theorem isCompactT2_complexSuspension (V : ComplexRep G) (hY : IsCompactT2 Y) :
    IsCompactT2 ((suspension V).obj Y) :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := ⟨fun g ↦
    (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩
  isCompactT2_repSuspension V hY

variable [Finite G] (hY : IsCompactT2 Y)

/-- The Thom isomorphism is determined by the external product with the Bott class. -/
theorem complexThom_eq_iff (V : ComplexRep G) (y : reducedContinuousK Y) (z) :
    complexThom V hY y = z ↔
      complexProd V Y y.1 = pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 :=
  ⟨fun h ↦ by rw [← h, pull_complexThom]; rfl, fun h ↦ pull_repQuot_complex_injective hY
    ((pull_complexThom V hY y).trans h)⟩

/-- **The Thom isomorphisms are natural for linear isomorphisms** `e : U → V` of representations:
the homeomorphism `S^U ∧ Y ≅ S^V ∧ Y` maps the Thom isomorphism of `V` to the one of `U`. -/
theorem complexThom_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (y : reducedContinuousK Y) :
    reducedKMap (suspensionCongr e he Y) (complexThom V hY y) = complexThom U hY y := by
  refine ((complexThom_eq_iff hY U y _).2 ?_).symm
  let i : Y × OnePoint U →[G] Y × OnePoint V :=
    ⟨fun p ↦ (p.1, linSphereHom e he p.2), fun g p ↦
      Prod.ext rfl ((linSphereHom e he).map_smul g p.2)⟩
  have hi : Continuous i :=
    continuous_fst.prodMk ((continuous_linSphereHom e he).comp continuous_snd)
  have h := congrArg (pullContinuousK i hi) (pull_complexThom V hY y)
  rw [map_mul] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine congrArg₂ (· * ·) (pull_pull (by exact fun _ ↦ rfl) _).symm ?_
    rw [← pull_linSphereHom_complexBottK e he]
    exact pull_square (by exact fun _ ↦ rfl) _
  · exact pull_square (g' := underlyingHom (suspensionCongr e he Y))
      (hg' := continuous_underlyingHom _) (by exact fun _ ↦ rfl) _

variable (U V : ComplexRep G)

/-- The quotient map `(Y × S^V) × S^U → S^U ∧ S^V ∧ Y`. -/
def doubleQuot (Y : PointedGSpace.{v} G) :
    (Y × OnePoint V) × OnePoint U →[G] (suspension U).obj ((suspension V).obj Y) :=
  (repQuot U ((suspension V).obj Y)).comp (prodMap (OnePoint U) (repQuot V Y))

omit [Finite G] in
theorem continuous_doubleQuot (Y : PointedGSpace.{v} G) : Continuous (doubleQuot U V Y) :=
  (continuous_repQuot U _).comp (continuous_prodMap (repQuot V Y) (continuous_repQuot V Y))

/-- The composite of two Thom isomorphisms is the external product with both Bott classes. -/
theorem pull_doubleQuot_complexThom (y : reducedContinuousK Y) :
    pullContinuousK (doubleQuot U V Y) (continuous_doubleQuot U V Y)
      (complexThom U (isCompactT2_complexSuspension V hY) (complexThom V hY y)).1 =
        complexProd U (Y × OnePoint V) (complexProd V Y y.1) := by
  refine (pullContinuousK_comp (prodMap (OnePoint U) (repQuot V Y))
    (continuous_prodMap (repQuot V Y)
    (continuous_repQuot V Y)) (repQuot U _) (continuous_repQuot U _) _).trans ?_
  rw [pull_complexThom]
  refine (pull_prodMap_complexProd U (repQuot V Y) (continuous_repQuot V Y) _).trans ?_
  rw [pull_complexThom]
  rfl

include hY in
/-- The pullback `K̃_G(S^U ∧ S^V ∧ Y) → K_G((Y × S^V) × S^U)` is injective. -/
theorem eq_of_pull_doubleQuot
    {z z' : reducedContinuousK ((suspension U).obj ((suspension V).obj Y))}
    (h : pullContinuousK (doubleQuot U V Y) (continuous_doubleQuot U V Y) z.1 =
      pullContinuousK (doubleQuot U V Y) (continuous_doubleQuot U V Y) z'.1) : z = z' := by
  have hV := isCompactT2_complexSuspension V hY
  have := hY.compactSpace
  obtain ⟨w, rfl⟩ := (complexThom U hV).surjective z
  obtain ⟨w', rfl⟩ := (complexThom U hV).surjective z'
  obtain ⟨y, rfl⟩ := (complexThom V hY).surjective w
  obtain ⟨y', rfl⟩ := (complexThom V hY).surjective w'
  rw [pull_doubleQuot_complexThom, pull_doubleQuot_complexThom] at h
  rw [Subtype.ext (complexProd_injective V (complexProd_injective U h))]

/-- **The composition of the Thom isomorphisms**: under the homeomorphism
`S^U ∧ S^V ∧ Y ≅ S^{U ⊕ V} ∧ Y` the Thom isomorphism of `U ⊕ V` is the composite of the Thom
isomorphisms of `V` and of `U`. -/
theorem complexThom_prod (y : reducedContinuousK Y) :
    reducedKMap (suspensionProd U V Y) (complexThom (U.prod V) hY y) =
      complexThom U (isCompactT2_complexSuspension V hY) (complexThom V hY y) := by
  refine eq_of_pull_doubleQuot hY U V ?_
  rw [pull_doubleQuot_complexThom]
  let μ := sphereSumHom (G := G) (LinearEquiv.refl ℂ (U × V)) fun _ _ ↦ rfl
  have hμ : Continuous μ := continuous_sphereSumHom _ _
  let i : (Y × OnePoint V) × OnePoint U →[G] Y × OnePoint (U.prod V) :=
    ⟨fun p ↦ (p.1.1, μ (p.1.2, p.2)), fun g p ↦ Prod.ext rfl (μ.map_smul g (p.1.2, p.2))⟩
  have hi : Continuous i := (continuous_fst.comp continuous_fst).prodMk
    (hμ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  refine (pull_square (g := underlyingHom (suspensionProd U V Y))
    (hg := continuous_underlyingHom _) (f' := i) (hf' := hi) (g' := repQuot (U.prod V) Y)
    (hg' := continuous_repQuot _ Y)
    (fun p ↦ sphereSumHomeomorph_mk Y.smul_pt _ p.2 p.1.2 p.1.1) _).trans ?_
  refine (congrArg (pullContinuousK i hi) (pull_complexThom (U.prod V) hY y)).trans ?_
  rw [map_mul, complexProd, complexProd, map_mul, mul_assoc]
  refine congrArg₂ (· * ·) (pull_square (by exact fun _ ↦ rfl) _) ?_
  let j : (Y × OnePoint V) × OnePoint U →[G] OnePoint V × OnePoint U :=
    ⟨fun p ↦ (p.1.2, p.2), fun _ _ ↦ rfl⟩
  have hj : Continuous j := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have h2 := congrArg (pullContinuousK j hj) (pull_sphereSumHom_complexBottK U V)
  rw [map_mul] at h2
  refine Eq.trans ?_ (h2.trans (congrArg₂ (· * ·) ?_ ?_))
  · exact pull_square (by exact fun _ ↦ rfl) _
  · exact pull_square (by exact fun _ ↦ rfl) _
  · exact pull_pull (by exact fun _ ↦ rfl) _

end Thom

end TopComb.EquivariantStable

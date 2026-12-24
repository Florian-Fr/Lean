module

public import TopComb.EquivariantHomotopy.StableLocalization.CohomologyTheory
public import TopComb.KTheory.EquivariantStable.DegreeSuspensions

/-!
# Equivariant K-theory as a stable equivariant cohomology theory

Let `G` be a finite group. The groups `K̃_G^m(X)`, `m ∈ ℤ`, of pointed compact Hausdorff `G`-spaces
form a stable equivariant cohomology theory in the sense of `TopComb.StableCohomologyTheory`, with
the grading group `R(G) × ℤ`: `h^{(r, m)}(X) = K̃_G^m(X) = K̃_G(S^{|m|} ∧ X)`. The element
`V ∈ R(G)` of a complex representation has the degree `(V, 0)`, and the suspension isomorphism
`h^a(X) ≅ h^{a+V}(S^V ∧ X)` is the Thom isomorphism.

* `TopComb.EquivariantStable.stableK`: the theory, for every class `C` of pointed compact Hausdorff
  `G`-spaces.

For the class of all pointed compact Hausdorff `G`-spaces see
`TopComb.EquivariantStable.compactK`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV, Section 10, p. 291, and II
(6.8), pp. 144–145.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

universe u v

variable {G : Type u} [Group G]

/-! ### The functors `K̃_G^{-n}` -/

section Functors

variable (C : ObjectProperty (PointedGSpace.{v} G))

/-- The functor `X ↦ K̃_G^{-n}(X) = K̃_G(Sⁿ ∧ X)`. -/
def suspendedK (n : ℕ) : C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{max 1 u v} where
  obj X := .of (reducedContinuousK ((suspension (TrivialRep G n)).obj X.unop.obj))
  map f := AddCommGrpCat.ofHom
    (reducedKMap ((suspension (TrivialRep G n)).map f.unop.hom)).toAddMonoidHom
  map_id X := by
    refine AddCommGrpCat.ext fun y ↦ ?_
    refine (congrArg (reducedKMap · y) ((suspension (TrivialRep G n)).map_id X.unop.obj)).trans ?_
    exact LinearMap.congr_fun (reducedKMap_id _) y
  map_comp f g := by
    refine AddCommGrpCat.ext fun y ↦ ?_
    refine (congrArg (reducedKMap · y)
      ((suspension (TrivialRep G n)).map_comp g.unop.hom f.unop.hom)).trans ?_
    exact LinearMap.congr_fun (reducedKMap_comp _ _) y

theorem suspendedK_map_apply (n : ℕ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (y) :
    (suspendedK C n).map f.op y = reducedKMap ((suspension (TrivialRep G n)).map f.hom) y := rfl

/-- The identification of the functors `K̃_G^{-n}` and `K̃_G^{-n'}` for `n = n'`. -/
def degreeShift {n n' : ℕ} (h : n = n') : suspendedK C n ⟶ suspendedK C n' :=
  eqToHom (congrArg (suspendedK C) h)

theorem degreeShift_rfl (n : ℕ) : degreeShift C (rfl : n = n) = 𝟙 _ := rfl

theorem degreeShift_comp {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') :
    degreeShift C h ≫ degreeShift C h' = degreeShift C (h.trans h') := eqToHom_trans _ _

instance {n n' : ℕ} (h : n = n') : IsIso (degreeShift C h) :=
  inferInstanceAs (IsIso (eqToHom _))

/-- Two identifications of the degrees can be composed. -/
theorem degreeShift_app_comp {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (X) :
    (degreeShift C h).app X ≫ (degreeShift C h').app X = (degreeShift C (h.trans h')).app X := by
  rw [← NatTrans.comp_app, degreeShift_comp]

end Functors

/-! ### The suspension maps -/

section Suspensions

variable {C : ObjectProperty (PointedGSpace.{v} G)}

/-- The suspension map `K̃_G^{-n-1}(X) → K̃_G^{-n}(S¹ ∧ X)`. -/
def lowerHom (n : ℕ) (X : C.FullSubcategory) (hX : C ((suspension (TrivialRep G 1)).obj X.obj)) :
    (suspendedK C (n + 1)).obj (.op X) ⟶ (suspendedK C n).obj (.op ⟨_, hX⟩) :=
  AddCommGrpCat.ofHom (lowerK n X.obj).toLinearMap.toAddMonoidHom

instance (n : ℕ) (X : C.FullSubcategory) (hX) : IsIso (lowerHom n X hX) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (lowerK n X.obj).bijective

theorem lowerHom_naturality (n : ℕ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (suspendedK C (n + 1)).map f.op ≫ lowerHom n X hX = lowerHom n Y hY ≫
      (suspendedK C n).map (Quiver.Hom.op (ObjectProperty.homMk
        ((suspension (TrivialRep G 1)).map f.hom) : (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) :=
  AddCommGrpCat.ext fun y ↦ lowerK_natural n f.hom y

variable [Finite G] (hC : ∀ X, C X → IsCompactT2 X)

/-- The suspension map `K̃_G^{-n}(X) → K̃_G^{-n-1}(S¹ ∧ X)`, the composite with the periodicity
isomorphism. -/
def raiseHom (n : ℕ) (X : C.FullSubcategory) (hX : C ((suspension (TrivialRep G 1)).obj X.obj)) :
    (suspendedK C n).obj (.op X) ⟶ (suspendedK C (n + 1)).obj (.op ⟨_, hX⟩) :=
  AddCommGrpCat.ofHom (raiseK n (hC _ X.property)).toLinearMap.toAddMonoidHom

instance (n : ℕ) (X : C.FullSubcategory) (hX) : IsIso (raiseHom hC n X hX) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (raiseK n (hC _ X.property)).bijective

theorem raiseHom_naturality (n : ℕ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (suspendedK C n).map f.op ≫ raiseHom hC n X hX = raiseHom hC n Y hY ≫
      (suspendedK C (n + 1)).map (Quiver.Hom.op (ObjectProperty.homMk
        ((suspension (TrivialRep G 1)).map f.hom) : (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) :=
  AddCommGrpCat.ext fun y ↦ raiseK_natural n (hC _ X.property) (hC _ Y.property) f.hom y

/-- The Thom isomorphism `K̃_G^{-n}(X) → K̃_G^{-n}(S^V ∧ X)`. -/
def thomHom (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)) :
    (suspendedK C n).obj (.op X) ⟶ (suspendedK C n).obj (.op ⟨_, hX⟩) :=
  AddCommGrpCat.ofHom (complexDegreeThom V n (hC _ X.property)).toLinearMap.toAddMonoidHom

instance (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) (hX) : IsIso (thomHom hC V n X hX) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (complexDegreeThom V n (hC _ X.property)).bijective

theorem thomHom_naturality (V : ComplexRep G) (n : ℕ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX)
    (hY) : (suspendedK C n).map f.op ≫ thomHom hC V n X hX = thomHom hC V n Y hY ≫
      (suspendedK C n).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) :=
  AddCommGrpCat.ext fun y ↦
    complexDegreeThom_natural V n (hC _ X.property) (hC _ Y.property) f.hom y

theorem thomHom_degreeShift (V : ComplexRep G) {n n' : ℕ} (h : n = n') (X : C.FullSubcategory)
    (hX) : thomHom hC V n X hX ≫ (degreeShift C h).app _ =
      (degreeShift C h).app _ ≫ thomHom hC V n' X hX := by
  subst h
  rw [degreeShift_rfl, NatTrans.id_app, NatTrans.id_app, Category.comp_id, Category.id_comp]

theorem thomHom_prod (U V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) (hV) (hU) (hUV) :
    thomHom hC V n X hV ≫ thomHom hC U n ⟨_, hV⟩ hU =
      thomHom hC (U.prod V) n X hUV ≫ (suspendedK C n).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hUV⟩)) :=
  AddCommGrpCat.ext fun y ↦ (complexDegreeThom_prod U V n (hC _ X.property) y).symm

theorem thomHom_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (n : ℕ) (X : C.FullSubcategory) (hU) (hV) :
    thomHom hC V n X hV ≫ (suspendedK C n).map (Quiver.Hom.op
      (ObjectProperty.homMk (suspensionCongr e he X.obj) :
        (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hV⟩)) = thomHom hC U n X hU :=
  AddCommGrpCat.ext fun y ↦ complexDegreeThom_congr n (hC _ X.property) e he y

theorem lowerHom_thomHom (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) (h1) (hV1) (hV) (h1V) :
    lowerHom n X h1 ≫ thomHom hC V n ⟨_, h1⟩ hV1 ≫ (suspendedK C n).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionTwist V X.obj) :
          (⟨_, h1V⟩ : C.FullSubcategory) ⟶ ⟨_, hV1⟩)) =
      thomHom hC V (n + 1) X hV ≫ lowerHom n ⟨_, hV⟩ h1V :=
  AddCommGrpCat.ext fun y ↦ complexDegreeThom_lowerK V n (hC _ X.property) y

theorem raiseHom_thomHom (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) (h1) (hV1) (hV) (h1V) :
    raiseHom hC n X h1 ≫ thomHom hC V (n + 1) ⟨_, h1⟩ hV1 ≫ (suspendedK C (n + 1)).map
        (Quiver.Hom.op (ObjectProperty.homMk (suspensionTwist V X.obj) :
          (⟨_, h1V⟩ : C.FullSubcategory) ⟶ ⟨_, hV1⟩)) =
      thomHom hC V n X hV ≫ raiseHom hC n ⟨_, hV⟩ h1V :=
  AddCommGrpCat.ext fun y ↦ complexDegreeThom_raiseK V n (hC _ X.property) y

/-! ### The suspension maps in the integral degrees -/

/-- **The suspension map** `σ : K̃_G^m(X) → K̃_G^{m+1}(S¹ ∧ X)`, `m ∈ ℤ`. For `m < 0` it comes from
the homeomorphism `Sⁿ ∧ S¹ ∧ X ≅ Sⁿ⁺¹ ∧ X`; for `m ≥ 0` it also contains the periodicity
isomorphism. -/
def integralSuspension : ∀ (m : ℤ) (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj)),
    (suspendedK C m.natAbs).obj (.op X) ⟶ (suspendedK C (m + 1).natAbs).obj (.op ⟨_, hX⟩)
  | .ofNat n, X, hX => raiseHom hC n X hX
  | .negSucc n, X, hX => lowerHom n X hX ≫ (degreeShift C (by omega)).app _

theorem isIso_integralSuspension (m : ℤ) (X : C.FullSubcategory) (hX) :
    IsIso (integralSuspension hC m X hX) := by
  cases m with
  | ofNat n => exact inferInstanceAs (IsIso (raiseHom hC n X hX))
  | negSucc n => exact inferInstanceAs (IsIso (lowerHom n X hX ≫ (degreeShift C _).app _))

theorem integralSuspension_naturality (m : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (suspendedK C m.natAbs).map f.op ≫ integralSuspension hC m X hX =
      integralSuspension hC m Y hY ≫ (suspendedK C (m + 1).natAbs).map
        (Quiver.Hom.op (ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom) :
          (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) := by
  cases m with
  | ofNat n => exact raiseHom_naturality hC n f hX hY
  | negSucc n =>
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (lowerHom_naturality n f hX hY)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (NatTrans.naturality _ _)

theorem integralSuspension_thomHom (V : ComplexRep G) (m : ℤ) (X : C.FullSubcategory) (h1) (hV1)
    (hV) (h1V) :
    integralSuspension hC m X h1 ≫ thomHom hC V (m + 1).natAbs ⟨_, h1⟩ hV1 ≫
        (suspendedK C (m + 1).natAbs).map (Quiver.Hom.op
          (ObjectProperty.homMk (suspensionTwist V X.obj) :
            (⟨_, h1V⟩ : C.FullSubcategory) ⟶ ⟨_, hV1⟩)) =
      thomHom hC V m.natAbs X hV ≫ integralSuspension hC m ⟨_, hV⟩ h1V := by
  cases m with
  | ofNat n => exact raiseHom_thomHom hC V n X h1 hV1 hV h1V
  | negSucc n =>
    have h := congrArg (· ≫ (degreeShift C (n := n) (n' := (Int.negSucc n + 1).natAbs)
      (by omega)).app _) (lowerHom_thomHom hC V n X h1 hV1 hV h1V)
    simp only [Category.assoc] at h
    rw [NatTrans.naturality, ← Category.assoc (thomHom hC V n _ _), thomHom_degreeShift,
      Category.assoc] at h
    refine Eq.trans ?_ h
    exact Category.assoc _ _ _

/-! ### Changes of the degree

The degrees of the composites in the axioms agree only up to equalities such as `m + 0 = m`. The
following statements contain the corresponding identifications. -/

theorem thomHom_naturality_shift (V : ComplexRep G) {n n₁ : ℕ} (e₁ : n = n₁)
    {X Y : C.FullSubcategory}
    (f : X ⟶ Y) (hX) (hY) :
    (suspendedK C n).map f.op ≫ thomHom hC V n X hX ≫ (degreeShift C e₁).app _ =
      (thomHom hC V n Y hY ≫ (degreeShift C e₁).app _) ≫ (suspendedK C n₁).map (Quiver.Hom.op
        (ObjectProperty.homMk ((suspension V).map f.hom) :
          (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) := by
  subst e₁
  simp only [degreeShift_rfl, NatTrans.id_app, Category.comp_id]
  exact thomHom_naturality hC V n f hX hY

theorem isIso_thomHom_shift (V : ComplexRep G) {n n₁ : ℕ} (e₁ : n = n₁) (X : C.FullSubcategory)
    (hX) : IsIso (thomHom hC V n X hX ≫ (degreeShift C e₁).app _) := inferInstance

theorem thomHom_prod_shift (U V : ComplexRep G) {n n₁ n₂ n₃ : ℕ} (e₁ : n = n₁) (e₂ : n₁ = n₂)
    (e₃ : n₂ = n₃) (X : C.FullSubcategory) (hV) (hU) (hUV) :
    (thomHom hC V n X hV ≫ (degreeShift C e₁).app _) ≫
        (thomHom hC U n₁ ⟨_, hV⟩ hU ≫ (degreeShift C e₂).app _) ≫ (degreeShift C e₃).app _ =
      (thomHom hC (U.prod V) n X hUV ≫ (degreeShift C ((e₁.trans e₂).trans e₃)).app _) ≫
        (suspendedK C n₃).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hUV⟩)) := by
  subst e₁ e₂ e₃
  simp only [degreeShift_rfl, NatTrans.id_app, Category.comp_id]
  exact thomHom_prod hC U V n X hV hU hUV

theorem thomHom_congr_shift {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) {n n₁ n₂ : ℕ} (e₁ : n = n₁) (e₂ : n₁ = n₂)
    (X : C.FullSubcategory) (hU) (hV) :
    (thomHom hC V n X hV ≫ (degreeShift C e₁).app _) ≫ (suspendedK C n₁).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionCongr e he X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hV⟩)) ≫ (degreeShift C e₂).app _ =
      thomHom hC U n X hU ≫ (degreeShift C (e₁.trans e₂)).app _ := by
  subst e₁ e₂
  simp only [degreeShift_rfl, NatTrans.id_app, Category.comp_id]
  exact thomHom_congr hC e he n X hU hV

theorem integralSuspension_thomHom_shift (V : ComplexRep G) {m m₁ : ℤ} (e₁ : m = m₁) {n : ℕ}
    (e₂ : (m + 1).natAbs = n) (e₃ : n = (m₁ + 1).natAbs) (X : C.FullSubcategory) (h1) (hV1) (hV)
    (h1V) :
    integralSuspension hC m X h1 ≫
        (thomHom hC V (m + 1).natAbs ⟨_, h1⟩ hV1 ≫ (degreeShift C e₂).app _) ≫
          (suspendedK C n).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionTwist V X.obj) :
            (⟨_, h1V⟩ : C.FullSubcategory) ⟶ ⟨_, hV1⟩)) ≫ (degreeShift C e₃).app _ =
      (thomHom hC V m.natAbs X hV ≫ (degreeShift C (congrArg Int.natAbs e₁)).app _) ≫
        integralSuspension hC m₁ ⟨_, hV⟩ h1V := by
  subst e₁ e₂
  simp only [degreeShift_rfl, NatTrans.id_app, Category.comp_id]
  exact integralSuspension_thomHom hC V m X h1 hV1 hV h1V

end Suspensions

/-! ### The theory -/

section Theory

variable [Finite G] (C : ObjectProperty (PointedGSpace.{v} G)) (hC : ∀ X, C X → IsCompactT2 X)

/-- **Equivariant K-theory is a stable equivariant cohomology theory** (T. tom Dieck,
*Transformation Groups*, p. 291). For a finite group `G` and a class `C` of pointed compact
Hausdorff `G`-spaces, the groups `h^{(r, m)}(X) = K̃_G^m(X) = K̃_G(S^{|m|} ∧ X)`, with the Thom
isomorphisms as the suspension isomorphisms `σ^V : h^a(X) ≅ h^{a+V}(S^V ∧ X)`, form a stable
equivariant cohomology theory which is graded over `R(G) × ℤ`. -/
def stableK : StableCohomologyTheory.{v, u, max 1 u v} C (repRing ℂ G × ℤ) where
  h a := suspendedK C a.2.natAbs
  ρ := AddMonoidHom.inl _ _
  ι := AddMonoidHom.inr _ _
  σRep V a X hX := thomHom hC V a.2.natAbs X hX ≫
    (degreeShift C (congrArg Int.natAbs (add_zero a.2).symm)).app _
  σRep_naturality V _ _ _ f hX hY := thomHom_naturality_shift hC V _ f hX hY
  σ a X hX := integralSuspension hC a.2 X hX
  σ_naturality a _ _ f hX hY := integralSuspension_naturality hC a.2 f hX hY
  homotopy_invariance a X _ _ _ h := AddCommGrpCat.ext fun y ↦ LinearMap.congr_fun
    (reducedKMap_suspension_homotopic a.2.natAbs (hC _ X.property) h) y
  isIso_σ a X hX := isIso_integralSuspension hC a.2 X hX
  exact a X Y f _ := exact_suspension_coneIncl a.2.natAbs f.hom (hC _ X.property)
    (hC _ Y.property)
  isIso_σRep V _ X hX := isIso_thomHom_shift hC V _ X hX
  σRep_prod U V _ X hV hU hUV := thomHom_prod_shift hC U V _ _
    (congrArg Int.natAbs (add_zero _)) X hV hU hUV
  σRep_twist V _ X h1 hV1 hV h1V :=
    integralSuspension_thomHom_shift hC V (add_zero _).symm _
      (congrArg Int.natAbs (add_right_comm _ _ _)) X h1 hV1 hV h1V
  σRep_congr e he _ X hU hV := thomHom_congr_shift hC e he _ rfl X hU hV

end Theory

end TopComb.EquivariantStable

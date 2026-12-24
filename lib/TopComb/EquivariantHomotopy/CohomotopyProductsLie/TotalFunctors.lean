module

public import TopComb.EquivariantHomotopy.CohomotopyModules.TotalFunctors
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SuspensionFunctors
public import TopComb.EquivariantHomotopy.LocalizationLie.EulerActions

/-!
# The total group of a theory over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. The direct sum `⨁ h_a(X)` of the groups of a
stable equivariant homology theory with suspension isomorphisms for the representations of `𝒜` is a
functor with suspension isomorphisms in the sense of `SuspensionFunctorOver`, and so is the direct
sum `⨁ h^a(X)` of the groups of a stable equivariant cohomology theory, considered as a covariant
functor into the opposite category of the category of abelian groups. Both functors are half exact
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144–145 and III §3,
p. 193–194).

* `StableHomologyTheoryOver.totalFunctor`, `StableHomologyTheoryOver.totalSuspension`
* `StableCohomologyTheoryOver.totalFunctor`, `StableCohomologyTheoryOver.totalSuspension`
* `StableHomologyTheoryOver.repShift`, `StableHomologyTheoryOver.lineShift` and the corresponding
  definitions for cohomology: the suspension isomorphisms of the total groups. Only suspensions with
  representations of `𝒜` are used.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsGradedActionStable 𝒜 C) {A : Type v} [AddCommGroup A] [DecidableEq A]

theorem shiftHom_bijective_of_isIso {A : Type*} [AddCommGroup A] [DecidableEq A]
    {M N : A → AddCommGrpCat.{w}} (c : A) (f : ∀ a, M a ⟶ N (a + c)) (hf : ∀ a, IsIso (f a)) :
    Function.Bijective (shiftHom (M' := fun a ↦ N a) (· + c) fun a ↦ (f a).hom) :=
  have h : ∀ a, Function.Bijective (f a) := fun a ↦ by
    have := hf a
    exact ConcreteCategory.bijective_of_isIso _
  ⟨shiftHom_injective (add_left_injective _) _ fun a ↦ (h a).1,
    shiftHom_surjective (add_right_surjective _) _ fun a ↦ (h a).2⟩

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- **The functor** `X ↦ ⨁ h_a(X)` of a stable homology theory. -/
def totalFunctor : C.FullSubcategory ⥤ AddCommGrpCat.{max w v} where
  obj X := .of (⨁ a, (T.h a).obj X)
  map f := AddCommGrpCat.ofHom (T.push f)
  map_id X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.push_id X))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.push_comp f g))

/-- The suspension isomorphism `σ^V : ⨁ h_a(X) → ⨁ h_a(S^V ∧ X)`, for `V ∈ 𝒜`. -/
def repShift {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    T.Total X →+ T.Total (hC.suspension.repObj hV X) :=
  shiftHom (· + T.ρ (classOf hV)) fun a ↦ (T.σRep V hV a X (hC.suspension.repObj hV X).property).hom

theorem repShift_of {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj X) :
    T.repShift hC hV X (.of _ a x) = .of (fun a ↦ (T.h a).obj (hC.suspension.repObj hV X)) _
      (T.σRep V hV a X (hC.suspension.repObj hV X).property x) := shiftHom_of _ _ _ _

/-- If `C` is closed under the suspensions with all complex representations, then the suspension
isomorphism is the one which is used for the Euler classes. -/
theorem repShift_eq_susp (hC' : IsSuspensionStable C) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (X : C.FullSubcategory) : T.repShift hC hV X = T.susp hC' hV X := rfl

theorem repShift_bijective {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Bijective (T.repShift hC hV X) :=
  shiftHom_bijective_of_isIso _ _ fun a ↦ T.isIso_σRep V hV a X _

theorem repShift_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (x : T.Total X) :
    T.repShift hC hV Y (T.push f x) = T.push (hC.suspension.map hV f) (T.repShift hC hV X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.repShift hC hV Y).comp (T.push f))
    (g := (T.push (hC.suspension.map hV f)).comp (T.repShift hC hV X)) fun a y ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_of, repShift_of, repShift_of, push_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σRep_naturality V hV a f _ _) y)

/-- The suspension isomorphism `⨁ h_a(X) ≅ ⨁ h_a(S¹ ∧ X)`. -/
def lineShift (X : C.FullSubcategory) : T.Total X →+ T.Total (hC.lineObj X) :=
  shiftHom (· + T.ι 1) fun a ↦ (T.σ a X (hC.lineObj X).property).hom

theorem lineShift_of (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    T.lineShift hC X (.of _ a x) = .of (fun a ↦ (T.h a).obj (hC.lineObj X)) _
      (T.σ a X (hC.lineObj X).property x) := shiftHom_of _ _ _ _

theorem lineShift_bijective (X : C.FullSubcategory) : Function.Bijective (T.lineShift hC X) :=
  shiftHom_bijective_of_isIso _ _ fun a ↦ T.isIso_σ a X _

theorem lineShift_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : T.Total X) :
    T.lineShift hC Y (T.push f x) = T.push (hC.lineHom f) (T.lineShift hC X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.lineShift hC Y).comp (T.push f))
    (g := (T.push (hC.lineHom f)).comp (T.lineShift hC X)) fun a y ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_of, lineShift_of, lineShift_of,
    push_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σ_naturality a f _ _) y)

/-- The composite of two suspension isomorphisms for an isomorphism `U ⊕ V ≅ W`. -/
theorem push_sumHom_repShift {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (U.prod V).Iso W) (X : C.FullSubcategory) (x : T.Total X) :
    T.push (hC.suspension.sumHom hU hV hW e X) (T.repShift hC hU _ (T.repShift hC hV X x)) =
      T.repShift hC hW X x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.push _).comp ((T.repShift hC hU _).comp (T.repShift hC hV X)))
    (g := T.repShift hC hW X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, repShift_of, repShift_of, repShift_of,
    push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_sum hC.suspension hU hV hW e a X
    (hC.suspension.repObj hV X).property
      (hC.suspension.repObj hU (hC.suspension.repObj hV X)).property
    (hC.suspension.repObj hW X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (map_classOf_add T.ρ hU hV hW e a) _ _ _).symm

/-- The exchange of the suspension isomorphisms of the line and of a representation. -/
theorem repShift_lineShift {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory)
    (x : T.Total X) :
    T.repShift hC hV (hC.lineObj X) (T.lineShift hC X x) =
      T.push (hC.twistHom hV X) (T.lineShift hC (hC.suspension.repObj hV X)
        (T.repShift hC hV X x)) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.repShift hC hV _).comp (T.lineShift hC X))
    (g := (T.push _).comp ((T.lineShift hC _).comp (T.repShift hC hV X))) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, repShift_of,
    lineShift_of, repShift_of, lineShift_of, push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_twist V hV a X (hC.lineObj X).property
    (hC.suspension.repObj hV (hC.lineObj X)).property (hC.suspension.repObj hV X).property
    (hC.lineObj (hC.suspension.repObj hV X)).property) x
  refine (congrArg _ h).trans ?_
  exact of_eqToHom_app T.h (add_right_comm _ _ _) _ _ _

/-- **The suspension isomorphisms** of the functor `X ↦ ⨁ h_a(X)`. -/
def totalSuspension : SuspensionFunctorOver hC T.totalFunctor where
  rep _ hV X := AddCommGrpCat.ofHom (T.repShift hC hV X)
  line X := AddCommGrpCat.ofHom (T.lineShift hC X)
  isIso_rep _ hV X :=
    StableHomologyTheory.isIso_ofHom_of_bijective _ (T.repShift_bijective hC hV X)
  isIso_line X := StableHomologyTheory.isIso_ofHom_of_bijective _ (T.lineShift_bijective hC X)
  rep_naturality _ hV {_ _} f := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.repShift_naturality hC hV f))
  line_naturality {_ _} f := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.lineShift_naturality hC f))
  map_congr _ _ h := congrArg AddCommGrpCat.ofHom (T.push_congr h)
  rep_sum {_ _ _} hU hV hW e X := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.push_sumHom_repShift hC hU hV hW e X))
  rep_twist _ hV X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.repShift_lineShift hC hV X))

/-- **The functor `X ↦ ⨁ h_a(X)` is half exact.** -/
theorem totalFunctor_isHalfExact (hP : ContainsPoints C) : IsHalfExact T.totalFunctor where
  map_congr f g h := congrArg AddCommGrpCat.ofHom
    (mapHom_congr T.h fun a ↦ T.homotopy_invariance a f g h)
  map_const f h := AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun a x ↦ by
    change mapHom T.h f _ = 0
    rw [mapHom_of, T.map_eq_zero_of_homotopic_const hP a f h]
    exact map_zero _)
  factor {X Y} i p hi hip Z u hu := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ ?_)
    have h1 := congrArg (fun f ↦ f.hom z) hu
    let y : ⨁ a, (T.h a).obj Y := u z
    change mapHom T.h _ y = 0 at h1
    change mapHom T.h i (mapHom T.h p y) = y
    refine DFinsupp.ext fun a ↦ ?_
    have h2 : (T.h a).map (ObjectProperty.homMk (coneIncl i.hom) : Y ⟶ ⟨_, hi⟩) (y a) = 0 :=
      (shiftHom_apply Function.injective_id _ y a).symm.trans
        (congrArg (fun y : ⨁ a, (T.h a).obj (⟨_, hi⟩ : C.FullSubcategory) ↦ y a) h1)
    obtain ⟨x, hx⟩ := (T.exact a i hi (y a)).1 h2
    refine (shiftHom_apply Function.injective_id _ _ a).trans ?_
    refine (congrArg ((T.h a).map i).hom (shiftHom_apply Function.injective_id _ y a)).trans ?_
    change (T.h a).map i ((T.h a).map p (y a)) = y a
    rw [← hx]
    refine congrArg ((T.h a).map i) ?_
    rw [← ConcreteCategory.comp_apply, ← (T.h a).map_comp, hip, (T.h a).map_id]
    rfl

end StableHomologyTheoryOver

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- **The functor** `X ↦ ⨁ h^a(X)` of a stable cohomology theory, as a covariant functor into the
opposite category of the category of abelian groups. -/
def totalFunctor : C.FullSubcategory ⥤ AddCommGrpCat.{max w v}ᵒᵖ where
  obj X := .op (.of (T.Total X))
  map f := (AddCommGrpCat.ofHom (T.res f)).op
  map_id X := congrArg Quiver.Hom.op (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.res_id X)))
  map_comp f g := congrArg Quiver.Hom.op
    (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.res_comp f g)))

/-- The suspension isomorphism `σ^V : ⨁ h^a(X) → ⨁ h^a(S^V ∧ X)`, for `V ∈ 𝒜`. -/
def repShift {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    T.Total X →+ T.Total (hC.suspension.repObj hV X) :=
  shiftHom (· + T.ρ (classOf hV)) fun a ↦ (T.σRep V hV a X (hC.suspension.repObj hV X).property).hom

theorem repShift_of {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj (.op X)) :
    T.repShift hC hV X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op (hC.suspension.repObj hV X))) _
        (T.σRep V hV a X (hC.suspension.repObj hV X).property x) := shiftHom_of _ _ _ _

/-- If `C` is closed under the suspensions with all complex representations, then the suspension
isomorphism is the one which is used for the Euler classes. -/
theorem repShift_eq_susp (hC' : IsSuspensionStable C) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (X : C.FullSubcategory) : T.repShift hC hV X = T.susp hC' hV X := rfl

theorem repShift_bijective {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Bijective (T.repShift hC hV X) :=
  shiftHom_bijective_of_isIso _ _ fun a ↦ T.isIso_σRep V hV a X _

theorem repShift_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (y : T.Total Y) :
    T.repShift hC hV X (T.res f y) = T.res (hC.suspension.map hV f) (T.repShift hC hV Y y) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.repShift hC hV X).comp (T.res f))
    (g := (T.res (hC.suspension.map hV f)).comp (T.repShift hC hV Y)) fun a y ↦ ?_) y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_of, repShift_of, repShift_of, res_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σRep_naturality V hV a f _ _) y)

/-- The suspension isomorphism `⨁ h^a(X) ≅ ⨁ h^a(S¹ ∧ X)`. -/
def lineShift (X : C.FullSubcategory) : T.Total X →+ T.Total (hC.lineObj X) :=
  shiftHom (· + T.ι 1) fun a ↦ (T.σ a X (hC.lineObj X).property).hom

theorem lineShift_of (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    T.lineShift hC X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op (hC.lineObj X))) (a + T.ι 1)
        (T.σ a X (hC.lineObj X).property x) := shiftHom_of _ _ _ _

theorem lineShift_bijective (X : C.FullSubcategory) : Function.Bijective (T.lineShift hC X) :=
  shiftHom_bijective_of_isIso _ _ fun a ↦ T.isIso_σ a X _

theorem lineShift_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (y : T.Total Y) :
    T.lineShift hC X (T.res f y) = T.res (hC.lineHom f) (T.lineShift hC Y y) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.lineShift hC X).comp (T.res f))
    (g := (T.res (hC.lineHom f)).comp (T.lineShift hC Y)) fun a y ↦ ?_) y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_of, lineShift_of, lineShift_of, res_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σ_naturality a f _ _) y)

/-- The composite of two suspension isomorphisms for an isomorphism `U ⊕ V ≅ W`. -/
theorem res_sumHom_repShift {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (U.prod V).Iso W) (X : C.FullSubcategory) (x : T.Total X) :
    T.res (hC.suspension.sumHom hU hV hW e X) (T.repShift hC hW X x) =
      T.repShift hC hU _ (T.repShift hC hV X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.res _).comp (T.repShift hC hW X))
    (g := (T.repShift hC hU _).comp (T.repShift hC hV X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, repShift_of, repShift_of, repShift_of,
    res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_sum hC.suspension hU hV hW e a X
    (hC.suspension.repObj hV X).property
      (hC.suspension.repObj hU (hC.suspension.repObj hV X)).property
    (hC.suspension.repObj hW X).property) x
  refine Eq.trans (congrArg _ h.symm) ?_
  exact of_eqToHom_app T.h (map_classOf_add T.ρ hU hV hW e a) _ _ _

/-- The exchange of the suspension isomorphisms of the line and of a representation. -/
theorem lineShift_repShift {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory)
    (x : T.Total X) :
    T.res (hC.twistHom hV X) (T.repShift hC hV (hC.lineObj X) (T.lineShift hC X x)) =
      T.lineShift hC (hC.suspension.repObj hV X) (T.repShift hC hV X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.res _).comp ((T.repShift hC hV _).comp (T.lineShift hC X)))
    (g := (T.lineShift hC _).comp (T.repShift hC hV X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, repShift_of,
    lineShift_of, repShift_of, lineShift_of, res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_twist V hV a X (hC.lineObj X).property
    (hC.suspension.repObj hV (hC.lineObj X)).property (hC.suspension.repObj hV X).property
    (hC.lineObj (hC.suspension.repObj hV X)).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (add_right_comm _ _ _) _ _ _).symm

/-- The suspension isomorphism of a complex representation as an isomorphism of groups. -/
def repShiftIso {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    AddCommGrpCat.of (T.Total X) ≅ AddCommGrpCat.of (T.Total (hC.suspension.repObj hV X)) :=
  have := StableHomologyTheory.isIso_ofHom_of_bijective _ (T.repShift_bijective hC hV X)
  asIso (AddCommGrpCat.ofHom (T.repShift hC hV X))

/-- The suspension isomorphism of the line as an isomorphism of groups. -/
def lineShiftIso (X : C.FullSubcategory) :
    AddCommGrpCat.of (T.Total X) ≅ AddCommGrpCat.of (T.Total (hC.lineObj X)) :=
  have := StableHomologyTheory.isIso_ofHom_of_bijective _ (T.lineShift_bijective hC X)
  asIso (AddCommGrpCat.ofHom (T.lineShift hC X))

open StableCohomologyTheory (inv_comp_eq_comp_inv)

/-- **The suspension isomorphisms** of the functor `X ↦ ⨁ h^a(X)`. -/
def totalSuspension : SuspensionFunctorOver hC T.totalFunctor where
  rep _ hV X := (T.repShiftIso hC hV X).inv.op
  line X := (T.lineShiftIso hC X).inv.op
  isIso_rep _ hV X := (T.repShiftIso hC hV X).symm.op.isIso_hom
  isIso_line X := (T.lineShiftIso hC X).symm.op.isIso_hom
  rep_naturality _ hV {X Y} f := congrArg Quiver.Hom.op
    (inv_comp_eq_comp_inv (T.repShiftIso hC hV X) (T.repShiftIso hC hV Y)
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.repShift_naturality hC hV f))))
  line_naturality {X Y} f := congrArg Quiver.Hom.op
    (inv_comp_eq_comp_inv (T.lineShiftIso hC X) (T.lineShiftIso hC Y)
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.lineShift_naturality hC f))))
  map_congr f g h := congrArg (fun k ↦ (AddCommGrpCat.ofHom k).op) (T.res_congr h)
  rep_sum {U V W} hU hV hW e X := by
    have h1 : (T.repShiftIso hC hW X).hom ≫
        AddCommGrpCat.ofHom (T.res (hC.suspension.sumHom hU hV hW e X)) =
        (T.repShiftIso hC hV X ≪≫ T.repShiftIso hC hU _).hom :=
      AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.res_sumHom_repShift hC hU hV hW e X))
    refine congrArg Quiver.Hom.op (Eq.trans (Category.assoc _ _ _) ?_)
    refine (Iso.comp_inv_eq (T.repShiftIso hC hV X ≪≫ T.repShiftIso hC hU _)).2 ?_
    exact ((Iso.inv_comp_eq _).2 h1.symm).symm
  rep_twist _ hV X := by
    refine congrArg Quiver.Hom.op (Eq.symm ((Category.assoc _ _ _).trans ?_))
    refine (inv_comp_eq_comp_inv (T.repShiftIso hC hV X ≪≫ T.lineShiftIso hC _)
      (T.lineShiftIso hC X ≪≫ T.repShiftIso hC hV _) (f := 𝟙 _) ?_).symm.trans (Category.comp_id _)
    refine (Category.id_comp _).trans ?_
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ (T.lineShift_repShift hC hV X x).symm)

/-- **The functor `X ↦ ⨁ h^a(X)` is half exact.** -/
theorem totalFunctor_isHalfExact (hP : ContainsPoints C) : IsHalfExact T.totalFunctor where
  map_congr f g h := congrArg (fun k ↦ (AddCommGrpCat.ofHom k).op) (T.res_congr h)
  map_const f h := by
    refine congrArg Quiver.Hom.op (AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun a x ↦ ?_))
    change T.res f _ = 0
    rw [res_of, T.map_eq_zero_of_homotopic_const hP a f h]
    exact map_zero _
  factor {X Y} i p hi hip Z u hu := by
    refine Quiver.Hom.unop_inj (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (y : T.Total Y) ↦ ?_))
    let q : Y ⟶ (⟨_, hi⟩ : C.FullSubcategory) := ObjectProperty.homMk (coneIncl i.hom)
    have h1 : ∀ y : T.Total Y, T.res i y = 0 → ∃ x, T.res q x = y := fun y ↦ by
      classical
      intro hy
      have h2 : ∀ a, ∃ x, (T.h a).map q.op x = y a := fun a ↦ (T.exact a i hi (y a)).1
        ((shiftHom_apply Function.injective_id _ y a).symm.trans
          (congrArg (fun y : T.Total X ↦ y a) hy))
      choose x hx using h2
      refine ⟨DirectSum.mk _ y.support fun a ↦ x a, DFinsupp.ext fun a ↦ ?_⟩
      refine (shiftHom_apply Function.injective_id _ _ a).trans ?_
      by_cases h : a ∈ y.support
      · exact (congrArg _ (DirectSum.mk_apply_of_mem h)).trans (hx a)
      · exact ((congrArg ((T.h a).map q.op).hom (DirectSum.mk_apply_of_notMem
          (β := fun a ↦ (T.h a).obj (.op ⟨_, hi⟩)) (s := y.support) h)).trans (map_zero _)).trans
          (DFinsupp.notMem_support_iff.1 h).symm
    obtain ⟨x, hx⟩ := h1 (y - T.res p (T.res i y)) (by
      rw [map_sub, ← T.res_comp i p, hip, res_id, sub_self])
    have h2 : u.unop (T.res q x) = 0 := congrArg (fun f ↦ f.unop.hom x) hu
    change u.unop (T.res p (T.res i y)) = u.unop y
    rw [hx] at h2
    exact (sub_eq_zero.1 ((map_sub u.unop.hom _ _).symm.trans h2)).symm

end StableCohomologyTheoryOver

end TopComb

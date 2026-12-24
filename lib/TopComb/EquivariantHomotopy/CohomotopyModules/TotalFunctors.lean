module

public import TopComb.EquivariantHomotopy.CohomotopyModules.Operators
public import TopComb.EquivariantHomotopy.StableCohomotopy.LocalizedAction

/-!
# The total group of an equivariant homology or cohomology theory

The direct sum `⨁ h_a(X)` of the groups of a stable equivariant homology theory is a functor with
suspension isomorphisms in the sense of `SuspensionFunctor`, and so is the direct sum `⨁ h^a(X)`
of the groups of a stable equivariant cohomology theory, considered as a covariant functor into the
opposite category of the category of abelian groups. Both functors are half exact
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144–145 and III §3,
p. 193–194).

* `StableHomologyTheory.totalFunctor`, `StableHomologyTheory.totalSuspension`
* `StableCohomologyTheory.totalFunctor`, `StableCohomologyTheory.totalSuspension`
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {A : Type v}
  [AddCommGroup A] [DecidableEq A]

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- **The functor** `X ↦ ⨁ h_a(X)` of a stable homology theory. -/
def totalFunctor : C.FullSubcategory ⥤ AddCommGrpCat.{max w v} where
  obj X := .of (⨁ a, (T.h a).obj X)
  map f := AddCommGrpCat.ofHom (T.push f)
  map_id X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.push_id X))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.push_comp f g))

theorem isIso_ofHom_of_bijective {A B : Type w} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Bijective f) : IsIso (AddCommGrpCat.ofHom f) :=
  isIso_ofHom_addEquiv (AddEquiv.ofBijective f hf)

/-- The composite of two suspension isomorphisms for an isomorphism `U ⊕ V ≅ W`. -/
theorem push_sumHom_susp {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (X : C.FullSubcategory) (x : T.Total X) :
    T.push (sumHom hC.suspension φ hφ X) (T.susp hC.suspension U _ (T.susp hC.suspension V X x)) =
      T.susp hC.suspension W X x := by
  rw [← prodHom_comp_congrHom, push_comp, susp_prod]
  exact T.susp_congr hC.suspension (U := U.prod V) φ hφ X x

/-- The exchange of the suspension isomorphisms of the line and of a representation. -/
theorem susp_lineSusp_twist (V : ComplexRep G) (X : C.FullSubcategory) (x : T.Total X) :
    T.susp hC.suspension V (hC.lineObj X) (T.lineSusp hC.line X x) =
      T.push (ObjectProperty.homMk (twist (TrivialRep G 1) V X.obj) :
          hC.lineObj (hC.suspension.obj V X) ⟶ hC.suspension.obj V (hC.lineObj X))
        (T.lineSusp hC.line (hC.suspension.obj V X) (T.susp hC.suspension V X x)) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.susp hC.suspension V (hC.lineObj X)).comp (T.lineSusp hC.line X))
    (g := (T.push _).comp ((T.lineSusp hC.line (hC.suspension.obj V X)).comp
      (T.susp hC.suspension V X))) fun a x ↦ ?_) x
  refine (congrArg _ (T.lineSusp_of hC.line X a x)).trans
    ((T.susp_of hC.suspension V _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z ↦ T.push _ (T.lineSusp hC.line (hC.suspension.obj V X) z))
    (T.susp_of hC.suspension V X a x)).symm
  refine Eq.trans ?_ (congrArg (T.push _) (T.lineSusp_of hC.line _ _ _)).symm
  refine Eq.trans ?_ (T.push_of _ _ _).symm
  have h1 := T.σRep_twist V a X (hC.lineObj X).property
    (hC.suspension.obj V (hC.lineObj X)).property (hC.suspension.obj V X).property
    (hC.lineObj (hC.suspension.obj V X)).property
  refine (congrArg _ (congrArg (fun k ↦ k.hom x) h1)).trans ?_
  exact of_eqToHom_app T.h (add_right_comm a (T.ρ V.repClass) (T.ι 1)) _ _ _

/-- **The suspension isomorphisms** of the functor `X ↦ ⨁ h_a(X)`. -/
def totalSuspension : SuspensionFunctor hC T.totalFunctor where
  rep V X := AddCommGrpCat.ofHom (T.susp hC.suspension V X)
  line X := AddCommGrpCat.ofHom (T.lineSusp hC.line X)
  isIso_rep V X := isIso_ofHom_of_bijective _ (T.susp_bijective hC.suspension V X)
  isIso_line X := isIso_ofHom_of_bijective _ (T.lineSusp_bijective hC.line X)
  rep_naturality V {_ _} f := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.susp_naturality hC.suspension V f))
  line_naturality {_ _} f := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (T.lineSusp_naturality hC.line f))
  map_congr _ _ h := congrArg AddCommGrpCat.ofHom (T.push_congr h)
  rep_sum {_ _ _} φ hφ X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.push_sumHom_susp hC φ hφ X))
  rep_twist V X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.susp_lineSusp_twist hC V X))

omit [TopologicalSpace G] [DiscreteTopology G] in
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
    rw [← hx, ← map_comp_apply a i p, hip, map_id_apply]

end StableHomologyTheory

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- **The functor** `X ↦ ⨁ h^a(X)` of a stable cohomology theory, as a covariant functor into the
opposite category of the category of abelian groups. -/
def totalFunctor : C.FullSubcategory ⥤ AddCommGrpCat.{max w v}ᵒᵖ where
  obj X := .op (.of (T.Total X))
  map f := (AddCommGrpCat.ofHom (T.res f)).op
  map_id X := congrArg Quiver.Hom.op (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.res_id X)))
  map_comp f g := congrArg Quiver.Hom.op
    (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.res_comp f g)))

/-- The suspension isomorphism `⨁ h^a(X) ≅ ⨁ h^a(S¹ ∧ X)`. -/
def lineShift (X : C.FullSubcategory) : T.Total X →+ T.Total (hC.lineObj X) :=
  shiftHom (· + T.ι 1) fun a ↦ (T.σ a X (hC.lineObj X).property).hom

theorem lineShift_of (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    T.lineShift hC X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op (hC.lineObj X))) (a + T.ι 1)
        (T.σ a X (hC.lineObj X).property x) := shiftHom_of _ _ _ _

/-- The suspension isomorphism of a complex representation as an isomorphism of groups. -/
def suspIso (V : ComplexRep G) (X : C.FullSubcategory) :
    AddCommGrpCat.of (T.Total X) ≅ AddCommGrpCat.of (T.Total (hC.suspension.obj V X)) :=
  have := StableHomologyTheory.isIso_ofHom_of_bijective _ (T.susp_bijective hC.suspension V X)
  asIso (AddCommGrpCat.ofHom (T.susp hC.suspension V X))

/-- The suspension isomorphism of the line as an isomorphism of groups. -/
def lineShiftIso (X : C.FullSubcategory) :
    AddCommGrpCat.of (T.Total X) ≅ AddCommGrpCat.of (T.Total (hC.lineObj X)) :=
  have h : ∀ a, Function.Bijective (T.σ a X (hC.lineObj X).property) := fun a ↦ by
    have := T.isIso_σ a X (hC.lineObj X).property
    exact ConcreteCategory.bijective_of_isIso _
  have := StableHomologyTheory.isIso_ofHom_of_bijective (T.lineShift hC X)
    ⟨shiftHom_injective (add_left_injective _) _ fun a ↦ (h a).1,
      shiftHom_surjective (add_right_surjective _) _ fun a ↦ (h a).2⟩
  asIso (AddCommGrpCat.ofHom (T.lineShift hC X))

theorem lineShift_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (y : T.Total Y) :
    T.lineShift hC X (T.res f y) = T.res (hC.lineHom f) (T.lineShift hC Y y) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.lineShift hC X).comp (T.res f))
    (g := (T.res (hC.lineHom f)).comp (T.lineShift hC Y)) fun a y ↦ ?_) y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_of, lineShift_of, lineShift_of, res_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σ_naturality a f _ _) y)

/-- The composite of two suspension isomorphisms for an isomorphism `U ⊕ V ≅ W`. -/
theorem res_sumHom_susp {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (X : C.FullSubcategory) (x : T.Total X) :
    T.res (sumHom hC.suspension φ hφ X) (T.susp hC.suspension W X x) =
      T.susp hC.suspension U _ (T.susp hC.suspension V X x) := by
  rw [← prodHom_comp_congrHom, res_comp, susp_prod]
  exact congrArg _ (T.susp_congr hC.suspension (U := U.prod V) φ hφ X x)

/-- The exchange of the suspension isomorphisms of the line and of a representation. -/
theorem lineShift_susp (V : ComplexRep G) (X : C.FullSubcategory) (x : T.Total X) :
    T.res (ObjectProperty.homMk (twist (TrivialRep G 1) V X.obj) :
          hC.lineObj (hC.suspension.obj V X) ⟶ hC.suspension.obj V (hC.lineObj X))
        (T.susp hC.suspension V (hC.lineObj X) (T.lineShift hC X x)) =
      T.lineShift hC (hC.suspension.obj V X) (T.susp hC.suspension V X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.res _).comp ((T.susp hC.suspension V (hC.lineObj X)).comp (T.lineShift hC X)))
    (g := (T.lineShift hC (hC.suspension.obj V X)).comp (T.susp hC.suspension V X))
      fun a x ↦ ?_) x
  refine (congrArg (fun z ↦ T.res _ (T.susp hC.suspension V (hC.lineObj X) z))
    (T.lineShift_of hC X a x)).trans ?_
  refine (congrArg (T.res _) (T.susp_of hC.suspension V _ _ _)).trans ((T.res_of _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (T.lineShift hC (hC.suspension.obj V X))
    (T.susp_of hC.suspension V X a x)).symm
  refine Eq.trans ?_ (T.lineShift_of hC _ _ _).symm
  have h1 := T.σRep_twist V a X (hC.lineObj X).property
    (hC.suspension.obj V (hC.lineObj X)).property (hC.suspension.obj V X).property
    (hC.lineObj (hC.suspension.obj V X)).property
  refine Eq.trans ?_ (congrArg _ (congrArg (fun k ↦ k.hom x) h1))
  exact (of_eqToHom_app T.h (add_right_comm a (T.ι 1) (T.ρ V.repClass)) _ _ _).symm

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem inv_comp_eq_comp_inv {A A' B B' : AddCommGrpCat.{w}} (e : A ≅ A') (e' : B ≅ B') {f : B ⟶ A}
    {f' : B' ⟶ A'} (h : f ≫ e.hom = e'.hom ≫ f') : e'.inv ≫ f = f' ≫ e.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

/-- **The suspension isomorphisms** of the functor `X ↦ ⨁ h^a(X)`. -/
def totalSuspension : SuspensionFunctor hC T.totalFunctor where
  rep V X := (T.suspIso hC V X).inv.op
  line X := (T.lineShiftIso hC X).inv.op
  isIso_rep V X := (T.suspIso hC V X).symm.op.isIso_hom
  isIso_line X := (T.lineShiftIso hC X).symm.op.isIso_hom
  rep_naturality V {X Y} f := congrArg Quiver.Hom.op
    (inv_comp_eq_comp_inv (T.suspIso hC V X) (T.suspIso hC V Y)
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.susp_naturality hC.suspension V f))))
  line_naturality {X Y} f := congrArg Quiver.Hom.op
    (inv_comp_eq_comp_inv (T.lineShiftIso hC X) (T.lineShiftIso hC Y)
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.lineShift_naturality hC f))))
  map_congr f g h := congrArg (fun k ↦ (AddCommGrpCat.ofHom k).op) (T.res_congr h)
  rep_sum {U V W} φ hφ X := by
    have h1 : (T.suspIso hC W X).hom ≫ AddCommGrpCat.ofHom (T.res (sumHom hC.suspension φ hφ X)) =
        (T.suspIso hC V X ≪≫ T.suspIso hC U _).hom :=
      AddCommGrpCat.hom_ext (AddMonoidHom.ext (T.res_sumHom_susp hC φ hφ X))
    refine congrArg Quiver.Hom.op (Eq.trans (Category.assoc _ _ _) ?_)
    refine (Iso.comp_inv_eq (T.suspIso hC V X ≪≫ T.suspIso hC U _)).2 ?_
    exact ((Iso.inv_comp_eq _).2 h1.symm).symm
  rep_twist V X := by
    refine congrArg Quiver.Hom.op (Eq.symm ((Category.assoc _ _ _).trans ?_))
    refine (inv_comp_eq_comp_inv (T.suspIso hC V X ≪≫ T.lineShiftIso hC _)
      (T.lineShiftIso hC X ≪≫ T.suspIso hC V _) (f := 𝟙 _) ?_).symm.trans (Category.comp_id _)
    refine (Category.id_comp _).trans ?_
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ (T.lineShift_susp hC V X x).symm)

omit [TopologicalSpace G] [DiscreteTopology G] in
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

end StableCohomologyTheory

end TopComb

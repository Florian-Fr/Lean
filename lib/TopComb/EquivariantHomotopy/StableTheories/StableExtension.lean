module

public import TopComb.EquivariantHomotopy.StableTheories.SplitSum

/-!
# The action of stable maps on stable equivariant theories

Let `F` be a functor on a class `C` of pointed `G`-spaces which is closed under suspensions.
A `StableExtension` of `F` assigns to each pointed `G`-map `f : S^V ∧ X → S^V ∧ Y`, `V` a complex
representation, a morphism `F(X) → F(Y)`, which is functorial, homotopy invariant, compatible with
the suspension `f ↦ S^U ∧ f`, and which is `F(g)` for `f = S^V ∧ g`.

* `StableHomologyTheory.extension`: for the functor `h_a` of a stable homology theory the morphism
  is the composite `h_a(X) ≅ h_{a+V}(S^V ∧ X) → h_{a+V}(S^V ∧ Y) ≅ h_a(Y)`.
* `StableCohomologyTheory.extension`: the same for the functors `h^a` of a cohomology theory, as
  covariant functors into the opposite category.
* `StableExtension.onStable`: the resulting map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))`.

This is the construction "suspend by `S^V` and apply the morphism induced by `f`" of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 9, p. 160.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsSuspensionStable C)

/-! ### The homeomorphism of a sum of representations -/

/-- The homeomorphism `S^U ∧ S^V ∧ X ≅ S^W ∧ X` of an isomorphism `φ : U ⊕ V ≅ W` as a morphism in
the full subcategory `C`. -/
def PointedGSpace.sumHom {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (X : C.FullSubcategory) :
    hC.obj U (hC.obj V X) ⟶ hC.obj W X :=
  ObjectProperty.homMk (sphereSumMap X.obj.smul_pt (φ.restrictScalars ℝ) hφ)

instance PointedGSpace.isIso_sumHom {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (X : C.FullSubcategory) :
    IsIso (sumHom hC φ hφ X) :=
  ⟨ObjectProperty.homMk (sphereSumInv X.obj.smul_pt (φ.restrictScalars ℝ) hφ),
    ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦
      (sphereSumHomeomorph X.obj.smul_pt (φ.restrictScalars ℝ)).symm_apply_apply z),
    ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦
      (sphereSumHomeomorph X.obj.smul_pt (φ.restrictScalars ℝ)).apply_symm_apply z)⟩

/-- The homeomorphism `S^U ∧ S^V ∧ X ≅ S^W ∧ X` is the composite of `S^U ∧ S^V ∧ X ≅ S^{U ⊕ V} ∧ X`
and `S^{U ⊕ V} ∧ X ≅ S^W ∧ X`. -/
theorem PointedGSpace.prodHom_comp_congrHom {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (X : C.FullSubcategory) :
    prodHom hC U V X ≫ congrHom hC (U := U.prod V) φ hφ X = sumHom hC φ hφ X := by
  refine ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦ ?_)
  induction z using smash₂_induction with
  | h u v x =>
    refine (congrArg (map (suspensionCongr (U := U.prod V) φ hφ X.obj)).1
      (sphereSumHomeomorph_mk X.obj.smul_pt (LinearEquiv.refl ℝ (U × V)) u v x)).trans ?_
    refine Eq.trans ?_ (sphereSumHomeomorph_mk X.obj.smul_pt (φ.restrictScalars ℝ) u v x).symm
    refine congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W X.obj.smul_pt)) ?_
    cases u <;> cases v <;> rfl

/-- The homeomorphism `S^U ∧ X ≅ S^V ∧ X` of an isomorphism has an inverse. -/
theorem PointedGSpace.congrHom_symm_comp {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (X : C.FullSubcategory) :
    congrHom hC e.symm (symm_smul_of_smul he) X ≫ congrHom hC e he X = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Smash.map_ext fun v x ↦ by
    refine congrArg (fun z ↦ (Smash.mk z x : RepSuspension G V X.obj.smul_pt)) ?_
    cases v with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (e.apply_symm_apply v))

/-- The homeomorphism `S^U ∧ X ≅ S^V ∧ X` of an isomorphism has an inverse. -/
theorem PointedGSpace.congrHom_comp_symm {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (X : C.FullSubcategory) :
    congrHom hC e he X ≫ congrHom hC e.symm (symm_smul_of_smul he) X = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Smash.map_ext fun v x ↦ by
    refine congrArg (fun z ↦ (Smash.mk z x : RepSuspension G U X.obj.smul_pt)) ?_
    cases v with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (e.symm_apply_apply v))

theorem PointedGSpace.suspHom_comp (V : ComplexRep G) {X Y Z : C.FullSubcategory} (f : X ⟶ Y)
    (g : Y ⟶ Z) : suspHom hC V (f ≫ g) = suspHom hC V f ≫ suspHom hC V g :=
  ObjectProperty.hom_ext _ ((suspension V).map_comp f.hom g.hom)

theorem PointedGSpace.suspHom_id (V : ComplexRep G) (X : C.FullSubcategory) :
    suspHom hC V (𝟙 X) = 𝟙 _ := ObjectProperty.hom_ext _ ((suspension V).map_id X.obj)

/-! ### Extensions to stable maps -/

/-- **An extension of a functor to stable maps.** It assigns to each morphism
`f : S^V ∧ X → S^V ∧ Y` a morphism `F(X) → F(Y)`. The last axiom states that the maps `f` and
`S^U ∧ f`, considered as a map `S^W ∧ X → S^W ∧ Y` for an isomorphism `U ⊕ V ≅ W`, have the same
value. -/
structure StableExtension {𝒟 : Type*} [Category 𝒟] (F : C.FullSubcategory ⥤ 𝒟) where
  /-- The morphism `F(X) → F(Y)` of `f : S^V ∧ X → S^V ∧ Y`. -/
  act : ∀ (V : ComplexRep G) {X Y : C.FullSubcategory}, (hC.obj V X ⟶ hC.obj V Y) →
    (F.obj X ⟶ F.obj Y)
  act_comp : ∀ (V : ComplexRep G) {X Y Z : C.FullSubcategory} (f : hC.obj V X ⟶ hC.obj V Y)
    (g : hC.obj V Y ⟶ hC.obj V Z), act V (f ≫ g) = act V f ≫ act V g
  act_suspHom : ∀ (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y),
    act V (suspHom hC V f) = F.map f
  act_congr : ∀ (V : ComplexRep G) {X Y : C.FullSubcategory} (f g : hC.obj V X ⟶ hC.obj V Y),
    Homotopic f.hom g.hom → act V f = act V g
  act_sum : ∀ {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    {X Y : C.FullSubcategory} (f : hC.obj V X ⟶ hC.obj V Y) (f' : hC.obj W X ⟶ hC.obj W Y),
    sumHom hC φ hφ X ≫ f' = suspHom hC U f ≫ sumHom hC φ hφ Y → act W f' = act V f

namespace StableExtension

variable {hC} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟} (E : StableExtension hC F)

theorem act_id (V : ComplexRep G) (X : C.FullSubcategory) : E.act V (𝟙 (hC.obj V X)) = 𝟙 _ := by
  rw [← suspHom_id, E.act_suspHom, F.map_id]

/-- The maps `f` and `e f e⁻¹` have the same value, for an isomorphism `e : U ≅ V`. -/
theorem act_iso {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    {X Y : C.FullSubcategory} (f : hC.obj U X ⟶ hC.obj U Y) (f' : hC.obj V X ⟶ hC.obj V Y)
    (h : congrHom hC e he X ≫ f' = f ≫ congrHom hC e he Y) : E.act V f' = E.act U f := by
  let φ : (ComplexRep.zero G × U) ≃ₗ[ℂ] V := (LinearEquiv.uniqueProd (M₂ := PUnit)).trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  have h1 : ∀ X : C.FullSubcategory, zeroHom hC (.zero G) _ ≫ sumHom hC φ hφ X =
      congrHom hC e he X := fun X ↦ ObjectProperty.hom_ext _ (Smash.map_ext fun u x ↦ by
    refine (sphereSumHomeomorph_mk X.obj.smul_pt (φ.restrictScalars ℝ) _ u x).trans ?_
    refine congrArg (fun z ↦ (Smash.mk z x : RepSuspension G V X.obj.smul_pt)) ?_
    cases u <;> rfl)
  refine E.act_sum φ hφ f f' ?_
  rw [← cancel_epi (zeroHom hC (.zero G) _), ← Category.assoc, h1, h, ← Category.assoc,
    ← zeroHom_naturality, Category.assoc, h1]

/-- The value on classes of maps `S^V ∧ X → S^V ∧ Y`. -/
def onClasses (V : ComplexRep G) {X Y : C.FullSubcategory} :
    RepClasses X.obj.smul_pt Y.obj.smul_pt V → (F.obj X ⟶ F.obj Y) :=
  Quotient.lift (fun f ↦ E.act V (ObjectProperty.homMk f : hC.obj V X ⟶ hC.obj V Y))
    fun _ _ h ↦ E.act_congr V _ _ h

/-- The values on classes of maps are compatible with stabilization. -/
theorem onClasses_stab {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) {X Y : C.FullSubcategory}
    (c : RepClasses X.obj.smul_pt Y.obj.smul_pt V) :
    E.onClasses W (stab φ hφ c) = E.onClasses V c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine E.act_sum φ hφ _ _ (ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦ ?_))
    let k : hC.obj V X ⟶ hC.obj V Y := ObjectProperty.homMk f
    exact congrArg (fun z ↦ (PointedGSpace.map (suspHom hC U k ≫ sumHom hC φ hφ Y).hom).1 z)
      ((sphereSumHomeomorph X.obj.smul_pt (φ.restrictScalars ℝ)).symm_apply_apply z)

/-- The representation on `ℂⁿ` as an object of the type of all complex representations. -/
abbrev _root_.TopComb.ComplexModule.rep (M : ComplexModule G) : ComplexRep G := ⟨M.Space⟩

/-- **The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))`** of an extension of `F` to stable maps. -/
def onStable (X Y : C.FullSubcategory) (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    F.obj X ⟶ F.obj Y :=
  StableClasses.lift (fun M c ↦ E.onClasses M.rep c)
    (fun U M L φ hφ c ↦ E.onClasses_stab (U := U.rep) (V := M.rep) (W := L.rep) φ hφ c) z

/-- The value on a stable class which is represented by a map `S^V ∧ X → S^V ∧ Y`. -/
theorem onStable_stableClass (V : ComplexRep G) {X Y : C.FullSubcategory}
    (c : RepClasses X.obj.smul_pt Y.obj.smul_pt V) :
    E.onStable X Y (stableClass c) = E.onClasses V c := by
  obtain ⟨M, e, he⟩ := exists_complexModule G V
  let φ : (ComplexRep.zero G × V) ≃ₗ[ℂ] M.rep := (LinearEquiv.uniqueProd (M₂ := PUnit)).trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  rw [← stableClass_stab hφ c, ← E.onClasses_stab φ hφ c]
  exact StableClasses.lift_stableClass _ _ M _

/-- The value on the class of a map `f : S^V ∧ X → S^V ∧ Y`. -/
theorem onStable_mk (V : ComplexRep G) {X Y : C.FullSubcategory}
    (f : hC.obj V X ⟶ hC.obj V Y) :
    E.onStable X Y (stableClass (V := V) (.mk f.hom)) = E.act V f :=
  E.onStable_stableClass V _

end StableExtension

/-! ### The extension of a stable homology theory -/

variable [Finite G] {A : Type*} [AddCommGroup A]

/-- The degrees in the composite of two suspension maps. -/
theorem map_degree_sum (ρ : repRing ℂ G →+ A) {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (a : A) :
    a + ρ V.repClass + ρ U.repClass = a + ρ W.repClass := by
  rw [← ComplexRep.repClass_congr (U := U.prod V) φ hφ, ComplexRep.repClass_prod, map_add,
    add_right_comm, add_assoc]

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A)

/-- The composite of two suspension maps for an isomorphism `U ⊕ V ≅ W`. -/
theorem σRep_sum {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (a : A) (X : C.FullSubcategory) :
    T.σRep V a X (hC.obj V X).property ≫ T.σRep U _ (hC.obj V X)
        (hC.obj U (hC.obj V X)).property ≫ (T.h _).map (sumHom hC φ hφ X) ≫
          (eqToHom (congrArg T.h (map_degree_sum T.ρ φ hφ a))).app _ =
      T.σRep W a X (hC.obj W X).property := by
  have h1 := T.σRep_prod U V a X (hC.obj V X).property (hC.obj U (hC.obj V X)).property
    (hC.obj (U.prod V) X).property
  have h2 := T.σRep_congr (U := U.prod V) φ hφ a X (hC.obj (U.prod V) X).property
    (hC.obj W X).property
  rw [← h2, ← h1, ← prodHom_comp_congrHom, Functor.map_comp]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ (NatTrans.naturality_assoc _ (congrHom hC (U := U.prod V) φ hφ X) _)
  rw [← NatTrans.comp_app, eqToHom_trans]

/-- **The extension of the functor `h_a` of a stable homology theory to stable maps** (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 9, p. 160): a map `f : S^V ∧ X → S^V ∧ Y` gives the
composite `h_a(X) ≅ h_{a+V}(S^V ∧ X) → h_{a+V}(S^V ∧ Y) ≅ h_a(Y)`. -/
def extension (a : A) : StableExtension hC (T.h a) where
  act V {X Y} f :=
    have := T.isIso_σRep V a Y (hC.obj V Y).property
    T.σRep V a X (hC.obj V X).property ≫ (T.h _).map f ≫
      inv (T.σRep V a Y (hC.obj V Y).property)
  act_comp V {X Y Z} f g := by
    have := T.isIso_σRep V a Y (hC.obj V Y).property
    simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  act_suspHom V {X Y} f := by
    have := T.isIso_σRep V a Y (hC.obj V Y).property
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (T.σRep_naturality V a f (hC.obj V X).property (hC.obj V Y).property).symm
  act_congr V {X Y} f g h := by rw [T.homotopy_invariance _ f g h]
  act_sum {U V W} φ hφ X Y f f' h := by
    have := T.isIso_σRep V a Y (hC.obj V Y).property
    have := T.isIso_σRep W a Y (hC.obj W Y).property
    rw [← Category.assoc, IsIso.comp_inv_eq]
    rw [← T.σRep_sum hC φ hφ a X, ← T.σRep_sum hC φ hφ a Y]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    have h1 := T.σRep_naturality U (a + T.ρ V.repClass) f (hC.obj U (hC.obj V X)).property
      (hC.obj U (hC.obj V Y)).property
    rw [← NatTrans.naturality, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]
    exact ((reassoc_of% h1) _).symm

end StableHomologyTheory

/-! ### The extension of a stable cohomology theory -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A)

/-- The composite of two suspension maps for an isomorphism `U ⊕ V ≅ W`. -/
theorem σRep_sum {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (a : A) (X : C.FullSubcategory) :
    T.σRep V a X (hC.obj V X).property ≫ T.σRep U _ (hC.obj V X)
        (hC.obj U (hC.obj V X)).property ≫
          (eqToHom (congrArg T.h (map_degree_sum T.ρ φ hφ a))).app _ =
      T.σRep W a X (hC.obj W X).property ≫ (T.h _).map (sumHom hC φ hφ X).op := by
  have h1 := T.σRep_prod U V a X (hC.obj V X).property (hC.obj U (hC.obj V X)).property
    (hC.obj (U.prod V) X).property
  have h2 := T.σRep_congr (U := U.prod V) φ hφ a X (hC.obj (U.prod V) X).property
    (hC.obj W X).property
  have h3 : T.h (a + T.ρ W.repClass) = T.h (a + T.ρ (U.prod V).repClass) := by
    rw [ComplexRep.repClass_congr (U := U.prod V) φ hφ]
  rw [← cancel_mono ((eqToHom h3).app _)]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app, eqToHom_trans, (eqToHom h3).naturality (sumHom hC φ hφ X).op,
    ← prodHom_comp_congrHom, op_comp,
    Functor.map_comp]
  refine h1.trans ?_
  rw [← h2]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact (eqToHom h3).naturality_assoc (congrHom hC (U := U.prod V) φ hφ X).op _

/-- **The extension of the functor `h^a` of a stable cohomology theory to stable maps** (T. tom
Dieck, *Transformation Groups*, II.(8.13), Exercise 9, p. 160): a map `f : S^V ∧ X → S^V ∧ Y` gives
the composite `h^a(Y) ≅ h^{a+V}(S^V ∧ Y) → h^{a+V}(S^V ∧ X) ≅ h^a(X)`. -/
def extension (a : A) : StableExtension hC (T.h a).rightOp where
  act V {X Y} f :=
    have := T.isIso_σRep V a X (hC.obj V X).property
    (T.σRep V a Y (hC.obj V Y).property ≫ (T.h _).map f.op ≫
      inv (T.σRep V a X (hC.obj V X).property)).op
  act_comp V {X Y Z} f g := by
    have := T.isIso_σRep V a X (hC.obj V X).property
    have := T.isIso_σRep V a Y (hC.obj V Y).property
    rw [← op_comp]
    simp only [op_comp, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  act_suspHom V {X Y} f := by
    have := T.isIso_σRep V a X (hC.obj V X).property
    refine congrArg Quiver.Hom.op ?_
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (T.σRep_naturality V a f (hC.obj V X).property (hC.obj V Y).property).symm
  act_congr V {X Y} f g h := by rw [T.homotopy_invariance _ f g h]
  act_sum {U V W} φ hφ X Y f f' h := by
    have := T.isIso_σRep V a X (hC.obj V X).property
    have := T.isIso_σRep W a X (hC.obj W X).property
    refine congrArg Quiver.Hom.op ?_
    rw [← Category.assoc, IsIso.comp_inv_eq, ← cancel_mono ((T.h _).map (sumHom hC φ hφ X).op)]
    simp only [Category.assoc]
    rw [← T.σRep_sum hC φ hφ a X, ← Functor.map_comp, ← op_comp, h, op_comp, Functor.map_comp,
      ← Category.assoc, ← T.σRep_sum hC φ hφ a Y]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    have h1 := T.σRep_naturality U (a + T.ρ V.repClass) f (hC.obj U (hC.obj V X)).property
      (hC.obj U (hC.obj V Y)).property
    rw [← NatTrans.naturality]
    exact ((reassoc_of% h1) _).symm

end StableCohomologyTheory

end TopComb

module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories

/-!
# Stable equivariant cohomology theories

`TopComb.StableCohomologyTheory C A` is the notion of a stable equivariant cohomology theory graded
over an abelian group `A`: contravariant functors `h^a`, `a ∈ A`, with suspension isomorphisms
`h^a(X) ≅ h^{a+V}(S^V ∧ X)` for all complex representations `V` and `h^a(X) ≅ h^{a+1}(S¹ ∧ X)`. It
is the dual of `TopComb.StableHomologyTheory`; see T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 145. The unstable theories contained in it are
`TopComb.StableCohomologyTheory.unstable`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] [Finite G] (C : ObjectProperty (PointedGSpace.{u} G))
  (A : Type*) [AddCommGroup A]

/-- **A (stable) equivariant cohomology theory graded over the abelian group `A`** (T. tom Dieck,
*Transformation Groups*, p. 145, the dual of (6.8)) on the full subcategory `C` of the category of
pointed `G`-spaces. The data are contravariant functors `h^a`, `a ∈ A`, homomorphisms `ρ : R(G) → A`
and `ι : ℤ → A`, and natural transformations `σ^V : h^a(X) → h^{a+V}(S^V ∧ X)`, for each complex
representation `V`, and `σ^a : h^a(X) → h^{a+1}(S¹ ∧ X)`. As for homology, the equalities in `A`
which are needed to compare the degrees appear as the morphisms `eqToHom`. -/
structure StableCohomologyTheory where
  /-- The functors `h^a`. -/
  h : A → C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}
  /-- The homomorphism `R(G) → A`. -/
  ρ : repRing ℂ G →+ A
  /-- The homomorphism `ℤ → A`. -/
  ι : ℤ →+ A
  /-- The suspension maps `σ^V`. -/
  σRep : ∀ (V : ComplexRep G) (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)),
    (h a).obj (.op X) ⟶ (h (a + ρ V.repClass)).obj (.op ⟨_, hX⟩)
  σRep_naturality : ∀ (V : ComplexRep G) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
    (h a).map f.op ≫ σRep V a X hX = σRep V a Y hY ≫
      (h _).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩))
  /-- The suspension maps `σ^a`. -/
  σ : ∀ (a : A) (X : C.FullSubcategory) (hX : C ((suspension (TrivialRep G 1)).obj X.obj)),
    (h a).obj (.op X) ⟶ (h (a + ι 1)).obj (.op ⟨_, hX⟩)
  σ_naturality : ∀ (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
    (h a).map f.op ≫ σ a X hX = σ a Y hY ≫
      (h _).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩))
  homotopy_invariance : ∀ (a : A) {X Y : C.FullSubcategory} (f g : X ⟶ Y),
    Homotopic f.hom g.hom → (h a).map f.op = (h a).map g.op
  isIso_σ : ∀ a X hX, IsIso (σ a X hX)
  exact : ∀ (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hf : C (cone f.hom)),
    Function.Exact
      ((h a).map (Quiver.Hom.op (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩)))
      ((h a).map f.op)
  isIso_σRep : ∀ V a X hX, IsIso (σRep V a X hX)
  σRep_prod : ∀ (U V : ComplexRep G) (a : A) (X : C.FullSubcategory) (hV) (hU) (hUV),
    σRep V a X hV ≫ σRep U _ ⟨_, hV⟩ hU ≫
        (eqToHom (congrArg h (by rw [ComplexRep.repClass_prod, map_add, add_right_comm,
          add_assoc]))).app _ =
      σRep (U.prod V) a X hUV ≫ (h _).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hUV⟩))
  σRep_twist : ∀ (V : ComplexRep G) (a : A) (X : C.FullSubcategory) (h1) (hV1) (hV) (h1V),
    σ a X h1 ≫ σRep V _ ⟨_, h1⟩ hV1 ≫
        (h _).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionTwist V X.obj) :
          (⟨_, h1V⟩ : C.FullSubcategory) ⟶ ⟨_, hV1⟩)) ≫
        (eqToHom (congrArg h (add_right_comm _ _ _))).app _ =
      σRep V a X hV ≫ σ _ ⟨_, hV⟩ h1V
  σRep_congr : ∀ {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (a : A) (X : C.FullSubcategory) (hU) (hV),
    σRep V a X hV ≫ (h _).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionCongr e he X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hV⟩)) ≫
        (eqToHom (congrArg h (by rw [ComplexRep.repClass_congr e he]))).app _ =
      σRep U a X hU

variable {C A}

/-- **The unstable theories in a stable cohomology theory**: for each `a ∈ A` the functors
`h^{a+n}` and the suspension maps `σ^{a+n}`, `n ∈ ℤ`, form an unstable cohomology theory. -/
def StableCohomologyTheory.unstable (T : StableCohomologyTheory.{u, v, w} C A) (a : A) :
    UnstableCohomologyTheory.{u, v, w} C where
  h n := T.h (a + T.ι n)
  σ n X hX := T.σ _ X hX ≫ (eqToHom (congrArg T.h (by rw [map_add, add_assoc]))).app _
  σ_naturality n X Y f hX hY := by
    rw [← Category.assoc, T.σ_naturality _ f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  homotopy_invariance n X Y f g hfg := T.homotopy_invariance _ f g hfg
  isIso_σ n X hX := by
    have := T.isIso_σ (a + T.ι n) X hX
    infer_instance
  exact n X Y f hf := T.exact _ f hf

/-- **A natural transformation between two stable cohomology theories** with the same homomorphisms
`R(G) → A` and `ℤ → A`: natural transformations `t_a : h^a → k^a` which commute with the suspension
maps `σ^a` and `σ^V`. -/
structure StableCohomologyTheory.Transformation (S T : StableCohomologyTheory.{u, v, w} C A)
    (hρ : S.ρ = T.ρ) (hι : S.ι = T.ι) where
  /-- The natural transformations `t_a`. -/
  t : ∀ a : A, S.h a ⟶ T.h a
  σ_comm : ∀ a X hX, S.σ a X hX ≫ (t _).app _ =
    (t a).app _ ≫ T.σ a X hX ≫ (eqToHom (congrArg T.h (by rw [hι]))).app _
  σRep_comm : ∀ V a X hX, S.σRep V a X hX ≫ (t _).app _ =
    (t a).app _ ≫ T.σRep V a X hX ≫ (eqToHom (congrArg T.h (by rw [hρ]))).app _

end TopComb

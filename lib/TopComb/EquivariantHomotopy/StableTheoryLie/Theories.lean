module

public import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationGroup
public import TopComb.EquivariantHomotopy.StableLocalization.CohomologyTheory

/-!
# Stable equivariant theories for a class of representations

Let `𝒜` be a class of complex representations of a group `G` (`TopComb.AdmissibleReps`). For a
compact Lie group `𝒜` is the class of the continuous representations. The definition of a stable
equivariant homology theory graded over an abelian group `A` in T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, (6.8), p. 144–145, uses a homomorphism `R(G) → A` and suspension
isomorphisms `σ^V` for the representations `V`. Here `V` runs through the class `𝒜` and `R(G)` is
the Grothendieck group `TopComb.AdmissibleReps.RepGroup 𝒜`.

* `TopComb.StableHomologyTheoryOver 𝒜 C A`: the stable homology theories;
* `TopComb.StableCohomologyTheoryOver 𝒜 C A`: the stable cohomology theories;
* `TopComb.StableHomologyTheoryOver.unstable`, `TopComb.StableCohomologyTheoryOver.unstable`: the
  unstable theories in a stable theory;
* `TopComb.StableHomologyTheoryOver.ofTransport`, `TopComb.StableCohomologyTheoryOver.ofTransport`:
  theories which are given by relations between the elements of their groups;
* `TopComb.StableHomologyTheoryOver.Transformation`,
  `TopComb.StableCohomologyTheoryOver.Transformation`: natural transformations of theories.

For a finite group and the class of all representations these are the notions
`TopComb.StableHomologyTheory` and `TopComb.StableCohomologyTheory`; see
`TopComb.StableHomologyTheory.over` and `TopComb.StableCohomologyTheory.over`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G] (𝒜 : AdmissibleReps G) (C : ObjectProperty (PointedGSpace.{u} G))
  (A : Type*) [AddCommGroup A]

/-- **A (stable) equivariant homology theory graded over the abelian group `A`** (T. tom Dieck,
*Transformation Groups*, (6.8), p. 144–145) on the full subcategory `C` of the category of pointed
`G`-spaces. The data are functors `h_a`, `a ∈ A`, homomorphisms `ρ : R(G) → A` and `ι : ℤ → A`, and
natural transformations `σ^V : h_a(X) → h_{a+V}(S^V ∧ X)`, for each representation `V` of the class
`𝒜`, and `σ_a : h_a(X) → h_{a+1}(S¹ ∧ X)`. The first four axioms state that for each `a` the
functors `h_{a+n}`, `n ∈ ℤ`, form an unstable homology theory; see
`StableHomologyTheoryOver.unstable`. The equalities in `A` which are needed to compare the degrees
appear as the morphisms `eqToHom`. -/
structure StableHomologyTheoryOver where
  /-- The functors `h_a`. -/
  h : A → C.FullSubcategory ⥤ AddCommGrpCat.{w}
  /-- The homomorphism `R(G) → A`. -/
  ρ : 𝒜.RepGroup →+ A
  /-- The homomorphism `ℤ → A`. -/
  ι : ℤ →+ A
  /-- The suspension maps `σ^V`. -/
  σRep : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)), (h a).obj X ⟶ (h (a + ρ (classOf hV))).obj ⟨_, hX⟩
  σRep_naturality : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) {X Y : C.FullSubcategory}
      (f : X ⟶ Y) (hX) (hY),
    (h a).map f ≫ σRep V hV a Y hY =
      σRep V hV a X hX ≫ (h _).map (ObjectProperty.homMk ((suspension V).map f.hom))
  /-- The suspension maps `σ_a`. -/
  σ : ∀ (a : A) (X : C.FullSubcategory) (hX : C ((suspension (TrivialRep G 1)).obj X.obj)),
    (h a).obj X ⟶ (h (a + ι 1)).obj ⟨_, hX⟩
  σ_naturality : ∀ (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
    (h a).map f ≫ σ a Y hY =
      σ a X hX ≫ (h _).map (ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom))
  homotopy_invariance : ∀ (a : A) {X Y : C.FullSubcategory} (f g : X ⟶ Y),
    Homotopic f.hom g.hom → (h a).map f = (h a).map g
  isIso_σ : ∀ a X hX, IsIso (σ a X hX)
  exact : ∀ (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hf : C (cone f.hom)),
    Function.Exact ((h a).map f)
      ((h a).map (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩))
  isIso_σRep : ∀ V hV a X hX, IsIso (σRep V hV a X hX)
  σRep_prod : ∀ (U V : ComplexRep G) (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory)
      (h1) (h2) (h3),
    σRep V hV a X h1 ≫ σRep U hU _ ⟨_, h1⟩ h2 ≫
        (h _).map (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩) ≫
        (eqToHom (congrArg h (by rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm,
          add_assoc]))).app _ =
      σRep (U.prod V) (prod_mem hU hV) a X h3
  σRep_twist : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) (h1) (h2) (h3)
      (h4),
    σ a X h1 ≫ σRep V hV _ ⟨_, h1⟩ h2 =
      σRep V hV a X h3 ≫ σ _ ⟨_, h3⟩ h4 ≫
        (h _).map (ObjectProperty.homMk (suspensionTwist V X.obj)) ≫
        (eqToHom (congrArg h (add_right_comm _ _ _))).app _
  σRep_congr : ∀ {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) (h1) (h2),
    σRep U hU a X h1 ≫ (h _).map (ObjectProperty.homMk (suspensionCongr e he X.obj) :
        (⟨_, h1⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩) ≫
        (eqToHom (congrArg h (by rw [classOf_congr ⟨e, he⟩ hU hV]))).app _ =
      σRep V hV a X h2

variable {𝒜 C A}

/-- **The unstable theories in a stable theory**, axiom (i) of (6.8): for each `a ∈ A` the functors
`h_{a+n}` and the suspension maps `σ_{a+n}`, `n ∈ ℤ`, form an unstable homology theory. -/
def StableHomologyTheoryOver.unstable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A) (a : A) :
    UnstableHomologyTheory.{u, v, w} C where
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

/-- **A natural transformation between two stable homology theories** with the same homomorphisms
`R(G) → A` and `ℤ → A` (T. tom Dieck, *Transformation Groups*, p. 146): natural transformations
`t_a : h_a → k_a` which commute with the suspension maps `σ_a` and `σ^V`. -/
structure StableHomologyTheoryOver.Transformation (S T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
    (hρ : S.ρ = T.ρ) (hι : S.ι = T.ι) where
  /-- The natural transformations `t_a`. -/
  t : ∀ a : A, S.h a ⟶ T.h a
  σ_comm : ∀ a X hX, S.σ a X hX ≫ (t _).app _ =
    (t a).app X ≫ T.σ a X hX ≫ (eqToHom (congrArg T.h (by rw [hι]))).app _
  σRep_comm : ∀ V hV a X hX, S.σRep V hV a X hX ≫ (t _).app _ =
    (t a).app X ≫ T.σRep V hV a X hX ≫ (eqToHom (congrArg T.h (by rw [hρ]))).app _


variable (𝒜 C A)

/-- **A (stable) equivariant cohomology theory graded over the abelian group `A`** (T. tom Dieck,
*Transformation Groups*, p. 145, the dual of (6.8)) on the full subcategory `C` of the category of
pointed `G`-spaces. The data are contravariant functors `h^a`, `a ∈ A`, homomorphisms `ρ : R(G) → A`
and `ι : ℤ → A`, and natural transformations `σ^V : h^a(X) → h^{a+V}(S^V ∧ X)`, for each
representation `V` of the class `𝒜`, and `σ^a : h^a(X) → h^{a+1}(S¹ ∧ X)`. As for homology, the
equalities in `A` which are needed to compare the degrees appear as the morphisms `eqToHom`. -/
structure StableCohomologyTheoryOver where
  /-- The functors `h^a`. -/
  h : A → C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}
  /-- The homomorphism `R(G) → A`. -/
  ρ : 𝒜.RepGroup →+ A
  /-- The homomorphism `ℤ → A`. -/
  ι : ℤ →+ A
  /-- The suspension maps `σ^V`. -/
  σRep : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)),
    (h a).obj (.op X) ⟶ (h (a + ρ (classOf hV))).obj (.op ⟨_, hX⟩)
  σRep_naturality : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) {X Y : C.FullSubcategory}
      (f : X ⟶ Y) (hX) (hY),
    (h a).map f.op ≫ σRep V hV a X hX = σRep V hV a Y hY ≫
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
  isIso_σRep : ∀ V hV a X hX, IsIso (σRep V hV a X hX)
  σRep_prod : ∀ (U V : ComplexRep G) (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory)
      (h1) (h2) (h3),
    σRep V hV a X h1 ≫ σRep U hU _ ⟨_, h1⟩ h2 ≫
        (eqToHom (congrArg h (by rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm,
          add_assoc]))).app _ =
      σRep (U.prod V) (prod_mem hU hV) a X h3 ≫ (h _).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩))
  σRep_twist : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) (h1) (h2) (h3)
      (h4),
    σ a X h1 ≫ σRep V hV _ ⟨_, h1⟩ h2 ≫
        (h _).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionTwist V X.obj) :
          (⟨_, h4⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩)) ≫
        (eqToHom (congrArg h (add_right_comm _ _ _))).app _ =
      σRep V hV a X h3 ≫ σ _ ⟨_, h3⟩ h4
  σRep_congr : ∀ {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) (h1) (h2),
    σRep V hV a X h2 ≫ (h _).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionCongr e he X.obj) :
          (⟨_, h1⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩)) ≫
        (eqToHom (congrArg h (by rw [classOf_congr ⟨e, he⟩ hU hV]))).app _ =
      σRep U hU a X h1

variable {𝒜 C A}

/-- **The unstable theories in a stable cohomology theory**: for each `a ∈ A` the functors
`h^{a+n}` and the suspension maps `σ^{a+n}`, `n ∈ ℤ`, form an unstable cohomology theory. -/
def StableCohomologyTheoryOver.unstable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A) (a : A) :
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
structure StableCohomologyTheoryOver.Transformation (S T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C
    A)
    (hρ : S.ρ = T.ρ) (hι : S.ι = T.ι) where
  /-- The natural transformations `t_a`. -/
  t : ∀ a : A, S.h a ⟶ T.h a
  σ_comm : ∀ a X hX, S.σ a X hX ≫ (t _).app _ =
    (t a).app _ ≫ T.σ a X hX ≫ (eqToHom (congrArg T.h (by rw [hι]))).app _
  σRep_comm : ∀ V hV a X hX, S.σRep V hV a X hX ≫ (t _).app _ =
    (t a).app _ ≫ T.σRep V hV a X hX ≫ (eqToHom (congrArg T.h (by rw [hρ]))).app _

/-! ### Theories given by elementwise relations -/

/-- A morphism `eqToHom` between two functors of a family is a given system of maps `t` between the
groups of the family for equal indices, if `t` is the identity for the equality `a = a`. -/
theorem eqToHom_app_eq_transport {ι D : Type*} [Category D] (h : ι → D ⥤ AddCommGrpCat.{w}) {X : D}
    (t : ∀ {a b : ι}, a = b → (h a).obj X → (h b).obj X) (ht : ∀ a z, t (rfl : a = a) z = z)
    {a b : ι} (e : a = b) (p : h a = h b) (z : (h a).obj X) : (eqToHom p).app X z = t e z := by
  subst e
  exact (ht a z).symm

section Transport

variable (h : A → C.FullSubcategory ⥤ AddCommGrpCat.{w}) (ρ : 𝒜.RepGroup →+ A) (ι : ℤ →+ A)
  (t : ∀ (X : C.FullSubcategory) {a b : A}, a = b → (h a).obj X → (h b).obj X)
  (t_refl : ∀ X a z, t X (rfl : a = a) z = z)
  (sRep : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b : A}, a + ρ (classOf hV) = b →
    ∀ (X : C.FullSubcategory) (hX : C ((suspension V).obj X.obj)), (h a).obj X ⟶ (h b).obj ⟨_, hX⟩)
  (s : ∀ {a b : A}, a + ι 1 = b → ∀ (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj)), (h a).obj X ⟶ (h b).obj ⟨_, hX⟩)

/-- **A stable homology theory from elementwise relations.** The suspension maps are given for all
degrees `b` with `b = a + V` or `b = a + 1`, and the relations between them compare groups in equal
degrees by given maps `t : h_a(X) → h_b(X)` for `a = b`, which are the identity for the equality
`a = a`. -/
def StableHomologyTheoryOver.ofTransport
    (sRep_naturality : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b : A} (e : a + ρ (classOf hV) = b)
      {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY), (h a).map f ≫ sRep V hV e Y hY =
        sRep V hV e X hX ≫ (h b).map (ObjectProperty.homMk ((suspension V).map f.hom)))
    (s_naturality : ∀ {a b : A} (e : a + ι 1 = b) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
      (h a).map f ≫ s e Y hY =
        s e X hX ≫ (h b).map (ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom)))
    (homotopy_invariance : ∀ (a : A) {X Y : C.FullSubcategory} (f g : X ⟶ Y),
      Homotopic f.hom g.hom → (h a).map f = (h a).map g)
    (isIso_s : ∀ {a b : A} (e : a + ι 1 = b) X hX, IsIso (s e X hX))
    (exact : ∀ (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hf : C (cone f.hom)),
      Function.Exact ((h a).map f)
        ((h a).map (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩)))
    (isIso_sRep : ∀ V hV {a b : A} (e : a + ρ (classOf hV) = b) X hX, IsIso (sRep V hV e X hX))
    (sRep_prod : ∀ (U V : ComplexRep G) (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {a b c d : A}
        (e₁ : a + ρ (classOf hV) = b) (e₂ : b + ρ (classOf hU) = c)
        (e₃ : a + ρ (classOf (prod_mem hU hV)) = d) (e : c = d) (X : C.FullSubcategory)
        (h1) (h2) (h3) (z : (h a).obj X),
      t _ e ((h c).map (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩)
            (sRep U hU e₂ ⟨_, h1⟩ h2 (sRep V hV e₁ X h1 z))) =
        sRep (U.prod V) (prod_mem hU hV) e₃ X h3 z)
    (sRep_twist : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b b' c d : A} (e₁ : a + ι 1 = b)
        (e₂ : b + ρ (classOf hV) = c) (e₃ : a + ρ (classOf hV) = b') (e₄ : b' + ι 1 = d)
        (e : d = c) (X : C.FullSubcategory) (h1) (h2) (h3) (h4) (z : (h a).obj X),
      sRep V hV e₂ ⟨_, h1⟩ h2 (s e₁ X h1 z) =
        t _ e ((h d).map (ObjectProperty.homMk (suspensionTwist V X.obj) :
          (⟨_, h4⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩) (s e₄ ⟨_, h3⟩ h4 (sRep V hV e₃ X h3 z))))
    (sRep_congr : ∀ {U V : ComplexRep G} (i : U ≃ₗ[ℂ] V) (hi : ∀ (g : G) u, i (g • u) = g • i u)
        (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {a b c : A} (e₁ : a + ρ (classOf hU) = b)
        (e₂ : a + ρ (classOf hV) = c) (e : b = c) (X : C.FullSubcategory) (h1) (h2)
        (z : (h a).obj X),
      t _ e ((h b).map (ObjectProperty.homMk (suspensionCongr i hi X.obj) :
          (⟨_, h1⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩) (sRep U hU e₁ X h1 z)) = sRep V hV e₂ X h2 z) :
    StableHomologyTheoryOver.{u, v, w} 𝒜 C A where
  h := h
  ρ := ρ
  ι := ι
  σRep V hV _ := sRep V hV rfl
  σRep_naturality V hV _ _ _ := sRep_naturality V hV rfl
  σ _ := s rfl
  σ_naturality _ _ _ := s_naturality rfl
  homotopy_invariance := homotopy_invariance
  isIso_σ _ := isIso_s rfl
  exact := exact
  isIso_σRep V hV _ := isIso_sRep V hV rfl
  σRep_prod U V hU hV a X h1 h2 h3 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_app_eq_transport h (t _) (t_refl _) (by
      rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm, add_assoc]) _ _).trans
        (sRep_prod U V hU hV rfl rfl rfl _ X h1 h2 h3 z))
  σRep_twist V hV a X h1 h2 h3 h4 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (sRep_twist V hV rfl rfl rfl rfl (add_right_comm _ _ _) X h1 h2 h3 h4 z).trans
      (eqToHom_app_eq_transport h (t _) (t_refl _) _ _ _).symm)
  σRep_congr i hi hU hV a X h1 h2 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_app_eq_transport h (t _) (t_refl _) (by rw [classOf_congr ⟨i, hi⟩ hU hV]) _ _).trans
      (sRep_congr i hi hU hV rfl rfl _ X h1 h2 z))

end Transport

section TransportCohomology

variable (h : A → C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}) (ρ : 𝒜.RepGroup →+ A) (ι : ℤ →+ A)
  (t : ∀ (X : C.FullSubcategory) {a b : A}, a = b → (h a).obj (.op X) → (h b).obj (.op X))
  (t_refl : ∀ X a z, t X (rfl : a = a) z = z)
  (sRep : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b : A}, a + ρ (classOf hV) = b →
    ∀ (X : C.FullSubcategory) (hX : C ((suspension V).obj X.obj)),
      (h a).obj (.op X) ⟶ (h b).obj (.op ⟨_, hX⟩))
  (s : ∀ {a b : A}, a + ι 1 = b → ∀ (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj)),
      (h a).obj (.op X) ⟶ (h b).obj (.op ⟨_, hX⟩))

/-- **A stable cohomology theory from elementwise relations**, as in
`TopComb.StableHomologyTheoryOver.ofTransport`. -/
def StableCohomologyTheoryOver.ofTransport
    (sRep_naturality : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b : A} (e : a + ρ (classOf hV) = b)
      {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY), (h a).map f.op ≫ sRep V hV e X hX =
        sRep V hV e Y hY ≫ (h b).map (Quiver.Hom.op (ObjectProperty.homMk
          ((suspension V).map f.hom) : (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)))
    (s_naturality : ∀ {a b : A} (e : a + ι 1 = b) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
      (h a).map f.op ≫ s e X hX = s e Y hY ≫ (h b).map (Quiver.Hom.op (ObjectProperty.homMk
        ((suspension (TrivialRep G 1)).map f.hom) : (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)))
    (homotopy_invariance : ∀ (a : A) {X Y : C.FullSubcategory} (f g : X ⟶ Y),
      Homotopic f.hom g.hom → (h a).map f.op = (h a).map g.op)
    (isIso_s : ∀ {a b : A} (e : a + ι 1 = b) X hX, IsIso (s e X hX))
    (exact : ∀ (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hf : C (cone f.hom)),
      Function.Exact
        ((h a).map (Quiver.Hom.op (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩)))
        ((h a).map f.op))
    (isIso_sRep : ∀ V hV {a b : A} (e : a + ρ (classOf hV) = b) X hX, IsIso (sRep V hV e X hX))
    (sRep_prod : ∀ (U V : ComplexRep G) (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {a b c d : A}
        (e₁ : a + ρ (classOf hV) = b) (e₂ : b + ρ (classOf hU) = c)
        (e₃ : a + ρ (classOf (prod_mem hU hV)) = d) (e : c = d) (X : C.FullSubcategory)
        (h1) (h2) (h3) (z : (h a).obj (.op X)),
      t ⟨_, h2⟩ e (sRep U hU e₂ ⟨_, h1⟩ h2 (sRep V hV e₁ X h1 z)) =
        (h d).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩)) (sRep (U.prod V) (prod_mem hU hV) e₃ X h3 z))
    (sRep_twist : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b b' c d : A} (e₁ : a + ι 1 = b)
        (e₂ : b + ρ (classOf hV) = c) (e₃ : a + ρ (classOf hV) = b') (e₄ : b' + ι 1 = d)
        (e : c = d) (X : C.FullSubcategory) (h1) (h2) (h3) (h4) (z : (h a).obj (.op X)),
      t ⟨_, h4⟩ e ((h c).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionTwist V X.obj) :
          (⟨_, h4⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩)) (sRep V hV e₂ ⟨_, h1⟩ h2 (s e₁ X h1 z))) =
        s e₄ ⟨_, h3⟩ h4 (sRep V hV e₃ X h3 z))
    (sRep_congr : ∀ {U V : ComplexRep G} (i : U ≃ₗ[ℂ] V) (hi : ∀ (g : G) u, i (g • u) = g • i u)
        (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {a b c : A} (e₁ : a + ρ (classOf hU) = b)
        (e₂ : a + ρ (classOf hV) = c) (e : c = b) (X : C.FullSubcategory) (h1) (h2)
        (z : (h a).obj (.op X)),
      t ⟨_, h1⟩ e ((h c).map (Quiver.Hom.op (ObjectProperty.homMk (suspensionCongr i hi X.obj) :
          (⟨_, h1⟩ : C.FullSubcategory) ⟶ ⟨_, h2⟩)) (sRep V hV e₂ X h2 z)) = sRep U hU e₁ X h1 z) :
    StableCohomologyTheoryOver.{u, v, w} 𝒜 C A where
  h := h
  ρ := ρ
  ι := ι
  σRep V hV _ := sRep V hV rfl
  σRep_naturality V hV _ _ _ := sRep_naturality V hV rfl
  σ _ := s rfl
  σ_naturality _ _ _ := s_naturality rfl
  homotopy_invariance := homotopy_invariance
  isIso_σ _ := isIso_s rfl
  exact := exact
  isIso_σRep V hV _ := isIso_sRep V hV rfl
  σRep_prod U V hU hV a X h1 h2 h3 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_app_eq_transport h (t ⟨_, h2⟩) (t_refl _) (by
      rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm, add_assoc]) _ _).trans
        (sRep_prod U V hU hV rfl rfl rfl _ X h1 h2 h3 z))
  σRep_twist V hV a X h1 h2 h3 h4 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_app_eq_transport h (t ⟨_, h4⟩) (t_refl _) (add_right_comm _ _ _) _ _).trans
      (sRep_twist V hV rfl rfl rfl rfl _ X h1 h2 h3 h4 z))
  σRep_congr i hi hU hV a X h1 h2 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_app_eq_transport h (t ⟨_, h1⟩) (t_refl _)
      (by rw [classOf_congr ⟨i, hi⟩ hU hV]) _ _).trans
        (sRep_congr i hi hU hV rfl rfl _ X h1 h2 z))

end TransportCohomology

end TopComb

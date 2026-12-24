module

public import TopComb.EquivariantHomotopy.StableTheories.StemAction

/-!
# Extensions to stable maps and suspension isomorphisms

Let `T` be a stable equivariant homology or cohomology theory. A map `f : S^V ∧ X → S^V ∧ Y` gives a
homomorphism between the groups of `X` and `Y` in each degree (`StableHomologyTheory.extension`).
The suspension isomorphisms `σ^U` and `σ_a` carry the homomorphism of `f` to the homomorphism of the
suspension of `f`, considered as a map `S^V ∧ S^U ∧ X → S^V ∧ S^U ∧ Y`:

* `extension_σRep`, `extension_σ`: the general statements.
* `stemMap_σRep`, `stemMap_σ`: the suspension isomorphisms are linear over the ring `ω₀ᴳ`.

This supplements T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 9,
p. 160.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsSuspensionStable C)

/-- The map `f ∧ id` on `S^V ∧ (S^U ∧ X)` and on `S^{V ⊕ U} ∧ X`. -/
theorem PointedGSpace.sumHom_comp_smashHom {U V W : ComplexRep G} (φ : (V × U) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G V) (X : C.FullSubcategory) :
    sumHom hC φ hφ X ≫ StableExtension.smashHom hC W
        (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞)) X =
      StableExtension.smashHom hC V f (hC.obj U X) ≫ sumHom hC φ hφ X := by
  refine ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦ ?_)
  induction z using smash₂_induction with
  | h v u x =>
    refine (congrArg (sphereSmashSpace X.obj.smul_pt
      (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞))).1
        (sphereSumHomeomorph_mk X.obj.smul_pt (φ.restrictScalars ℝ) v u x)).trans ?_
    refine Eq.trans ?_ (sphereSumHomeomorph_mk X.obj.smul_pt (φ.restrictScalars ℝ) (f.1 v) u
      x).symm
    exact congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W X.obj.smul_pt))
      (sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ f (.id G ∞) (v, u))

/-- The map `f ∧ id` on `S¹ ∧ S^V ∧ X` and on `S^V ∧ S¹ ∧ X`. -/
theorem PointedGSpace.suspensionTwist_comp_smashHom (V : ComplexRep G) (f : SphereSelfMap G V)
    (X : PointedGSpace.{u} G) :
    suspensionTwist V X ≫ (sphereSmashSpace ((suspension (TrivialRep G 1)).obj X).smul_pt f :
        (suspension V).obj _ ⟶ (suspension V).obj _) =
      (suspension (TrivialRep G 1)).map (sphereSmashSpace X.smul_pt f :
        (suspension V).obj X ⟶ (suspension V).obj X) ≫ suspensionTwist V X := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using smash₂_induction with
  | h t v x =>
    refine (congrArg (sphereSmashSpace ((suspension (TrivialRep G 1)).obj X).smul_pt f).1
      (twistMap_mk X.smul_pt t v x)).trans ?_
    exact (twistMap_mk X.smul_pt t (f.1 v) x).symm

/-- The interchange map `S¹ ∧ S^V ∧ X → S^V ∧ S¹ ∧ X` is an isomorphism. -/
theorem PointedGSpace.isIso_suspensionTwist (V : ComplexRep G) (X : PointedGSpace.{u} G) :
    IsIso (suspensionTwist V X) :=
  ⟨twistMap X.smul_pt V (TrivialRep G 1), twistMap_comp_twistMap X.smul_pt,
    twistMap_comp_twistMap X.smul_pt⟩

variable [Finite G] {A : Type*} [AddCommGroup A]

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A)

/-- The defining property of the homomorphism of a map `f : S^V ∧ X → S^V ∧ Y`. -/
theorem extension_act_comp (a : A) (V : ComplexRep G) {X Y : C.FullSubcategory}
    (f : hC.obj V X ⟶ hC.obj V Y) :
    (T.extension hC a).act V f ≫ T.σRep V a Y (hC.obj V Y).property =
      T.σRep V a X (hC.obj V X).property ≫ (T.h (a + T.ρ V.repClass)).map f := by
  have := T.isIso_σRep V a Y (hC.obj V Y).property
  rw [← IsIso.eq_comp_inv, Category.assoc]
  rfl

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ^U`.** Here `f'`
is a map `S^V ∧ S^U ∧ X → S^V ∧ S^U ∧ Y` which corresponds to `f : S^W ∧ X → S^W ∧ Y` under an
isomorphism `V ⊕ U ≅ W`. -/
theorem extension_σRep (a : A) {U V W : ComplexRep G} (φ : (V × U) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) {X Y : C.FullSubcategory}
    (f : hC.obj W X ⟶ hC.obj W Y) (f' : hC.obj V (hC.obj U X) ⟶ hC.obj V (hC.obj U Y))
    (h : sumHom hC φ hφ X ≫ f = f' ≫ sumHom hC φ hφ Y) :
    (T.extension hC a).act W f ≫ T.σRep U a Y (hC.obj U Y).property =
      T.σRep U a X (hC.obj U X).property ≫ (T.extension hC (a + T.ρ U.repClass)).act V f' := by
  have h0 := T.isIso_σRep V (a + T.ρ U.repClass) (hC.obj U Y) (hC.obj V (hC.obj U Y)).property
  have h1 := T.extension_act_comp hC a W f
  rw [← T.σRep_sum hC φ hφ a X, ← T.σRep_sum hC φ hφ a Y] at h1
  simp only [Category.assoc] at h1
  rw [← NatTrans.naturality, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc] at h1
  rw [← cancel_mono (T.σRep V (a + T.ρ U.repClass) (hC.obj U Y) (hC.obj V (hC.obj U Y)).property),
    Category.assoc, Category.assoc, T.extension_act_comp hC,
    ← cancel_mono ((T.h _).map (sumHom hC φ hφ Y) ≫
      (eqToHom (congrArg T.h (map_degree_sum T.ρ φ hφ a))).app _)]
  simpa only [Category.assoc] using h1

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ_a`.** Here `f'`
is the map `S^V ∧ S¹ ∧ X → S^V ∧ S¹ ∧ Y` which is given by the suspension of `f`. -/
theorem extension_σ (a : A) (V : ComplexRep G) {X Y : C.FullSubcategory}
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hY : C ((suspension (TrivialRep G 1)).obj Y.obj))
    (hX' : C ((suspension (TrivialRep G 1)).obj (hC.obj V X).obj))
    (hY' : C ((suspension (TrivialRep G 1)).obj (hC.obj V Y).obj))
    (f : hC.obj V X ⟶ hC.obj V Y)
    (f' : hC.obj V ⟨_, hX⟩ ⟶ hC.obj V ⟨_, hY⟩)
    (h : suspensionTwist V X.obj ≫ f'.hom =
      (suspension (TrivialRep G 1)).map f.hom ≫ suspensionTwist V Y.obj) :
    (T.extension hC a).act V f ≫ T.σ a Y hY =
      T.σ a X hX ≫ (T.extension hC (a + T.ι 1)).act V f' := by
  have h0 := T.isIso_σRep V (a + T.ι 1) ⟨_, hY⟩ (hC.obj V ⟨_, hY⟩).property
  have h1 := T.σRep_twist V a X hX (hC.obj V ⟨_, hX⟩).property (hC.obj V X).property hX'
  have h2 := T.σRep_twist V a Y hY (hC.obj V ⟨_, hY⟩).property (hC.obj V Y).property hY'
  have h3 := T.σ_naturality (a + T.ρ V.repClass) f hX' hY'
  rw [← cancel_mono (T.σRep V (a + T.ι 1) ⟨_, hY⟩ (hC.obj V ⟨_, hY⟩).property), Category.assoc,
    Category.assoc, T.extension_act_comp hC, h2, ← Category.assoc, T.extension_act_comp hC,
    ← Category.assoc (T.σ a X hX), h1]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% h3, ← NatTrans.naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun k ↦ T.σ (a + T.ρ V.repClass) (hC.obj V X) hX' ≫ (T.h _).map k ≫ _)
    (ObjectProperty.hom_ext _ h.symm)

/-- The isomorphisms `σ^U` commute with the endomorphisms given by a map `S^V → S^V`. -/
theorem stemMap_σRep_stemClass (a : A) (U : ComplexRep G) (X : C.FullSubcategory) (V : ComplexRep G)
    (f : SphereSelfMap G V) :
    (T.extension hC a).stemMap X (stemClass f) ≫ T.σRep U a X (hC.obj U X).property =
      T.σRep U a X (hC.obj U X).property ≫
        (T.extension hC (a + T.ρ U.repClass)).stemMap (hC.obj U X) (stemClass f) := by
  have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (V × U) (g • p) =
    g • LinearEquiv.refl ℂ (V × U) p := fun _ _ ↦ rfl
  have h1 := (T.extension hC (a + T.ρ U.repClass)).stemMap_stemClass (hC.obj U X) V f
  have h2 := (T.extension hC a).stemMap_stemClass X (V.prod U)
    (sphereSmash ((LinearEquiv.refl ℂ (V × U)).restrictScalars ℝ) hr f (.id G ∞))
  replace h2 := (congrArg _ (stemClass_smash_id _ hr f).symm).trans h2
  exact (congrArg (· ≫ _) h2).trans ((T.extension_σRep hC a (W := V.prod U) _ hr _ _
    (sumHom_comp_smashHom hC _ hr f X)).trans (congrArg (_ ≫ ·) h1.symm))

/-- The isomorphisms `σ^U` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σRep (a : A) (U : ComplexRep G) (X : C.FullSubcategory) (s : StableStem G) :
    (T.extension hC a).stemMap X s ≫ T.σRep U a X (hC.obj U X).property =
      T.σRep U a X (hC.obj U X).property ≫
        (T.extension hC (a + T.ρ U.repClass)).stemMap (hC.obj U X) s := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass s s
  exact T.stemMap_σRep_stemClass hC a U X ⟨TrivialLine G × M.Space⟩ f

/-- The isomorphisms `σ_a` commute with the endomorphisms given by a map `S^V → S^V`. -/
theorem stemMap_σ_stemClass (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hX' : ∀ V : ComplexRep G, C ((suspension (TrivialRep G 1)).obj (hC.obj V X).obj))
    (V : ComplexRep G) (f : SphereSelfMap G V) :
    (T.extension hC a).stemMap X (stemClass f) ≫ T.σ a X hX =
      T.σ a X hX ≫ (T.extension hC (a + T.ι 1)).stemMap ⟨_, hX⟩ (stemClass f) := by
  have h1 := (T.extension hC (a + T.ι 1)).stemMap_stemClass ⟨_, hX⟩ V f
  have h2 := (T.extension hC a).stemMap_stemClass X V f
  exact (congrArg (· ≫ _) h2).trans ((T.extension_σ hC a V hX hX (hX' V) (hX' V) _ _
    (suspensionTwist_comp_smashHom V f X.obj)).trans (congrArg (_ ≫ ·) h1.symm))

/-- The isomorphisms `σ_a` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σ (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hX' : ∀ V : ComplexRep G, C ((suspension (TrivialRep G 1)).obj (hC.obj V X).obj))
    (s : StableStem G) :
    (T.extension hC a).stemMap X s ≫ T.σ a X hX =
      T.σ a X hX ≫ (T.extension hC (a + T.ι 1)).stemMap ⟨_, hX⟩ s := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass s s
  exact T.stemMap_σ_stemClass hC a X hX hX' ⟨TrivialLine G × M.Space⟩ f

end StableHomologyTheory

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A)

/-- The defining property of the homomorphism of a map `f : S^V ∧ X → S^V ∧ Y`. -/
theorem extension_act_comp (a : A) (V : ComplexRep G) {X Y : C.FullSubcategory}
    (f : hC.obj V X ⟶ hC.obj V Y) :
    ((T.extension hC a).act V f).unop ≫ T.σRep V a X (hC.obj V X).property =
      T.σRep V a Y (hC.obj V Y).property ≫ (T.h (a + T.ρ V.repClass)).map f.op := by
  have := T.isIso_σRep V a X (hC.obj V X).property
  rw [← IsIso.eq_comp_inv, Category.assoc]
  rfl

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ^U`.** Here `f'`
is a map `S^V ∧ S^U ∧ X → S^V ∧ S^U ∧ Y` which corresponds to `f : S^W ∧ X → S^W ∧ Y` under an
isomorphism `V ⊕ U ≅ W`. -/
theorem extension_σRep (a : A) {U V W : ComplexRep G} (φ : (V × U) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) {X Y : C.FullSubcategory}
    (f : hC.obj W X ⟶ hC.obj W Y) (f' : hC.obj V (hC.obj U X) ⟶ hC.obj V (hC.obj U Y))
    (h : sumHom hC φ hφ X ≫ f = f' ≫ sumHom hC φ hφ Y) :
    ((T.extension hC a).act W f).unop ≫ T.σRep U a X (hC.obj U X).property =
      T.σRep U a Y (hC.obj U Y).property ≫
        ((T.extension hC (a + T.ρ U.repClass)).act V f').unop := by
  have h0 := T.isIso_σRep V (a + T.ρ U.repClass) (hC.obj U X)
    (hC.obj V (hC.obj U X)).property
  have h1 := congrArg (· ≫ (T.h _).map (sumHom hC φ hφ X).op) (T.extension_act_comp hC a W f)
  simp only [Category.assoc] at h1
  rw [← T.σRep_sum hC φ hφ a X, ← Functor.map_comp, ← op_comp, h, op_comp, Functor.map_comp,
    ← Category.assoc (T.σRep W a Y _), ← T.σRep_sum hC φ hφ a Y] at h1
  simp only [Category.assoc] at h1
  rw [← NatTrans.naturality] at h1
  rw [← cancel_mono (T.σRep V (a + T.ρ U.repClass) (hC.obj U X)
      (hC.obj V (hC.obj U X)).property), Category.assoc,
    Category.assoc, T.extension_act_comp hC,
    ← cancel_mono ((eqToHom (congrArg T.h (map_degree_sum T.ρ φ hφ a))).app _)]
  simpa only [Category.assoc] using h1

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ_a`.** Here `f'`
is the map `S^V ∧ S¹ ∧ X → S^V ∧ S¹ ∧ Y` which is given by the suspension of `f`. -/
theorem extension_σ (a : A) (V : ComplexRep G) {X Y : C.FullSubcategory}
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hY : C ((suspension (TrivialRep G 1)).obj Y.obj))
    (hX' : C ((suspension (TrivialRep G 1)).obj (hC.obj V X).obj))
    (hY' : C ((suspension (TrivialRep G 1)).obj (hC.obj V Y).obj))
    (f : hC.obj V X ⟶ hC.obj V Y)
    (f' : hC.obj V ⟨_, hX⟩ ⟶ hC.obj V ⟨_, hY⟩)
    (h : suspensionTwist V X.obj ≫ f'.hom =
      (suspension (TrivialRep G 1)).map f.hom ≫ suspensionTwist V Y.obj) :
    ((T.extension hC a).act V f).unop ≫ T.σ a X hX =
      T.σ a Y hY ≫ ((T.extension hC (a + T.ι 1)).act V f').unop := by
  have h0 := T.isIso_σRep V (a + T.ι 1) ⟨_, hX⟩ (hC.obj V ⟨_, hX⟩).property
  have h1 := T.σRep_twist V a X hX (hC.obj V ⟨_, hX⟩).property (hC.obj V X).property hX'
  have h2 := T.σRep_twist V a Y hY (hC.obj V ⟨_, hY⟩).property (hC.obj V Y).property hY'
  have h3 := T.σ_naturality (a + T.ρ V.repClass) f hX' hY'
  let t : (⟨_, hX'⟩ : C.FullSubcategory) ⟶ hC.obj V ⟨_, hX⟩ :=
    ObjectProperty.homMk (suspensionTwist V X.obj)
  have ht : IsIso t := by
    obtain ⟨k, hk, hk'⟩ := (isIso_suspensionTwist V X.obj).out
    exact ⟨ObjectProperty.homMk k, ObjectProperty.hom_ext _ hk, ObjectProperty.hom_ext _ hk'⟩
  rw [← cancel_mono (T.σRep V (a + T.ι 1) ⟨_, hX⟩ (hC.obj V ⟨_, hX⟩).property ≫
      (T.h _).map t.op ≫ (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _),
    Category.assoc, Category.assoc, h1, ← Category.assoc, T.extension_act_comp hC,
    Category.assoc, h3, ← Category.assoc, ← h2]
  simp only [Category.assoc]
  rw [reassoc_of% (T.extension_act_comp hC (a + T.ι 1) V f'), ← NatTrans.naturality,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp]
  exact congrArg (fun k ↦ T.σ a Y hY ≫ T.σRep V (a + T.ι 1) ⟨_, hY⟩ _ ≫ (T.h _).map k ≫ _)
    (congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ h.symm))

/-- The isomorphisms `σ^U` commute with the endomorphisms given by a map `S^V → S^V`. -/
theorem stemMap_σRep_stemClass (a : A) (U : ComplexRep G) (X : C.FullSubcategory) (V : ComplexRep G)
    (f : SphereSelfMap G V) :
    ((T.extension hC a).stemMap X (stemClass f)).unop ≫ T.σRep U a X (hC.obj U X).property =
      T.σRep U a X (hC.obj U X).property ≫
        ((T.extension hC (a + T.ρ U.repClass)).stemMap (hC.obj U X) (stemClass f)).unop := by
  have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (V × U) (g • p) =
    g • LinearEquiv.refl ℂ (V × U) p := fun _ _ ↦ rfl
  have h1 := (T.extension hC (a + T.ρ U.repClass)).stemMap_stemClass (hC.obj U X) V f
  have h2 := (T.extension hC a).stemMap_stemClass X (V.prod U)
    (sphereSmash ((LinearEquiv.refl ℂ (V × U)).restrictScalars ℝ) hr f (.id G ∞))
  replace h2 := (congrArg _ (stemClass_smash_id _ hr f).symm).trans h2
  exact (congrArg (·.unop ≫ _) h2).trans ((T.extension_σRep hC a (W := V.prod U) _ hr _ _
    (sumHom_comp_smashHom hC _ hr f X)).trans (congrArg (_ ≫ ·.unop) h1.symm))

/-- The isomorphisms `σ^U` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σRep (a : A) (U : ComplexRep G) (X : C.FullSubcategory) (s : StableStem G) :
    ((T.extension hC a).stemMap X s).unop ≫ T.σRep U a X (hC.obj U X).property =
      T.σRep U a X (hC.obj U X).property ≫
        ((T.extension hC (a + T.ρ U.repClass)).stemMap (hC.obj U X) s).unop := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass s s
  exact T.stemMap_σRep_stemClass hC a U X ⟨TrivialLine G × M.Space⟩ f

/-- The isomorphisms `σ_a` commute with the endomorphisms given by a map `S^V → S^V`. -/
theorem stemMap_σ_stemClass (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hX' : ∀ V : ComplexRep G, C ((suspension (TrivialRep G 1)).obj (hC.obj V X).obj))
    (V : ComplexRep G) (f : SphereSelfMap G V) :
    ((T.extension hC a).stemMap X (stemClass f)).unop ≫ T.σ a X hX =
      T.σ a X hX ≫ ((T.extension hC (a + T.ι 1)).stemMap ⟨_, hX⟩ (stemClass f)).unop := by
  have h1 := (T.extension hC (a + T.ι 1)).stemMap_stemClass ⟨_, hX⟩ V f
  have h2 := (T.extension hC a).stemMap_stemClass X V f
  exact (congrArg (·.unop ≫ _) h2).trans ((T.extension_σ hC a V hX hX (hX' V) (hX' V) _ _
    (suspensionTwist_comp_smashHom V f X.obj)).trans (congrArg (_ ≫ ·.unop) h1.symm))

/-- The isomorphisms `σ_a` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σ (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hX' : ∀ V : ComplexRep G, C ((suspension (TrivialRep G 1)).obj (hC.obj V X).obj))
    (s : StableStem G) :
    ((T.extension hC a).stemMap X s).unop ≫ T.σ a X hX =
      T.σ a X hX ≫ ((T.extension hC (a + T.ι 1)).stemMap ⟨_, hX⟩ s).unop := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass s s
  exact T.stemMap_σ_stemClass hC a X hX hX' ⟨TrivialLine G × M.Space⟩ f

end StableCohomologyTheory

end TopComb

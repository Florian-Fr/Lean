module

public import TopComb.EquivariantHomotopy.StableTheories.SuspensionCompatibility
public import TopComb.EquivariantHomotopy.StableTheoryLie.StemAction

/-!
# The suspension isomorphisms are linear over the ring `ω₀ᴳ`

Let `𝒜` be a class of complex representations of a group `G`, and let `T` be a stable equivariant
homology or cohomology theory over `𝒜`. A map `f : S^V ∧ X → S^V ∧ Y`, `V ∈ 𝒜`, gives a homomorphism
between the groups of `X` and `Y` in each degree. The suspension isomorphisms `σ^U` and `σ_a` carry
this homomorphism to the homomorphism of the suspension of `f`, considered as a map
`S^V ∧ S^U ∧ X → S^V ∧ S^U ∧ Y`:

* `extension_σRep`, `extension_σ`: the general statements;
* `σRep_stem_smul`, `σ_stem_smul`: the suspension isomorphisms are linear over the ring `ω₀ᴳ`;
* `σRep_burnside_smul`, `σ_burnside_smul`: for a compact Lie group they are linear over the Burnside
  ring.

This supplements T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 9,
p. 160.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace ComplexRep AdmissibleReps StableClassesOver

section General

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The suspension `S^V ∧ X` with a representation `V` of the class `𝒜`, as an object of `C`. -/
abbrev IsSuspensionStableOver.obj (hC : IsSuspensionStableOver 𝒜 C) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨(suspension V).obj X.obj, hC V hV _ X.property⟩

/-- The map `f ∧ id` on `S^V ∧ (S^U ∧ X)` and on `S^W ∧ X` for `V ⊕ U ≅ W`. -/
theorem PointedGSpace.isoSumMap_comp_sphereSmashSpace {U V W : ComplexRep G}
    (e : (V.prod U).Iso W) (f : SphereSelfMap G V) (X : PointedGSpace.{u} G) :
    isoSumMap e X ≫ (sphereSmashSpace X.smul_pt
        (sphereSmash (U := V) (V := U) e.real e.map_smul f (.id G ∞)) :
          (suspension W).obj X ⟶ (suspension W).obj X) =
      (sphereSmashSpace ((suspension U).obj X).smul_pt f :
        (suspension V).obj _ ⟶ (suspension V).obj _) ≫ isoSumMap e X := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using smash₂_induction with
  | h v u x =>
    refine (congrArg (sphereSmashSpace X.smul_pt
      (sphereSmash (U := V) (V := U) e.real e.map_smul f (.id G ∞))).1
        (sphereSumHomeomorph_mk X.smul_pt e.real v u x)).trans ?_
    refine Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt e.real (f.1 v) u x).symm
    exact congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W X.smul_pt))
      (sphereSmash_sphereAdd (U := V) (V := U) e.real e.map_smul f (.id G ∞) (v, u))

variable (hC : IsSuspensionStableOver 𝒜 C) {A : Type*} [AddCommGroup A]

/-! ### Homology theories -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- The defining property of the homomorphism of a map `f : S^V ∧ X → S^V ∧ Y`. -/
theorem extension_act_comp (a : A) {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (f : hC.obj hV X ⟶ hC.obj hV Y) :
    (T.extension hC a).act V hV f.hom ≫ T.σRep V hV a Y (hC.obj hV Y).property =
      T.σRep V hV a X (hC.obj hV X).property ≫ (T.h (a + T.ρ (classOf hV))).map f := by
  have := T.isIso_σRep V hV a Y (hC.obj hV Y).property
  rw [← IsIso.eq_comp_inv, Category.assoc]
  rfl

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ^U`.** Here `f'`
is a map `S^V ∧ S^U ∧ X → S^V ∧ S^U ∧ Y` which corresponds to `f : S^W ∧ X → S^W ∧ Y` under an
isomorphism `V ⊕ U ≅ W`. -/
theorem extension_σRep (a : A) {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (V.prod U).Iso W) {X Y : C.FullSubcategory} (f : hC.obj hW X ⟶ hC.obj hW Y)
    (f' : hC.obj hV (hC.obj hU X) ⟶ hC.obj hV (hC.obj hU Y))
    (h : isoSumMap e X.obj ≫ f.hom = f'.hom ≫ isoSumMap e Y.obj) :
    (T.extension hC a).act W hW f.hom ≫ T.σRep U hU a Y (hC.obj hU Y).property =
      T.σRep U hU a X (hC.obj hU X).property ≫
        (T.extension hC (a + T.ρ (classOf hU))).act V hV f'.hom := by
  let s : ∀ X : C.FullSubcategory, hC.obj hV (hC.obj hU X) ⟶ hC.obj hW X := fun X ↦
    ObjectProperty.homMk (isoSumMap e X.obj)
  have h' : s X ≫ f = f' ≫ s Y := ObjectProperty.hom_ext _ h
  have h0 := T.isIso_σRep V hV (a + T.ρ (classOf hU)) (hC.obj hU Y)
    (hC.obj hV (hC.obj hU Y)).property
  have h1 := T.extension_act_comp hC a hW f
  have k : ∀ X, T.σRep U hU a X _ ≫ T.σRep V hV _ (hC.obj hU X) (hC.obj hV (hC.obj hU X)).property ≫
      (T.h _).map (s X) ≫ (eqToHom (congrArg T.h (map_classOf_add T.ρ hV hU hW e a))).app _ =
        T.σRep W hW a X (hC.obj hW X).property := fun X ↦ T.σRep_sum hC hV hU hW e a X _ _ _
  rw [← k X, ← k Y] at h1
  simp only [Category.assoc] at h1
  rw [← NatTrans.naturality, ← Functor.map_comp_assoc, h', Functor.map_comp_assoc] at h1
  have hs : IsIso ((T.h _).map (s Y) ≫
      (eqToHom (congrArg T.h (map_classOf_add T.ρ hV hU hW e a))).app _) := by
    have k0 := T.isIso_σRep U hU a Y (hC.obj hU Y).property
    have k1 := T.isIso_σRep W hW a Y (hC.obj hW Y).property
    rw [← k Y] at k1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h0 (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ k0 k1)
  rw [← cancel_mono (T.σRep V hV (a + T.ρ (classOf hU)) (hC.obj hU Y)
      (hC.obj hV (hC.obj hU Y)).property), Category.assoc, Category.assoc,
    T.extension_act_comp hC, ← cancel_mono ((T.h _).map (s Y) ≫
      (eqToHom (congrArg T.h (map_classOf_add T.ρ hV hU hW e a))).app _)]
  simpa only [Category.assoc] using h1

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ_a`.** Here `f'`
is the map `S^V ∧ S¹ ∧ X → S^V ∧ S¹ ∧ Y` which is given by the suspension of `f`. -/
theorem extension_σ (a : A) {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hY : C ((suspension (TrivialRep G 1)).obj Y.obj))
    (hX' : C ((suspension (TrivialRep G 1)).obj (hC.obj hV X).obj))
    (hY' : C ((suspension (TrivialRep G 1)).obj (hC.obj hV Y).obj))
    (f : hC.obj hV X ⟶ hC.obj hV Y) (f' : hC.obj hV ⟨_, hX⟩ ⟶ hC.obj hV ⟨_, hY⟩)
    (h : suspensionTwist V X.obj ≫ f'.hom =
      (suspension (TrivialRep G 1)).map f.hom ≫ suspensionTwist V Y.obj) :
    (T.extension hC a).act V hV f.hom ≫ T.σ a Y hY =
      T.σ a X hX ≫ (T.extension hC (a + T.ι 1)).act V hV f'.hom := by
  have h0 := T.isIso_σRep V hV (a + T.ι 1) ⟨_, hY⟩ (hC.obj hV ⟨_, hY⟩).property
  have h1 := T.σRep_twist V hV a X hX (hC.obj hV ⟨_, hX⟩).property (hC.obj hV X).property hX'
  have h2 := T.σRep_twist V hV a Y hY (hC.obj hV ⟨_, hY⟩).property (hC.obj hV Y).property hY'
  have h3 := T.σ_naturality (a + T.ρ (classOf hV)) f hX' hY'
  rw [← cancel_mono (T.σRep V hV (a + T.ι 1) ⟨_, hY⟩ (hC.obj hV ⟨_, hY⟩).property), Category.assoc,
    Category.assoc, T.extension_act_comp hC, h2, ← Category.assoc, T.extension_act_comp hC,
    ← Category.assoc (T.σ a X hX), h1]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% h3, ← NatTrans.naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun k ↦ T.σ (a + T.ρ (classOf hV)) (hC.obj hV X) hX' ≫ (T.h _).map k ≫ _)
    (ObjectProperty.hom_ext _ h.symm)

/-- The isomorphisms `σ^U` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σRep (a : A) {U : ComplexRep G} (hU : U ∈ 𝒜) (X : C.FullSubcategory)
    (s : StableStemOver 𝒜) :
    (T.extension hC a).stemMap X s ≫ T.σRep U hU a X (hC.obj hU X).property =
      T.σRep U hU a X (hC.obj hU X).property ≫
        (T.extension hC (a + T.ρ (classOf hU))).stemMap (hC.obj hU X) s := by
  induction s using stemClassOver_induction with | h V hV f
  have h1 := (T.extension hC (a + T.ρ (classOf hU))).stemMap_stemClassOver (hC.obj hU X) hV f
  have h2 := (T.extension hC a).stemMap_stemClassOver X (prod_mem hV hU)
    (sphereSmash (U := V) (V := U) (Iso.refl (V.prod U)).real (Iso.refl (V.prod U)).map_smul f
      (.id G ∞))
  replace h2 := (congrArg _ (stemClassOver_smash_id (prod_mem hV hU) _ f).symm).trans h2
  exact (congrArg (· ≫ _) h2).trans ((T.extension_σRep hC a hU hV (prod_mem hV hU) (.refl _)
    (smashSpaceHom _ X _) (smashSpaceHom f (hC.obj hU X) (hC.obj hV (hC.obj hU X)).property)
      (isoSumMap_comp_sphereSmashSpace (.refl _) f X.obj)).trans (congrArg (_ ≫ ·) h1.symm))

/-- The isomorphisms `σ_a` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σ (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) :
    (T.extension hC a).stemMap X s ≫ T.σ a X (hC' _ X.property) =
      T.σ a X (hC' _ X.property) ≫
        (T.extension hC (a + T.ι 1)).stemMap ⟨_, hC' _ X.property⟩ s := by
  induction s using stemClassOver_induction with | h V hV f
  have h1 := (T.extension hC (a + T.ι 1)).stemMap_stemClassOver ⟨_, hC' _ X.property⟩ hV f
  have h2 := (T.extension hC a).stemMap_stemClassOver X hV f
  exact (congrArg (· ≫ _) h2).trans ((T.extension_σ hC a hV _ _ (hC' _ (hC.obj hV X).property)
    (hC' _ (hC.obj hV X).property) (smashSpaceHom f X _) (smashSpaceHom f ⟨_, _⟩
      (hC.obj hV ⟨_, hC' _ X.property⟩).property) (suspensionTwist_comp_smashHom V f X.obj)).trans
        (congrArg (_ ≫ ·) h1.symm))

/-- **The suspension isomorphisms `σ^U` are linear** over `ω₀ᴳ`. -/
theorem σRep_stem_smul (hC : IsActionStable 𝒜 C) (a : A) {U : ComplexRep G} (hU : U ∈ 𝒜)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC (a + T.ρ (classOf hU)) (hC.suspension.obj hU X)
    T.σRep U hU a X (hC.suspension.obj hU X).property (s • x) =
      s • (T.σRep U hU a X (hC.suspension.obj hU X).property x :
        (T.h (a + T.ρ (classOf hU))).obj (hC.suspension.obj hU X)) :=
  congrArg (fun f ↦ f.hom x) (T.stemMap_σRep hC.suspension a hU X s)

/-- **The suspension isomorphisms `σ_a` are linear** over `ω₀ᴳ`. -/
theorem σ_stem_smul (hC : IsActionStable 𝒜 C)
    (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A) (X : C.FullSubcategory)
    (s : StableStemOver 𝒜) (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC (a + T.ι 1) ⟨_, hC' _ X.property⟩
    T.σ a X (hC' _ X.property) (s • x) =
      s • (T.σ a X (hC' _ X.property) x : (T.h (a + T.ι 1)).obj ⟨_, hC' _ X.property⟩) :=
  congrArg (fun f ↦ f.hom x) (T.stemMap_σ hC.suspension hC' a X s)

end StableHomologyTheoryOver

/-! ### Cohomology theories -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- The defining property of the homomorphism of a map `f : S^V ∧ X → S^V ∧ Y`. -/
theorem extension_act_comp (a : A) {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (f : hC.obj hV X ⟶ hC.obj hV Y) :
    ((T.extension hC a).act V hV f.hom).unop ≫ T.σRep V hV a X (hC.obj hV X).property =
      T.σRep V hV a Y (hC.obj hV Y).property ≫ (T.h (a + T.ρ (classOf hV))).map f.op := by
  have := T.isIso_σRep V hV a X (hC.obj hV X).property
  rw [← IsIso.eq_comp_inv, Category.assoc]
  rfl

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ^U`.** Here `f'`
is a map `S^V ∧ S^U ∧ X → S^V ∧ S^U ∧ Y` which corresponds to `f : S^W ∧ X → S^W ∧ Y` under an
isomorphism `V ⊕ U ≅ W`. -/
theorem extension_σRep (a : A) {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (V.prod U).Iso W) {X Y : C.FullSubcategory} (f : hC.obj hW X ⟶ hC.obj hW Y)
    (f' : hC.obj hV (hC.obj hU X) ⟶ hC.obj hV (hC.obj hU Y))
    (h : isoSumMap e X.obj ≫ f.hom = f'.hom ≫ isoSumMap e Y.obj) :
    ((T.extension hC a).act W hW f.hom).unop ≫ T.σRep U hU a X (hC.obj hU X).property =
      T.σRep U hU a Y (hC.obj hU Y).property ≫
        ((T.extension hC (a + T.ρ (classOf hU))).act V hV f'.hom).unop := by
  let s : ∀ X : C.FullSubcategory, hC.obj hV (hC.obj hU X) ⟶ hC.obj hW X := fun X ↦
    ObjectProperty.homMk (isoSumMap e X.obj)
  have h' : s X ≫ f = f' ≫ s Y := ObjectProperty.hom_ext _ h
  have h0 := T.isIso_σRep V hV (a + T.ρ (classOf hU)) (hC.obj hU X)
    (hC.obj hV (hC.obj hU X)).property
  have k : ∀ X, T.σRep U hU a X _ ≫ T.σRep V hV _ (hC.obj hU X) (hC.obj hV (hC.obj hU X)).property ≫
      (eqToHom (congrArg T.h (map_classOf_add T.ρ hV hU hW e a))).app _ =
        T.σRep W hW a X (hC.obj hW X).property ≫ (T.h _).map (s X).op := fun X ↦
    T.σRep_sum hC hV hU hW e a X _ _ _
  have h1 := congrArg (· ≫ (T.h _).map (s X).op) (T.extension_act_comp hC a hW f)
  simp only [Category.assoc] at h1
  rw [← k X, ← Functor.map_comp, ← op_comp, h', op_comp, Functor.map_comp,
    ← Category.assoc (T.σRep W hW a Y _), ← k Y] at h1
  simp only [Category.assoc] at h1
  rw [← NatTrans.naturality] at h1
  rw [← cancel_mono (T.σRep V hV (a + T.ρ (classOf hU)) (hC.obj hU X)
      (hC.obj hV (hC.obj hU X)).property), Category.assoc,
    Category.assoc, T.extension_act_comp hC,
    ← cancel_mono ((eqToHom (congrArg T.h (map_classOf_add T.ρ hV hU hW e a))).app _)]
  simpa only [Category.assoc] using h1

/-- **The homomorphisms of stable maps commute with the suspension isomorphisms `σ_a`.** Here `f'`
is the map `S^V ∧ S¹ ∧ X → S^V ∧ S¹ ∧ Y` which is given by the suspension of `f`. -/
theorem extension_σ (a : A) {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hY : C ((suspension (TrivialRep G 1)).obj Y.obj))
    (hX' : C ((suspension (TrivialRep G 1)).obj (hC.obj hV X).obj))
    (hY' : C ((suspension (TrivialRep G 1)).obj (hC.obj hV Y).obj))
    (f : hC.obj hV X ⟶ hC.obj hV Y) (f' : hC.obj hV ⟨_, hX⟩ ⟶ hC.obj hV ⟨_, hY⟩)
    (h : suspensionTwist V X.obj ≫ f'.hom =
      (suspension (TrivialRep G 1)).map f.hom ≫ suspensionTwist V Y.obj) :
    ((T.extension hC a).act V hV f.hom).unop ≫ T.σ a X hX =
      T.σ a Y hY ≫ ((T.extension hC (a + T.ι 1)).act V hV f'.hom).unop := by
  have h0 := T.isIso_σRep V hV (a + T.ι 1) ⟨_, hX⟩ (hC.obj hV ⟨_, hX⟩).property
  have h1 := T.σRep_twist V hV a X hX (hC.obj hV ⟨_, hX⟩).property (hC.obj hV X).property hX'
  have h2 := T.σRep_twist V hV a Y hY (hC.obj hV ⟨_, hY⟩).property (hC.obj hV Y).property hY'
  have h3 := T.σ_naturality (a + T.ρ (classOf hV)) f hX' hY'
  let t : (⟨_, hX'⟩ : C.FullSubcategory) ⟶ hC.obj hV ⟨_, hX⟩ :=
    ObjectProperty.homMk (suspensionTwist V X.obj)
  have ht : IsIso t := by
    obtain ⟨k, hk, hk'⟩ := (isIso_suspensionTwist V X.obj).out
    exact ⟨ObjectProperty.homMk k, ObjectProperty.hom_ext _ hk, ObjectProperty.hom_ext _ hk'⟩
  rw [← cancel_mono (T.σRep V hV (a + T.ι 1) ⟨_, hX⟩ (hC.obj hV ⟨_, hX⟩).property ≫
      (T.h _).map t.op ≫ (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _),
    Category.assoc, Category.assoc, h1, ← Category.assoc, T.extension_act_comp hC,
    Category.assoc, h3, ← Category.assoc, ← h2]
  simp only [Category.assoc]
  rw [reassoc_of% (T.extension_act_comp hC (a + T.ι 1) hV f'), ← NatTrans.naturality,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp]
  exact congrArg (fun k ↦ T.σ a Y hY ≫ T.σRep V hV (a + T.ι 1) ⟨_, hY⟩ _ ≫ (T.h _).map k ≫ _)
    (congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ h.symm))

/-- The isomorphisms `σ^U` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σRep (a : A) {U : ComplexRep G} (hU : U ∈ 𝒜) (X : C.FullSubcategory)
    (s : StableStemOver 𝒜) :
    ((T.extension hC a).stemMap X s).unop ≫ T.σRep U hU a X (hC.obj hU X).property =
      T.σRep U hU a X (hC.obj hU X).property ≫
        ((T.extension hC (a + T.ρ (classOf hU))).stemMap (hC.obj hU X) s).unop := by
  induction s using stemClassOver_induction with | h V hV f
  have h1 := (T.extension hC (a + T.ρ (classOf hU))).stemMap_stemClassOver (hC.obj hU X) hV f
  have h2 := (T.extension hC a).stemMap_stemClassOver X (prod_mem hV hU)
    (sphereSmash (U := V) (V := U) (Iso.refl (V.prod U)).real (Iso.refl (V.prod U)).map_smul f
      (.id G ∞))
  replace h2 := (congrArg _ (stemClassOver_smash_id (prod_mem hV hU) _ f).symm).trans h2
  exact (congrArg (·.unop ≫ _) h2).trans ((T.extension_σRep hC a hU hV (prod_mem hV hU) (.refl _)
    (smashSpaceHom _ X _) (smashSpaceHom f (hC.obj hU X) (hC.obj hV (hC.obj hU X)).property)
      (isoSumMap_comp_sphereSmashSpace (.refl _) f X.obj)).trans (congrArg (_ ≫ ·.unop) h1.symm))

/-- The isomorphisms `σ_a` commute with the endomorphisms given by `ω₀ᴳ`. -/
theorem stemMap_σ (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) :
    ((T.extension hC a).stemMap X s).unop ≫ T.σ a X (hC' _ X.property) =
      T.σ a X (hC' _ X.property) ≫
        ((T.extension hC (a + T.ι 1)).stemMap ⟨_, hC' _ X.property⟩ s).unop := by
  induction s using stemClassOver_induction with | h V hV f
  have h1 := (T.extension hC (a + T.ι 1)).stemMap_stemClassOver ⟨_, hC' _ X.property⟩ hV f
  have h2 := (T.extension hC a).stemMap_stemClassOver X hV f
  exact (congrArg (·.unop ≫ _) h2).trans ((T.extension_σ hC a hV _ _
    (hC' _ (hC.obj hV X).property) (hC' _ (hC.obj hV X).property) (smashSpaceHom f X _)
      (smashSpaceHom f ⟨_, _⟩ (hC.obj hV ⟨_, hC' _ X.property⟩).property)
        (suspensionTwist_comp_smashHom V f X.obj)).trans (congrArg (_ ≫ ·.unop) h1.symm))

/-- **The suspension isomorphisms `σ^U` are linear** over `ω₀ᴳ`. -/
theorem σRep_stem_smul (hC : IsActionStable 𝒜 C) (a : A) {U : ComplexRep G} (hU : U ∈ 𝒜)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC (a + T.ρ (classOf hU)) (hC.suspension.obj hU X)
    T.σRep U hU a X (hC.suspension.obj hU X).property (s • x) =
      s • (T.σRep U hU a X (hC.suspension.obj hU X).property x :
        (T.h (a + T.ρ (classOf hU))).obj (.op (hC.suspension.obj hU X))) :=
  congrArg (fun f ↦ f.hom x) (T.stemMap_σRep hC.suspension a hU X s)

/-- **The suspension isomorphisms `σ_a` are linear** over `ω₀ᴳ`. -/
theorem σ_stem_smul (hC : IsActionStable 𝒜 C)
    (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A) (X : C.FullSubcategory)
    (s : StableStemOver 𝒜) (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC (a + T.ι 1) ⟨_, hC' _ X.property⟩
    T.σ a X (hC' _ X.property) (s • x) =
      s • (T.σ a X (hC' _ X.property) x :
        (T.h (a + T.ι 1)).obj (.op ⟨_, hC' _ X.property⟩)) :=
  congrArg (fun f ↦ f.hom x) (T.stemMap_σ hC.suspension hC' a X s)

end StableCohomologyTheoryOver

end General

/-! ### Compact Lie groups -/

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsActionStable (AdmissibleReps.continuous G) C)
  {A : Type*} [AddCommGroup A]

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, 0, w} (AdmissibleReps.continuous G) C A)

/-- For a compact Lie group the suspension isomorphisms `σ^U` are linear over the Burnside ring. -/
theorem σRep_burnside_smul (a : A) {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G)
    (X : C.FullSubcategory) (b : LieBurnsideRing G) (x : (T.h a).obj X) :
    letI := T.burnsideModule hC a X
    letI := T.burnsideModule hC (a + T.ρ (classOf hU)) (hC.suspension.obj hU X)
    T.σRep U hU a X (hC.suspension.obj hU X).property (b • x) =
      b • (T.σRep U hU a X (hC.suspension.obj hU X).property x :
        (T.h (a + T.ρ (classOf hU))).obj (hC.suspension.obj hU X)) :=
  T.σRep_stem_smul hC a hU X (burnsideStemEquivLie G b) x

/-- For a compact Lie group the suspension isomorphisms `σ_a` are linear over the Burnside ring. -/
theorem σ_burnside_smul (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A)
    (X : C.FullSubcategory) (b : LieBurnsideRing G) (x : (T.h a).obj X) :
    letI := T.burnsideModule hC a X
    letI := T.burnsideModule hC (a + T.ι 1) ⟨_, hC' _ X.property⟩
    T.σ a X (hC' _ X.property) (b • x) =
      b • (T.σ a X (hC' _ X.property) x :
        (T.h (a + T.ι 1)).obj ⟨_, hC' _ X.property⟩) :=
  T.σ_stem_smul hC hC' a X (burnsideStemEquivLie G b) x

end StableHomologyTheoryOver

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, 0, w} (AdmissibleReps.continuous G) C A)

/-- For a compact Lie group the suspension isomorphisms `σ^U` are linear over the Burnside ring. -/
theorem σRep_burnside_smul (a : A) {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G)
    (X : C.FullSubcategory) (b : LieBurnsideRing G) (x : (T.h a).obj (.op X)) :
    letI := T.burnsideModule hC a X
    letI := T.burnsideModule hC (a + T.ρ (classOf hU)) (hC.suspension.obj hU X)
    T.σRep U hU a X (hC.suspension.obj hU X).property (b • x) =
      b • (T.σRep U hU a X (hC.suspension.obj hU X).property x :
        (T.h (a + T.ρ (classOf hU))).obj (.op (hC.suspension.obj hU X))) :=
  T.σRep_stem_smul hC a hU X (burnsideStemEquivLie G b) x

/-- For a compact Lie group the suspension isomorphisms `σ_a` are linear over the Burnside ring. -/
theorem σ_burnside_smul (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A)
    (X : C.FullSubcategory) (b : LieBurnsideRing G) (x : (T.h a).obj (.op X)) :
    letI := T.burnsideModule hC a X
    letI := T.burnsideModule hC (a + T.ι 1) ⟨_, hC' _ X.property⟩
    T.σ a X (hC' _ X.property) (b • x) =
      b • (T.σ a X (hC' _ X.property) x :
        (T.h (a + T.ι 1)).obj (.op ⟨_, hC' _ X.property⟩)) :=
  T.σ_stem_smul hC hC' a X (burnsideStemEquivLie G b) x

end StableCohomologyTheoryOver

end Burnside

end TopComb

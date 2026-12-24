module

public import TopComb.EquivariantHomotopy.StableTheories.SetSmashExchange
public import TopComb.EquivariantHomotopy.StableTheories.SuspensionCompatibility
public import TopComb.EquivariantHomotopy.StableTheories.Transfer

/-!
# The canonical Mackey structure of a stable equivariant theory

Let `h` be a stable equivariant homology or cohomology theory for the finite group `G`.

* `StableHomologyTheory.smashSet`, `StableCohomologyTheory.smashSet`: the theory
  `h[S] : X ↦ h(S⁺ ∧ X)` of a finite `G`-set `S`.
* `StableHomologyTheory.transferTransformation`: the transfer of a `G`-map `f : S → T` is a
  transformation of stable theories `h[T] → h[S]`; and `h[S] → h[T]` for cohomology.
* `StableHomologyTheory.MackeyStructure`: a contravariant functor `S ↦ h[S]` from finite `G`-sets to
  stable theories, which gives for each degree and each space a Mackey functor together with the
  induced maps.
* `StableHomologyTheory.canonicalMackeyStructure`,
  `StableCohomologyTheory.canonicalMackeyStructure`: **the canonical Mackey structure**.

This is T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(9.16), Exercise 5, p. 168; the
definition of a Mackey structure is on p. 163.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Limits

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Commutative squares in `C` give commutative squares. -/
theorem map_comp_map_eq {𝒟 : Type*} [Category 𝒟] (F : C.FullSubcategory ⥤ 𝒟)
    {X Y Y' Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z)
    (h : f.hom ≫ g.hom = f'.hom ≫ g'.hom) : F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (ObjectProperty.hom_ext _ h)

/-- **The functor `X ↦ S⁺ ∧ X`** on the class `C`. -/
def IsTransferStable.smashFunctor (S : Type u) [MulAction G S] [Finite S] :
    C.FullSubcategory ⥤ C.FullSubcategory where
  obj X := hC.obj S X
  map f := hC.mapRightHom S f
  map_id _ := ObjectProperty.hom_ext _ (SetSmash.hom_ext fun _ _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (SetSmash.hom_ext fun _ _ ↦ rfl)

/-- The homeomorphism `S¹ ∧ (S⁺ ∧ X) ≅ S⁺ ∧ (S¹ ∧ X)` as a morphism of `C`. -/
abbrev IsTransferStable.lineExchange (S : Type u) [MulAction G S] [Finite S] (X : C.FullSubcategory)
    (hX : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    (⟨_, hC.line _ (hC.obj S X).property⟩ : C.FullSubcategory) ⟶ hC.obj S ⟨_, hX⟩ :=
  ObjectProperty.homMk (SetSmash.exchange (TrivialRep G 1) S X.obj)

/-- The homeomorphism `S⁺ ∧ (S¹ ∧ X) ≅ S¹ ∧ (S⁺ ∧ X)` as a morphism of `C`. -/
abbrev IsTransferStable.lineExchangeInv (S : Type u) [MulAction G S] [Finite S]
    (X : C.FullSubcategory)
    (hX : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    hC.obj S ⟨_, hX⟩ ⟶ (⟨_, hC.line _ (hC.obj S X).property⟩ : C.FullSubcategory) :=
  ObjectProperty.homMk (SetSmash.exchangeInv (TrivialRep G 1) S X.obj)

instance IsTransferStable.isIso_exchangeHom (S : Type u) [MulAction G S] [Finite S]
    (V : ComplexRep G) (X : C.FullSubcategory) : IsIso (CollapseData.exchangeHom hC S V X) :=
  ⟨CollapseData.exchangeInvHom hC S V X,
    ObjectProperty.hom_ext _ (SetSmash.exchange_comp_exchangeInv V S X.obj),
    ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange V S X.obj)⟩

instance IsTransferStable.isIso_lineExchange (S : Type u) [MulAction G S] [Finite S]
    (X : C.FullSubcategory) (hX : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    IsIso (hC.lineExchange S X hX) :=
  ⟨hC.lineExchangeInv S X hX,
    ObjectProperty.hom_ext _ (SetSmash.exchange_comp_exchangeInv (TrivialRep G 1) S X.obj),
    ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange (TrivialRep G 1) S X.obj)⟩

open CollapseData

variable [Finite G] {A : Type*} [AddCommGroup A]

omit [Finite G] in
/-- The transfer is given by the family `c_s ∧ id` on `S^V ∧ S^U`. -/
theorem StableExtension.transfer_eq_prodLeft {𝒟 : Type*} [Category 𝒟]
    {F : C.FullSubcategory ⥤ 𝒟} (E : StableExtension hC.suspension F) {S S' : Type u}
    [MulAction G S] [MulAction G S'] [Finite S] [Finite S'] {f : S →[G] S'} {U V W : ComplexRep G}
    (φ : (V × U) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c : CollapseData V f)
    (hc : c.IsHomotopicId) (X : C.FullSubcategory) :
    E.transfer hC f X = E.act W ((c.prodLeft (φ.restrictScalars ℝ) hφ).transferHom hC X) :=
  (E.transfer_eq hC c hc X).trans
    (E.act_sum _ _ _ _ (CollapseData.sumHom_comp_prodLeft hC φ hφ c X)).symm

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem smash_eqToHom_app {a b : A} (e : a = b) (K : C.FullSubcategory ⥤ C.FullSubcategory)
    (h : K ⋙ T.h a = K ⋙ T.h b) (X : C.FullSubcategory) :
    (eqToHom h).app X = (eqToHom (congrArg T.h e)).app (K.obj X) := by
  subst e
  rfl

section Suspension

variable (S : Type u) [MulAction G S] [Finite S] (a : A) (X : C.FullSubcategory)

/-- The suspension maps of `h[S]` and sums of representations. -/
theorem smashSet_σRep_prod (U V : ComplexRep G)
    (e : a + T.ρ V.repClass + T.ρ U.repClass = a + T.ρ (U.prod V).repClass) :
    (T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
        (T.h _).map (exchangeHom hC S V X)) ≫
      (T.σRep U _ (hC.obj S (hC.suspension.obj V X))
          (hC.suspension.obj U (hC.obj S (hC.suspension.obj V X))).property ≫
        (T.h _).map (exchangeHom hC S U (hC.suspension.obj V X))) ≫
      (T.h _).map (hC.mapRightHom S (prodHom hC.suspension U V X)) ≫
      (eqToHom (congrArg T.h e)).app (hC.obj S (hC.suspension.obj (U.prod V) X)) =
    T.σRep (U.prod V) a (hC.obj S X) (hC.suspension.obj (U.prod V) (hC.obj S X)).property ≫
      (T.h _).map (exchangeHom hC S (U.prod V) X) := by
  have h1 := T.σRep_prod U V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property
    (hC.suspension.obj U (hC.suspension.obj V (hC.obj S X))).property
    (hC.suspension.obj (U.prod V) (hC.obj S X)).property
  have h2 := T.σRep_naturality U (a + T.ρ V.repClass) (exchangeHom hC S V X)
    (hC.suspension.obj U (hC.suspension.obj V (hC.obj S X))).property
    (hC.suspension.obj U (hC.obj S (hC.suspension.obj V X))).property
  rw [← h1]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% h2]
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  exact congrArg (fun k ↦ (T.h _).map k ≫ _)
    (ObjectProperty.hom_ext _ (SetSmash.exchange_prod S X.obj U V))

/-- The suspension maps of `h[S]` and isomorphisms of representations. -/
theorem smashSet_σRep_congr {U V : ComplexRep G} (k : U ≃ₗ[ℂ] V)
    (hk : ∀ (g : G) u, k (g • u) = g • k u) (e : a + T.ρ U.repClass = a + T.ρ V.repClass) :
    (T.σRep U a (hC.obj S X) (hC.suspension.obj U (hC.obj S X)).property ≫
        (T.h _).map (exchangeHom hC S U X)) ≫
      (T.h _).map (hC.mapRightHom S (congrHom hC.suspension k hk X)) ≫
      (eqToHom (congrArg T.h e)).app (hC.obj S (hC.suspension.obj V X)) =
    T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
      (T.h _).map (exchangeHom hC S V X) := by
  have h1 := T.σRep_congr k hk a (hC.obj S X) (hC.suspension.obj U (hC.obj S X)).property
    (hC.suspension.obj V (hC.obj S X)).property
  rw [← h1]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun k ↦ (T.h _).map k ≫ _)
    (ObjectProperty.hom_ext _ (SetSmash.exchange_congr S X.obj k hk))

/-- The two kinds of suspension maps of `h[S]`. -/
theorem smashSet_σRep_twist (V : ComplexRep G)
    (h1 : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    (T.σ a (hC.obj S X) (hC.line _ (hC.obj S X).property) ≫
        (T.h _).map (hC.lineExchange S X h1)) ≫
      T.σRep V _ (hC.obj S ⟨_, h1⟩) (hC.suspension.obj V (hC.obj S ⟨_, h1⟩)).property ≫
        (T.h _).map (exchangeHom hC S V ⟨_, h1⟩) =
    (T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
        (T.h _).map (exchangeHom hC S V X)) ≫
      (T.σ _ (hC.obj S (hC.suspension.obj V X)) (hC.line _ (hC.obj S _).property) ≫
        (T.h _).map (hC.lineExchange S (hC.suspension.obj V X)
          (hC.line _ (hC.suspension.obj V X).property))) ≫
      (T.h _).map (hC.mapRightHom S (ObjectProperty.homMk (suspensionTwist V X.obj) :
        (⟨_, hC.line _ (hC.suspension.obj V X).property⟩ : C.FullSubcategory) ⟶
          hC.suspension.obj V ⟨_, h1⟩)) ≫
      (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _ := by
  have h2 := T.σRep_twist V a (hC.obj S X) (hC.line _ (hC.obj S X).property)
    (hC.suspension.obj V ⟨_, hC.line _ (hC.obj S X).property⟩).property
    (hC.suspension.obj V (hC.obj S X)).property
    (hC.line _ (hC.suspension.obj V (hC.obj S X)).property)
  have h3 := T.σRep_naturality V (a + T.ι 1) (hC.lineExchange S X h1)
    (hC.suspension.obj V ⟨_, hC.line _ (hC.obj S X).property⟩).property
    (hC.suspension.obj V (hC.obj S ⟨_, h1⟩)).property
  have h4 := T.σ_naturality (a + T.ρ V.repClass) (exchangeHom hC S V X)
    (hC.line _ (hC.suspension.obj V (hC.obj S X)).property)
    (hC.line _ (hC.obj S (hC.suspension.obj V X)).property)
  simp only [Category.assoc]
  rw [reassoc_of% h3, reassoc_of% h2]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% h4]
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  exact congrArg (fun k ↦ (T.h _).map k ≫ _)
    (ObjectProperty.hom_ext _ (SetSmash.exchange_twist S X.obj V).symm)

end Suspension

/-- **The stable homology theory `h[S] : X ↦ h(S⁺ ∧ X)`** of a finite `G`-set `S`. -/
def smashSet (S : Type u) [MulAction G S] [Finite S] : StableHomologyTheory.{u, u, w} C A where
  h a := hC.smashFunctor S ⋙ T.h a
  ρ := T.ρ
  ι := T.ι
  σRep V a X hX := T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
    (T.h _).map (exchangeHom hC S V X)
  σRep_naturality V a X Y f hX hY := by
    have h1 := T.σRep_naturality V a (hC.mapRightHom S f)
      (hC.suspension.obj V (hC.obj S X)).property (hC.suspension.obj V (hC.obj S Y)).property
    change (T.h a).map (hC.mapRightHom S f) ≫ _ ≫ _ = (_ ≫ _) ≫ (T.h _).map _
    rw [reassoc_of% h1, Category.assoc]
    exact congrArg (_ ≫ ·) (map_comp_map_eq _ _ _ _ _ (SetSmash.exchange_naturality V S f.hom))
  σ a X hX := T.σ a (hC.obj S X) (hC.line _ (hC.obj S X).property) ≫
    (T.h _).map (hC.lineExchange S X hX)
  σ_naturality a X Y f hX hY := by
    have h1 := T.σ_naturality a (hC.mapRightHom S f)
      (hC.line _ (hC.obj S X).property) (hC.line _ (hC.obj S Y).property)
    change (T.h a).map (hC.mapRightHom S f) ≫ _ ≫ _ = (_ ≫ _) ≫ (T.h _).map _
    rw [reassoc_of% h1, Category.assoc]
    exact congrArg (_ ≫ ·) (map_comp_map_eq _ _ _ _ _
      (SetSmash.exchange_naturality (TrivialRep G 1) S f.hom))
  homotopy_invariance a X Y f g h :=
    T.homotopy_invariance a _ _ (RelSmash.homotopic_map_right _ h)
  isIso_σ a X hX := by
    have := T.isIso_σ a (hC.obj S X) (hC.line _ (hC.obj S X).property)
    exact IsIso.comp_isIso' this (@Functor.map_isIso _ _ _ _ _ _ (T.h _) _
      (hC.isIso_lineExchange S X hX))
  exact a X Y f hf := by
    have h1 := T.exact a (hC.mapRightHom S f)
      (hC.cone _ (hC.obj S X).property (hC.obj S Y).property)
    let Z : C.FullSubcategory := ⟨_, hC.cone (SetSmash.mapRight S f.hom) (hC.obj S X).property
      (hC.obj S Y).property⟩
    let P : hC.obj S Y ⟶ Z := ObjectProperty.homMk (coneIncl (SetSmash.mapRight S f.hom))
    let k : Z ⟶ hC.obj S ⟨_, hf⟩ := ObjectProperty.homMk (SetSmash.ofCone S f.hom)
    let l : hC.obj S ⟨_, hf⟩ ⟶ Z := ObjectProperty.homMk (SetSmash.toCone S f.hom)
    let P' : hC.obj S Y ⟶ hC.obj S ⟨_, hf⟩ :=
      hC.mapRightHom S (ObjectProperty.homMk (coneIncl f.hom))
    have h2 : P ≫ k = P' := ObjectProperty.hom_ext _ (SetSmash.coneIncl_comp_ofCone S f.hom)
    have h3 : P' ≫ l = P :=
      ObjectProperty.hom_ext _ (SetSmash.mapRight_coneIncl_comp_toCone S f.hom)
    intro y
    refine Iff.trans ?_ (h1 y)
    change (T.h a).map P' y = 0 ↔ (T.h a).map P y = 0
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h3]
      exact (T.map_comp_apply a P' l y).trans
        ((congrArg ((T.h a).map l) h).trans (map_zero ((T.h a).map l).hom))
    · rw [← h2]
      exact (T.map_comp_apply a P k y).trans
        ((congrArg ((T.h a).map k) h).trans (map_zero ((T.h a).map k).hom))
  isIso_σRep V a X hX := by
    have := T.isIso_σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property
    exact IsIso.comp_isIso' this (@Functor.map_isIso _ _ _ _ _ _ (T.h _) _
      (hC.isIso_exchangeHom S V X))
  σRep_prod U V a X hV hU hUV := by
    have e : a + T.ρ V.repClass + T.ρ U.repClass = a + T.ρ (U.prod V).repClass := by
      rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc]
    rw [T.smash_eqToHom_app e]
    exact T.smashSet_σRep_prod hC S a X U V e
  σRep_twist V a X h1 hV1 hV h1V := by
    rw [T.smash_eqToHom_app (add_right_comm a (T.ρ V.repClass) (T.ι 1))]
    exact T.smashSet_σRep_twist hC S a X V h1
  σRep_congr {U V} k hk a X hU hV := by
    have e : a + T.ρ U.repClass = a + T.ρ V.repClass := by rw [ComplexRep.repClass_congr k hk]
    rw [T.smash_eqToHom_app e]
    exact T.smashSet_σRep_congr hC S a X k hk e

section Transfer

variable {S S' : Type u} [MulAction G S] [MulAction G S'] [Finite S] [Finite S'] (f : S →[G] S')
  (a : A) (X : C.FullSubcategory)

/-- **The transfers commute with the suspension maps `σ^U`** of the theories `h[S]`. -/
theorem σRep_comp_transfer (U : ComplexRep G) :
    (T.σRep U a (hC.obj S' X) (hC.suspension.obj U (hC.obj S' X)).property ≫
        (T.h _).map (exchangeHom hC S' U X)) ≫
      (T.extension hC.suspension (a + T.ρ U.repClass)).transfer hC f (hC.suspension.obj U X) =
    (T.extension hC.suspension a).transfer hC f X ≫
      T.σRep U a (hC.obj S X) (hC.suspension.obj U (hC.obj S X)).property ≫
        (T.h _).map (exchangeHom hC S U X) := by
  let V := CollapseData.permRep G S
  let c := CollapseData.ofPoints (CollapseData.permPoints G S) f
  have hc : c.IsHomotopicId := CollapseData.isHomotopicId_ofPoints _ f
  let φ : (V × U) ≃ₗ[ℂ] (V.prod U) := LinearEquiv.refl ℂ (V × U)
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  let E := T.extension hC.suspension (a + T.ρ U.repClass)
  have h1 := T.extension_σRep hC.suspension a φ hφ _ _
    (CollapseData.sumHom_comp_prodLeft_exchange hC φ hφ c X)
  rw [(T.extension hC.suspension a).transfer_eq_prodLeft hC φ hφ c hc X, ← Category.assoc, h1,
    E.transfer_eq hC c hc, E.act_comp, E.act_comp, E.act_suspHom, E.act_suspHom]
  simp only [Category.assoc]
  rw [← Functor.map_comp,
    show exchangeInvHom hC S U X ≫ exchangeHom hC S U X = 𝟙 _ from
      ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange U S X.obj),
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The transfers commute with the suspension maps `σ_a`** of the theories `h[S]`. -/
theorem σ_comp_transfer (hX : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    (T.σ a (hC.obj S' X) (hC.line _ (hC.obj S' X).property) ≫
        (T.h _).map (hC.lineExchange S' X hX)) ≫
      (T.extension hC.suspension (a + T.ι 1)).transfer hC f ⟨_, hX⟩ =
    (T.extension hC.suspension a).transfer hC f X ≫
      T.σ a (hC.obj S X) (hC.line _ (hC.obj S X).property) ≫
        (T.h _).map (hC.lineExchange S X hX) := by
  let V := CollapseData.permRep G S
  let c := CollapseData.ofPoints (CollapseData.permPoints G S) f
  have hc : c.IsHomotopicId := CollapseData.isHomotopicId_ofPoints _ f
  let E := T.extension hC.suspension (a + T.ι 1)
  have h1 := T.extension_σ hC.suspension a V (hC.line _ (hC.obj S' X).property)
    (hC.line _ (hC.obj S X).property)
    (hC.line _ (hC.suspension.obj V (hC.obj S' X)).property)
    (hC.line _ (hC.suspension.obj V (hC.obj S X)).property) (c.transferHom hC X)
    (suspHom hC.suspension V (hC.lineExchange S' X hX) ≫ c.transferHom hC ⟨_, hX⟩ ≫
      suspHom hC.suspension V (hC.lineExchangeInv S X hX))
    (CollapseData.suspensionTwist_comp_exchange c X.obj)
  rw [(T.extension hC.suspension a).transfer_eq hC c hc X, ← Category.assoc, h1,
    E.transfer_eq hC c hc, E.act_comp, E.act_comp, E.act_suspHom, E.act_suspHom]
  simp only [Category.assoc]
  rw [← Functor.map_comp,
    show hC.lineExchangeInv S X hX ≫ hC.lineExchange S X hX = 𝟙 _ from
      ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange (TrivialRep G 1) S X.obj),
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The transfer `f^! : h[S'] → h[S]`** of a `G`-map `f : S → S'` is a transformation of stable
homology theories. -/
def transferTransformation : Transformation (T.smashSet hC S') (T.smashSet hC S) rfl rfl where
  t a :=
    { app := fun X ↦ (T.extension hC.suspension a).transfer hC f X
      naturality := fun _ _ k ↦ ((T.extension hC.suspension a).transfer_naturality hC f k).symm }
  σ_comm a X hX := (T.σ_comp_transfer hC f a X hX).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  σRep_comm V a X _ := (T.σRep_comp_transfer hC f a X V).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)

end Transfer

/-- **A Mackey structure on a stable equivariant homology theory** `h` (T. tom Dieck,
*Transformation Groups*, p. 163): a contravariant functor `S ↦ h[S]` from finite `G`-sets to stable
homology theories, with `h[S](X) = h(S⁺ ∧ X)`, such that for each degree `a` and each `X` the groups
`h_a(S⁺ ∧ X)`, with the maps induced by `G`-maps and with these transfers, are a Mackey functor. -/
structure MackeyStructure where
  /-- The transformation `f^! : h[S'] → h[S]` for `f : S → S'`. -/
  transfer : ∀ {S S' : Action FintypeCat.{u} G}, (S ⟶ S') →
    Transformation (T.smashSet hC S'.V) (T.smashSet hC S.V) rfl rfl
  transfer_id : ∀ (S : Action FintypeCat.{u} G) a X, ((transfer (𝟙 S)).t a).app X = 𝟙 _
  transfer_comp : ∀ {S S' S'' : Action FintypeCat.{u} G} (f : S ⟶ S') (k : S' ⟶ S'') a X,
    ((transfer (f ≫ k)).t a).app X = ((transfer k).t a).app X ≫ ((transfer f).t a).app X
  /-- The Mackey axiom (9.2). -/
  mackey : ∀ {P S S' Q : Action FintypeCat.{u} G} {k : P ⟶ S} {l : P ⟶ S'} {m : S ⟶ Q}
    {n : S' ⟶ Q}, IsPullback k l m n → ∀ (a : A) (X : C.FullSubcategory),
      ((transfer l).t a).app X ≫ (T.h a).map (hC.mapHom (BurnsideCat.toHom k) X) =
        (T.h a).map (hC.mapHom (BurnsideCat.toHom n) X) ≫ ((transfer m).t a).app X
  /-- Additivity (9.3). -/
  additive : ∀ {S S' : Action FintypeCat.{u} G} (c : BinaryCofan S S'), IsColimit c →
    ∀ (a : A) (X : C.FullSubcategory), Function.Bijective
      fun x : (T.h a).obj (hC.obj c.pt.V X) ↦
        (((transfer c.inl).t a).app X x, ((transfer c.inr).t a).app X x)

/-- **The canonical Mackey structure of a stable equivariant homology theory** (T. tom Dieck,
*Transformation Groups*, II.(9.16), Exercise 5, p. 168). -/
def canonicalMackeyStructure : T.MackeyStructure hC where
  transfer f := T.transferTransformation hC (BurnsideCat.toHom f)
  transfer_id S a X := (T.extension hC.suspension a).transfer_id hC S.V X
  transfer_comp f k a X := (T.extension hC.suspension a).transfer_comp hC (BurnsideCat.toHom f)
    (BurnsideCat.toHom k) X
  mackey hpb a X := by
    obtain ⟨h1, h2, h3⟩ := elementary_of_isPullback hpb
    exact ((T.extension hC.suspension a).map_comp_transfer hC h1 h2 h3 X).symm
  additive c hc a X := (T.mackeyFunctor hC a X).additive c hc

variable {T} in
/-- The Mackey functor `S ↦ h_a(S⁺ ∧ X)` of a theory with a Mackey structure. -/
def MackeyStructure.mackeyFunctor (μ : T.MackeyStructure hC) (a : A) (X : C.FullSubcategory) :
    MackeyFunctor.{u, w, u} G where
  obj S := (T.h a).obj (hC.obj S.V X)
  push f := ((T.h a).map (hC.mapHom (BurnsideCat.toHom f) X)).hom
  pull f := AddCommGrpCat.Hom.hom (((μ.transfer f).t a).app X)
  push_id S := (T.mackeyFunctor hC a X).push_id S
  push_comp f g := (T.mackeyFunctor hC a X).push_comp f g
  pull_id S := congrArg AddCommGrpCat.Hom.hom (μ.transfer_id S a X)
  pull_comp f g := congrArg AddCommGrpCat.Hom.hom (μ.transfer_comp f g a X)
  mackey hpb := congrArg AddCommGrpCat.Hom.hom (μ.mackey hpb a X)
  additive c hc := μ.additive c hc a X

end StableHomologyTheory

end TopComb

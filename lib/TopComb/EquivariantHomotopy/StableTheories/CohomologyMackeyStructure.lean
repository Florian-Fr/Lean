module

public import TopComb.EquivariantHomotopy.StableTheories.MackeyStructure

/-!
# The canonical Mackey structure of a stable equivariant cohomology theory

Let `h` be a stable equivariant cohomology theory for the finite group `G`.

* `StableCohomologyTheory.smashSet`: the theory `h[S] : X ↦ h(S⁺ ∧ X)` of a finite `G`-set `S`.
* `StableCohomologyTheory.transferTransformation`: the transfer of a `G`-map `f : S → S'` is a
  transformation of stable theories `h[S] → h[S']`.
* `StableCohomologyTheory.MackeyStructure`, `StableCohomologyTheory.canonicalMackeyStructure`:
  **the canonical Mackey structure**.

This is the statement for cohomology of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.(9.16), Exercise 5, p. 168; the statement for homology is in the file `MackeyStructure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Limits

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace CollapseData

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Commutative squares in `C` give commutative squares, for contravariant functors. -/
theorem map_op_comp_map_op_eq {𝒟 : Type*} [Category 𝒟] (F : C.FullSubcategoryᵒᵖ ⥤ 𝒟)
    {X Y Y' Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z)
    (h : f.hom ≫ g.hom = f'.hom ≫ g'.hom) :
    F.map g.op ≫ F.map f.op = F.map g'.op ≫ F.map f'.op := by
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg (fun k ↦ F.map (Quiver.Hom.op k)) (ObjectProperty.hom_ext _ h)

instance IsTransferStable.isIso_exchangeInvHom (S : Type u) [MulAction G S] [Finite S]
    (V : ComplexRep G) (X : C.FullSubcategory) : IsIso (exchangeInvHom hC S V X) :=
  ⟨exchangeHom hC S V X,
    ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange V S X.obj),
    ObjectProperty.hom_ext _ (SetSmash.exchange_comp_exchangeInv V S X.obj)⟩

instance IsTransferStable.isIso_lineExchangeInv (S : Type u) [MulAction G S] [Finite S]
    (X : C.FullSubcategory) (hX : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    IsIso (hC.lineExchangeInv S X hX) :=
  ⟨hC.lineExchange S X hX,
    ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange (TrivialRep G 1) S X.obj),
    ObjectProperty.hom_ext _ (SetSmash.exchange_comp_exchangeInv (TrivialRep G 1) S X.obj)⟩

variable [Finite G] {A : Type*} [AddCommGroup A]

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem smash_eqToHom_app {a b : A} (e : a = b) (K : C.FullSubcategory ⥤ C.FullSubcategory)
    (h : K.op ⋙ T.h a = K.op ⋙ T.h b) (X : C.FullSubcategory) :
    (eqToHom h).app (.op X) = (eqToHom (congrArg T.h e)).app (.op (K.obj X)) := by
  subst e
  rfl

section Suspension

variable (S : Type u) [MulAction G S] [Finite S] (a : A) (X : C.FullSubcategory)

/-- The suspension maps of `h[S]` and sums of representations. -/
theorem smashSet_σRep_prod (U V : ComplexRep G)
    (e : a + T.ρ V.repClass + T.ρ U.repClass = a + T.ρ (U.prod V).repClass) :
    (T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
        (T.h _).map (exchangeInvHom hC S V X).op) ≫
      (T.σRep U _ (hC.obj S (hC.suspension.obj V X))
          (hC.suspension.obj U (hC.obj S (hC.suspension.obj V X))).property ≫
        (T.h _).map (exchangeInvHom hC S U (hC.suspension.obj V X)).op) ≫
      (eqToHom (congrArg T.h e)).app
        (.op (hC.obj S (hC.suspension.obj U (hC.suspension.obj V X)))) =
    (T.σRep (U.prod V) a (hC.obj S X) (hC.suspension.obj (U.prod V) (hC.obj S X)).property ≫
      (T.h _).map (exchangeInvHom hC S (U.prod V) X).op) ≫
      (T.h _).map (hC.mapRightHom S (prodHom hC.suspension U V X)).op := by
  have h1 := T.σRep_prod U V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property
    (hC.suspension.obj U (hC.suspension.obj V (hC.obj S X))).property
    (hC.suspension.obj (U.prod V) (hC.obj S X)).property
  have h2 := T.σRep_naturality U (a + T.ρ V.repClass) (exchangeInvHom hC S V X)
    (hC.suspension.obj U (hC.obj S (hC.suspension.obj V X))).property
    (hC.suspension.obj U (hC.suspension.obj V (hC.obj S X))).property
  have h3 := map_op_comp_map_op_eq (T.h (a + T.ρ (U.prod V).repClass))
    (exchangeInvHom hC S U (hC.suspension.obj V X))
    (suspHom hC.suspension U (exchangeInvHom hC S V X) ≫ prodHom hC.suspension U V (hC.obj S X))
    (hC.mapRightHom S (prodHom hC.suspension U V X)) (exchangeInvHom hC S (U.prod V) X)
    (SetSmash.exchangeInv_prod S X.obj U V)
  simp only [Category.assoc]
  rw [← h3, op_comp, Functor.map_comp, ← Category.assoc (T.σRep (U.prod V) a _ _),
    ← Category.assoc (T.σRep (U.prod V) a _ _)]
  refine Eq.trans ?_ (congrArg (fun k ↦ (k ≫ _) ≫ _) h1)
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% h2]
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality]
  rfl

/-- The suspension maps of `h[S]` and isomorphisms of representations. -/
theorem smashSet_σRep_congr {U V : ComplexRep G} (k : U ≃ₗ[ℂ] V)
    (hk : ∀ (g : G) u, k (g • u) = g • k u) (e : a + T.ρ V.repClass = a + T.ρ U.repClass) :
    (T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
        (T.h _).map (exchangeInvHom hC S V X).op) ≫
      (T.h _).map (hC.mapRightHom S (congrHom hC.suspension k hk X)).op ≫
      (eqToHom (congrArg T.h e)).app (.op (hC.obj S (hC.suspension.obj U X))) =
    T.σRep U a (hC.obj S X) (hC.suspension.obj U (hC.obj S X)).property ≫
      (T.h _).map (exchangeInvHom hC S U X).op := by
  have h1 := T.σRep_congr k hk a (hC.obj S X) (hC.suspension.obj U (hC.obj S X)).property
    (hC.suspension.obj V (hC.obj S X)).property
  have h3 := map_op_comp_map_op_eq (T.h (a + T.ρ V.repClass)) (exchangeInvHom hC S U X)
    (congrHom hC.suspension k hk (hC.obj S X)) (hC.mapRightHom S (congrHom hC.suspension k hk X))
    (exchangeInvHom hC S V X) (SetSmash.exchangeInv_congr S X.obj k hk)
  rw [← h1]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← reassoc_of% h3, ← NatTrans.naturality]
  rfl

/-- The two kinds of suspension maps of `h[S]`. -/
theorem smashSet_σRep_twist (V : ComplexRep G)
    (h1 : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    (T.σ a (hC.obj S X) (hC.line _ (hC.obj S X).property) ≫
        (T.h _).map (hC.lineExchangeInv S X h1).op) ≫
      (T.σRep V _ (hC.obj S ⟨_, h1⟩) (hC.suspension.obj V (hC.obj S ⟨_, h1⟩)).property ≫
        (T.h _).map (exchangeInvHom hC S V ⟨_, h1⟩).op) ≫
      (T.h _).map (hC.mapRightHom S (ObjectProperty.homMk (suspensionTwist V X.obj) :
        (⟨_, hC.line _ (hC.suspension.obj V X).property⟩ : C.FullSubcategory) ⟶
          hC.suspension.obj V ⟨_, h1⟩)).op ≫
      (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _ =
    (T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
        (T.h _).map (exchangeInvHom hC S V X).op) ≫
      (T.σ _ (hC.obj S (hC.suspension.obj V X)) (hC.line _ (hC.obj S _).property) ≫
        (T.h _).map (hC.lineExchangeInv S (hC.suspension.obj V X)
          (hC.line _ (hC.suspension.obj V X).property)).op) := by
  have h2 := T.σRep_twist V a (hC.obj S X) (hC.line _ (hC.obj S X).property)
    (hC.suspension.obj V ⟨_, hC.line _ (hC.obj S X).property⟩).property
    (hC.suspension.obj V (hC.obj S X)).property
    (hC.line _ (hC.suspension.obj V (hC.obj S X)).property)
  have h3 := T.σRep_naturality V (a + T.ι 1) (hC.lineExchangeInv S X h1)
    (hC.suspension.obj V (hC.obj S ⟨_, h1⟩)).property
    (hC.suspension.obj V ⟨_, hC.line _ (hC.obj S X).property⟩).property
  have h4 := T.σ_naturality (a + T.ρ V.repClass) (exchangeInvHom hC S V X)
    (hC.line _ (hC.obj S (hC.suspension.obj V X)).property)
    (hC.line _ (hC.suspension.obj V (hC.obj S X)).property)
  let tw : (⟨_, hC.line _ (hC.suspension.obj V (hC.obj S X)).property⟩ : C.FullSubcategory) ⟶
      hC.suspension.obj V ⟨_, hC.line _ (hC.obj S X).property⟩ :=
    ObjectProperty.homMk (suspensionTwist V (setSmash S X.obj))
  let l : (⟨_, hC.line _ (hC.obj S (hC.suspension.obj V X)).property⟩ : C.FullSubcategory) ⟶
      ⟨_, hC.line _ (hC.suspension.obj V (hC.obj S X)).property⟩ :=
    ObjectProperty.homMk ((PointedGSpace.suspension (TrivialRep G 1)).map
      (exchangeInvHom hC S V X).hom)
  have h5 := map_op_comp_map_op_eq (T.h (a + T.ι 1 + T.ρ V.repClass))
    (hC.lineExchangeInv S (hC.suspension.obj V X) (hC.line _ (hC.suspension.obj V X).property))
    (l ≫ tw)
    (hC.mapRightHom S (ObjectProperty.homMk (suspensionTwist V X.obj) :
        (⟨_, hC.line _ (hC.suspension.obj V X).property⟩ : C.FullSubcategory) ⟶
          hC.suspension.obj V ⟨_, h1⟩))
    (exchangeInvHom hC S V ⟨_, h1⟩ ≫ suspHom hC.suspension V (hC.lineExchangeInv S X h1))
    (SetSmash.exchangeInv_twist S X.obj V)
  simp only [Category.assoc]
  rw [reassoc_of% h4, reassoc_of% h3, ← reassoc_of% h2]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc] at h5
  have h6 := congrArg (· ≫ (eqToHom (congrArg T.h (add_right_comm a (T.ι 1)
    (T.ρ V.repClass)))).app (.op (hC.obj S ⟨_, hC.line _ (hC.suspension.obj V X).property⟩))) h5
  simp only [Category.assoc] at h6
  refine h6.symm.trans ?_
  rw [NatTrans.naturality, NatTrans.naturality_assoc]

end Suspension

/-- **The stable cohomology theory `h[S] : X ↦ h(S⁺ ∧ X)`** of a finite `G`-set `S`. -/
def smashSet (S : Type u) [MulAction G S] [Finite S] : StableCohomologyTheory.{u, u, w} C A where
  h a := (hC.smashFunctor S).op ⋙ T.h a
  ρ := T.ρ
  ι := T.ι
  σRep V a X hX := T.σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property ≫
    (T.h _).map (exchangeInvHom hC S V X).op
  σRep_naturality V a X Y f hX hY := by
    have h1 := T.σRep_naturality V a (hC.mapRightHom S f)
      (hC.suspension.obj V (hC.obj S X)).property (hC.suspension.obj V (hC.obj S Y)).property
    change (T.h a).map (hC.mapRightHom S f).op ≫ _ ≫ _ = (_ ≫ _) ≫ (T.h _).map _
    rw [reassoc_of% h1, Category.assoc]
    exact congrArg (_ ≫ ·)
      (map_op_comp_map_op_eq _ _ _ _ _ (SetSmash.exchangeInv_naturality S V f.hom))
  σ a X hX := T.σ a (hC.obj S X) (hC.line _ (hC.obj S X).property) ≫
    (T.h _).map (hC.lineExchangeInv S X hX).op
  σ_naturality a X Y f hX hY := by
    have h1 := T.σ_naturality a (hC.mapRightHom S f)
      (hC.line _ (hC.obj S X).property) (hC.line _ (hC.obj S Y).property)
    change (T.h a).map (hC.mapRightHom S f).op ≫ _ ≫ _ = (_ ≫ _) ≫ (T.h _).map _
    rw [reassoc_of% h1, Category.assoc]
    exact congrArg (_ ≫ ·) (map_op_comp_map_op_eq _ _ _ _ _
      (SetSmash.exchangeInv_naturality S (TrivialRep G 1) f.hom))
  homotopy_invariance a X Y f g h :=
    T.homotopy_invariance a _ _ (RelSmash.homotopic_map_right _ h)
  isIso_σ a X hX := by
    have := T.isIso_σ a (hC.obj S X) (hC.line _ (hC.obj S X).property)
    have h2 := hC.isIso_lineExchangeInv S X hX
    exact IsIso.comp_isIso' this (@Functor.map_isIso _ _ _ _ _ _ (T.h _) _ (isIso_op _))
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
    have h2 : (T.h a).map k.op ≫ (T.h a).map P.op = (T.h a).map P'.op :=
      ((T.h a).map_comp _ _).symm.trans (congrArg (fun k ↦ (T.h a).map (Quiver.Hom.op k))
        (ObjectProperty.hom_ext _ (SetSmash.coneIncl_comp_ofCone S f.hom)))
    have h3 : (T.h a).map l.op ≫ (T.h a).map P'.op = (T.h a).map P.op :=
      ((T.h a).map_comp _ _).symm.trans (congrArg (fun k ↦ (T.h a).map (Quiver.Hom.op k))
        (ObjectProperty.hom_ext _ (SetSmash.mapRight_coneIncl_comp_toCone S f.hom)))
    intro y
    refine Iff.trans (h1 y) ?_
    change (∃ z, (T.h a).map P.op z = y) ↔ ∃ z, (T.h a).map P'.op z = y
    refine ⟨fun ⟨z, h⟩ ↦ ⟨(T.h a).map l.op z, ?_⟩, fun ⟨z, h⟩ ↦ ⟨(T.h a).map k.op z, ?_⟩⟩
    · exact (ConcreteCategory.congr_hom h3 z).trans h
    · exact (ConcreteCategory.congr_hom h2 z).trans h
  isIso_σRep V a X hX := by
    have := T.isIso_σRep V a (hC.obj S X) (hC.suspension.obj V (hC.obj S X)).property
    have h2 := hC.isIso_exchangeInvHom S V X
    exact IsIso.comp_isIso' this (@Functor.map_isIso _ _ _ _ _ _ (T.h _) _ (isIso_op _))
  σRep_prod U V a X hV hU hUV := by
    have e : a + T.ρ V.repClass + T.ρ U.repClass = a + T.ρ (U.prod V).repClass := by
      rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc]
    rw [T.smash_eqToHom_app e]
    exact T.smashSet_σRep_prod hC S a X U V e
  σRep_twist V a X h1 hV1 hV h1V := by
    rw [T.smash_eqToHom_app (add_right_comm a (T.ι 1) (T.ρ V.repClass))]
    exact T.smashSet_σRep_twist hC S a X V h1
  σRep_congr {U V} k hk a X hU hV := by
    have e : a + T.ρ V.repClass = a + T.ρ U.repClass := by rw [ComplexRep.repClass_congr k hk]
    rw [T.smash_eqToHom_app e]
    exact T.smashSet_σRep_congr hC S a X k hk e

section Transfer

variable {S S' : Type u} [MulAction G S] [MulAction G S'] [Finite S] [Finite S'] (f : S →[G] S')
  (a : A) (X : C.FullSubcategory)

/-- **The transfers commute with the suspension maps `σ^U`** of the theories `h[S]`. -/
theorem σRep_comp_transfer (U : ComplexRep G) :
    (T.σRep U a (hC.obj S X) (hC.suspension.obj U (hC.obj S X)).property ≫
        (T.h _).map (exchangeInvHom hC S U X).op) ≫
      ((T.extension hC.suspension (a + T.ρ U.repClass)).transfer hC f
        (hC.suspension.obj U X)).unop =
    ((T.extension hC.suspension a).transfer hC f X).unop ≫
      T.σRep U a (hC.obj S' X) (hC.suspension.obj U (hC.obj S' X)).property ≫
        (T.h _).map (exchangeInvHom hC S' U X).op := by
  let V := CollapseData.permRep G S
  let c := CollapseData.ofPoints (CollapseData.permPoints G S) f
  have hc : c.IsHomotopicId := CollapseData.isHomotopicId_ofPoints _ f
  let φ : (V × U) ≃ₗ[ℂ] (V.prod U) := LinearEquiv.refl ℂ (V × U)
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  let E := T.extension hC.suspension (a + T.ρ U.repClass)
  have h1 := T.extension_σRep hC.suspension a φ hφ _ _
    (CollapseData.sumHom_comp_prodLeft_exchange hC φ hφ c X)
  rw [(T.extension hC.suspension a).transfer_eq_prodLeft hC φ hφ c hc X, reassoc_of% h1,
    E.transfer_eq hC c hc, E.act_comp, E.act_comp, E.act_suspHom, E.act_suspHom]
  have h2 : (T.h (a + T.ρ U.repClass)).map (exchangeHom hC S' U X).op ≫
      (T.h _).map (exchangeInvHom hC S' U X).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp,
      show exchangeInvHom hC S' U X ≫ exchangeHom hC S' U X = 𝟙 _ from
        ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange U S' X.obj), op_id,
      CategoryTheory.Functor.map_id]
  simp only [unop_comp, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h2.symm)

/-- **The transfers commute with the suspension maps `σ_a`** of the theories `h[S]`. -/
theorem σ_comp_transfer (hX : C ((PointedGSpace.suspension (TrivialRep G 1)).obj X.obj)) :
    (T.σ a (hC.obj S X) (hC.line _ (hC.obj S X).property) ≫
        (T.h _).map (hC.lineExchangeInv S X hX).op) ≫
      ((T.extension hC.suspension (a + T.ι 1)).transfer hC f ⟨_, hX⟩).unop =
    ((T.extension hC.suspension a).transfer hC f X).unop ≫
      T.σ a (hC.obj S' X) (hC.line _ (hC.obj S' X).property) ≫
        (T.h _).map (hC.lineExchangeInv S' X hX).op := by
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
  rw [(T.extension hC.suspension a).transfer_eq hC c hc X, reassoc_of% h1,
    E.transfer_eq hC c hc, E.act_comp, E.act_comp, E.act_suspHom, E.act_suspHom]
  have h2 : (T.h (a + T.ι 1)).map (hC.lineExchange S' X hX).op ≫
      (T.h _).map (hC.lineExchangeInv S' X hX).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp,
      show hC.lineExchangeInv S' X hX ≫ hC.lineExchange S' X hX = 𝟙 _ from
        ObjectProperty.hom_ext _ (SetSmash.exchangeInv_comp_exchange (TrivialRep G 1) S' X.obj),
      op_id, CategoryTheory.Functor.map_id]
  simp only [unop_comp, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h2.symm)

/-- **The transfer `f_! : h[S] → h[S']`** of a `G`-map `f : S → S'` is a transformation of stable
cohomology theories. -/
def transferTransformation : Transformation (T.smashSet hC S) (T.smashSet hC S') rfl rfl where
  t a :=
    { app := fun X ↦ ((T.extension hC.suspension a).transfer hC f X.unop).unop
      naturality := fun _ _ k ↦ congrArg Quiver.Hom.unop
        ((T.extension hC.suspension a).transfer_naturality hC f k.unop) }
  σ_comm a X hX := (T.σ_comp_transfer hC f a X hX).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  σRep_comm V a X _ := (T.σRep_comp_transfer hC f a X V).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)

end Transfer

/-- **A Mackey structure on a stable equivariant cohomology theory** `h` (T. tom Dieck,
*Transformation Groups*, p. 163): a covariant functor `S ↦ h[S]` from finite `G`-sets to stable
cohomology theories, with `h[S](X) = h(S⁺ ∧ X)`, such that for each degree `a` and each `X` the
groups `h^a(S⁺ ∧ X)`, with the maps induced by `G`-maps and with these transfers, are a Mackey
functor. -/
structure MackeyStructure where
  /-- The transformation `f_! : h[S] → h[S']` for `f : S → S'`. -/
  transfer : ∀ {S S' : Action FintypeCat.{u} G}, (S ⟶ S') →
    Transformation (T.smashSet hC S.V) (T.smashSet hC S'.V) rfl rfl
  transfer_id : ∀ (S : Action FintypeCat.{u} G) a X, ((transfer (𝟙 S)).t a).app X = 𝟙 _
  transfer_comp : ∀ {S S' S'' : Action FintypeCat.{u} G} (f : S ⟶ S') (k : S' ⟶ S'') a X,
    ((transfer (f ≫ k)).t a).app X = ((transfer f).t a).app X ≫ ((transfer k).t a).app X
  /-- The Mackey axiom (9.2). -/
  mackey : ∀ {P S S' Q : Action FintypeCat.{u} G} {k : P ⟶ S} {l : P ⟶ S'} {m : S ⟶ Q}
    {n : S' ⟶ Q}, IsPullback k l m n → ∀ (a : A) (X : C.FullSubcategory),
      (T.h a).map (hC.mapHom (BurnsideCat.toHom l) X).op ≫ ((transfer k).t a).app (.op X) =
        ((transfer n).t a).app (.op X) ≫ (T.h a).map (hC.mapHom (BurnsideCat.toHom m) X).op
  /-- Additivity (9.3). -/
  additive : ∀ {S S' : Action FintypeCat.{u} G} (c : BinaryCofan S S'), IsColimit c →
    ∀ (a : A) (X : C.FullSubcategory), Function.Bijective
      fun x : (T.h a).obj (.op (hC.obj c.pt.V X)) ↦
        ((T.h a).map (hC.mapHom (BurnsideCat.toHom c.inl) X).op x,
          (T.h a).map (hC.mapHom (BurnsideCat.toHom c.inr) X).op x)

/-- **The canonical Mackey structure of a stable equivariant cohomology theory** (T. tom Dieck,
*Transformation Groups*, II.(9.16), Exercise 5, p. 168). -/
def canonicalMackeyStructure : T.MackeyStructure hC where
  transfer f := T.transferTransformation hC (BurnsideCat.toHom f)
  transfer_id S a X := congrArg Quiver.Hom.unop
    ((T.extension hC.suspension a).transfer_id hC S.V X.unop)
  transfer_comp f k a X := congrArg Quiver.Hom.unop
    ((T.extension hC.suspension a).transfer_comp hC (BurnsideCat.toHom f) (BurnsideCat.toHom k)
      X.unop)
  mackey hpb a X := by
    obtain ⟨h1, h2, h3⟩ := elementary_of_isPullback hpb.flip
    exact congrArg Quiver.Hom.unop
      ((T.extension hC.suspension a).map_comp_transfer hC h1 h2 h3 X).symm
  additive c hc a X := (T.mackeyFunctor hC a X).additive c hc

variable {T} in
/-- The Mackey functor `S ↦ h^a(S⁺ ∧ X)` of a theory with a Mackey structure. -/
def MackeyStructure.mackeyFunctor (μ : T.MackeyStructure hC) (a : A) (X : C.FullSubcategory) :
    MackeyFunctor.{u, w, u} G where
  obj S := (T.h a).obj (.op (hC.obj S.V X))
  push f := AddCommGrpCat.Hom.hom (((μ.transfer f).t a).app (.op X))
  pull f := ((T.h a).map (hC.mapHom (BurnsideCat.toHom f) X).op).hom
  pull_id S := (T.mackeyFunctor hC a X).pull_id S
  pull_comp f g := (T.mackeyFunctor hC a X).pull_comp f g
  push_id S := congrArg AddCommGrpCat.Hom.hom (μ.transfer_id S a (.op X))
  push_comp f g := congrArg AddCommGrpCat.Hom.hom (μ.transfer_comp f g a (.op X))
  mackey hpb := congrArg AddCommGrpCat.Hom.hom (μ.mackey hpb a X)
  additive c hc := μ.additive c hc a X

end StableCohomologyTheory

end TopComb

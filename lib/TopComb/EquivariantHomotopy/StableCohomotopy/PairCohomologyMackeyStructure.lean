module

public import TopComb.EquivariantHomotopy.StableCohomotopy.GysinSequence
public import TopComb.EquivariantHomotopy.StableCohomotopy.PairMackeyStructure
public import TopComb.EquivariantHomotopy.StableTheories.CohomologyMackeyStructure

/-!
# Mackey structures of stable cohomology theories on pairs of `G`-spaces

Let `h` be a stable equivariant cohomology theory for a finite group `G` on a class `C` of pointed
`G`-spaces. For a pair `(X, A)` of `G`-spaces with `X⁺` and `A⁺` in `C` let `h^a(X, A)` be the group
`h^a(C(A⁺ → X⁺))`, and let `δ : h^a(A) → h^{a+1}(X, A)` be the homomorphism which is given by the
suspension isomorphism and the collapse `C(A⁺ → X⁺) → S¹ ∧ A⁺`
(`StableCohomologyTheory.coboundaryOfPair`).

A Mackey structure on `h` gives transfers `f_! : h^a(S × X, S × A) → h^a(S' × X, S' × A)` for maps
`f : S → S'` of finite `G`-sets (`MackeyStructure.pairTransfer`).

* `MackeyStructure.pairMackeyFunctor`: for each pair `(X, A)` and each degree the groups
  `h^a(S × X, S × A)` with these transfers and the induced maps are a Mackey functor in `S`.
* `MackeyStructure.pairTransfer_naturality`, `pairTransfer_coboundary`: the transfers are natural in
  `(X, A)` and commute with the homomorphisms `δ`.
* `StableCohomologyTheory.bijective_wedge_smashSet`: if `h` takes wedges to products, then so does
  `h[S] : X ↦ h(S⁺ ∧ X)`.

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 163 and II.(9.16), Exercise 5,
p. 168.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Limits

universe u v w

namespace TopComb

open PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C)
  [Finite G] {A : Type*} [AddCommGroup A] {P Q : GTopPair G}

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- **The homomorphism `δ : h^a(A) → h^{a+1}(X, A)`** of a pair, with
`h^a(X, A) = h^a(C(A⁺ → X⁺))`. -/
def coboundaryOfPair (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (.op (pairSubObj hP)) ⟶ (T.h (a + T.ι 1)).obj (.op (pairObj hC hP)) :=
  T.σ a (pairSubObj hP) (hC.line _ hP.sub) ≫ (T.h _).map (pairCollapse hC hP).op

/-- A transformation `h[S] → h[S']` commutes with the homomorphisms `δ`. -/
theorem coboundaryOfPair_transformation {S S' : Type u} [MulAction G S] [MulAction G S'] [Finite S]
    [Finite S'] (t : Transformation (T.smashSet hC S) (T.smashSet hC S') rfl rfl)
    (hP : IsPairIn C P) (a : A) :
    (T.smashSet hC S).coboundaryOfPair hC hP a ≫ (t.t (a + T.ι 1)).app _ =
      (t.t a).app _ ≫ (T.smashSet hC S').coboundaryOfPair hC hP a := by
  have h1 := (t.σ_comm a (pairSubObj hP) (hC.line _ hP.sub)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))
  have h2 := (t.t (a + T.ι 1)).naturality (pairCollapse hC hP).op
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))))

variable [C.IsClosedUnderIsomorphisms]

/-- **The homomorphism `δ` of the pair `S × (X, A)`** corresponds to the homomorphism `δ` of the
theory `h[S]`. -/
theorem smashSet_coboundaryOfPair (S : Type u) [MulAction G S] [Finite S] (hP : IsPairIn C P)
    (a : A) : (T.smashSet hC S).coboundaryOfPair hC hP a ≫
        (T.h (a + T.ι 1)).map (pairIso hC S hP).hom.op =
      (T.h a).map (pairSubIso hC S hP).hom.op ≫ T.coboundaryOfPair hC (hP.setProd hC S) a := by
  let l : (⟨_, hC.line _ (hP.setProd hC S).sub⟩ : C.FullSubcategory) ⟶
      ⟨_, hC.line _ (hC.obj S (pairSubObj hP)).property⟩ :=
    ObjectProperty.homMk ((suspension (TrivialRep G 1)).map (subIso S P).hom)
  let x := hC.lineExchangeInv S (pairSubObj hP) (hC.line _ hP.sub)
  have h1 := T.σ_naturality a (pairSubIso hC S hP).hom (hC.line _ (hP.setProd hC S).sub)
    (hC.line _ (hC.obj S (pairSubObj hP)).property)
  have h2 : (pairIso hC S hP).hom ≫ hC.mapRightHom S (pairCollapse hC hP) ≫ x =
      pairCollapse hC (hP.setProd hC S) ≫ l := by
    refine ObjectProperty.hom_ext _ ?_
    change (coneIso S P).hom ≫ SetSmash.mapRight S (coneToLine P.plusIncl) ≫
      SetSmash.exchangeInv (TrivialRep G 1) S (addBasepoint P.sub) = _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coneIso_comp_coneToLine S P)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (SetSmash.exchange_comp_exchangeInv (TrivialRep G 1) S _)).trans
            (Category.comp_id _))))))
  have h3 : (T.h (a + T.ι 1)).map x.op ≫
      (T.h _).map (hC.mapRightHom S (pairCollapse hC hP)).op ≫
        (T.h _).map (pairIso hC S hP).hom.op =
      (T.h _).map l.op ≫ (T.h _).map (pairCollapse hC (hP.setProd hC S)).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      ← op_comp, Category.assoc, h2]
  refine (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h3)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1.symm).trans (Category.assoc _ _ _))

namespace MackeyStructure

variable {T} (μ : T.MackeyStructure hC) {S S' : Action FintypeCat.{u} G}

/-- The isomorphism `h^a(S⁺ ∧ C(A⁺ → X⁺)) ≅ h^a(S × X, S × A)`. -/
abbrev pairGroupIso (T : StableCohomologyTheory.{u, u, w} C A) (S : Action FintypeCat.{u} G)
    (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (.op (hC.obj S.V (pairObj hC hP))) ≅
      (T.h a).obj (.op (pairObj hC (hP.setProd hC S.V))) :=
  (T.h a).mapIso (pairIso hC S.V hP).op

/-- The isomorphism `h^a(S⁺ ∧ A⁺) ≅ h^a(S × A)`. -/
abbrev pairSubGroupIso (T : StableCohomologyTheory.{u, u, w} C A) (S : Action FintypeCat.{u} G)
    (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (.op (hC.obj S.V (pairSubObj hP))) ≅
      (T.h a).obj (.op (pairSubObj (hP.setProd hC S.V))) :=
  (T.h a).mapIso (pairSubIso hC S.V hP).op

/-- **The transfer `f_! : h^a(S × X, S × A) → h^a(S' × X, S' × A)`** of a map `f : S → S'`. -/
def pairTransfer (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (.op (pairObj hC (hP.setProd hC S.V))) ⟶
      (T.h a).obj (.op (pairObj hC (hP.setProd hC S'.V))) :=
  (pairGroupIso hC T S hP a).inv ≫ ((μ.transfer f).t a).app (.op (pairObj hC hP)) ≫
    (pairGroupIso hC T S' hP a).hom

/-- The transfer `f_! : h^a(S × A) → h^a(S' × A)` for the subspace of a pair. -/
def pairSubTransfer (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (.op (pairSubObj (hP.setProd hC S.V))) ⟶
      (T.h a).obj (.op (pairSubObj (hP.setProd hC S'.V))) :=
  (pairSubGroupIso hC T S hP a).inv ≫ ((μ.transfer f).t a).app (.op (pairSubObj hP)) ≫
    (pairSubGroupIso hC T S' hP a).hom

/-- **The transfers are natural in the pair.** -/
theorem pairTransfer_naturality (f : S ⟶ S') (hP : IsPairIn C P) (hQ : IsPairIn C Q) (k : P ⟶ Q)
    (a : A) : μ.pairTransfer hC f hQ a ≫ (T.h a).map
        (pairObjMap hC (hP.setProd hC S'.V) (hQ.setProd hC S'.V) (setProdMap S'.V k)).op =
      (T.h a).map
        (pairObjMap hC (hP.setProd hC S.V) (hQ.setProd hC S.V) (setProdMap S.V k)).op ≫
        μ.pairTransfer hC f hP a := by
  have h1 : ∀ S : Action FintypeCat.{u} G, (T.h a).map
      (pairObjMap hC (hP.setProd hC S.V) (hQ.setProd hC S.V) (setProdMap S.V k)).op ≫
        (pairGroupIso hC T S hP a).inv = (pairGroupIso hC T S hQ a).inv ≫
          (T.h a).map (hC.mapRightHom S.V (pairObjMap hC hP hQ k)).op := fun S ↦ by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact map_op_comp_map_op_eq _ _ _ _ _ (coneIso_naturality k)
  exact conj_comp_eq (i := (pairGroupIso hC T S' hQ a).symm)
    (i' := (pairGroupIso hC T S hQ a).symm) (j := (pairGroupIso hC T S' hP a).symm)
    (j' := (pairGroupIso hC T S hP a).symm) (h1 S') (h1 S)
      (((μ.transfer f).t a).naturality (pairObjMap hC hP hQ k).op)

/-- **The transfers commute with the homomorphisms `δ`.** -/
theorem pairTransfer_coboundary (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    μ.pairSubTransfer hC f hP a ≫ T.coboundaryOfPair hC (hP.setProd hC S'.V) a =
      T.coboundaryOfPair hC (hP.setProd hC S.V) a ≫ μ.pairTransfer hC f hP (a + T.ι 1) := by
  have h1 : ∀ S : Action FintypeCat.{u} G, T.coboundaryOfPair hC (hP.setProd hC S.V) a ≫
      (pairGroupIso hC T S hP (a + T.ι 1)).inv = (pairSubGroupIso hC T S hP a).inv ≫
        (T.smashSet hC S.V).coboundaryOfPair hC hP a := fun S ↦ by
    refine (Iso.comp_inv_eq _).2 (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (Iso.eq_inv_comp _).2 (T.smashSet_coboundaryOfPair hC S.V hP a).symm
  exact conj_comp_eq (i := (pairSubGroupIso hC T S' hP a).symm)
    (i' := (pairSubGroupIso hC T S hP a).symm) (j := (pairGroupIso hC T S' hP _).symm)
    (j' := (pairGroupIso hC T S hP _).symm) (h1 S') (h1 S)
      (T.coboundaryOfPair_transformation hC (μ.transfer f) hP a)

/-- **The Mackey functor `S ↦ h^a(S × X, S × A)`** of a pair `(X, A)` and a cohomology theory with a
Mackey structure (T. tom Dieck, *Transformation Groups*, p. 163). -/
def pairMackeyFunctor (hP : IsPairIn C P) (a : A) : MackeyFunctor.{u, w, u} G :=
  (μ.mackeyFunctor hC a (pairObj hC hP)).transport
    (fun S ↦ (T.h a).obj (.op (pairObj hC (hP.setProd hC S.V))))
    fun S ↦ (pairGroupIso hC T S hP a).symm.addCommGroupIsoToAddEquiv

/-- The contravariant part is given by the maps `f × id`. -/
theorem pairMackeyFunctor_pull (f : S ⟶ S') (hP : IsPairIn C P) (a : A)
    (x : (T.h a).obj (.op (pairObj hC (hP.setProd hC S'.V)))) :
    (μ.pairMackeyFunctor hC hP a).pull f x = (T.h a).map (pairObjMap hC (hP.setProd hC S.V)
      (hP.setProd hC S'.V) (setProdPush (BurnsideCat.toHom f) P)).op x := by
  have h : pairObjMap hC (hP.setProd hC S.V) (hP.setProd hC S'.V)
      (setProdPush (BurnsideCat.toHom f) P) = (pairIso hC S.V hP).hom ≫
        hC.mapHom (BurnsideCat.toHom f) (pairObj hC hP) ≫ (pairIso hC S'.V hP).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (coneIso_push (BurnsideCat.toHom f))
  rw [h, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- The covariant part is given by the transfers. -/
theorem pairMackeyFunctor_push (f : S ⟶ S') (hP : IsPairIn C P) (a : A)
    (x : (T.h a).obj (.op (pairObj hC (hP.setProd hC S.V)))) :
    (μ.pairMackeyFunctor hC hP a).push f x = μ.pairTransfer hC f hP a x := rfl

end MackeyStructure

/-- **Additivity of the theories `h[S]`**: if `h` takes wedges to products, then so does
`h[S] : X ↦ h(S⁺ ∧ X)`. -/
theorem bijective_wedge_smashSet
    (hT : ∀ (a : A) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj)),
      Function.Bijective fun (x : (T.h a).obj (.op ⟨_, hX⟩)) (j : J) ↦
        (T.h a).map (Quiver.Hom.op (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) :
          X j ⟶ ⟨_, hX⟩)) x)
    (S : Type u) [MulAction G S] [Finite S] (a : A) (J : Type u) (X : J → C.FullSubcategory)
    (hX : C (wedge fun j ↦ (X j).obj)) :
    Function.Bijective fun (x : ((T.smashSet hC S).h a).obj (.op ⟨_, hX⟩)) (j : J) ↦
      ((T.smashSet hC S).h a).map (Quiver.Hom.op (ObjectProperty.homMk
        (wedgeIncl (fun j ↦ (X j).obj) j) : X j ⟶ ⟨_, hX⟩)) x := by
  have hX' : C (wedge fun j ↦ (hC.obj S (X j)).obj) :=
    C.prop_of_iso (SetSmash.wedgeIso S fun j ↦ (X j).obj).symm (hC.smash S _ hX)
  let e : (⟨_, hX'⟩ : C.FullSubcategory) ≅ hC.obj S ⟨_, hX⟩ :=
    C.isoMk (SetSmash.wedgeIso S fun j ↦ (X j).obj)
  have h := (hT a J (fun j ↦ hC.obj S (X j)) hX').comp
    (ConcreteCategory.bijective_of_isIso ((T.h a).map e.hom.op))
  refine (congrArg Function.Bijective (funext fun x ↦ funext fun j ↦ ?_)).mp h
  refine (T.map_op_comp_apply a _ e.hom x).symm.trans ?_
  exact congrArg (fun k : hC.obj S (X j) ⟶ hC.obj S ⟨_, hX⟩ ↦ (T.h a).map k.op x)
    (ObjectProperty.hom_ext _ (SetSmash.wedgeIncl_comp_wedgeIso S (fun j ↦ (X j).obj) j))

end StableCohomologyTheory

end TopComb

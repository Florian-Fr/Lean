module

public import TopComb.EquivariantHomotopy.StableCohomotopy.SetPairs
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Mackey structures of stable equivariant theories on pairs of `G`-spaces

Let `h` be a stable equivariant homology theory for a finite group `G` on a class `C` of pointed
`G`-spaces. For a pair `(X, A)` of `G`-spaces with `X⁺` and `A⁺` in `C` let `h_a(X, A)` be the group
`h_a(C(A⁺ → X⁺))` of the mapping cone of the inclusion, and let
`∂ : h_{a+1}(X, A) → h_a(A) = h_a(A⁺)` be the homomorphism which is given by the collapse
`C(A⁺ → X⁺) → S¹ ∧ A⁺` and the suspension isomorphism (`StableHomologyTheory.boundaryOfPair`).

A Mackey structure on `h` gives transfers `f^! : h_a(S' × X, S' × A) → h_a(S × X, S × A)` for maps
`f : S → S'` of finite `G`-sets (`MackeyStructure.pairTransfer`).

* `MackeyStructure.pairMackeyFunctor`: for each pair `(X, A)` and each degree the groups
  `h_a(S × X, S × A)` with the induced maps and these transfers are a Mackey functor in `S`.
* `MackeyStructure.pairTransfer_naturality`, `pairTransfer_boundary`: the transfers are natural in
  `(X, A)` and commute with the homomorphisms `∂`, so that `f^!` is a transformation of homology
  theories on pairs.
* `StableHomologyTheory.isAdditive_smashSet`: if `h` is additive, then so is
  `h[S] : X ↦ h(S⁺ ∧ X)`.

The statements for cohomology are in the file `PairCohomologyMackeyStructure`.

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 163 and II.(9.16), Exercise 5,
p. 168.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Limits

universe u v w

namespace TopComb

open PointedGSpace GTopPair

/-- A Mackey functor transported along isomorphisms of its values. -/
def MackeyFunctor.transport {G : Type u} [Group G] (M : MackeyFunctor.{u, w, u} G)
    (N : Action FintypeCat.{u} G → Type w) [∀ S, AddCommGroup (N S)] (e : ∀ S, N S ≃+ M.obj S) :
    MackeyFunctor.{u, w, u} G where
  obj := N
  push {S T} f := (e T).symm.toAddMonoidHom.comp ((M.push f).comp (e S).toAddMonoidHom)
  pull {S T} f := (e S).symm.toAddMonoidHom.comp ((M.pull f).comp (e T).toAddMonoidHom)
  push_id S := AddMonoidHom.ext fun x ↦ (congrArg (e S).symm (M.push_id_apply S (e S x))).trans
    ((e S).symm_apply_apply x)
  push_comp {S T U} f g := AddMonoidHom.ext fun x ↦
    congrArg (e U).symm ((M.push_comp_apply f g (e S x)).trans
      (congrArg (M.push g) ((e T).apply_symm_apply _).symm))
  pull_id S := AddMonoidHom.ext fun x ↦ (congrArg (e S).symm
    (DFunLike.congr_fun (M.pull_id S) (e S x))).trans ((e S).symm_apply_apply x)
  pull_comp {S T U} f g := AddMonoidHom.ext fun x ↦
    congrArg (e S).symm ((M.pull_comp_apply f g (e U x)).trans
      (congrArg (M.pull f) ((e T).apply_symm_apply _).symm))
  mackey {U S T V F H h f} hp := AddMonoidHom.ext fun x ↦ congrArg (e S).symm
    ((congrArg (M.push F) ((e U).apply_symm_apply _)).trans
      ((DFunLike.congr_fun (M.mackey hp) (e T x)).trans
        (congrArg (M.pull h) ((e V).apply_symm_apply _).symm)))
  additive {S T} c hc := by
    have h := ((e S).symm.toEquiv.prodCongr (e T).symm.toEquiv).bijective.comp
      ((M.additive c hc).comp (e c.pt).bijective)
    exact h

section Squares

variable {𝒟 : Type*} [Category 𝒟] {B B' D D' E E' F F' : 𝒟}

theorem comp_inv_comp_eq {c' : B' ⟶ E'} {c : B ⟶ E} {s' : D' ⟶ E'} {s : D ⟶ E} (hs' : IsIso s')
    (hs : IsIso s) {tB : B' ⟶ B} {tD : D' ⟶ D} {tE : E' ⟶ E} (h1 : s' ≫ tE = tD ≫ s)
    (h2 : c' ≫ tE = tB ≫ c) :
    (c' ≫ inv s') ≫ tD = tB ≫ c ≫ inv s := by
  rw [← cancel_mono s, Category.assoc, Category.assoc, ← h1, IsIso.inv_hom_id_assoc, h2,
    Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem conj_comp_eq {i : B ≅ E} {i' : B' ≅ E'} {j : D ≅ F} {j' : D' ≅ F'} {t : E' ⟶ E}
    {t' : F' ⟶ F} {m : B ⟶ D} {m' : B' ⟶ D'} {n : E ⟶ F} {n' : E' ⟶ F'}
    (h : m ≫ j.hom = i.hom ≫ n) (h' : m' ≫ j'.hom = i'.hom ≫ n') (ht : n' ≫ t' = t ≫ n) :
    (i'.hom ≫ t ≫ i.inv) ≫ m = m' ≫ j'.hom ≫ t' ≫ j.inv := by
  rw [← cancel_mono j.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, Iso.inv_hom_id_assoc, reassoc_of% h', ht]

end Squares

/-- The pairs `(X, A)` for which `X⁺` and `A⁺` belong to the class `C`. -/
structure GTopPair.IsPairIn {G : Type u} [Group G] [TopologicalSpace G]
    (C : ObjectProperty (PointedGSpace.{u} G)) (P : GTopPair G) : Prop where
  sub : C (addBasepoint P.sub)
  space : C (addBasepoint P.carrier)

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C)

section Objects

variable {P Q : GTopPair G}

/-- The mapping cone `C(A⁺ → X⁺)` as an object of `C`. -/
abbrev pairObj (hP : IsPairIn C P) : C.FullSubcategory :=
  ⟨P.coneSpace, hC.cone _ hP.sub hP.space⟩

/-- The space `A⁺` as an object of `C`. -/
abbrev pairSubObj (hP : IsPairIn C P) : C.FullSubcategory := ⟨addBasepoint P.sub, hP.sub⟩

/-- The map of mapping cones as a morphism of `C`. -/
abbrev pairObjMap (hP : IsPairIn C P) (hQ : IsPairIn C Q) (f : P ⟶ Q) :
    pairObj hC hP ⟶ pairObj hC hQ := ObjectProperty.homMk (coneSpaceMap f)

/-- The collapse `C(A⁺ → X⁺) → S¹ ∧ A⁺` as a morphism of `C`. -/
abbrev pairCollapse (hP : IsPairIn C P) :
    pairObj hC hP ⟶ (⟨_, hC.line _ hP.sub⟩ : C.FullSubcategory) :=
  ObjectProperty.homMk (coneToLine P.plusIncl)

variable [C.IsClosedUnderIsomorphisms]

include hC in
theorem GTopPair.IsPairIn.setProd (hP : IsPairIn C P) (S : Type u) [MulAction G S] [Finite S] :
    IsPairIn C (setProd S P) :=
  ⟨C.prop_of_iso (subIso S P).symm (hC.smash S _ hP.sub),
    C.prop_of_iso (spaceIso S P).symm (hC.smash S _ hP.space)⟩

variable (S : Type u) [MulAction G S] [Finite S] (hP : IsPairIn C P)

/-- The isomorphism `C((S × A)⁺ → (S × X)⁺) ≅ S⁺ ∧ C(A⁺ → X⁺)` in `C`. -/
abbrev pairIso : pairObj hC (hP.setProd hC S) ≅ hC.obj S (pairObj hC hP) :=
  C.isoMk (coneIso S P)

/-- The isomorphism `(S × A)⁺ ≅ S⁺ ∧ A⁺` in `C`. -/
abbrev pairSubIso : pairSubObj (hP.setProd hC S) ≅ hC.obj S (pairSubObj hP) :=
  C.isoMk (subIso S P)

end Objects

variable [Finite G] {A : Type*} [AddCommGroup A] {P Q : GTopPair G}

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- **The homomorphism `∂ : h_{a+1}(X, A) → h_a(A)`** of a pair, with
`h_a(X, A) = h_a(C(A⁺ → X⁺))`. -/
def boundaryOfPair (hP : IsPairIn C P) (a : A) :
    (T.h (a + T.ι 1)).obj (pairObj hC hP) ⟶ (T.h a).obj (pairSubObj hP) :=
  have := T.isIso_σ a (pairSubObj hP) (hC.line _ hP.sub)
  (T.h _).map (pairCollapse hC hP) ≫ inv (T.σ a (pairSubObj hP) (hC.line _ hP.sub))

/-- A transformation `h[S'] → h[S]` commutes with the homomorphisms `∂`. -/
theorem boundaryOfPair_transformation {S S' : Type u} [MulAction G S] [MulAction G S'] [Finite S]
    [Finite S'] (t : Transformation (T.smashSet hC S') (T.smashSet hC S) rfl rfl)
    (hP : IsPairIn C P) (a : A) :
    (T.smashSet hC S').boundaryOfPair hC hP a ≫ (t.t a).app _ =
      (t.t (a + T.ι 1)).app _ ≫ (T.smashSet hC S).boundaryOfPair hC hP a :=
  comp_inv_comp_eq ((T.smashSet hC S').isIso_σ a (pairSubObj hP) (hC.line _ hP.sub))
    ((T.smashSet hC S).isIso_σ a (pairSubObj hP) (hC.line _ hP.sub))
    ((t.σ_comm a (pairSubObj hP) (hC.line _ hP.sub)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))) ((t.t (a + T.ι 1)).naturality (pairCollapse hC hP))

variable [C.IsClosedUnderIsomorphisms]

/-- **The homomorphism `∂` of the pair `S × (X, A)`** corresponds to the homomorphism `∂` of the
theory `h[S]`. -/
theorem smashSet_boundaryOfPair (S : Type u) [MulAction G S] [Finite S] (hP : IsPairIn C P)
    (a : A) : T.boundaryOfPair hC (hP.setProd hC S) a ≫ (T.h a).map (pairSubIso hC S hP).hom =
      (T.h (a + T.ι 1)).map (pairIso hC S hP).hom ≫ (T.smashSet hC S).boundaryOfPair hC hP a := by
  let l : (⟨_, hC.line _ (hP.setProd hC S).sub⟩ : C.FullSubcategory) ⟶
      ⟨_, hC.line _ (hC.obj S (pairSubObj hP)).property⟩ :=
    ObjectProperty.homMk ((suspension (TrivialRep G 1)).map (subIso S P).hom)
  let x := hC.lineExchange S (pairSubObj hP) (hC.line _ hP.sub)
  refine comp_inv_comp_eq (T.isIso_σ a (pairSubObj (hP.setProd hC S))
    (hC.line _ (hP.setProd hC S).sub))
      ((T.smashSet hC S).isIso_σ a (pairSubObj hP) (hC.line _ hP.sub))
    (tE := (T.h (a + T.ι 1)).map l ≫ (T.h (a + T.ι 1)).map x) ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (T.h (a + T.ι 1)).map x)
      (T.σ_naturality a (pairSubIso hC S hP).hom (hC.line _ (hP.setProd hC S).sub)
        (hC.line _ (hC.obj S (pairSubObj hP)).property)).symm).trans (Category.assoc _ _ _))
  · refine (congrArg (_ ≫ ·) ((T.h _).map_comp l x).symm).trans ?_
    exact map_comp_map_eq (T.h (a + T.ι 1)) _ _ _ _
      (coneIso_comp_coneToLine S P).symm

namespace MackeyStructure

variable {T} (μ : T.MackeyStructure hC) {S S' : Action FintypeCat.{u} G}

/-- **The transfer `f^! : h_a(S' × X, S' × A) → h_a(S × X, S × A)`** of a map `f : S → S'`. -/
def pairTransfer (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (pairObj hC (hP.setProd hC S'.V)) ⟶ (T.h a).obj (pairObj hC (hP.setProd hC S.V)) :=
  (T.h a).map (pairIso hC S'.V hP).hom ≫ ((μ.transfer f).t a).app (pairObj hC hP) ≫
    (T.h a).map (pairIso hC S.V hP).inv

/-- The transfer `f^! : h_a(S' × A) → h_a(S × A)` for the subspace of a pair. -/
def pairSubTransfer (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    (T.h a).obj (pairSubObj (hP.setProd hC S'.V)) ⟶ (T.h a).obj (pairSubObj (hP.setProd hC S.V)) :=
  (T.h a).map (pairSubIso hC S'.V hP).hom ≫ ((μ.transfer f).t a).app (pairSubObj hP) ≫
    (T.h a).map (pairSubIso hC S.V hP).inv

/-- **The transfers are natural in the pair.** -/
theorem pairTransfer_naturality (f : S ⟶ S') (hP : IsPairIn C P) (hQ : IsPairIn C Q) (k : P ⟶ Q)
    (a : A) : μ.pairTransfer hC f hP a ≫
        (T.h a).map (pairObjMap hC (hP.setProd hC S.V) (hQ.setProd hC S.V) (setProdMap S.V k)) =
      (T.h a).map (pairObjMap hC (hP.setProd hC S'.V) (hQ.setProd hC S'.V) (setProdMap S'.V k)) ≫
        μ.pairTransfer hC f hQ a := by
  have h1 : ∀ S : Action FintypeCat.{u} G,
      (T.h a).map (pairObjMap hC (hP.setProd hC S.V) (hQ.setProd hC S.V) (setProdMap S.V k)) ≫
        (T.h a).map (pairIso hC S.V hQ).hom = (T.h a).map (pairIso hC S.V hP).hom ≫
          (T.h a).map (hC.mapRightHom S.V (pairObjMap hC hP hQ k)) := fun S ↦
    map_comp_map_eq _ _ _ _ _ (coneIso_naturality k)
  exact conj_comp_eq (i := (T.h a).mapIso (pairIso hC S.V hP))
    (i' := (T.h a).mapIso (pairIso hC S'.V hP)) (j := (T.h a).mapIso (pairIso hC S.V hQ))
    (j' := (T.h a).mapIso (pairIso hC S'.V hQ)) (h1 S) (h1 S')
      (((μ.transfer f).t a).naturality (pairObjMap hC hP hQ k))

/-- **The transfers commute with the homomorphisms `∂`.** -/
theorem pairTransfer_boundary (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    μ.pairTransfer hC f hP (a + T.ι 1) ≫ T.boundaryOfPair hC (hP.setProd hC S.V) a =
      T.boundaryOfPair hC (hP.setProd hC S'.V) a ≫ μ.pairSubTransfer hC f hP a :=
  conj_comp_eq (i := (T.h (a + T.ι 1)).mapIso (pairIso hC S.V hP))
    (i' := (T.h (a + T.ι 1)).mapIso (pairIso hC S'.V hP))
    (j := (T.h a).mapIso (pairSubIso hC S.V hP)) (j' := (T.h a).mapIso (pairSubIso hC S'.V hP))
    (T.smashSet_boundaryOfPair hC S.V hP a) (T.smashSet_boundaryOfPair hC S'.V hP a)
      (T.boundaryOfPair_transformation hC (μ.transfer f) hP a)

/-- **The Mackey functor `S ↦ h_a(S × X, S × A)`** of a pair `(X, A)` and a theory with a Mackey
structure (T. tom Dieck, *Transformation Groups*, p. 163). -/
def pairMackeyFunctor (hP : IsPairIn C P) (a : A) : MackeyFunctor.{u, w, u} G :=
  (μ.mackeyFunctor hC a (pairObj hC hP)).transport
    (fun S ↦ (T.h a).obj (pairObj hC (hP.setProd hC S.V)))
    fun S ↦ ((T.h a).mapIso (pairIso hC S.V hP)).addCommGroupIsoToAddEquiv

/-- The covariant part is given by the maps `f × id`. -/
theorem pairMackeyFunctor_push (f : S ⟶ S') (hP : IsPairIn C P) (a : A)
    (x : (T.h a).obj (pairObj hC (hP.setProd hC S.V))) :
    (μ.pairMackeyFunctor hC hP a).push f x = (T.h a).map (pairObjMap hC (hP.setProd hC S.V)
      (hP.setProd hC S'.V) (setProdPush (BurnsideCat.toHom f) P)) x := by
  have h : pairObjMap hC (hP.setProd hC S.V) (hP.setProd hC S'.V)
      (setProdPush (BurnsideCat.toHom f) P) = (pairIso hC S.V hP).hom ≫
        hC.mapHom (BurnsideCat.toHom f) (pairObj hC hP) ≫ (pairIso hC S'.V hP).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (coneIso_push (BurnsideCat.toHom f))
  rw [h, Functor.map_comp, Functor.map_comp]
  rfl

/-- The contravariant part is given by the transfers. -/
theorem pairMackeyFunctor_pull (f : S ⟶ S') (hP : IsPairIn C P) (a : A)
    (x : (T.h a).obj (pairObj hC (hP.setProd hC S'.V))) :
    (μ.pairMackeyFunctor hC hP a).pull f x = μ.pairTransfer hC f hP a x := rfl

end MackeyStructure

/-- **Additivity of the theories `h[S]`**: if `h` takes wedges to direct sums, then so does
`h[S] : X ↦ h(S⁺ ∧ X)`. -/
theorem isAdditive_smashSet (hT : T.IsAdditive) (S : Type u) [MulAction G S] [Finite S] :
    (T.smashSet hC S).IsAdditive := by
  classical
  intro a J X hX
  have hX' : C (wedge fun j ↦ (hC.obj S (X j)).obj) :=
    C.prop_of_iso (SetSmash.wedgeIso S fun j ↦ (X j).obj).symm (hC.smash S _ hX)
  let e : (⟨_, hX'⟩ : C.FullSubcategory) ≅ hC.obj S ⟨_, hX⟩ :=
    C.isoMk (SetSmash.wedgeIso S fun j ↦ (X j).obj)
  have h := (ConcreteCategory.bijective_of_isIso ((T.h a).map e.hom)).comp
    (hT a J (fun j ↦ hC.obj S (X j)) hX')
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mp h
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := ((T.h a).map e.hom).hom.comp (DirectSum.toAddMonoid _)) fun j x ↦ ?_) x
  have h1 := DirectSum.toAddMonoid_of (fun j ↦ ((T.h a).map (ObjectProperty.homMk
    (wedgeIncl (fun j ↦ (hC.obj S (X j)).obj) j) : hC.obj S (X j) ⟶ ⟨_, hX'⟩)).hom) j x
  have h2 := DirectSum.toAddMonoid_of (fun j ↦ (((T.smashSet hC S).h a).map (ObjectProperty.homMk
    (wedgeIncl (fun j ↦ (X j).obj) j) : X j ⟶ ⟨_, hX⟩)).hom) j x
  refine (congrArg ((T.h a).map e.hom) h1).trans (Eq.trans ?_ h2.symm)
  refine (T.map_comp_apply a _ e.hom x).symm.trans ?_
  exact congrArg (fun k : hC.obj S (X j) ⟶ hC.obj S ⟨_, hX⟩ ↦ (T.h a).map k x)
    (ObjectProperty.hom_ext _ (SetSmash.wedgeIncl_comp_wedgeIso S (fun j ↦ (X j).obj) j))

end StableHomologyTheory

end TopComb

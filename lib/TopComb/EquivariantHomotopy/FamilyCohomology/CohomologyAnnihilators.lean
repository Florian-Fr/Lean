module

public import TopComb.BurnsideRing.FamilyHomology.FamilyTorsion
public import TopComb.EquivariantHomotopy.StableCohomotopy.GysinSequence
public import TopComb.EquivariantHomotopy.StableTheories.CohomologyMackeyStructure

/-!
# Elements of the Burnside ring which annihilate cohomology groups

Let `h` be a stable equivariant cohomology theory for the finite group `G`. For a pointed `G`-space
`X` the groups `h^a(S⁺ ∧ X)`, `S` a finite `G`-set, form a Mackey functor, in particular they are
modules over the Burnside ring `A(G)`. We study the pointed `G`-spaces `X` for which a given element
`d ∈ A(G)` annihilates these groups (`TopComb.StableCohomologyTheory.IsAnnihilated`).

* `StableCohomologyTheory.IsAdditive`: the theory takes wedges to products.
* `cohomologyMap`, `cohomologyLine`: the induced maps and the suspension isomorphisms are morphisms
  of Mackey functors.
* `StableCohomologyTheory.HasNoTorsionPrimeTo p`: no nonzero element of a group `h^a(X)` is
  annihilated by an integer prime to `p`; for `p = 0` the groups are torsion free.
* `IsAnnihilated.of_exact`, `IsAnnihilated.cone`, `IsAnnihilated.sigma`: suppose that `d² = n d`
  with an integer `n` which acts injectively on the cohomology groups. Then the property passes to
  extensions and mapping cones, and, for an additive theory, to disjoint unions.

In contrast to homology, elements of an infinite product which are torsion for a multiplicative set
need not have a common annihilator. This is the reason for working with one element `d` here.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe u v w

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor

namespace StableCohomologyTheory

section Additive

variable {G : Type u} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (T : StableCohomologyTheory.{u, u, w} C A)

/-- A stable equivariant cohomology theory is **additive** if for each family `(X_j)` of pointed
`G`-spaces of `C` whose wedge belongs to `C` the inclusions induce isomorphisms
`h^a(⋁ X_j) ≅ ∏ h^a(X_j)`. -/
def IsAdditive : Prop :=
  ∀ (a : A) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj)),
    Function.Bijective fun (x : (T.h a).obj (.op ⟨_, hX⟩)) (j : J) ↦
      (T.h a).map (Quiver.Hom.op (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) :
        X j ⟶ ⟨_, hX⟩)) x

/-- The groups `h^a(X)` have **no torsion prime to `p`**: an integer `n` which is not divisible by
`p` annihilates only the zero element. For `p = 0` this means that the groups are torsion free. The
condition is satisfied if the groups are modules over the localization `ℤ_(p)`, `ℤ_(0) = ℚ`. -/
def HasNoTorsionPrimeTo (p : ℕ) : Prop :=
  ∀ n : ℤ, ¬ (p : ℤ) ∣ n → ∀ (a : A) (X : C.FullSubcategory) (x : (T.h a).obj (.op X)),
    n • x = 0 → x = 0

end Additive

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  (T : StableCohomologyTheory.{u, u, u} C A)

/-! ### Morphisms of Mackey functors -/

section Mackey

variable (hC : IsTransferStable C) (a : A) {X Y : C.FullSubcategory}

/-- The morphism of Mackey functors `h^a(S⁺ ∧ Y) → h^a(S⁺ ∧ X)` induced by a morphism `X → Y`. -/
def cohomologyMap (f : X ⟶ Y) : Hom (T.mackeyFunctor hC a Y) (T.mackeyFunctor hC a X) where
  app S := ((T.h a).map (hC.mapRightHom S.V f).op).hom
  app_pull g x := ConcreteCategory.congr_hom (map_op_comp_map_op_eq (T.h a) _ _ _ _
    (SetSmash.map_naturality (toHom g) f.hom)).symm x
  app_push g x := (ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop
    ((T.extension hC.suspension a).transfer_naturality hC (toHom g) f)) x).symm

variable (X) in
/-- The suspension isomorphisms form a morphism of Mackey functors. -/
def cohomologyLine (hX : C ((suspension (TrivialRep G 1)).obj X.obj)) :
    Hom (T.mackeyFunctor hC a X) (T.mackeyFunctor hC (a + T.ι 1) ⟨_, hX⟩) where
  app S := ((T.smashSet hC S.V).σ a X hX).hom
  app_push g x := (ConcreteCategory.congr_hom (T.σ_comp_transfer hC (toHom g) a X hX) x).symm
  app_pull {S S'} g x := by
    have h1 := T.σ_naturality a (hC.mapHom (toHom g) X) (hC.line _ (hC.obj S.V X).property)
      (hC.line _ (hC.obj S'.V X).property)
    have h2 : (T.h a).map (hC.mapHom (toHom g) X).op ≫ T.σ a (hC.obj S.V X)
        (hC.line _ (hC.obj S.V X).property) ≫ (T.h _).map (hC.lineExchangeInv S.V X hX).op =
      (T.σ a (hC.obj S'.V X) (hC.line _ (hC.obj S'.V X).property) ≫
        (T.h _).map (hC.lineExchangeInv S'.V X hX).op) ≫
          (T.h _).map (hC.mapHom (toHom g) ⟨_, hX⟩).op := by
      rw [reassoc_of% h1, Category.assoc]
      refine congrArg (_ ≫ ·) (map_op_comp_map_op_eq _ _ _ _ _ ?_)
      refine SetSmash.hom_ext_suspension fun s v x ↦ ?_
      exact (congrArg (PointedGSpace.map ((suspension (TrivialRep G 1)).map
        (SetSmash.map (toHom g) X.obj))).1
          (SetSmash.exchangeInv_mk (TrivialRep G 1) S.V X.obj v s x)).trans
        (SetSmash.exchangeInv_mk (TrivialRep G 1) S'.V X.obj v (toHom g s) x).symm
    exact ConcreteCategory.congr_hom h2 x

theorem bijective_cohomologyLine (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (S : Action FintypeCat.{u} G) : Function.Bijective ((T.cohomologyLine hC a X hX).app S) := by
  have := (T.smashSet hC S.V).isIso_σ a X hX
  exact ConcreteCategory.bijective_of_isIso ((T.smashSet hC S.V).σ a X hX)

end Mackey

variable {T} (hC : IsFamilyStable C) {X Y Z : C.FullSubcategory}

/-- Homotopic maps induce the same morphism of Mackey functors. -/
theorem cohomologyMap_congr {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) (a : A)
    (S : Action FintypeCat.{u} G) (y : (T.mackeyFunctor hC.isTransferStable a Y).obj S) :
    (T.cohomologyMap hC.isTransferStable a f).app S y =
      (T.cohomologyMap hC.isTransferStable a g).app S y :=
  (T.smashSet hC.isTransferStable S.V).map_op_congr a h y

theorem cohomologyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : A) (S : Action FintypeCat.{u} G)
    (z : (T.mackeyFunctor hC.isTransferStable a Z).obj S) :
    (T.cohomologyMap hC.isTransferStable a (f ≫ g)).app S z =
      (T.cohomologyMap hC.isTransferStable a f).app S
        ((T.cohomologyMap hC.isTransferStable a g).app S z) :=
  (T.smashSet hC.isTransferStable S.V).map_op_comp_apply a f g z

theorem cohomologyMap_id (a : A) (S : Action FintypeCat.{u} G)
    (x : (T.mackeyFunctor hC.isTransferStable a X).obj S) :
    (T.cohomologyMap hC.isTransferStable a (𝟙 X)).app S x = x :=
  (T.smashSet hC.isTransferStable S.V).map_op_id_apply a X x

/-- Commutative squares of morphisms of `C` up to homotopy. -/
theorem cohomologyMap_square {Y' : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y')
    (g' : Y' ⟶ Z) (h : Homotopic (f ≫ g).hom (f' ≫ g').hom) (a : A) (S : Action FintypeCat.{u} G)
    (z : (T.mackeyFunctor hC.isTransferStable a Z).obj S) :
    (T.cohomologyMap hC.isTransferStable a f).app S
        ((T.cohomologyMap hC.isTransferStable a g).app S z) =
      (T.cohomologyMap hC.isTransferStable a f').app S
        ((T.cohomologyMap hC.isTransferStable a g').app S z) := by
  rw [← cohomologyMap_comp hC, ← cohomologyMap_comp hC]
  exact cohomologyMap_congr hC h a S z

/-- The suspension isomorphisms commute with the induced maps. -/
theorem cohomologyLine_naturality (f : X ⟶ Y) (a : A) (S : Action FintypeCat.{u} G)
    (y : (T.mackeyFunctor hC.isTransferStable a Y).obj S) :
    (T.cohomologyMap hC.isTransferStable (a + T.ι 1) (lineMap hC f)).app S
        ((T.cohomologyLine hC.isTransferStable a Y (hC.lineObj Y).property).app S y) =
      (T.cohomologyLine hC.isTransferStable a X (hC.lineObj X).property).app S
        ((T.cohomologyMap hC.isTransferStable a f).app S y) :=
  (ConcreteCategory.congr_hom ((T.smashSet hC.isTransferStable S.V).σ_naturality a f
    (hC.lineObj X).property (hC.lineObj Y).property) y).symm

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Morphisms of Mackey functors are linear over the Burnside ring. -/
theorem _root_.TopComb.MackeyFunctor.Hom.app_smul {M N : MackeyFunctor.{u, u, u} G}
    (φ : MackeyFunctor.Hom M N) (S : Action FintypeCat.{u} G) (d : BurnsideRing G) (x : M.obj S) :
    φ.app S (d • x) = d • φ.app S x :=
  (φ.linear S).map_smul d x

/-! ### Annihilators -/

variable (T) (d : BurnsideRing G)

/-- The element `d ∈ A(G)` annihilates the groups `h^a(S⁺ ∧ X)` for all `a` and all finite `G`-sets
`S`. -/
def IsAnnihilated (X : C.FullSubcategory) : Prop :=
  ∀ (a : A) (S : Action FintypeCat.{u} G) (x : (T.mackeyFunctor hC.isTransferStable a X).obj S),
    d • x = 0

/-- The element `d ∈ A(G)` satisfies `d² = n d` for an integer `n` which acts injectively on all
cohomology groups. -/
def IsQuasiIdempotent : Prop :=
  ∃ n : ℤ, d * d = n • d ∧ ∀ (a : A) (X : C.FullSubcategory) (x : (T.h a).obj (.op X)),
    n • x = 0 → x = 0

variable {T d}

theorem IsQuasiIdempotent.smul_eq_zero (hd : T.IsQuasiIdempotent d) {a : A}
    {S : Action FintypeCat.{u} G} {x : (T.mackeyFunctor hC.isTransferStable a X).obj S}
    (h : d • d • x = 0) : d • x = 0 := by
  obtain ⟨n, hn, h1⟩ := hd
  refine h1 a (hC.isTransferStable.obj S.V X) _ ?_
  rwa [← mul_smul, hn, smul_assoc] at h

theorem IsQuasiIdempotent.pow_smul_eq_zero (hd : T.IsQuasiIdempotent d) {a : A}
    {S : Action FintypeCat.{u} G} {x : (T.mackeyFunctor hC.isTransferStable a X).obj S} {k : ℕ}
    (h : d ^ k • x = 0) : d • x = 0 := by
  induction k with
  | zero => rw [← one_smul (BurnsideRing G) x, ← pow_zero d, h, smul_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      refine ih ?_
      rw [pow_succ', mul_smul] at h ⊢
      rw [pow_succ', mul_smul] at h
      exact hd.smul_eq_zero hC h

/-- The middle term of an exact sequence. -/
theorem IsAnnihilated.of_exact (hd : T.IsQuasiIdempotent d) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : ∀ a S, Function.Exact ((T.cohomologyMap hC.isTransferStable a g).app S)
      ((T.cohomologyMap hC.isTransferStable a f).app S))
    (hX : T.IsAnnihilated hC d X) (hZ : T.IsAnnihilated hC d Z) : T.IsAnnihilated hC d Y :=
  fun a S y ↦ by
  obtain ⟨z, hz⟩ := (hfg a S (d • y)).1 ((Hom.app_smul _ S d y).trans (hX a S _))
  refine hd.smul_eq_zero hC ?_
  rw [← hz, ← Hom.app_smul, hZ, map_zero]

/-- **Exactness of `h^a(S⁺ ∧ C(f)) → h^a(S⁺ ∧ Y) → h^a(S⁺ ∧ X)`.** -/
theorem exact_cohomologyMap_inclCone (f : X ⟶ Y) (a : A) (S : Action FintypeCat.{u} G) :
    Function.Exact ((T.cohomologyMap hC.isTransferStable a (inclCone hC f)).app S)
      ((T.cohomologyMap hC.isTransferStable a f).app S) :=
  (T.smashSet hC.isTransferStable S.V).exact_map_cone hC a f

/-- **Exactness of `h^a(S⁺ ∧ S¹ ∧ X) → h^a(S⁺ ∧ C(f)) → h^a(S⁺ ∧ Y)`.** -/
theorem exact_cohomologyMap_collapseCone (f : X ⟶ Y) (a : A) (S : Action FintypeCat.{u} G) :
    Function.Exact ((T.cohomologyMap hC.isTransferStable a (collapseCone hC f)).app S)
      ((T.cohomologyMap hC.isTransferStable a (inclCone hC f)).app S) :=
  (T.smashSet hC.isTransferStable S.V).exact_coneToLine hC a f

/-- **Exactness of `h^a(S⁺ ∧ S¹ ∧ Y) → h^a(S⁺ ∧ S¹ ∧ X) → h^a(S⁺ ∧ C(f))`.** -/
theorem exact_cohomologyMap_lineMap (f : X ⟶ Y) (a : A) (S : Action FintypeCat.{u} G) :
    Function.Exact ((T.cohomologyMap hC.isTransferStable a (lineMap hC f)).app S)
      ((T.cohomologyMap hC.isTransferStable a (collapseCone hC f)).app S) :=
  (T.smashSet hC.isTransferStable S.V).exact_lineMap hC a f

/-- The property passes to retracts up to homotopy. -/
theorem IsAnnihilated.of_retract (h : T.IsAnnihilated hC d Y) (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : Homotopic (i ≫ r).hom (𝟙 X.obj)) : T.IsAnnihilated hC d X := fun a S x ↦ by
  have h1 := (cohomologyMap_comp (T := T) hC i r a S x).symm.trans
    ((cohomologyMap_congr (g := 𝟙 X) hC hir a S x).trans (cohomologyMap_id hC a S x))
  rw [← h1, ← Hom.app_smul, h, map_zero]

theorem IsAnnihilated.line (h : T.IsAnnihilated hC d X) :
    T.IsAnnihilated hC d (hC.lineObj X) := fun b S y ↦ by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + T.ι 1 := ⟨b - T.ι 1, (sub_add_cancel _ _).symm⟩
  obtain ⟨x, rfl⟩ :=
    (T.bijective_cohomologyLine hC.isTransferStable a (hC.lineObj X).property S).2 y
  rw [← Hom.app_smul, h, map_zero]

/-- The property passes to mapping cones. -/
theorem IsAnnihilated.cone (hd : T.IsQuasiIdempotent d) (f : X ⟶ Y)
    (hX : T.IsAnnihilated hC d X) (hY : T.IsAnnihilated hC d Y) :
    T.IsAnnihilated hC d (hC.coneObj f) :=
  .of_exact hC hd (inclCone hC f) (collapseCone hC f)
    (fun a S ↦ exact_cohomologyMap_collapseCone hC f a S) hY (hX.line hC)

/-! ### Disjoint unions -/

section Sigma

open StableHomologyTheory

variable {J : Type u} {F : J → Type u} [∀ j, TopologicalSpace (F j)] [∀ j, MulAction G (F j)]
  [∀ j, ContinuousSMul G (F j)]

omit [DiscreteTopology G] in
/-- **Additivity for disjoint unions**: an element of `h^a((⨆ F_j)⁺ ∧ X)` is zero if its images in
all groups `h^a(F_j⁺ ∧ X)` are zero. -/
theorem IsAdditive.sigma_ext (hT : T.IsAdditive) (X : C.FullSubcategory) (a : A)
    (z : (T.h a).obj (.op (hC.halfObj (Σ j, F j) X)))
    (hz : ∀ j, (T.h a).map (sigmaPieceHom hC F X j).op z = 0) : z = 0 := by
  have hW : C (wedge fun j ↦ (hC.halfObj (F j) X).obj) :=
    hC.wedge _ fun j ↦ (hC.halfObj (F j) X).property
  let α : hC.halfObj (Σ j, F j) X ⟶ ⟨_, hW⟩ := ObjectProperty.homMk (sigmaToWedge F X.obj)
  let β : (⟨_, hW⟩ : C.FullSubcategory) ⟶ hC.halfObj (Σ j, F j) X :=
    ObjectProperty.homMk (wedgeDesc (sigmaPiece F X.obj))
  have hαβ : α ≫ β = 𝟙 _ := ObjectProperty.hom_ext _ (sigmaToWedge_comp_wedgeDesc F X.obj)
  have h1 : (T.h a).map α.op ((T.h a).map β.op z) = z := by
    rw [← map_op_comp_apply, hαβ, map_op_id_apply]
  have h2 : (T.h a).map β.op z = 0 := by
    refine (hT a J (fun j ↦ hC.halfObj (F j) X) hW).1 (funext fun j ↦ ?_)
    refine (Eq.trans ?_ (hz j)).trans
      (map_zero ((T.h a).map (Quiver.Hom.op (ObjectProperty.homMk (wedgeIncl
        (fun j ↦ (hC.halfObj (F j) X).obj) j) : hC.halfObj (F j) X ⟶ ⟨_, hW⟩))).hom).symm
    refine (T.map_op_comp_apply a _ β z).symm.trans ?_
    exact congrArg (fun f ↦ (T.h a).map (Quiver.Hom.op f) z) (ObjectProperty.hom_ext _
      (wedgeIncl_comp_wedgeDesc (sigmaPiece F X.obj) j))
  rw [← h1, h2]
  exact map_zero ((T.h a).map α.op).hom

/-- **Disjoint unions.** -/
theorem IsAnnihilated.sigma (hT : T.IsAdditive) (X : C.FullSubcategory)
    (h : ∀ j, T.IsAnnihilated hC d (hC.halfObj (F j) X)) :
    T.IsAnnihilated hC d (hC.halfObj (Σ j, F j) X) := fun a S x ↦ by
  let Y := hC.halfObj (Σ j, F j) X
  let Z := hC.halfObj (Σ j, DiscreteSet S.V × F j) X
  let r : Z ⟶ hC.isTransferStable.obj S.V Y := ObjectProperty.homMk (sigmaToSet F S.V X.obj)
  let i : hC.isTransferStable.obj S.V Y ⟶ Z := ObjectProperty.homMk (setToSigma F S.V X.obj)
  have hir : i ≫ r = 𝟙 _ :=
    ObjectProperty.hom_ext _ (setToSigma_comp_sigmaToSet F S.V X.obj)
  let y : (T.h a).obj (.op (hC.isTransferStable.obj S.V Y)) := d • x
  have h1 : (T.h a).map i.op ((T.h a).map r.op y) = y := by
    rw [← map_op_comp_apply, hir, map_op_id_apply]
  have h2 : (T.h a).map r.op y = 0 := hT.sigma_ext hC X a _ fun j ↦ by
    let q : hC.halfObj (DiscreteSet S.V × F j) X ⟶
        hC.isTransferStable.obj S.V (hC.halfObj (F j) X) :=
      ObjectProperty.homMk (prodToSet S.V X.obj (F j))
    have h3 : sigmaPieceHom hC (fun j ↦ DiscreteSet S.V × F j) X j ≫ r =
        q ≫ hC.isTransferStable.mapRightHom S.V (sigmaPieceHom hC F X j) :=
      ObjectProperty.hom_ext _ (RelSmash.hom_ext fun _ _ ↦ rfl)
    have h4 : (T.h a).map (hC.isTransferStable.mapRightHom S.V (sigmaPieceHom hC F X j)).op y = 0 :=
      (Hom.app_smul (T.cohomologyMap hC.isTransferStable a (sigmaPieceHom hC F X j)) S d x).trans
        (h j a S _)
    rw [← map_op_comp_apply, h3, map_op_comp_apply, h4]
    exact map_zero ((T.h a).map q.op).hom
  change y = 0
  rw [← h1, h2]
  exact map_zero ((T.h a).map i.op).hom

end Sigma

end StableCohomologyTheory

end TopComb

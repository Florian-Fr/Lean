module

public import TopComb.EquivariantHomotopy.StableTheory.StableExact
public import TopComb.GCW.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Injective
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Equivariant homology and cohomology theories

* `TopComb.PointedGSpace G`: the category of pointed `G`-spaces and pointed `G`-maps, with the
  suspension functors `X ↦ S^V ∧ X` (`TopComb.PointedGSpace.suspension`) and the mapping cones
  (`TopComb.PointedGSpace.cone`). The objects which admit the structure of a pointed `G`-complex are
  given by `TopComb.PointedGSpace.isGComplex`.
* `TopComb.UnstableHomologyTheory C`: unstable equivariant homology theories on the full
  subcategory `C` of pointed `G`-spaces; `TopComb.UnstableCohomologyTheory C`: the dual notion.
* `TopComb.StableHomologyTheory C A`: stable equivariant homology theories graded over an abelian
  group `A`, with suspension isomorphisms for all complex representations, and the unstable theories
  which they contain (`TopComb.StableHomologyTheory.unstable`).

These are the definitions (6.7) and (6.8) of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 144–145; there `C` is the category of pointed `G`-complexes. The suspension isomorphisms
are required for those `X` for which `X` and its suspension belong to `C`, and the exactness for
those `f` whose mapping cone belongs to `C`.

The stable homotopy groups `Y ↦ ω_nᴳ(A; Y)` form an unstable homology theory, and
`X ↦ ω_Gⁿ(X; A)` form an unstable cohomology theory (`TopComb.stableHomotopyHomology`,
`TopComb.stableHomotopyCohomology`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory OnePoint TauCeti

universe u v w

namespace TopComb

/-! ### The category of pointed `G`-spaces -/

/-- A pointed `G`-space: a space with an action of the group `G` and a fixed base point. -/
structure PointedGSpace (G : Type v) [Group G] : Type (max v (u + 1)) where
  /-- The underlying space. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [mulAction : MulAction G carrier]
  /-- The base point. -/
  pt : carrier
  smul_pt : ∀ g : G, g • pt = pt

namespace PointedGSpace

attribute [instance] topologicalSpace mulAction

variable {G : Type v} [Group G]

instance : CoeSort (PointedGSpace.{u} G) (Type u) := ⟨carrier⟩

instance : Category (PointedGSpace.{u} G) where
  Hom X Y := PointedEquivariantMap G X Y X.pt Y.pt
  id X := .id G X.pt
  comp f g := PointedEquivariantMap.comp g f

/-- The pointed `G`-map of a morphism. -/
def map {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) : PointedEquivariantMap G X Y X.pt Y.pt := f

/-- Pointed `G`-homotopic morphisms. -/
def Homotopic {X Y : PointedGSpace.{u} G} (f g : X ⟶ Y) : Prop :=
  PointedEquivariantHomotopic (map f) (map g)

/-- **The suspension functor** `X ↦ S^V ∧ X` of a real representation `V`. -/
def suspension (V : Type) [NormedAddCommGroup V] [DistribMulAction G V] :
    PointedGSpace.{u} G ⥤ PointedGSpace.{u} G where
  obj X := ⟨RepSuspension G V X.smul_pt, Smash.base, Smash.smul_base⟩
  map {X Y} f := repSmashMap X.smul_pt Y.smul_pt V (map f)
  map_id _ := repSmashMap_id
  map_comp {_ Y _} f g := repSmashMap_comp (hx₀' := Y.smul_pt) (map g) (map f)

/-- **The mapping cone** of a pointed `G`-map. -/
def cone {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) : PointedGSpace.{u} G :=
  ⟨MappingCone X.smul_pt (map f), MappingCone.base _ _, MappingCone.smul_base _ _⟩

/-- **The map `P(f) : Y → C(f)`.** -/
def coneIncl {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) : Y ⟶ cone f :=
  MappingCone.incl X.smul_pt (map f)

/-- **The pointed spaces which admit the structure of a pointed `G`-complex** (T. tom Dieck,
*Transformation Groups*, p. 144). -/
def isGComplex (G : Type v) [Group G] [TopologicalSpace G] :
    ObjectProperty (PointedGSpace.{u} G) :=
  fun X ↦ Nonempty (RelGCWComplex G (univ : Set X) {X.pt})

end PointedGSpace

open PointedGSpace

/-! ### Unstable theories -/

section Unstable

variable {G : Type v} [Group G] (C : ObjectProperty (PointedGSpace.{u} G))

/-- **An (unstable) equivariant homology theory** (T. tom Dieck, *Transformation Groups*, (6.7),
p. 144) on the full subcategory `C` of the category of pointed `G`-spaces: covariant functors `hₙ`,
`n ∈ ℤ`, to abelian groups with natural suspension isomorphisms `σₙ : hₙ(X) ≅ hₙ₊₁(S¹ ∧ X)`, which
are homotopy invariant and exact on the sequences `X → Y → C(f)`. -/
structure UnstableHomologyTheory where
  /-- The functors `hₙ`. -/
  h : ℤ → C.FullSubcategory ⥤ AddCommGrpCat.{w}
  /-- The suspension maps `σₙ`. -/
  σ : ∀ (n : ℤ) (X : C.FullSubcategory) (hX : C ((suspension (TrivialRep G 1)).obj X.obj)),
    (h n).obj X ⟶ (h (n + 1)).obj ⟨_, hX⟩
  σ_naturality : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
    (h n).map f ≫ σ n Y hY =
      σ n X hX ≫ (h (n + 1)).map (ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom))
  homotopy_invariance : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f g : X ⟶ Y),
    Homotopic f.hom g.hom → (h n).map f = (h n).map g
  isIso_σ : ∀ n X hX, IsIso (σ n X hX)
  exact : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hf : C (cone f.hom)),
    Function.Exact ((h n).map f)
      ((h n).map (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩))

/-- **An (unstable) equivariant cohomology theory** (T. tom Dieck, *Transformation Groups*, p. 145):
contravariant functors `hⁿ`, `n ∈ ℤ`, to abelian groups with natural suspension isomorphisms
`σⁿ : hⁿ(X) ≅ hⁿ⁺¹(S¹ ∧ X)`, which are homotopy invariant and exact on the sequences
`X → Y → C(f)`. -/
structure UnstableCohomologyTheory where
  /-- The functors `hⁿ`. -/
  h : ℤ → C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}
  /-- The suspension maps `σⁿ`. -/
  σ : ∀ (n : ℤ) (X : C.FullSubcategory) (hX : C ((suspension (TrivialRep G 1)).obj X.obj)),
    (h n).obj (.op X) ⟶ (h (n + 1)).obj (.op ⟨_, hX⟩)
  σ_naturality : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
    (h n).map f.op ≫ σ n X hX = σ n Y hY ≫
      (h (n + 1)).map (Quiver.Hom.op (ObjectProperty.homMk
        ((suspension (TrivialRep G 1)).map f.hom)))
  homotopy_invariance : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f g : X ⟶ Y),
    Homotopic f.hom g.hom → (h n).map f.op = (h n).map g.op
  isIso_σ : ∀ n X hX, IsIso (σ n X hX)
  exact : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hf : C (cone f.hom)),
    Function.Exact ((h n).map (Quiver.Hom.op (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩)))
      ((h n).map f.op)

end Unstable

/-! ### Complex representations and their classes in `R(G)` -/

/-- A complex representation of `G` of finite dimension. -/
structure ComplexRep (G : Type v) [Group G] : Type (max v 1) where
  /-- The underlying vector space. -/
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]
  [distribMulAction : DistribMulAction G carrier]
  [smulCommClass : SMulCommClass G ℂ carrier]

namespace ComplexRep

attribute [instance] normedAddCommGroup normedSpace finiteDimensional distribMulAction smulCommClass

variable {G : Type v} [Group G]

instance : CoeSort (ComplexRep G) Type := ⟨carrier⟩

/-- The direct sum of two representations. -/
def prod (U V : ComplexRep G) : ComplexRep G := ⟨U × V⟩

/-- **The class of a representation in the representation ring `R(G)`.** -/
def repClass (V : ComplexRep G) : repRing ℂ G :=
  SplitK0.of (FDRep.of (Representation.ofDistribMulAction ℂ G V))

theorem repRingCharacter_repClass (V : ComplexRep G) (g : G) :
    repRingCharacter ℂ G V.repClass g =
      LinearMap.trace ℂ V (Representation.ofDistribMulAction ℂ G V g) := by
  rw [repClass, repRingCharacter_of]
  rfl

/-- The class of a direct sum is the sum of the classes. -/
theorem repClass_prod [Finite G] (U V : ComplexRep G) :
    (U.prod V).repClass = U.repClass + V.repClass := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [map_add, Pi.add_apply, repRingCharacter_repClass, repRingCharacter_repClass,
    repRingCharacter_repClass, ← LinearMap.trace_prodMap']
  rfl

/-- Isomorphic representations have the same class. -/
theorem repClass_congr [Finite G] {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) : U.repClass = V.repClass := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [repRingCharacter_repClass, repRingCharacter_repClass, ← LinearMap.trace_conj' _ e]
  refine congrArg _ (LinearMap.ext fun v ↦ ?_)
  change e (g • e.symm v) = g • v
  rw [he, LinearEquiv.apply_symm_apply]

end ComplexRep

/-! ### Stable theories -/

section Stable

variable {G : Type v} [Group G] [Finite G] (C : ObjectProperty (PointedGSpace.{u} G))
  (A : Type*) [AddCommGroup A]

/-- The pointed `G`-homeomorphism `S^U ∧ X ≅ S^V ∧ X` of an isomorphism `e : U ≅ V`. -/
def PointedGSpace.suspensionCongr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (X : PointedGSpace.{u} G) :
    (suspension U).obj X ⟶ (suspension V).obj X :=
  smashLeft onePoint_smul_infty onePoint_smul_infty X.smul_pt
    ⟨⟨⟨OnePoint.map e, (e.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous⟩,
      fun g u ↦ by
        induction u using OnePoint.rec with
        | infty => rfl
        | coe u => exact congrArg OnePoint.some (he g u)⟩, rfl⟩

/-- The canonical homeomorphism `S^U ∧ S^V ∧ X ≅ S^{U ⊕ V} ∧ X`. -/
def PointedGSpace.suspensionProd (U V : ComplexRep G) (X : PointedGSpace.{u} G) :
    (suspension U).obj ((suspension V).obj X) ⟶ (suspension (U.prod V)).obj X :=
  sphereSumMap X.smul_pt (LinearEquiv.refl ℝ (U × V)) fun _ _ ↦ rfl

/-- The exchange `T : S¹ ∧ S^V ∧ X ≅ S^V ∧ S¹ ∧ X`. -/
def PointedGSpace.suspensionTwist (V : ComplexRep G) (X : PointedGSpace.{u} G) :
    (suspension (TrivialRep G 1)).obj ((suspension V).obj X) ⟶
      (suspension V).obj ((suspension (TrivialRep G 1)).obj X) :=
  twistMap X.smul_pt (TrivialRep G 1) V

/-- **A (stable) equivariant homology theory graded over the abelian group `A`** (T. tom Dieck,
*Transformation Groups*, (6.8), p. 144–145) on the full subcategory `C` of the category of pointed
`G`-spaces. The data are functors `h_a`, `a ∈ A`, homomorphisms `ρ : R(G) → A` and `ι : ℤ → A`, and
natural transformations `σ^V : h_a(X) → h_{a+V}(S^V ∧ X)`, for each complex representation `V`, and
`σ_a : h_a(X) → h_{a+1}(S¹ ∧ X)`. The first four axioms state that for each `a` the functors
`h_{a+n}`, `n ∈ ℤ`, form an unstable homology theory; see `StableHomologyTheory.unstable`. The
equalities in `A` which are needed to compare the degrees appear as the morphisms `eqToHom`. -/
structure StableHomologyTheory where
  /-- The functors `h_a`. -/
  h : A → C.FullSubcategory ⥤ AddCommGrpCat.{w}
  /-- The homomorphism `R(G) → A`. -/
  ρ : repRing ℂ G →+ A
  /-- The homomorphism `ℤ → A`. -/
  ι : ℤ →+ A
  /-- The suspension maps `σ^V`. -/
  σRep : ∀ (V : ComplexRep G) (a : A) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)), (h a).obj X ⟶ (h (a + ρ V.repClass)).obj ⟨_, hX⟩
  σRep_naturality : ∀ (V : ComplexRep G) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY),
    (h a).map f ≫ σRep V a Y hY =
      σRep V a X hX ≫ (h _).map (ObjectProperty.homMk ((suspension V).map f.hom))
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
  isIso_σRep : ∀ V a X hX, IsIso (σRep V a X hX)
  σRep_prod : ∀ (U V : ComplexRep G) (a : A) (X : C.FullSubcategory) (hV) (hU) (hUV),
    σRep V a X hV ≫ σRep U _ ⟨_, hV⟩ hU ≫
        (h _).map (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hUV⟩) ≫
        (eqToHom (congrArg h (by rw [ComplexRep.repClass_prod, map_add, add_right_comm,
          add_assoc]))).app _ =
      σRep (U.prod V) a X hUV
  σRep_twist : ∀ (V : ComplexRep G) (a : A) (X : C.FullSubcategory) (h1) (hV1) (hV) (h1V),
    σ a X h1 ≫ σRep V _ ⟨_, h1⟩ hV1 =
      σRep V a X hV ≫ σ _ ⟨_, hV⟩ h1V ≫
        (h _).map (ObjectProperty.homMk (suspensionTwist V X.obj)) ≫
        (eqToHom (congrArg h (add_right_comm _ _ _))).app _
  σRep_congr : ∀ {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (a : A) (X : C.FullSubcategory) (hU) (hV),
    σRep U a X hU ≫ (h _).map (ObjectProperty.homMk (suspensionCongr e he X.obj) :
        (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hV⟩) ≫
        (eqToHom (congrArg h (by rw [ComplexRep.repClass_congr e he]))).app _ =
      σRep V a X hV

variable {C A}

/-- **The unstable theories in a stable theory**, axiom (i) of (6.8): for each `a ∈ A` the functors
`h_{a+n}` and the suspension maps `σ_{a+n}`, `n ∈ ℤ`, form an unstable homology theory. -/
def StableHomologyTheory.unstable (T : StableHomologyTheory.{u, v, w} C A) (a : A) :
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
structure StableHomologyTheory.Transformation (S T : StableHomologyTheory.{u, v, w} C A)
    (hρ : S.ρ = T.ρ) (hι : S.ι = T.ι) where
  /-- The natural transformations `t_a`. -/
  t : ∀ a : A, S.h a ⟶ T.h a
  σ_comm : ∀ a X hX, S.σ a X hX ≫ (t _).app _ =
    (t a).app X ≫ T.σ a X hX ≫ (eqToHom (congrArg T.h (by rw [hι]))).app _
  σRep_comm : ∀ V a X hX, S.σRep V a X hX ≫ (t _).app _ =
    (t a).app X ≫ T.σRep V a X hX ≫ (eqToHom (congrArg T.h (by rw [hρ]))).app _

end Stable

/-! ### Stable homotopy as an unstable theory -/

section StableHomotopy

variable {G : Type v} [Group G]

section Naturality

variable {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀} {hx₀' : ∀ g : G, g • x₀' = x₀'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

theorem sphereSumMap_naturality {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V]
    [DistribMulAction G W] (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    (repSmashMap hx₀ hy₀ W f).comp (sphereSumMap hx₀ φ hφ) = (sphereSumMap hy₀ φ hφ).comp
      (repSmashMap (suspBase V hx₀) (suspBase V hy₀) U (repSmashMap hx₀ hy₀ V f)) := by
  refine Smash.map_ext fun u z ↦ ?_
  induction z using Smash.mk_induction with
  | h v x =>
    exact (congrArg (repSmashMap hx₀ hy₀ W f).1 (sphereSumHomeomorph_mk hx₀ φ u v x)).trans
      (sphereSumHomeomorph_mk hy₀ φ u v (f.1 x)).symm

theorem sphereSumInv_naturality {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V]
    [DistribMulAction G W] (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    (repSmashMap (suspBase V hx₀) (suspBase V hy₀) U (repSmashMap hx₀ hy₀ V f)).comp
      (sphereSumInv hx₀ φ hφ) = (sphereSumInv hy₀ φ hφ).comp (repSmashMap hx₀ hy₀ W f) := by
  refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := (sphereSumHomeomorph hx₀ φ).surjective w
  refine Eq.trans ?_ (congrArg (fun r : PointedEquivariantMap G (RepSuspension₂ G U V hx₀)
    (RepSuspension G W hy₀) Smash.base Smash.base ↦ (sphereSumHomeomorph hy₀ φ).symm (r.1 z))
      (sphereSumMap_naturality (hx₀ := hx₀) (hy₀ := hy₀) φ hφ f)).symm
  refine Eq.trans ?_ (Homeomorph.symm_apply_apply (sphereSumHomeomorph hy₀ φ) _).symm
  exact congrArg (repSmashMap (suspBase V hx₀) (suspBase V hy₀) U (repSmashMap hx₀ hy₀ V f)).1
    (Homeomorph.symm_apply_apply (sphereSumHomeomorph hx₀ φ) z)

/-- **Naturality of the suspension isomorphisms** `ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
theorem gradedSuspendRight_naturality (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) (z : GradedStableClasses hx₀ hy₀ n) :
    gradedSuspendRight hx₀' hy₀' n (gradedMapHom α β n z) =
      gradedMapHom α (repSmashMap hy₀ hy₀' (TrivialRep G 1) β) (n + 1)
        (gradedSuspendRight hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => StableClasses.suspend_map _ α β z
  | .ofNat (n + 1) => by
    refine (congrArg (StableClasses.map _ _) (StableClasses.suspend_map _ _ β z)).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    rw [sphereSumInv_naturality]
    rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => by
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    rw [← sphereSumInv_naturality]
    rfl

/-- **Naturality of the suspension isomorphisms** `ω_{n+1}ᴳ(X; Y) ≅ ω_nᴳ(S¹ ∧ X; Y)`. -/
theorem gradedSuspendLeft_naturality (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) (z : GradedStableClasses hx₀ hy₀ (n + 1)) :
    gradedSuspendLeft hx₀' hy₀' n (gradedMapHom α β (n + 1) z) =
      gradedMapHom (repSmashMap hx₀' hx₀ (TrivialRep G 1) α) β n
        (gradedSuspendLeft hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => by
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    rw [sphereSumMap_naturality]
    rfl
  | .negSucc 0 => StableClasses.suspend_map _ α β z
  | .negSucc (n + 1) => by
    refine (congrArg (StableClasses.map _ _) (StableClasses.suspend_map _ α _ z)).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    rw [← sphereSumMap_naturality]
    rfl

/-- The identification of the groups `ω_mᴳ(X; Y)` and `ω_nᴳ(X; Y)` for `m = n`. -/
def gradedCongr {m n : ℤ} (h : m = n) :
    GradedStableClasses hx₀ hy₀ m ≃+ GradedStableClasses hx₀ hy₀ n :=
  h ▸ AddEquiv.refl _

theorem gradedCongr_naturality (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') {m n : ℤ} (h : m = n)
    (z : GradedStableClasses hx₀ hy₀ m) :
    (gradedCongr h (gradedMapHom α β m z) : GradedStableClasses hx₀' hy₀' n) =
      gradedMapHom α β n (gradedCongr h z) := by
  subst h
  rfl

end Naturality

theorem isIso_ofHom_addEquiv {A B : Type w} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    IsIso (AddCommGrpCat.ofHom e.toAddMonoidHom) :=
  ⟨⟨AddCommGrpCat.ofHom e.symm.toAddMonoidHom,
    AddCommGrpCat.hom_ext (AddMonoidHom.ext e.symm_apply_apply),
    AddCommGrpCat.hom_ext (AddMonoidHom.ext e.apply_symm_apply)⟩⟩

variable (C : ObjectProperty (PointedGSpace.{u} G))

/-- **Stable homotopy as a homology theory**: for each pointed `G`-space `A` the functors
`Y ↦ ω_nᴳ(A; Y)` form an unstable equivariant homology theory. -/
def stableHomotopyHomology (A : PointedGSpace.{u} G) :
    UnstableHomologyTheory.{u, v, max u v} C where
  h n :=
    { obj := fun Y ↦ .of (GradedStableClasses A.smul_pt Y.obj.smul_pt n)
      map := fun f ↦ AddCommGrpCat.ofHom (gradedMapHom (.id G A.pt) (map f.hom) n)
      map_id := fun _ ↦ congrArg AddCommGrpCat.ofHom (gradedMapHom_id n)
      map_comp := fun {_ Y _} f g ↦ congrArg AddCommGrpCat.ofHom
        (gradedMapHom_comp (hx₀' := A.smul_pt) (hy₀' := Y.obj.smul_pt) (.id G A.pt) (map f.hom)
          (.id G A.pt) (map g.hom) n).symm }
  σ n Y _ := AddCommGrpCat.ofHom (gradedSuspendRightHom A.smul_pt Y.obj.smul_pt n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    gradedSuspendRight_naturality (.id G A.pt) (map f.hom) n z)
  homotopy_invariance n _ _ _ _ hfg := congrArg AddCommGrpCat.ofHom
    (gradedMapHom_congr (.refl _) hfg n)
  isIso_σ n Y _ := isIso_ofHom_addEquiv (gradedSuspendRightHom A.smul_pt Y.obj.smul_pt n)
  exact n _ _ f _ := graded_exact_right (map f.hom) n

/-- The suspension isomorphism `ω_Gⁿ(X; A) ≅ ω_Gⁿ⁺¹(S¹ ∧ X; A)`, where `ω_Gⁿ = ω_{-n}ᴳ`. -/
def cohomologySuspension {X A : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
    [TopologicalSpace A] [MulAction G A] {a₀ : A} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (n : ℤ) :
    GradedStableClasses hx₀ ha₀ (-n) ≃+ GradedStableClasses (trivialBase 1 hx₀) ha₀ (-(n + 1)) :=
  (gradedCongr (by ring)).trans (gradedSuspendLeftHom hx₀ ha₀ (-(n + 1)))

/-- **Stable homotopy as a cohomology theory**: for each pointed `G`-space `A` the functors
`X ↦ ω_Gⁿ(X; A) = ω_{-n}ᴳ(X; A)` form an unstable equivariant cohomology theory. -/
def stableHomotopyCohomology (A : PointedGSpace.{u} G) :
    UnstableCohomologyTheory.{u, v, max u v} C where
  h n :=
    { obj := fun X ↦ .of (GradedStableClasses X.unop.obj.smul_pt A.smul_pt (-n))
      map := fun f ↦ AddCommGrpCat.ofHom (gradedMapHom (map f.unop.hom) (.id G A.pt) (-n))
      map_id := fun _ ↦ congrArg AddCommGrpCat.ofHom (gradedMapHom_id (-n))
      map_comp := fun {_ Y _} f g ↦ congrArg AddCommGrpCat.ofHom
        (gradedMapHom_comp (hx₀' := Y.unop.obj.smul_pt) (hy₀' := A.smul_pt) (map f.unop.hom)
          (.id G A.pt) (map g.unop.hom) (.id G A.pt) (-n)).symm }
  σ n X _ := AddCommGrpCat.ofHom
    (cohomologySuspension X.obj.smul_pt A.smul_pt n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (congrArg (gradedSuspendLeft _ _ _)
      (gradedCongr_naturality (map f.hom) (.id G A.pt) (by ring) z)).trans
        (gradedSuspendLeft_naturality (map f.hom) (.id G A.pt) (-(n + 1)) _))
  homotopy_invariance n _ _ _ _ hfg := congrArg AddCommGrpCat.ofHom
    (gradedMapHom_congr hfg (.refl _) (-n))
  isIso_σ n X _ := isIso_ofHom_addEquiv (cohomologySuspension X.obj.smul_pt A.smul_pt n)
  exact n _ _ f _ := graded_exact_left (map f.hom) (-n)

end StableHomotopy

end TopComb

module

public import TopComb.EquivariantHomotopy.StableCohomotopy.GysinSequence
public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-!
# The localization of a stable cohomology theory in an exact triangle

Let `h` be a stable equivariant cohomology theory for a finite group `G`, let `S` be a class of
complex representations which contains `0` and is closed under direct sums and isomorphisms, and let
`V₀, V₁, …` with `V_{i+1} ≅ V_i ⊕ W_i` be a cofinal sequence in `S`.

* `StableCohomologyTheory.SphereLimit`: the direct limit of the groups `h^{a+V_i}(S(V_i)⁺ ∧ X)` over
  the Gysin homomorphisms;
* `toSphereLimit : (S⁻¹h^*(X))_a → SphereLimit`: the homomorphism given by the projections
  `S(V_i)⁺ ∧ X → X`;
* `sphereLimitBoundary : SphereLimit → h^{a+1}(X)`: the homomorphism given by the homomorphisms `δ`
  of the Gysin sequences;
* `exact_toLocalizedPiece`, `exact_toSphereLimit`, `exact_sphereLimitBoundary`: the sequence
  `h^a(X) → (S⁻¹h^*(X))_a → SphereLimit → h^{a+1}(X) → (S⁻¹h^*(X))_{a+1}` is exact.

All homomorphisms are natural in `X`. This is the exact triangle for the localization map in
cohomology of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.12), p. 195.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set unitInterval

universe u v w

namespace TopComb

open PointedGSpace SphereCofibre

variable {G : Type u} [Group G]

namespace CofinalSequence

variable {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S)

/-- The isomorphism `W_i ⊕ V_i ≅ V_{i+1}`. -/
def isoSwap (i : ℕ) : (c.W i × c.V i) ≃ₗ[ℂ] c.V (i + 1) :=
  (LinearEquiv.prodComm ℂ _ _).trans (c.iso i)

theorem isoSwap_smul (i : ℕ) (g : G) (p : c.W i × c.V i) :
    c.isoSwap i (g • p) = g • c.isoSwap i p := c.iso_smul i g (p.2, p.1)

end CofinalSequence

variable [Finite G]

namespace StableCohomologyTheory

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {S : AddSubmonoid (ComplexRepClass G)} (T : StableCohomologyTheory.{u, u, w} C A)

/-! ### The homomorphisms of the graded parts of the localization -/

section Localization

variable (hC : IsSuspensionStable C) (S) {X Y : C.FullSubcategory}

/-- The canonical map `h^a(X) → (S⁻¹h^*(X))_a`. -/
def toLocalizedPiece (X : C.FullSubcategory) (a : A) :
    (T.h a).obj (.op X) →+ T.localizedPiece hC S X a where
  toFun x := ⟨T.toLocalized hC S X a x, T.toLocalized_mem hC S X a x⟩
  map_zero' := Subtype.ext (map_zero (T.toLocalized hC S X a))
  map_add' x y := Subtype.ext (map_add (T.toLocalized hC S X a) x y)

/-- The map `(S⁻¹h^*(Y))_a → (S⁻¹h^*(X))_a` of a pointed `G`-map `X → Y`. -/
def localizedPieceMap (f : X ⟶ Y) (a : A) :
    T.localizedPiece hC S Y a →+ T.localizedPiece hC S X a :=
  (T.eulerAction hC Y).pieceMap S (T.res f) (T.res_op hC f) rfl (T.exists_res_of f) a

theorem coe_localizedPieceMap (f : X ⟶ Y) (a : A) (z : T.localizedPiece hC S Y a) :
    (T.localizedPieceMap S hC f a z : T.Localized hC S X) = T.localizedRes hC S f z := rfl

theorem toLocalizedPiece_naturality (f : X ⟶ Y) (a : A) (y : (T.h a).obj (.op Y)) :
    T.localizedPieceMap S hC f a (T.toLocalizedPiece S hC Y a y) =
      T.toLocalizedPiece S hC X a ((T.h a).map f.op y) :=
  Subtype.ext ((T.localizedRes_frac hC S f _ 0).trans
    (congrArg (fun z ↦ (T.eulerAction hC X).frac z 0) (T.res_of f a y)))

end Localization

variable [TopologicalSpace G] [DiscreteTopology G] (hC : IsFamilyStable C) (c : CofinalSequence S)
  (a : A)

/-! ### The direct limit over the Gysin homomorphisms -/

section Limit

variable (X : C.FullSubcategory)

/-- The group `h^{a+V_i}(S(V_i)⁺ ∧ X)`. -/
abbrev sphereGroup (i : ℕ) : AddCommGrpCat.{w} :=
  (T.h (a + T.ρ (c.V i).repClass)).obj (.op (sphereObj hC (c.V i) X))

omit [TopologicalSpace G] [DiscreteTopology G] [DecidableEq A] in
theorem degree_succ (i : ℕ) : a + T.ρ (c.V i).repClass + T.ρ (c.W i).repClass =
    a + T.ρ (c.V (i + 1)).repClass := by
  rw [← ComplexRep.repClass_congr (U := (c.V i).prod (c.W i)) (c.iso i) (c.iso_smul i),
    ComplexRep.repClass_prod, map_add, add_assoc]

/-- **The Gysin homomorphism `h^{a+V_i}(S(V_i)⁺ ∧ X) → h^{a+V_{i+1}}(S(V_{i+1})⁺ ∧ X)`.** -/
def gysinStep (i : ℕ) : T.sphereGroup hC c a X i ⟶ T.sphereGroup hC c a X (i + 1) :=
  AddCommGrpCat.ofHom (T.gysinMap hC (c.isoSwap i) (c.isoSwap_smul i) _ X) ≫
    (eqToHom (congrArg T.h (T.degree_succ c a i))).app _

theorem of_gysinStep (i : ℕ) (x : T.sphereGroup hC c a X i) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (i + 1)) X))) _
        (T.gysinStep hC c a X i x) =
      T.gysin hC (c.isoSwap i) (c.isoSwap_smul i) X
        (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V i) X))) _ x) :=
  (of_eqToHom_app T.h (T.degree_succ c a i) _ _ _).trans (T.gysin_of hC _ _ _ _).symm

/-- The composites `h^{a+V_i}(S(V_i)⁺ ∧ X) → h^{a+V_j}(S(V_j)⁺ ∧ X)` of the Gysin homomorphisms. -/
def gysinTransition (i j : ℕ) (h : i ≤ j) :
    T.sphereGroup hC c a X i →+ T.sphereGroup hC c a X j :=
  ((Functor.ofSequence (T.gysinStep hC c a X)).map (homOfLE h)).hom

omit [DecidableEq A] in
theorem gysinTransition_self (i : ℕ) (x : T.sphereGroup hC c a X i) :
    T.gysinTransition hC c a X i i le_rfl x = x :=
  ConcreteCategory.congr_hom ((Functor.ofSequence (T.gysinStep hC c a X)).map_id i) x

omit [DecidableEq A] in
theorem gysinTransition_succ (i j : ℕ) (h : i ≤ j) (x : T.sphereGroup hC c a X i) :
    T.gysinTransition hC c a X i (j + 1) (Nat.le_succ_of_le h) x =
      T.gysinStep hC c a X j (T.gysinTransition hC c a X i j h x) := by
  have h1 : (Functor.ofSequence (T.gysinStep hC c a X)).map (homOfLE (Nat.le_succ_of_le h)) =
      (Functor.ofSequence (T.gysinStep hC c a X)).map (homOfLE h) ≫ T.gysinStep hC c a X j := by
    rw [← Functor.ofSequence_map_homOfLE_succ (T.gysinStep hC c a X) j]
    exact (Functor.ofSequence (T.gysinStep hC c a X)).map_comp (homOfLE h) (homOfLE j.le_succ)
  exact ConcreteCategory.congr_hom h1 x

instance directedSystem_gysinTransition : DirectedSystem (fun i ↦ T.sphereGroup hC c a X i)
    fun i j h ↦ T.gysinTransition hC c a X i j h where
  map_self i x := T.gysinTransition_self hC c a X i x
  map_map _ _ _ hij hjk x := (ConcreteCategory.congr_hom
    ((Functor.ofSequence (T.gysinStep hC c a X)).map_comp (homOfLE hij) (homOfLE hjk)) x).symm

/-- **The direct limit of the groups `h^{a+V_i}(S(V_i)⁺ ∧ X)` over the Gysin homomorphisms.** -/
abbrev SphereLimit : Type _ :=
  AddCommGroup.DirectLimit (fun i ↦ T.sphereGroup hC c a X i) (T.gysinTransition hC c a X)

/-- The homomorphism `h^{a+V_i}(X) → h^{a+V_i}(S(V_i)⁺ ∧ X)` given by the projection. -/
def sphereRes (i : ℕ) :
    (T.h (a + T.ρ (c.V i).repClass)).obj (.op X) →+ T.sphereGroup hC c a X i :=
  ((T.h _).map (sphereProj hC (c.V i) X).op).hom

/-- The Gysin homomorphisms are compatible with the multiplication with Euler classes. -/
theorem gysinTransition_sphereRes (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X)) :
    T.gysinTransition hC c a X i j h (T.sphereRes hC c a X i x) =
      T.sphereRes hC c a X j (T.eulerTransition hC.suspension c X a i j h x) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [gysinTransition_self]
    refine congrArg _ (DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _ ?_)
    rw [of_eulerTransition, GradedMonoidAction.step, Finset.Ico_self, Finset.sum_empty,
      GradedMonoidAction.op_zero]
  | succ j h ih =>
    rw [T.gysinTransition_succ hC c a X i j h, ih]
    refine DirectSum.of_injective
      (β := fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (j + 1)) X))) _ ?_
    have h2 : GradedMonoidAction.step (fun i ↦ ComplexRepClass.mk (c.W i)) i (j + 1) =
        .mk (c.W j) + GradedMonoidAction.step (fun i ↦ .mk (c.W i)) i j :=
      (Finset.sum_Ico_succ_top h _).trans (add_comm _ _)
    refine (T.of_gysinStep hC c a X j _).trans ?_
    refine (congrArg _ (T.res_of (sphereProj hC (c.V j) X) _ _).symm).trans ?_
    refine (T.gysin_sphereRes hC _ _ _).trans ?_
    refine Eq.trans (congrArg _ ?_) (T.res_of (sphereProj hC (c.V (j + 1)) X) _ _)
    refine Eq.trans ?_ (T.of_eulerTransition hC.suspension c X a i (j + 1) _ x).symm
    rw [h2, GradedMonoidAction.op_add, of_eulerTransition]
    rfl

/-- The Gysin homomorphisms are compatible with the homomorphisms `δ`. -/
theorem gysinBoundary_gysinTransition (i j : ℕ) (h : i ≤ j) (x : T.sphereGroup hC c a X i) :
    T.gysinBoundary hC (c.V j) X a (T.gysinTransition hC c a X i j h x) =
      T.gysinBoundary hC (c.V i) X a x := by
  induction j, h using Nat.le_induction with
  | base => rw [gysinTransition_self]
  | succ j h ih =>
    rw [T.gysinTransition_succ hC c a X i j h, ← ih]
    exact T.gysinBoundary_gysin hC a _ _ _ _ (T.of_gysinStep hC c a X j _)

/-- The homomorphisms `h^{a+V_i}(X) → h^{a+V_i}(S(V_i)⁺ ∧ X)` in the direct limit. -/
def toSphereLimitAt (i : ℕ) :
    (T.h (a + T.ρ (c.V i).repClass)).obj (.op X) →+ T.SphereLimit hC c a X :=
  (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC c a X i)
    (T.gysinTransition hC c a X) i).comp (T.sphereRes hC c a X i)

theorem toSphereLimitAt_eulerTransition (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X)) :
    T.toSphereLimitAt hC c a X j (T.eulerTransition hC.suspension c X a i j h x) =
      T.toSphereLimitAt hC c a X i x :=
  (congrArg (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC c a X i)
    (T.gysinTransition hC c a X) j) (T.gysinTransition_sphereRes hC c a X i j h x).symm).trans
      (AddCommGroup.DirectLimit.of_f h _)

/-- **The homomorphism from the localization to the direct limit of the groups
`h^{a+V_i}(S(V_i)⁺ ∧ X)`.** The fraction `x / e(V_i)` is mapped to the class of the image of `x`
under the projection `S(V_i)⁺ ∧ X → X`; see `toSphereLimit_frac`. -/
def toSphereLimit : T.localizedPiece hC.suspension S X a →+ T.SphereLimit hC c a X :=
  (AddCommGroup.DirectLimit.lift (fun i ↦ (T.h (a + T.ρ (c.V i).repClass)).obj (.op X))
    (T.eulerTransition hC.suspension c X a) (T.SphereLimit hC c a X)
    (T.toSphereLimitAt hC c a X) (T.toSphereLimitAt_eulerTransition hC c a X)).comp
      (T.directLimitEquiv hC.suspension c X a).symm.toAddMonoidHom

theorem toSphereLimit_of (i : ℕ) (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X)) :
    T.toSphereLimit hC c a X (T.directLimitEquiv hC.suspension c X a
      (AddCommGroup.DirectLimit.of _ _ i x)) =
        AddCommGroup.DirectLimit.of _ _ i (T.sphereRes hC c a X i x) := by
  refine (congrArg (AddCommGroup.DirectLimit.lift _ _ _ _
    (T.toSphereLimitAt_eulerTransition hC c a X))
      ((T.directLimitEquiv hC.suspension c X a).symm_apply_apply _)).trans ?_
  exact AddCommGroup.DirectLimit.lift_of _ (T.toSphereLimitAt hC c a X)
    (T.toSphereLimitAt_eulerTransition hC c a X) i x

theorem toSphereLimit_frac (i : ℕ) (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X))
    (z : T.localizedPiece hC.suspension S X a) (hz : (z : T.Localized hC.suspension S X) =
      (T.eulerAction hC.suspension X).frac (.of (fun a ↦ (T.h a).obj (.op X)) _ x)
        ⟨.mk (c.V i), c.mem i⟩) :
    T.toSphereLimit hC c a X z = AddCommGroup.DirectLimit.of _ _ i (T.sphereRes hC c a X i x) := by
  rw [← toSphereLimit_of]
  exact congrArg _ (Subtype.ext (hz.trans (T.directLimitEquiv_of hC.suspension c X a i x).symm))

/-- **The homomorphism from the direct limit of the groups `h^{a+V_i}(S(V_i)⁺ ∧ X)` to
`h^{a+1}(X)`** which is given by the homomorphisms `δ` of the Gysin sequences. -/
def sphereLimitBoundary : T.SphereLimit hC c a X →+ (T.h (a + T.ι 1)).obj (.op X) :=
  AddCommGroup.DirectLimit.lift (fun i ↦ T.sphereGroup hC c a X i) (T.gysinTransition hC c a X) _
    (fun i ↦ T.gysinBoundary hC (c.V i) X a)
    fun i j h x ↦ T.gysinBoundary_gysinTransition hC c a X i j h x

theorem sphereLimitBoundary_of (i : ℕ) (x : T.sphereGroup hC c a X i) :
    T.sphereLimitBoundary hC c a X (AddCommGroup.DirectLimit.of _ _ i x) =
      T.gysinBoundary hC (c.V i) X a x :=
  AddCommGroup.DirectLimit.lift_of _ (fun i ↦ T.gysinBoundary hC (c.V i) X a)
    (T.gysinBoundary_gysinTransition hC c a X) i x

omit [DiscreteTopology G] in
/-- The image of `x` in the localization is the fraction `e(V_i) x / e(V_i)`. -/
theorem toLocalizedPiece_eq (i : ℕ) (x : (T.h a).obj (.op X)) :
    T.toLocalizedPiece S hC.suspension X a x = T.directLimitEquiv hC.suspension c X a
      (AddCommGroup.DirectLimit.of _ _ i (T.eulerMap hC.suspension (c.V i) a X x)) := by
  refine Subtype.ext (Eq.symm ((T.directLimitEquiv_of hC.suspension c X a i _).trans ?_))
  refine Eq.trans ?_ ((T.eulerAction hC.suspension X).frac_op _ 0 ⟨_, c.mem i⟩ (zero_add _).symm)
  exact congrArg (fun z ↦ (T.eulerAction hC.suspension X).frac z _)
    (T.euler_of hC.suspension (c.V i) X a x).symm

/-! ### Exactness -/

/-- **Exactness of `h^a(X) → (S⁻¹h^*(X))_a → SphereLimit`.** -/
theorem exact_toLocalizedPiece : Function.Exact (T.toLocalizedPiece S hC.suspension X a)
    (T.toSphereLimit hC c a X) := fun z ↦ by
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := (T.directLimitEquiv hC.suspension c X a).surjective z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [toSphereLimit_of] at hz
      obtain ⟨j, hij, hj⟩ := AddCommGroup.DirectLimit.of.zero_exact
        (G := fun i ↦ T.sphereGroup hC c a X i) (f := T.gysinTransition hC c a X) _ _ hz
      rw [gysinTransition_sphereRes] at hj
      obtain ⟨y, hy⟩ := (T.exact_euler_sphere hC (c.V j) X a _).1 hj
      refine ⟨y, ?_⟩
      rw [T.toLocalizedPiece_eq hC c a X j, hy]
      exact congrArg (T.directLimitEquiv hC.suspension c X a) (AddCommGroup.DirectLimit.of_f
        (f := T.eulerTransition hC.suspension c X a) hij x)
  · rintro ⟨x, rfl⟩
    rw [T.toLocalizedPiece_eq hC c a X 0, toSphereLimit_of]
    exact (congrArg _ ((T.exact_euler_sphere hC (c.V 0) X a _).2 ⟨x, rfl⟩)).trans (map_zero _)

/-- **Exactness of `(S⁻¹h^*(X))_a → SphereLimit → h^{a+1}(X)`.** -/
theorem exact_toSphereLimit : Function.Exact (T.toSphereLimit hC c a X)
    (T.sphereLimitBoundary hC c a X) := fun z ↦ by
  constructor
  · intro hz
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [sphereLimitBoundary_of] at hz
      obtain ⟨y, rfl⟩ := (T.exact_sphere_gysinBoundary hC (c.V i) X a x).1 hz
      exact ⟨_, T.toSphereLimit_of hC c a X i y⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := (T.directLimitEquiv hC.suspension c X a).surjective z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [toSphereLimit_of, sphereLimitBoundary_of]
      exact (T.exact_sphere_gysinBoundary hC (c.V i) X a _).2 ⟨x, rfl⟩

/-- **Exactness of `SphereLimit → h^{a+1}(X) → (S⁻¹h^*(X))_{a+1}`.** -/
theorem exact_sphereLimitBoundary : Function.Exact (T.sphereLimitBoundary hC c a X)
    (T.toLocalizedPiece S hC.suspension X (a + T.ι 1)) := fun y ↦ by
  constructor
  · intro hy
    obtain ⟨V, hV, hVy⟩ := (T.toLocalized_eq_zero_iff hC.suspension X _ y).1
      (congrArg Subtype.val hy)
    obtain ⟨i, R, hR⟩ := c.cofinal V hV
    have h1 : T.eulerMap hC.suspension (c.V i) (a + T.ι 1) X y = 0 := by
      refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _ ?_
      rw [← euler_of, T.euler_congr hC.suspension
        (hR.trans (ComplexRep.isIsomorphic_prod_comm V R)),
        euler_prod, map_zero]
      change T.euler hC.suspension R X (T.euler hC.suspension V X
        (.of (fun a ↦ (T.h a).obj (.op X)) _ y)) = 0
      rw [euler_of, hVy, map_zero, map_zero]
    obtain ⟨x, rfl⟩ := (T.exact_gysinBoundary_euler hC (c.V i) X a y).1 h1
    exact ⟨_, T.sphereLimitBoundary_of hC c a X i x⟩
  · rintro ⟨z, rfl⟩
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [sphereLimitBoundary_of]
      refine Subtype.ext ((T.toLocalized_eq_zero_iff hC.suspension X _ _).2 ⟨c.V i, c.mem i, ?_⟩)
      exact (T.exact_gysinBoundary_euler hC (c.V i) X a _).2 ⟨x, rfl⟩

end Limit

/-! ### Naturality -/

section Natural

variable {X Y : C.FullSubcategory} (f : X ⟶ Y)

/-- The homomorphism `h^{a+V_i}(S(V_i)⁺ ∧ Y) → h^{a+V_i}(S(V_i)⁺ ∧ X)` of a map `X → Y`. -/
def sphereGroupMap (i : ℕ) : T.sphereGroup hC c a Y i →+ T.sphereGroup hC c a X i :=
  ((T.h _).map (sphereMap hC (c.V i) f).op).hom

theorem gysinTransition_naturality (i j : ℕ) (h : i ≤ j) (y : T.sphereGroup hC c a Y i) :
    T.gysinTransition hC c a X i j h (T.sphereGroupMap hC c a f i y) =
      T.sphereGroupMap hC c a f j (T.gysinTransition hC c a Y i j h y) := by
  induction j, h using Nat.le_induction with
  | base => rw [gysinTransition_self, gysinTransition_self]
  | succ j h ih =>
    rw [T.gysinTransition_succ hC c a X i j h, T.gysinTransition_succ hC c a Y i j h, ih]
    refine DirectSum.of_injective
      (β := fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (j + 1)) X))) _ ?_
    refine (T.of_gysinStep hC c a X j _).trans ?_
    refine (congrArg _ (T.res_of (sphereMap hC (c.V j) f) _ _).symm).trans ?_
    refine (T.gysin_naturality hC _ _ f _).trans ?_
    refine Eq.trans (congrArg _ ?_) (T.res_of (sphereMap hC (c.V (j + 1)) f) _ _)
    exact (T.of_gysinStep hC c a Y j _).symm

/-- The homomorphisms `h^{a+V_i}(S(V_i)⁺ ∧ Y) → h^{a+V_i}(S(V_i)⁺ ∧ X)` in the direct limit. -/
def sphereLimitMapAt (i : ℕ) : T.sphereGroup hC c a Y i →+ T.SphereLimit hC c a X :=
  (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC c a X i)
    (T.gysinTransition hC c a X) i).comp (T.sphereGroupMap hC c a f i)

theorem sphereLimitMapAt_gysinTransition (i j : ℕ) (h : i ≤ j) (y : T.sphereGroup hC c a Y i) :
    T.sphereLimitMapAt hC c a f j (T.gysinTransition hC c a Y i j h y) =
      T.sphereLimitMapAt hC c a f i y :=
  (congrArg (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC c a X i)
    (T.gysinTransition hC c a X) j) (T.gysinTransition_naturality hC c a f i j h y).symm).trans
      (AddCommGroup.DirectLimit.of_f h _)

/-- The homomorphism of the direct limits given by a map `X → Y`. -/
def sphereLimitMap : T.SphereLimit hC c a Y →+ T.SphereLimit hC c a X :=
  AddCommGroup.DirectLimit.lift (fun i ↦ T.sphereGroup hC c a Y i) (T.gysinTransition hC c a Y) _
    (T.sphereLimitMapAt hC c a f) (T.sphereLimitMapAt_gysinTransition hC c a f)

theorem sphereLimitMap_of (i : ℕ) (y : T.sphereGroup hC c a Y i) :
    T.sphereLimitMap hC c a f (AddCommGroup.DirectLimit.of _ _ i y) =
      AddCommGroup.DirectLimit.of _ _ i (T.sphereGroupMap hC c a f i y) :=
  AddCommGroup.DirectLimit.lift_of _ (T.sphereLimitMapAt hC c a f)
    (T.sphereLimitMapAt_gysinTransition hC c a f) i y

/-- The homomorphisms from the localization to the direct limit are natural. -/
theorem toSphereLimit_naturality (z : T.localizedPiece hC.suspension S Y a) :
    T.toSphereLimit hC c a X (T.localizedPieceMap S hC.suspension f a z) =
      T.sphereLimitMap hC c a f (T.toSphereLimit hC c a Y z) := by
  obtain ⟨z, rfl⟩ := (T.directLimitEquiv hC.suspension c Y a).surjective z
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i y =>
    rw [toSphereLimit_of, sphereLimitMap_of]
    refine (T.toSphereLimit_frac hC c a X i ((T.h _).map f.op y) _ ?_).trans (congrArg _ ?_)
    · refine (congrArg (T.localizedRes hC.suspension S f)
        (T.directLimitEquiv_of hC.suspension c Y a i y)).trans ?_
      rw [localizedRes_frac, res_of]
    · refine (T.map_op_comp_apply _ (sphereProj hC (c.V i) X) f y).symm.trans
        (Eq.trans ?_ (T.map_op_comp_apply _ (sphereMap hC (c.V i) f) (sphereProj hC (c.V i) Y) y))
      exact congrArg (fun k : sphereObj hC (c.V i) X ⟶ Y ↦ (T.h _).map k.op y)
        (ObjectProperty.hom_ext _ (RelSmash.proj_naturality (c.V i).Sphere f.hom).symm)

/-- The homomorphisms from the direct limit to `h^{a+1}(X)` are natural. -/
theorem sphereLimitBoundary_naturality (z : T.SphereLimit hC c a Y) :
    T.sphereLimitBoundary hC c a X (T.sphereLimitMap hC c a f z) =
      (T.h _).map f.op (T.sphereLimitBoundary hC c a Y z) := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i y =>
    rw [sphereLimitMap_of, sphereLimitBoundary_of, sphereLimitBoundary_of]
    exact T.gysinBoundary_naturality hC a f y

end Natural

end StableCohomologyTheory

end TopComb

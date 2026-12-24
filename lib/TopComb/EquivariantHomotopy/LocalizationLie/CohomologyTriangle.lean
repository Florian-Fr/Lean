module

public import TopComb.EquivariantHomotopy.LocalizationLie.DirectLimits
public import TopComb.EquivariantHomotopy.LocalizationLie.GysinSequence
public import TopComb.EquivariantHomotopy.LocalizationLie.InfiniteRepresentation
public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomologyTriangle

/-!
# The localization of a stable cohomology theory in an exact triangle, for compact groups

Let `h` be a stable equivariant cohomology theory over a class `𝒜` of complex representations of a
compact group `G`, let `S` be a class of continuous representations which belong to `𝒜`, closed
under direct sums, and let `V₀, V₁, …` with `V_{i+1} ≅ V_i ⊕ W_i` be a cofinal sequence in `S`. For
a compact Lie group cofinal sequences exist (`TopComb.CofinalSequence.nonempty_of_isLieGroup`).

* `StableCohomologyTheoryOver.SphereLimit`: the direct limit of the groups
  `h^{a+V_i}(S(V_i)⁺ ∧ X)` over the Gysin homomorphisms;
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

open PointedGSpace OrbitSphereCofibre AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {S : AddSubmonoid (ComplexRepClass G)}

/-- The summands `W_i` of a cofinal sequence of continuous representations are continuous. -/
instance CofinalSequence.continuousSMul_W [TopologicalSpace G] (c : CofinalSequence S)
    [∀ i, ContinuousSMul G (c.V i)] (i : ℕ) : ContinuousSMul G (c.W i) :=
  c.continuousSMul_block (i + 1)

namespace StableCohomologyTheoryOver

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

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
  (T.eulerAction hC Y).pieceMap (S.within 𝒜) (T.res f) (T.res_op hC f) rfl (T.exists_res_of f) a

/-- The map of the groups of degree `a` is the restriction of the map of the localizations. -/
theorem coe_localizedPieceMap (f : X ⟶ Y) (a : A) (z : T.localizedPiece hC S Y a) :
    (T.localizedPieceMap S hC f a z : T.Localized hC S X) = T.localizedRes hC S f z := rfl

/-- The canonical maps are natural. -/
theorem toLocalizedPiece_naturality (f : X ⟶ Y) (a : A) (y : (T.h a).obj (.op Y)) :
    T.localizedPieceMap S hC f a (T.toLocalizedPiece S hC Y a y) =
      T.toLocalizedPiece S hC X a ((T.h a).map f.op y) :=
  Subtype.ext ((T.localizedRes_frac hC S f _ 0).trans
    (congrArg (fun z ↦ (T.eulerAction hC X).frac z 0) (T.res_of f a y)))

end Localization

variable [TopologicalSpace G] [CompactSpace G]

/-! ### The Gysin sequence in a given degree -/

section Degree

variable (hC : IsFamilyStable C) {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A)

/-- The multiplication with the Euler class of `V` as a homomorphism `h^a(X) → h^b(X)`, where
`b = a + V`. -/
def eulerMapAt (hC : IsSuspensionStable C) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (X : C.FullSubcategory) (a : A) {b : A} (hb : b = a + T.ρ (classOf hV)) :
    (T.h a).obj (.op X) →+ (T.h b).obj (.op X) :=
  (T.eulerMap hC hV a X ≫ (eqToHom (congrArg T.h hb.symm)).app _).hom

omit [TopologicalSpace G] [CompactSpace G] in
/-- The multiplication with the Euler class as the action of the class of `V`. -/
theorem eulerAction_op_ofAt (hC : IsSuspensionStable C) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (X : C.FullSubcategory) (a : A) {b : A} (hb : b = a + T.ρ (classOf hV))
    (x : (T.h a).obj (.op X)) :
    (T.eulerAction hC X).op (classMk hV) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op X)) b (T.eulerMapAt hC hV X a hb x) := by
  subst hb
  rw [eulerAction_op, euler_of]
  rfl

variable [ContinuousSMul G V] {b : A} (hb : b = a + T.ρ (classOf hV))

omit [DecidableEq A] in
/-- The homomorphism `δ : h^b(S(V)⁺ ∧ X) → h^{a+1}(X)` of the Gysin sequence, where `b = a + V`. -/
def gysinBoundaryAt : (T.h b).obj (.op (sphereObj hC V X)) →+ (T.h (a + T.ι 1)).obj (.op X) :=
  (T.gysinBoundary hC hV X a).comp ((eqToHom (congrArg T.h hb)).app _).hom

omit [DecidableEq A] in
/-- Exactness of `h^a(X) → h^b(X) → h^b(S(V)⁺ ∧ X)`, where `b = a + V`. -/
theorem exact_euler_sphereAt : Function.Exact (T.eulerMapAt hC.suspension hV X a hb)
    ((T.h b).map (sphereProj hC V X).op) := by
  subst hb
  exact T.exact_euler_sphere hC hV X a

omit [DecidableEq A] in
/-- Exactness of `h^b(X) → h^b(S(V)⁺ ∧ X) → h^{a+1}(X)`, where `b = a + V`. -/
theorem exact_sphere_gysinBoundaryAt : Function.Exact ((T.h b).map (sphereProj hC V X).op)
    (T.gysinBoundaryAt hC hV X a hb) := by
  subst hb
  exact T.exact_sphere_gysinBoundary hC hV X a

omit [DecidableEq A] in
/-- Exactness of `h^b(S(V)⁺ ∧ X) → h^{a+1}(X) → h^{a+1+V}(X)`, where `b = a + V`. -/
theorem exact_gysinBoundary_eulerAt : Function.Exact (T.gysinBoundaryAt hC hV X a hb)
    (T.eulerMap hC.suspension hV (a + T.ι 1) X) := by
  subst hb
  exact T.exact_gysinBoundary_euler hC hV X a

variable {X} in
/-- The homomorphism `δ` is natural in `X`. -/
theorem gysinBoundaryAt_naturality {Y : C.FullSubcategory} (f : X ⟶ Y)
    (y : (T.h b).obj (.op (sphereObj hC V Y))) :
    T.gysinBoundaryAt hC hV X a hb ((T.h _).map (sphereMap hC V f).op y) =
      (T.h _).map f.op (T.gysinBoundaryAt hC hV Y a hb y) := by
  subst hb
  exact T.gysinBoundary_naturality hC hV a f y

variable {X} in
/-- The Gysin homomorphisms are compatible with the homomorphisms `δ`. -/
theorem gysinBoundaryAt_gysin {W U : ComplexRep G} [ContinuousSMul G W] [ContinuousSMul G U]
    (hW : W ∈ 𝒜) (φ : (W × V) ≃ₗ[ℂ] U) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (hU : U ∈ 𝒜)
    {b' : A} (hb : b = a + T.ρ (classOf hV)) (hb' : b' = a + T.ρ (classOf hU))
    (x : (T.h b).obj (.op (sphereObj hC V X))) (x' : (T.h b').obj (.op (sphereObj hC U X)))
    (h : DirectSum.of (fun a ↦ (T.h a).obj (.op (sphereObj hC U X))) _ x' =
      T.gysin hC hW φ hφ X (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC V X))) _ x)) :
    T.gysinBoundaryAt hC hU X a hb' x' = T.gysinBoundaryAt hC hV X a hb x := by
  subst hb hb'
  exact T.gysinBoundary_gysin hC hV a hW φ hφ hU x x' h

end Degree

variable (hC : IsFamilyStable C) (hSA : S ≤ 𝒜.toAddSubmonoid) (c : CofinalSequence S)
  [∀ i, ContinuousSMul G (c.V i)] (a : A)

/-! ### The direct limit over the Gysin homomorphisms -/

section Limit

variable (X : C.FullSubcategory)

/-- The group `h^{a+V_i}(S(V_i)⁺ ∧ X)`. -/
abbrev sphereGroup (i : ℕ) : AddCommGrpCat.{w} :=
  (T.h (a + T.ρ (c.degree hSA i))).obj (.op (sphereObj hC (c.V i) X))

omit [TopologicalSpace G] [CompactSpace G] [DecidableEq A] [∀ i, ContinuousSMul G (c.V i)] in
/-- The degree of the group with index `i`. -/
theorem degree_eq (i : ℕ) : a + T.ρ (c.degree hSA i) = a + T.ρ (classOf (c.V_mem hSA i)) := by
  rw [CofinalSequence.degree, classHom_classMk]

omit [TopologicalSpace G] [CompactSpace G] [DecidableEq A] [∀ i, ContinuousSMul G (c.V i)] in
/-- The degrees `a + V_i + W_i` and `a + V_{i+1}` are equal. -/
theorem degree_succ (i : ℕ) : a + T.ρ (c.degree hSA i) + T.ρ (classOf (c.W_mem hSA i)) =
    a + T.ρ (c.degree hSA (i + 1)) := by
  rw [CofinalSequence.degree, CofinalSequence.degree, c.classMk_succ hSA, map_add, map_add,
    classHom_classMk (c.W_mem hSA i), add_assoc]

/-- **The Gysin homomorphism `h^{a+V_i}(S(V_i)⁺ ∧ X) → h^{a+V_{i+1}}(S(V_{i+1})⁺ ∧ X)`.** -/
def gysinStep (i : ℕ) : T.sphereGroup hC hSA c a X i ⟶ T.sphereGroup hC hSA c a X (i + 1) :=
  AddCommGrpCat.ofHom (T.gysinMap hC (c.W_mem hSA i) (c.isoSwap i) (c.isoSwap_smul i) _ X) ≫
    (eqToHom (congrArg T.h (T.degree_succ hSA c a i))).app _

/-- The Gysin homomorphism in the direct sum of the groups. -/
theorem of_gysinStep (i : ℕ) (x : T.sphereGroup hC hSA c a X i) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (i + 1)) X))) _
        (T.gysinStep hC hSA c a X i x) =
      T.gysin hC (c.W_mem hSA i) (c.isoSwap i) (c.isoSwap_smul i) X
        (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V i) X))) _ x) :=
  (of_eqToHom_app T.h (T.degree_succ hSA c a i) _ _ _).trans (T.gysin_of hC _ _ _ _ _).symm

/-- The composites `h^{a+V_i}(S(V_i)⁺ ∧ X) → h^{a+V_j}(S(V_j)⁺ ∧ X)` of the Gysin homomorphisms. -/
def gysinTransition (i j : ℕ) (h : i ≤ j) :
    T.sphereGroup hC hSA c a X i →+ T.sphereGroup hC hSA c a X j :=
  ((Functor.ofSequence (T.gysinStep hC hSA c a X)).map (homOfLE h)).hom

omit [DecidableEq A] in
/-- The composite for `i = j` is the identity. -/
theorem gysinTransition_self (i : ℕ) (x : T.sphereGroup hC hSA c a X i) :
    T.gysinTransition hC hSA c a X i i le_rfl x = x :=
  ConcreteCategory.congr_hom ((Functor.ofSequence (T.gysinStep hC hSA c a X)).map_id i) x

omit [DecidableEq A] in
/-- The composites are given by the Gysin homomorphisms. -/
theorem gysinTransition_succ (i j : ℕ) (h : i ≤ j) (x : T.sphereGroup hC hSA c a X i) :
    T.gysinTransition hC hSA c a X i (j + 1) (Nat.le_succ_of_le h) x =
      T.gysinStep hC hSA c a X j (T.gysinTransition hC hSA c a X i j h x) := by
  have h1 : (Functor.ofSequence (T.gysinStep hC hSA c a X)).map (homOfLE (Nat.le_succ_of_le h)) =
      (Functor.ofSequence (T.gysinStep hC hSA c a X)).map (homOfLE h) ≫ T.gysinStep hC hSA c a X
        j := by
    rw [← Functor.ofSequence_map_homOfLE_succ (T.gysinStep hC hSA c a X) j]
    exact (Functor.ofSequence (T.gysinStep hC hSA c a X)).map_comp (homOfLE h) (homOfLE j.le_succ)
  exact ConcreteCategory.congr_hom h1 x

instance directedSystem_gysinTransition : DirectedSystem (fun i ↦ T.sphereGroup hC hSA c a X i)
    fun i j h ↦ T.gysinTransition hC hSA c a X i j h where
  map_self i x := T.gysinTransition_self hC hSA c a X i x
  map_map _ _ _ hij hjk x := (ConcreteCategory.congr_hom
    ((Functor.ofSequence (T.gysinStep hC hSA c a X)).map_comp (homOfLE hij) (homOfLE hjk)) x).symm

/-- **The direct limit of the groups `h^{a+V_i}(S(V_i)⁺ ∧ X)` over the Gysin homomorphisms.** -/
abbrev SphereLimit : Type _ :=
  AddCommGroup.DirectLimit (fun i ↦ T.sphereGroup hC hSA c a X i) (T.gysinTransition hC hSA c a X)

/-- The homomorphism `h^{a+V_i}(X) → h^{a+V_i}(S(V_i)⁺ ∧ X)` given by the projection. -/
def sphereRes (i : ℕ) :
    (T.h (a + T.ρ (c.degree hSA i))).obj (.op X) →+ T.sphereGroup hC hSA c a X i :=
  ((T.h _).map (sphereProj hC (c.V i) X).op).hom

/-- The Gysin homomorphisms are compatible with the multiplication with Euler classes. -/
theorem gysinTransition_sphereRes (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X)) :
    T.gysinTransition hC hSA c a X i j h (T.sphereRes hC hSA c a X i x) =
      T.sphereRes hC hSA c a X j (T.eulerTransition hC.suspension hSA c X a i j h x) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [gysinTransition_self]
    refine congrArg _ (DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _ ?_)
    rw [of_eulerTransition, GradedMonoidAction.step, Finset.Ico_self, Finset.sum_empty,
      GradedMonoidAction.op_zero]
  | succ j h ih =>
    rw [T.gysinTransition_succ hC hSA c a X i j h, ih]
    refine DirectSum.of_injective
      (β := fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (j + 1)) X))) _ ?_
    have h2 : GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i (j + 1) =
        classMk (c.W_mem hSA j) + GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i j :=
      (Finset.sum_Ico_succ_top h _).trans (add_comm _ _)
    refine (T.of_gysinStep hC hSA c a X j _).trans ?_
    refine (congrArg _ (T.res_of (sphereProj hC (c.V j) X) _ _).symm).trans ?_
    refine (T.gysin_sphereRes hC _ _ _ _).trans ?_
    refine Eq.trans (congrArg _ ?_) (T.res_of (sphereProj hC (c.V (j + 1)) X) _ _)
    refine Eq.trans ?_ (T.of_eulerTransition hC.suspension hSA c X a i (j + 1) _ x).symm
    rw [h2, GradedMonoidAction.op_add, of_eulerTransition,
      eulerAction_op]

/-- The Gysin homomorphisms are compatible with the homomorphisms `δ`. -/
theorem gysinBoundary_gysinTransition (i j : ℕ) (h : i ≤ j) (x : T.sphereGroup hC hSA c a X i) :
    T.gysinBoundaryAt hC (c.V_mem hSA j) X a (T.degree_eq hSA c a j)
      (T.gysinTransition hC hSA c a X i j h x) =
      T.gysinBoundaryAt hC (c.V_mem hSA i) X a (T.degree_eq hSA c a i) x := by
  induction j, h using Nat.le_induction with
  | base => rw [gysinTransition_self]
  | succ j h ih =>
    rw [T.gysinTransition_succ hC hSA c a X i j h, ← ih]
    exact T.gysinBoundaryAt_gysin hC (c.V_mem hSA j) a (c.W_mem hSA j) (c.isoSwap j)
      (c.isoSwap_smul j) (c.V_mem hSA (j + 1)) _ _ _ _ (T.of_gysinStep hC hSA c a X j _)

/-- The homomorphisms `h^{a+V_i}(X) → h^{a+V_i}(S(V_i)⁺ ∧ X)` in the direct limit. -/
def toSphereLimitAt (i : ℕ) :
    (T.h (a + T.ρ (c.degree hSA i))).obj (.op X) →+ T.SphereLimit hC hSA c a X :=
  (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC hSA c a X i)
    (T.gysinTransition hC hSA c a X) i).comp (T.sphereRes hC hSA c a X i)

/-- The homomorphisms are compatible with the maps of the direct systems. -/
theorem toSphereLimitAt_eulerTransition (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X)) :
    T.toSphereLimitAt hC hSA c a X j (T.eulerTransition hC.suspension hSA c X a i j h x) =
      T.toSphereLimitAt hC hSA c a X i x :=
  (congrArg (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC hSA c a X i)
    (T.gysinTransition hC hSA c a X) j) (T.gysinTransition_sphereRes hC hSA c a X i j h
      x).symm).trans
      (AddCommGroup.DirectLimit.of_f h _)

/-- **The homomorphism from the localization to the direct limit of the groups
`h^{a+V_i}(S(V_i)⁺ ∧ X)`.** The fraction `x / e(V_i)` is mapped to the class of the image of `x`
under the projection `S(V_i)⁺ ∧ X → X`; see `toSphereLimit_frac`. -/
def toSphereLimit : T.localizedPiece hC.suspension S X a →+ T.SphereLimit hC hSA c a X :=
  (AddCommGroup.DirectLimit.lift (fun i ↦ (T.h (a + T.ρ (c.degree hSA i))).obj (.op X))
    (T.eulerTransition hC.suspension hSA c X a) (T.SphereLimit hC hSA c a X)
    (T.toSphereLimitAt hC hSA c a X) (T.toSphereLimitAt_eulerTransition hC hSA c a X)).comp
      (T.directLimitEquiv hC.suspension hSA c X a).symm.toAddMonoidHom

/-- The homomorphism on the class of `x` in the group with index `i`. -/
theorem toSphereLimit_of (i : ℕ) (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X)) :
    T.toSphereLimit hC hSA c a X (T.directLimitEquiv hC.suspension hSA c X a
      (AddCommGroup.DirectLimit.of _ _ i x)) =
        AddCommGroup.DirectLimit.of _ _ i (T.sphereRes hC hSA c a X i x) := by
  refine (congrArg (AddCommGroup.DirectLimit.lift _ _ _ _
    (T.toSphereLimitAt_eulerTransition hC hSA c a X))
      ((T.directLimitEquiv hC.suspension hSA c X a).symm_apply_apply _)).trans ?_
  exact AddCommGroup.DirectLimit.lift_of _ (T.toSphereLimitAt hC hSA c a X)
    (T.toSphereLimitAt_eulerTransition hC hSA c a X) i x

/-- The homomorphism maps the fraction `x / e(V_i)` to the class of the image of `x` under the
projection. -/
theorem toSphereLimit_frac (i : ℕ) (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X))
    (z : T.localizedPiece hC.suspension S X a) (hz : (z : T.Localized hC.suspension S X) =
      (T.eulerAction hC.suspension X).frac (.of (fun a ↦ (T.h a).obj (.op X)) _ x)
        ⟨classMk (c.V_mem hSA i), c.mem i⟩) :
    T.toSphereLimit hC hSA c a X z = AddCommGroup.DirectLimit.of _ _ i
      (T.sphereRes hC hSA c a X i x) := by
  rw [← toSphereLimit_of]
  exact congrArg _ (Subtype.ext (hz.trans (T.directLimitEquiv_of hC.suspension hSA c X a i x).symm))

/-- **The homomorphism from the direct limit of the groups `h^{a+V_i}(S(V_i)⁺ ∧ X)` to
`h^{a+1}(X)`** which is given by the homomorphisms `δ` of the Gysin sequences. -/
def sphereLimitBoundary : T.SphereLimit hC hSA c a X →+ (T.h (a + T.ι 1)).obj (.op X) :=
  AddCommGroup.DirectLimit.lift (fun i ↦ T.sphereGroup hC hSA c a X i)
    (T.gysinTransition hC hSA c a X) _
    (fun i ↦ T.gysinBoundaryAt hC (c.V_mem hSA i) X a (T.degree_eq hSA c a i))
    fun i j h x ↦ T.gysinBoundary_gysinTransition hC hSA c a X i j h x

/-- The homomorphism on the class of `x` in the group with index `i`. -/
theorem sphereLimitBoundary_of (i : ℕ) (x : T.sphereGroup hC hSA c a X i) :
    T.sphereLimitBoundary hC hSA c a X (AddCommGroup.DirectLimit.of _ _ i x) =
      T.gysinBoundaryAt hC (c.V_mem hSA i) X a (T.degree_eq hSA c a i) x :=
  AddCommGroup.DirectLimit.lift_of _ (fun i ↦ T.gysinBoundaryAt hC (c.V_mem hSA i) X a
    (T.degree_eq hSA c a i))
    (T.gysinBoundary_gysinTransition hC hSA c a X) i x

omit [CompactSpace G] [∀ i, ContinuousSMul G (c.V i)] in
/-- The image of `x` in the localization is the fraction `e(V_i) x / e(V_i)`. -/
theorem toLocalizedPiece_eq (i : ℕ) (x : (T.h a).obj (.op X)) :
    T.toLocalizedPiece S hC.suspension X a x = T.directLimitEquiv hC.suspension hSA c X a
      (AddCommGroup.DirectLimit.of _ _ i (T.eulerMapAt hC.suspension (c.V_mem hSA i) X a
        (T.degree_eq hSA c a i) x)) := by
  refine Subtype.ext (Eq.symm ((T.directLimitEquiv_of hC.suspension hSA c X a i _).trans ?_))
  refine Eq.trans ?_ ((T.eulerAction hC.suspension X).frac_op _ 0
    ⟨classMk (c.V_mem hSA i), c.mem i⟩ (zero_add _).symm)
  exact congrArg (fun z ↦ (T.eulerAction hC.suspension X).frac z _)
    (T.eulerAction_op_ofAt hC.suspension (c.V_mem hSA i) X a (T.degree_eq hSA c a i) x).symm

/-! ### Exactness -/

/-- **Exactness of `h^a(X) → (S⁻¹h^*(X))_a → SphereLimit`.** -/
theorem exact_toLocalizedPiece : Function.Exact (T.toLocalizedPiece S hC.suspension X a)
    (T.toSphereLimit hC hSA c a X) := fun z ↦ by
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := (T.directLimitEquiv hC.suspension hSA c X a).surjective z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [toSphereLimit_of] at hz
      obtain ⟨j, hij, hj⟩ := AddCommGroup.DirectLimit.of.zero_exact
        (G := fun i ↦ T.sphereGroup hC hSA c a X i) (f := T.gysinTransition hC hSA c a X) _ _ hz
      rw [gysinTransition_sphereRes] at hj
      obtain ⟨y, hy⟩ := (T.exact_euler_sphereAt hC (c.V_mem hSA j) X a (T.degree_eq hSA c a j) _).1
        hj
      refine ⟨y, ?_⟩
      rw [T.toLocalizedPiece_eq hC hSA c a X j, hy]
      exact congrArg (T.directLimitEquiv hC.suspension hSA c X a) (AddCommGroup.DirectLimit.of_f
        (f := T.eulerTransition hC.suspension hSA c X a) hij x)
  · rintro ⟨x, rfl⟩
    rw [T.toLocalizedPiece_eq hC hSA c a X 0, toSphereLimit_of]
    exact (congrArg _ ((T.exact_euler_sphereAt hC (c.V_mem hSA 0) X a (T.degree_eq hSA c a 0) _).2
      ⟨x, rfl⟩)).trans (map_zero _)

/-- **Exactness of `(S⁻¹h^*(X))_a → SphereLimit → h^{a+1}(X)`.** -/
theorem exact_toSphereLimit : Function.Exact (T.toSphereLimit hC hSA c a X)
    (T.sphereLimitBoundary hC hSA c a X) := fun z ↦ by
  constructor
  · intro hz
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [sphereLimitBoundary_of] at hz
      obtain ⟨y, rfl⟩ := (T.exact_sphere_gysinBoundaryAt hC (c.V_mem hSA i) X a
        (T.degree_eq hSA c a i) x).1 hz
      exact ⟨_, T.toSphereLimit_of hC hSA c a X i y⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := (T.directLimitEquiv hC.suspension hSA c X a).surjective z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [toSphereLimit_of, sphereLimitBoundary_of]
      exact (T.exact_sphere_gysinBoundaryAt hC (c.V_mem hSA i) X a (T.degree_eq hSA c a i) _).2
        ⟨x, rfl⟩

/-- **Exactness of `SphereLimit → h^{a+1}(X) → (S⁻¹h^*(X))_{a+1}`.** -/
theorem exact_sphereLimitBoundary : Function.Exact (T.sphereLimitBoundary hC hSA c a X)
    (T.toLocalizedPiece S hC.suspension X (a + T.ι 1)) := fun y ↦ by
  constructor
  · intro hy
    obtain ⟨V, hV, hVS, hVy⟩ := (T.toLocalized_eq_zero_iff hC.suspension X _ y).1
      (congrArg Subtype.val hy)
    obtain ⟨i, R, hR⟩ := c.cofinal V hVS
    obtain ⟨e, he⟩ := hR.symm
    have hRA : R ∈ 𝒜 := right_mem ⟨e, he⟩ (c.V_mem hSA i)
    have h1 : T.eulerMap hC.suspension (c.V_mem hSA i) (a + T.ι 1) X y = 0 := by
      refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _ ?_
      rw [← euler_of, T.euler_congr hC.suspension (c.V_mem hSA i) (prod_mem hRA hV)
        (hR.trans (ComplexRep.isIsomorphic_prod_comm V R)),
        euler_prod, map_zero]
      change T.euler hC.suspension hRA X (T.euler hC.suspension hV X
        (.of (fun a ↦ (T.h a).obj (.op X)) _ y)) = 0
      rw [euler_of, hVy, map_zero, map_zero]
    obtain ⟨x, rfl⟩ := (T.exact_gysinBoundary_eulerAt hC (c.V_mem hSA i) X a (T.degree_eq hSA c a i)
      y).1 h1
    exact ⟨_, T.sphereLimitBoundary_of hC hSA c a X i x⟩
  · rintro ⟨z, rfl⟩
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [sphereLimitBoundary_of]
      refine Subtype.ext ((T.toLocalized_eq_zero_iff hC.suspension X _ _).2 ⟨c.V i, c.V_mem hSA i,
        c.mem i, ?_⟩)
      exact (T.exact_gysinBoundary_eulerAt hC (c.V_mem hSA i) X a (T.degree_eq hSA c a i) _).2
        ⟨x, rfl⟩

end Limit

/-! ### Naturality -/

section Natural

variable {X Y : C.FullSubcategory} (f : X ⟶ Y)

/-- The homomorphism `h^{a+V_i}(S(V_i)⁺ ∧ Y) → h^{a+V_i}(S(V_i)⁺ ∧ X)` of a map `X → Y`. -/
def sphereGroupMap (i : ℕ) : T.sphereGroup hC hSA c a Y i →+ T.sphereGroup hC hSA c a X i :=
  ((T.h _).map (sphereMap hC (c.V i) f).op).hom

/-- The Gysin homomorphisms are natural in `X`. -/
theorem gysinTransition_naturality (i j : ℕ) (h : i ≤ j) (y : T.sphereGroup hC hSA c a Y i) :
    T.gysinTransition hC hSA c a X i j h (T.sphereGroupMap hC hSA c a f i y) =
      T.sphereGroupMap hC hSA c a f j (T.gysinTransition hC hSA c a Y i j h y) := by
  induction j, h using Nat.le_induction with
  | base => rw [gysinTransition_self, gysinTransition_self]
  | succ j h ih =>
    rw [T.gysinTransition_succ hC hSA c a X i j h, T.gysinTransition_succ hC hSA c a Y i j h, ih]
    refine DirectSum.of_injective
      (β := fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (j + 1)) X))) _ ?_
    refine (T.of_gysinStep hC hSA c a X j _).trans ?_
    refine (congrArg _ (T.res_of (sphereMap hC (c.V j) f) _ _).symm).trans ?_
    refine (T.gysin_naturality hC _ _ _ f _).trans ?_
    refine Eq.trans (congrArg _ ?_) (T.res_of (sphereMap hC (c.V (j + 1)) f) _ _)
    exact (T.of_gysinStep hC hSA c a Y j _).symm

/-- The homomorphisms `h^{a+V_i}(S(V_i)⁺ ∧ Y) → h^{a+V_i}(S(V_i)⁺ ∧ X)` in the direct limit. -/
def sphereLimitMapAt (i : ℕ) : T.sphereGroup hC hSA c a Y i →+ T.SphereLimit hC hSA c a X :=
  (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC hSA c a X i)
    (T.gysinTransition hC hSA c a X) i).comp (T.sphereGroupMap hC hSA c a f i)

/-- The homomorphisms are compatible with the maps of the direct systems. -/
theorem sphereLimitMapAt_gysinTransition (i j : ℕ) (h : i ≤ j) (y : T.sphereGroup hC hSA c a Y i) :
    T.sphereLimitMapAt hC hSA c a f j (T.gysinTransition hC hSA c a Y i j h y) =
      T.sphereLimitMapAt hC hSA c a f i y :=
  (congrArg (AddCommGroup.DirectLimit.of (fun i ↦ T.sphereGroup hC hSA c a X i)
    (T.gysinTransition hC hSA c a X) j) (T.gysinTransition_naturality hC hSA c a f i j h
      y).symm).trans
      (AddCommGroup.DirectLimit.of_f h _)

/-- The homomorphism of the direct limits given by a map `X → Y`. -/
def sphereLimitMap : T.SphereLimit hC hSA c a Y →+ T.SphereLimit hC hSA c a X :=
  AddCommGroup.DirectLimit.lift (fun i ↦ T.sphereGroup hC hSA c a Y i)
    (T.gysinTransition hC hSA c a Y) _
    (T.sphereLimitMapAt hC hSA c a f) (T.sphereLimitMapAt_gysinTransition hC hSA c a f)

/-- The homomorphism on the class of `y` in the group with index `i`. -/
theorem sphereLimitMap_of (i : ℕ) (y : T.sphereGroup hC hSA c a Y i) :
    T.sphereLimitMap hC hSA c a f (AddCommGroup.DirectLimit.of _ _ i y) =
      AddCommGroup.DirectLimit.of _ _ i (T.sphereGroupMap hC hSA c a f i y) :=
  AddCommGroup.DirectLimit.lift_of _ (T.sphereLimitMapAt hC hSA c a f)
    (T.sphereLimitMapAt_gysinTransition hC hSA c a f) i y

/-- The homomorphisms from the localization to the direct limit are natural. -/
theorem toSphereLimit_naturality (z : T.localizedPiece hC.suspension S Y a) :
    T.toSphereLimit hC hSA c a X (T.localizedPieceMap S hC.suspension f a z) =
      T.sphereLimitMap hC hSA c a f (T.toSphereLimit hC hSA c a Y z) := by
  obtain ⟨z, rfl⟩ := (T.directLimitEquiv hC.suspension hSA c Y a).surjective z
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i y =>
    rw [toSphereLimit_of, sphereLimitMap_of]
    refine (T.toSphereLimit_frac hC hSA c a X i ((T.h _).map f.op y) _ ?_).trans (congrArg _ ?_)
    · refine (congrArg (T.localizedRes hC.suspension S f)
        (T.directLimitEquiv_of hC.suspension hSA c Y a i y)).trans ?_
      rw [localizedRes_frac, res_of]
    · refine (T.map_op_comp_apply _ (sphereProj hC (c.V i) X) f y).symm.trans
        (Eq.trans ?_ (T.map_op_comp_apply _ (sphereMap hC (c.V i) f) (sphereProj hC (c.V i) Y) y))
      exact congrArg (fun k : sphereObj hC (c.V i) X ⟶ Y ↦ (T.h _).map k.op y)
        (ObjectProperty.hom_ext _ (RelSmash.proj_naturality (c.V i).OrbitSphere f.hom).symm)

/-- The homomorphisms from the direct limit to `h^{a+1}(X)` are natural. -/
theorem sphereLimitBoundary_naturality (z : T.SphereLimit hC hSA c a Y) :
    T.sphereLimitBoundary hC hSA c a X (T.sphereLimitMap hC hSA c a f z) =
      (T.h _).map f.op (T.sphereLimitBoundary hC hSA c a Y z) := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i y =>
    rw [sphereLimitMap_of, sphereLimitBoundary_of, sphereLimitBoundary_of]
    exact T.gysinBoundaryAt_naturality hC (c.V_mem hSA i) a (T.degree_eq hSA c a i) f y

end Natural

end StableCohomologyTheoryOver

end TopComb

module

public import TopComb.EquivariantHomotopy.CohomotopyModules.IdentityElement

/-!
# The graded ring of the stable homotopy groups of spheres

For a finite group `G` the sum of the groups `ω_a`, `a = U - V ∈ R(G) × ℤ`, of the stable maps
`S^U → S^V` is a ring under composition. This ring acts on each functor with suspension isomorphisms
which is half exact, in particular on each equivariant homology and cohomology theory
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194). In the grading by
`V - U` this is the ring of the stable cohomotopy of a point.

* `CohomotopyRing`: the ring; `CohomotopyRing.ofPair`: the elements of the stable maps `S^U → S^V`.
* `CohomotopyRing.ofPair_mul`: the product of composable stable maps is the composite.
* `CohomotopyRing.ofDegree_mul`: the degrees add under multiplication.
* `SuspensionFunctor.action`: the action on a functor; `SuspensionFunctor.action_mul`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable (G : Type u) [Group G] [Finite G]

/-- **The sum** `⨁ ω_a`, `a ∈ R(G) × ℤ`, of the groups of the stable maps `S^U → S^V` with
`a = U - V`. -/
def CohomotopyRing : Type u := ClassSum (pointedZeroSphere G) (pointedZeroSphere G)

namespace CohomotopyRing

instance : AddCommGroup (CohomotopyRing G) :=
  inferInstanceAs (AddCommGroup (ClassSum (pointedZeroSphere G) (pointedZeroSphere G)))

variable {G}

/-- The stable maps `S^U → S^V`. -/
abbrev Maps (P : DegreePair G) : Type u := P.Classes (pointedZeroSphere G) (pointedZeroSphere G)

/-- The inclusion of the group `ω_a`. -/
def ofDegree (a : repRing ℂ G × ℤ) : Maps (pairOf a) →+ CohomotopyRing G := TopComb.ofDegree _ _ a

/-- **The element of the ring of a stable map** `S^U → S^V`. -/
def ofPair (P : DegreePair G) : Maps P →+ CohomotopyRing G := degreeClass P

theorem ofPair_pairOf (a : repRing ℂ G × ℤ) (z : Maps (pairOf a)) :
    ofPair (pairOf a) z = ofDegree a z := degreeClass_pairOf a z

theorem ofPair_eq (P : DegreePair G) (z : Maps P) :
    ofPair P z = ofDegree P.degree (transition _ _ (degree_pairOf P.degree).symm z) := rfl

theorem ofPair_transition {P Q : DegreePair G} (h : P.degree = Q.degree) (z : Maps P) :
    ofPair Q (transition _ _ h z) = ofPair P z := degreeClass_transition h z

@[elab_as_elim]
theorem induction_on {p : CohomotopyRing G → Prop} (x : CohomotopyRing G)
    (of : ∀ (P : DegreePair G) (z : Maps P), p (ofPair P z)) (add : ∀ x y, p x → p y → p (x + y)) :
    p x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero (ofPair (.zero G, .zero G))) ▸ of _ 0
  | of a z => exact (ofPair_pairOf a z) ▸ of _ z
  | add x y hx hy => exact add x y hx hy

/-- Homomorphisms on the ring are determined by the values on the elements of stable maps. -/
theorem addHom_ext {B : Type*} [AddCommGroup B] {f g : CohomotopyRing G →+ B}
    (h : ∀ (P : DegreePair G) (z : Maps P), f (ofPair P z) = g (ofPair P z)) : f = g :=
  AddMonoidHom.ext fun x ↦ induction_on x h fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

open scoped Classical in
/-- A family of homomorphisms on the groups `ω_a` as a homomorphism on the sum. -/
def lift {B : Type*} [AddCommGroup B] (f : ∀ a, Maps (G := G) (pairOf a) →+ B) :
    CohomotopyRing G →+ B := DirectSum.toAddMonoid f

theorem lift_ofDegree {B : Type*} [AddCommGroup B] (f : ∀ a, Maps (G := G) (pairOf a) →+ B) (a z) :
    lift f (ofDegree a z) = f a z := by
  classical
  exact DirectSum.toAddMonoid_of f a z

/-! ### The product -/

/-- **The product of two stable maps** `x : S^U → S^V` and `y : S^{U'} → S^{V'}`: the composite
`S^{U ⊕ U'} → S^{U ⊕ V'} ≅ S^{V' ⊕ U} → S^{V' ⊕ V}`. -/
def mapsMul (P Q : DegreePair G) :
    Maps P →+ Maps Q →+ Maps (SumIso.sum P.1 Q.1, SumIso.sum Q.2 P.2) :=
  let ψ : SumIso Q.2 P.1 (SumIso.sum P.1 Q.2) := (SumIso.nonempty_of_degree (by
    rw [← (SumIso.toSum P.1 Q.2).degree_add, add_comm])).some
  let D : DegreeHom Q (SumIso.sum P.1 Q.1, SumIso.sum P.1 Q.2) :=
    ⟨P.1, SumIso.toSum _ _, SumIso.toSum _ _⟩
  let E : DegreeHom P (SumIso.sum P.1 Q.2, SumIso.sum Q.2 P.2) := ⟨Q.2, ψ, SumIso.toSum _ _⟩
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
    (fun y ↦ StableClasses.compose (E.shift _ _ x) (D.shift _ _ y)) fun y y' ↦ by
      rw [map_add]; exact StableClasses.compose_add _ _ _) fun x x' ↦
    AddMonoidHom.ext fun y ↦ by
      refine (congrArg (StableClasses.compose · _) (map_add (E.shift _ _) x x')).trans ?_
      exact StableClasses.add_compose _ _ _

theorem degree_mul (P Q : DegreePair G) :
    DegreePair.degree (SumIso.sum P.1 Q.1, SumIso.sum Q.2 P.2) = P.degree + Q.degree := by
  change (SumIso.sum P.1 Q.1).degree - (SumIso.sum Q.2 P.2).degree = _
  rw [← (SumIso.toSum _ _).degree_add, ← (SumIso.toSum _ _).degree_add]
  change _ = P.1.degree - P.2.degree + (Q.1.degree - Q.2.degree)
  abel

/-- The product as a biadditive map. -/
def mulHom : CohomotopyRing G →+ CohomotopyRing G →+ CohomotopyRing G :=
  lift fun a ↦ AddMonoidHom.flip (lift fun b ↦ AddMonoidHom.flip
    ((AddMonoidHom.compHom (ofPair _)).comp (mapsMul (pairOf a) (pairOf b))))

instance : Mul (CohomotopyRing G) := ⟨fun x y ↦ mulHom x y⟩

instance : One (CohomotopyRing G) :=
  ⟨ofPair (.zero G, .zero G) (idClass (pointedZeroSphere G) (.zero G))⟩

theorem one_eq (A : GradedRep G) :
    (1 : CohomotopyRing G) = ofPair (A, A) (idClass (pointedZeroSphere G) A) :=
  (degreeClass_idClass A).symm

theorem ofDegree_mul_ofDegree (a b : repRing ℂ G × ℤ) (x : Maps (pairOf a)) (y : Maps (pairOf b)) :
    ofDegree a x * ofDegree b y = ofPair _ (mapsMul (pairOf a) (pairOf b) x y) := by
  change mulHom _ _ = _
  rw [mulHom, lift_ofDegree, AddMonoidHom.flip_apply, lift_ofDegree]
  rfl

end CohomotopyRing

/-- The smash product of the class of the identity of `S^A` with `X`. -/
theorem StableClasses.smashSpace_classOfMap_id {G : Type u} [Group G] {A X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
    [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) :
    smashSpace hx₀ (classOfMap (suspBase A (ZeroSphere.fix.{u} G))
      (suspBase A (ZeroSphere.fix.{u} G)) (.id G _)) =
        classOfMap (suspBase A hx₀) (suspBase A hx₀) (.id G _) := by
  rw [classOfMap, classOfMap, repSmashMap_id, repSmashMap_id]
  exact (smashSpace_stableClass hx₀ _).trans
    (congrArg (fun k ↦ stableClass (.mk k)) (TopComb.smashSpace_id hx₀))

namespace SuspensionFunctor

open CohomotopyRing

variable {G} [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (S : SuspensionFunctor hC F) (hF : IsHalfExact F)

/-- **The action of the ring of the stable maps of spheres** on the values of a half exact functor
with suspension isomorphisms. -/
def action (X : C.FullSubcategory) : CohomotopyRing G →+ (F.obj X ⟶ F.obj X) :=
  lift fun _ ↦ AddMonoidHom.mk' (fun z ↦ S.op z X) fun z w ↦ S.op_add hF z w X

/-- The action of the element of a stable map `S^U → S^V` is its operator. -/
theorem action_ofPair (X : C.FullSubcategory) (P : DegreePair G) (z : Maps P) :
    S.action hF X (ofPair P z) = S.op z X := by
  rw [ofPair_eq, action, lift_ofDegree]
  exact S.op_transition _ z X

omit [Finite G] [Preadditive 𝒟] in
theorem op_idClass (A : GradedRep G) (X : C.FullSubcategory) :
    S.op (P := (A, A)) (idClass (pointedZeroSphere G) A) X = 𝟙 _ := by
  refine Eq.trans (congrArg (S.stableMap (P := (A, A))) ?_) (S.stableMap_id A)
  exact StableClasses.smashSpace_classOfMap_id X.obj.smul_pt

theorem action_one (X : C.FullSubcategory) : S.action hF X 1 = 𝟙 _ :=
  (S.action_ofPair hF X _ _).trans (S.op_idClass _ X)

omit [Preadditive 𝒟] in
theorem op_mapsMul (X : C.FullSubcategory) {P Q : DegreePair G} (x : Maps P)
    (y : Maps Q) : S.op (mapsMul P Q x y) X = S.op y X ≫ S.op x X := by
  refine (S.op_compose (A := SumIso.sum P.1 Q.1) (B := SumIso.sum P.1 Q.2)
    (D := SumIso.sum Q.2 P.2) _ _ X).trans ?_
  exact congrArg₂ (· ≫ ·) (S.op_shift _ _ X) (S.op_shift _ _ X)

/-- **The action is multiplicative.** -/
theorem action_mul (X : C.FullSubcategory) (x y : CohomotopyRing G) :
    S.action hF X (x * y) = S.action hF X y ≫ S.action hF X x := by
  induction x using CohomotopyRing.induction_on with
  | of P x =>
    induction y using CohomotopyRing.induction_on with
    | of Q y =>
      rw [ofPair_eq P, ofPair_eq Q, ofDegree_mul_ofDegree, action_ofPair, op_mapsMul,
        ← ofPair_pairOf, ← ofPair_pairOf, action_ofPair, action_ofPair]
    | add y y' hy hy' =>
      rw [map_add, Preadditive.add_comp, ← hy, ← hy', ← map_add]
      exact congrArg _ (map_add (mulHom (ofPair P x)) y y')
  | add x x' hx hx' =>
    rw [map_add, Preadditive.comp_add, ← hx, ← hx', ← map_add]
    exact congrArg _ (DFunLike.congr_fun (map_add mulHom x x') y)

theorem action_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : CohomotopyRing G) :
    S.action hF X x ≫ F.map f = F.map f ≫ S.action hF Y x := by
  induction x using CohomotopyRing.induction_on with
  | of P z => rw [action_ofPair, action_ofPair, S.op_naturality]
  | add x y hx hy => rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy]

/-- The action commutes with the suspension isomorphisms of the complex representations. -/
theorem action_rep (W : ComplexRep G) (X : C.FullSubcategory) (x : CohomotopyRing G) :
    S.rep W X ≫ S.action hF (hC.suspension.obj W X) x = S.action hF X x ≫ S.rep W X := by
  induction x using CohomotopyRing.induction_on with
  | of P z => rw [action_ofPair, action_ofPair, S.op_rep]
  | add x y hx hy => rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy]

end SuspensionFunctor

namespace CohomotopyRing

variable {G}

section Faithful

variable [TopologicalSpace G] [DiscreteTopology G]

open scoped Classical in
variable (G) in
/-- The action of the ring on the stable homotopy of `S⁰`. -/
def selfAction : CohomotopyRing G →+
    AddMonoid.End (ClassSum (pointedZeroSphere G) (pointedZeroSphere G)) :=
  let T := stableHomotopyTheory (⊤ : ObjectProperty (PointedGSpace.{u} G)) (pointedZeroSphere G)
  let S := T.totalSuspension isTransferStable_top
  AddMonoidHom.mk' (fun x ↦ (S.action (T.totalFunctor_isHalfExact isTransferStable_top.point)
    ⟨pointedZeroSphere G, trivial⟩ x).hom) fun x y ↦ by rw [map_add]; rfl

theorem selfAction_mul (x y : CohomotopyRing G) :
    selfAction G (x * y) = selfAction G x * selfAction G y := by
  classical
  let T := stableHomotopyTheory (⊤ : ObjectProperty (PointedGSpace.{u} G)) (pointedZeroSphere G)
  let S := T.totalSuspension isTransferStable_top
  exact congrArg AddCommGrpCat.Hom.hom (S.action_mul
    (T.totalFunctor_isHalfExact isTransferStable_top.point) ⟨pointedZeroSphere G, trivial⟩ x y)

theorem selfAction_one : selfAction G 1 = 1 := by
  classical
  let T := stableHomotopyTheory (⊤ : ObjectProperty (PointedGSpace.{u} G)) (pointedZeroSphere G)
  let S := T.totalSuspension isTransferStable_top
  exact congrArg AddCommGrpCat.Hom.hom (S.action_one
    (T.totalFunctor_isHalfExact isTransferStable_top.point) ⟨pointedZeroSphere G, trivial⟩)

/-- **The action on the element `1`** of the stable homotopy of `S⁰` gives back the element of the
ring. -/
theorem selfAction_apply_one (x : CohomotopyRing G) :
    selfAction G x (1 : CohomotopyRing G) = x := by
  classical
  let T := stableHomotopyTheory (⊤ : ObjectProperty (PointedGSpace.{u} G)) (pointedZeroSphere G)
  let S := T.totalSuspension isTransferStable_top
  induction x using CohomotopyRing.induction_on with
  | of P x =>
    exact (congrArg (fun k ↦ k.hom (1 : CohomotopyRing G)) (S.action_ofPair
      (T.totalFunctor_isHalfExact isTransferStable_top.point) ⟨pointedZeroSphere G, trivial⟩ P
        x)).trans
        (op_degreeClass_id isTransferStable_top trivial x)
  | add x y hx hy => rw [map_add]; exact congrArg₂ (· + ·) hx hy

theorem selfAction_injective : Function.Injective (selfAction G) := fun x y h ↦ by
  rw [← selfAction_apply_one x, h, selfAction_apply_one]

end Faithful

/-- **The graded ring of the stable maps of spheres.** -/
instance : Ring (CohomotopyRing G) :=
  { (inferInstance : AddCommGroup (CohomotopyRing G)), (inferInstance : Mul (CohomotopyRing G)),
    (inferInstance : One (CohomotopyRing G)) with
    left_distrib := fun x y z ↦ map_add (mulHom x) y z
    right_distrib := fun x y z ↦ DFunLike.congr_fun (map_add mulHom x y) z
    zero_mul := fun x ↦ DFunLike.congr_fun (map_zero mulHom) x
    mul_zero := fun x ↦ map_zero (mulHom x)
    mul_assoc := fun x y z ↦ by
      let _ : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      refine selfAction_injective ?_
      rw [selfAction_mul, selfAction_mul, selfAction_mul, selfAction_mul, mul_assoc]
    one_mul := fun x ↦ by
      let _ : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      refine selfAction_injective ?_
      rw [selfAction_mul, selfAction_one, one_mul]
    mul_one := fun x ↦ by
      let _ : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      refine selfAction_injective ?_
      rw [selfAction_mul, selfAction_one, mul_one] }

/-- **The product of composable stable maps** is the composite. -/
theorem ofPair_mul {A B D : GradedRep G} (x : Maps (B, D)) (y : Maps (A, B)) :
    ofPair (B, D) x * ofPair (A, B) y = ofPair (A, D) (StableClasses.compose x y) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let T := stableHomotopyTheory (⊤ : ObjectProperty (PointedGSpace.{u} G)) (pointedZeroSphere G)
  let S := T.totalSuspension isTransferStable_top
  have hF := T.totalFunctor_isHalfExact isTransferStable_top.point
  let X : (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory :=
    ⟨pointedZeroSphere G, trivial⟩
  refine selfAction_injective (congrArg AddCommGrpCat.Hom.hom ?_ :
    (S.action hF X _).hom = (S.action hF X _).hom)
  rw [S.action_mul, S.action_ofPair, S.action_ofPair, S.action_ofPair, S.op_compose]

/-- **The product of two stable maps** of pairs `(U, V)` and `(U', V')`. -/
theorem ofPair_mul_ofPair (P Q : DegreePair G) (x : Maps P) (y : Maps Q) :
    ofPair P x * ofPair Q y = ofPair _ (mapsMul P Q x y) := by
  refine Eq.trans ?_ (ofPair_mul (A := SumIso.sum P.1 Q.1) (B := SumIso.sum P.1 Q.2)
    (D := SumIso.sum Q.2 P.2) _ _)
  exact congrArg₂ (· * ·) (degreeClass_shift _ x).symm (degreeClass_shift _ y).symm

/-- **The degrees add under multiplication.** -/
theorem ofDegree_mul (a b : repRing ℂ G × ℤ) (x : Maps (pairOf a)) (y : Maps (pairOf b)) :
    ∃ z : Maps (pairOf (a + b)), ofDegree a x * ofDegree b y = ofDegree (a + b) z := by
  have h : DegreePair.degree (SumIso.sum (pairOf a).1 (pairOf b).1,
      SumIso.sum (pairOf b).2 (pairOf a).2) = (pairOf (a + b)).degree := by
    rw [degree_mul, degree_pairOf, degree_pairOf, degree_pairOf]
  refine ⟨transition _ _ h (mapsMul _ _ x y), ?_⟩
  rw [ofDegree_mul_ofDegree, ← ofPair_pairOf, ofPair_transition]

/-- The element `1` has the degree `0`. -/
theorem one_eq_ofDegree : ∃ z : Maps (pairOf (0 : repRing ℂ G × ℤ)), 1 = ofDegree 0 z := by
  have h : DegreePair.degree (GradedRep.zero G, GradedRep.zero G) =
      (pairOf (0 : repRing ℂ G × ℤ)).degree := by
    rw [degree_pairOf]; exact sub_self _
  exact ⟨transition _ _ h (idClass _ _), by rw [← ofPair_pairOf, ofPair_transition]; rfl⟩

end CohomotopyRing

end TopComb

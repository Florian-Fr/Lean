module

public import TopComb.EquivariantHomotopy.CohomotopyModules.CohomotopyRing

/-!
# The composition of stable maps of arbitrary degrees

For pointed `G`-spaces `X` and `Y` the group `⨁ ω_aᴳ(X; Y)`, `a ∈ R(G) × ℤ`, consists of the stable
maps `S^U ∧ X → S^V ∧ Y` with `a = U - V`. Stable maps `S^B ∧ Y → S^D ∧ Z` and `S^A ∧ X → S^B ∧ Y`
have a composite `S^A ∧ X → S^D ∧ Z`, and this defines a biadditive composition of the groups
`⨁ ω_aᴳ`. The degrees add under composition. A half exact functor with suspension isomorphisms is a
functor on this category (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144 and
III §3, p. 193–194).

* `ClassSum.comp`, `ClassSum.comp_degreeClass`: the composition.
* `ClassSum.comp_assoc`, `ClassSum.id_comp`, `ClassSum.comp_id`: the axioms of a category.
* `ClassSum.push`, `ClassSum.pull`: induced maps.
* `SuspensionFunctor.total`, `SuspensionFunctor.total_comp`: the values of a functor on stable maps
  of arbitrary degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

/-- **The shift maps are compatible with composition.** -/
theorem DegreePair.shift_compose {X Y Z : PointedGSpace.{u} G} {A B D A' B' D' E : GradedRep G}
    (φ : SumIso E A A') (χ : SumIso E B B') (ψ : SumIso E D D')
    (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)) :
    (⟨E, φ, ψ⟩ : DegreeHom (A, D) (A', D')).shift X Z (StableClasses.compose w z) =
      StableClasses.compose ((⟨E, χ, ψ⟩ : DegreeHom (B, D) (B', D')).shift Y Z w)
        ((⟨E, φ, χ⟩ : DegreeHom (A, B) (A', B')).shift X Y z) := by
  obtain ⟨M, d, c, rfl, rfl⟩ := StableClasses.exists_common_pair w z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', rfl⟩ := Quotient.exists_rep d
  refine (congrArg _ (StableClasses.compose_stableClass _ _)).trans
    ((StableClasses.shift_stableClass _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ StableClasses.compose (StableClasses.shift_stableClass f')
    (StableClasses.shift_stableClass f)).symm
  refine Eq.trans ?_ (StableClasses.compose_stableClass _ _).symm
  refine congrArg (fun k ↦ stableClass (.mk k)) (eq_repShiftMap _ fun a w ↦ ?_).symm
  exact (congrArg _ (repShiftMap_insShift f a w)).trans (repShiftMap_insShift f' a _)

variable [Finite G]

/-- The degree of a sum of representations. -/
theorem SumIso.degree_sum (A B : GradedRep G) :
    (SumIso.sum A B).degree = A.degree + B.degree := (SumIso.toSum A B).degree_add.symm

namespace DegreePair

omit [Finite G] in
theorem degree_mk (A B : GradedRep G) : degree (A, B) = A.degree - B.degree := rfl

/-- Three pairs can be replaced by composable pairs of the same degrees. -/
theorem exists_composable₃ (P Q R : DegreePair G) : ∃ A B D E : GradedRep G,
    P.degree = degree (D, E) ∧ Q.degree = degree (B, D) ∧ R.degree = degree (A, B) := by
  obtain ⟨P₁, P₂⟩ := P
  obtain ⟨Q₁, Q₂⟩ := Q
  obtain ⟨R₁, R₂⟩ := R
  let s := SumIso.sum (G := G)
  refine ⟨s (s P₁ Q₁) R₁, s (s P₁ Q₁) R₂, s (s P₁ Q₂) R₂, s (s P₂ Q₂) R₂, ?_, ?_, ?_⟩ <;>
  · simp only [degree_mk, s, SumIso.degree_sum]
    abel

/-- Two pairs can be replaced by composable pairs of the same degrees. -/
theorem exists_composable (P Q : DegreePair G) : ∃ A B D : GradedRep G,
    P.degree = degree (B, D) ∧ Q.degree = degree (A, B) := by
  obtain ⟨A, B, D, -, -, h, h'⟩ := exists_composable₃ P P Q
  exact ⟨A, B, D, h, h'⟩

variable {X Y Z : PointedGSpace.{u} G}

/-- **The element of a composite** depends only on the elements of the two stable maps. -/
theorem degreeClass_compose_transition {A B D A' B' D' : GradedRep G}
    (h : degree (B, D) = degree (B', D')) (h' : degree (A, B) = degree (A', B'))
    (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)) :
    degreeClass (A', D') (StableClasses.compose (transition Y Z h w) (transition X Y h' z)) =
      degreeClass (A, D) (StableClasses.compose w z) := by
  -- Suspend the first pair with `B'` and the second one with `B`.
  have hB : B.degree + B'.degree = (SumIso.sum B' B).degree := by
    rw [SumIso.degree_sum, add_comm]
  have hA : B.degree + A'.degree = (SumIso.sum B' A).degree := by
    rw [SumIso.degree_sum]
    rw [degree_mk, degree_mk, sub_eq_sub_iff_add_eq_add] at h'
    rw [add_comm, ← h', add_comm]
  have hD : B.degree + D'.degree = (SumIso.sum B' D).degree := by
    rw [SumIso.degree_sum]
    rw [degree_mk, degree_mk, sub_eq_sub_iff_add_eq_add] at h
    exact h
  obtain ⟨φ⟩ := SumIso.nonempty_of_degree hA
  obtain ⟨χ⟩ := SumIso.nonempty_of_degree hB
  obtain ⟨ψ⟩ := SumIso.nonempty_of_degree hD
  let φ₀ := SumIso.toSum B' A
  let χ₀ := SumIso.toSum B' B
  let ψ₀ := SumIso.toSum B' D
  rw [← degreeClass_shift (⟨B, φ, ψ⟩ : DegreeHom (A', D') (SumIso.sum B' A, SumIso.sum B' D)),
    ← degreeClass_shift (⟨B', φ₀, ψ₀⟩ : DegreeHom (A, D) (SumIso.sum B' A, SumIso.sum B' D)),
    shift_compose φ χ ψ, shift_compose φ₀ χ₀ ψ₀]
  have h1 := transition_spec (K := Y) (X := Z) h
    (⟨B', χ₀, ψ₀⟩ : DegreeHom (B, D) (SumIso.sum B' B, SumIso.sum B' D))
    (⟨B, χ, ψ⟩ : DegreeHom (B', D') (SumIso.sum B' B, SumIso.sum B' D)) w
  have h2 := transition_spec (K := X) (X := Y) h'
    (⟨B', φ₀, χ₀⟩ : DegreeHom (A, B) (SumIso.sum B' A, SumIso.sum B' B))
    (⟨B, φ, χ⟩ : DegreeHom (A', B') (SumIso.sum B' A, SumIso.sum B' B)) z
  rw [h1, h2]

end DegreePair

namespace ClassSum

variable {X Y Z T : PointedGSpace.{u} G}

@[elab_as_elim]
theorem induction_on {p : ClassSum X Y → Prop} (x : ClassSum X Y)
    (of : ∀ (P : DegreePair G) (z : P.Classes X Y), p (degreeClass P z))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero (degreeClass (K := X) (X := Y)
    (GradedRep.zero G, GradedRep.zero G))) ▸ of _ 0
  | of a z => exact (degreeClass_pairOf a z) ▸ of _ z
  | add x y hx hy => exact add x y hx hy

open scoped Classical in
/-- A family of homomorphisms on the groups `ω_aᴳ(X; Y)` as a homomorphism on the sum. -/
def lift {B : Type*} [AddCommGroup B] (f : ∀ a, Classes X Y (pairOf (G := G) a) →+ B) :
    ClassSum X Y →+ B := DirectSum.toAddMonoid f

theorem lift_ofDegree {B : Type*} [AddCommGroup B]
    (f : ∀ a, Classes X Y (pairOf (G := G) a) →+ B) (a z) : lift f (ofDegree X Y a z) = f a z := by
  classical
  exact DirectSum.toAddMonoid_of f a z

/-- If a family of homomorphisms on the groups of all pairs is compatible with the canonical
isomorphisms, then the homomorphism on the sum has the given values on all pairs. -/
theorem lift_degreeClass {B : Type*} [AddCommGroup B] (f : ∀ P : DegreePair G, P.Classes X Y →+ B)
    (hf : ∀ {P Q : DegreePair G} (h : P.degree = Q.degree) z, f Q (transition X Y h z) = f P z)
    (P : DegreePair G) (z : P.Classes X Y) :
    lift (fun a ↦ f (pairOf a)) (degreeClass P z) = f P z := by
  rw [degreeClass_apply, lift_ofDegree]
  exact hf _ z

/-! ### Composition -/

/-- The first representation of the chosen composable pairs of the degrees `a` and `b`. -/
def compSource (P Q : DegreePair G) : GradedRep G := (exists_composable P Q).choose

/-- The second representation of the chosen composable pairs. -/
def compMiddle (P Q : DegreePair G) : GradedRep G := (exists_composable P Q).choose_spec.choose

/-- The third representation of the chosen composable pairs. -/
def compTarget (P Q : DegreePair G) : GradedRep G :=
  (exists_composable P Q).choose_spec.choose_spec.choose

theorem compSpec (P Q : DegreePair G) :
    P.degree = degree (compMiddle P Q, compTarget P Q) ∧
      Q.degree = degree (compSource P Q, compMiddle P Q) :=
  (exists_composable P Q).choose_spec.choose_spec.choose_spec

/-- The composition of the stable maps of two pairs, with values in the sum of the groups. -/
def pairComp (P Q : DegreePair G) : P.Classes Y Z →+ Q.Classes X Y →+ ClassSum X Z :=
  ((AddMonoidHom.compHom (degreeClass (compSource P Q, compTarget P Q))).comp
    ((StableClasses.composeHom.comp
      (transition Y Z (Q := (compMiddle P Q, compTarget P Q)) (compSpec P Q).1).toAddMonoidHom)
        )).compl₂ (transition X Y (Q := (compSource P Q, compMiddle P Q))
          (compSpec P Q).2).toAddMonoidHom

theorem pairComp_eq {A B D : GradedRep G} {P Q : DegreePair G} (h : P.degree = degree (B, D))
    (h' : Q.degree = degree (A, B)) (w : P.Classes Y Z) (z : Q.Classes X Y) :
    pairComp P Q w z = degreeClass (A, D)
      (StableClasses.compose (transition Y Z h w) (transition X Y h' z)) := by
  have h1 := degreeClass_compose_transition (h.symm.trans (compSpec P Q).1)
    (h'.symm.trans (compSpec P Q).2) (transition Y Z h w) (transition X Y h' z)
  rw [transition_trans, transition_trans] at h1
  exact h1

/-- **The composition** `⨁ ω_aᴳ(Y; Z) × ⨁ ω_bᴳ(X; Y) → ⨁ ω_cᴳ(X; Z)`. -/
def comp : ClassSum Y Z →+ ClassSum X Y →+ ClassSum X Z :=
  lift fun a ↦ AddMonoidHom.flip (lift fun b ↦ AddMonoidHom.flip (pairComp (pairOf a) (pairOf b)))

theorem comp_degreeClass_eq (P Q : DegreePair G) (w : P.Classes Y Z) (z : Q.Classes X Y) :
    comp (degreeClass P w) (degreeClass Q z) = pairComp P Q w z := by
  obtain ⟨A, B, D, h, h'⟩ := exists_composable P Q
  rw [degreeClass_apply, degreeClass_apply, comp, lift_ofDegree, AddMonoidHom.flip_apply,
    lift_ofDegree, AddMonoidHom.flip_apply, pairComp_eq h h',
    pairComp_eq ((degree_pairOf _).trans h) ((degree_pairOf _).trans h'), transition_trans,
    transition_trans]

/-- **The composite of composable stable maps** `z : S^A ∧ X → S^B ∧ Y` and
`w : S^B ∧ Y → S^D ∧ Z`. -/
theorem comp_degreeClass {A B D : GradedRep G} (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)) :
    comp (degreeClass (B, D) w) (degreeClass (A, B) z) =
      degreeClass (A, D) (StableClasses.compose w z) := by
  rw [comp_degreeClass_eq, pairComp_eq rfl rfl, transition_refl, transition_refl]

/-- Statements about two composable elements can be checked on composable stable maps. -/
theorem induction₂ {p : ClassSum Y Z → ClassSum X Y → Prop} (x : ClassSum Y Z) (y : ClassSum X Y)
    (of : ∀ (A B D : GradedRep G) (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)),
      p (degreeClass (B, D) w) (degreeClass (A, B) z))
    (add_left : ∀ x x' y, p x y → p x' y → p (x + x') y)
    (add_right : ∀ x y y', p x y → p x y' → p x (y + y')) : p x y := by
  induction x using induction_on with
  | of P w =>
    induction y using induction_on with
    | of Q z =>
      obtain ⟨A, B, D, h, h'⟩ := exists_composable P Q
      rw [← degreeClass_transition h, ← degreeClass_transition h']
      exact of _ _ _ _ _
    | add y y' h h' => exact add_right _ _ _ h h'
  | add x x' h h' => exact add_left _ _ _ h h'

/-- **The composition is associative.** -/
theorem comp_assoc (x : ClassSum Z T) (y : ClassSum Y Z) (z : ClassSum X Y) :
    comp (comp x y) z = comp x (comp y z) := by
  induction x using induction_on with
  | of P x =>
    induction y using induction_on with
    | of Q y =>
      induction z using induction_on with
      | of R z =>
        obtain ⟨A, B, D, E, h, h', h''⟩ := exists_composable₃ P Q R
        rw [← degreeClass_transition h, ← degreeClass_transition h', ← degreeClass_transition h'',
          comp_degreeClass, comp_degreeClass, comp_degreeClass, comp_degreeClass,
          StableClasses.compose_assoc]
      | add z z' h h' => rw [map_add, map_add, map_add, h, h']
    | add y y' h h' =>
      simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add x x' h h' =>
    simp only [map_add, AddMonoidHom.add_apply, h, h']

variable (X) in
/-- The class of the identity. -/
def id : ClassSum X X := degreeClass (.zero G, .zero G) (idClass X (.zero G))

theorem id_eq (A : GradedRep G) : id X = degreeClass (A, A) (idClass X A) :=
  (degreeClass_idClass A).symm

theorem id_comp (x : ClassSum X Y) : comp (id Y) x = x := by
  induction x using induction_on with
  | of P x =>
    obtain ⟨A, B⟩ := P
    rw [id_eq B, comp_degreeClass]
    exact congrArg _ (StableClasses.id_compose x)
  | add x y h h' => rw [map_add, h, h']

theorem comp_id (x : ClassSum X Y) : comp x (id X) = x := by
  induction x using induction_on with
  | of P x =>
    obtain ⟨A, B⟩ := P
    rw [id_eq A, comp_degreeClass]
    exact congrArg _ (StableClasses.compose_id x)
  | add x y h h' => rw [map_add, AddMonoidHom.add_apply, h, h']

/-- For the sphere `S⁰` the composition is the product of the ring of stable cohomotopy. -/
theorem comp_eq_mul (x y : CohomotopyRing G) :
    comp (X := pointedZeroSphere G) (Y := pointedZeroSphere G) (Z := pointedZeroSphere G) x y =
      x * y := by
  induction x, y using induction₂ (X := pointedZeroSphere G) (Y := pointedZeroSphere G)
    (Z := pointedZeroSphere G) with
  | of A B D w z => rw [comp_degreeClass]; exact (CohomotopyRing.ofPair_mul w z).symm
  | add_left x x' y h h' =>
    exact (DFunLike.congr_fun (map_add comp x x') y).trans
      ((congrArg₂ (· + ·) h h').trans (add_mul (R := CohomotopyRing G) x x' y).symm)
  | add_right x y y' h h' =>
    exact (map_add (comp x) y y').trans
      ((congrArg₂ (· + ·) h h').trans (mul_add (R := CohomotopyRing G) x y y').symm)

/-! ### Induced maps -/

section Maps

variable {X' Y' Z' : PointedGSpace.{u} G}

/-- The map of the classes of one pair which is induced by `f : X' → X`. -/
def pairPull (f : X' ⟶ X) (P : DegreePair G) : P.Classes X Y →+ P.Classes X' Y :=
  StableClasses.mapHom (repSmashMap X'.smul_pt X.smul_pt P.1.Space (map f)) (.id G Smash.base)

omit [Finite G] in
theorem repSmashMap_id_hom (X : PointedGSpace.{u} G) (W : GradedRep G) :
    repSmashMap X.smul_pt X.smul_pt W.Space (map (𝟙 X)) = .id G Smash.base := repSmashMap_id

/-- **The map** `⨁ ω_aᴳ(X; Y) → ⨁ ω_aᴳ(X; Y')` of a pointed `G`-map `g : Y → Y'`. -/
def push (g : Y ⟶ Y') : ClassSum X Y →+ ClassSum X Y' :=
  lift fun a ↦ (degreeClass (pairOf a)).comp (classesMap (pairOf a) g)

/-- **The map** `⨁ ω_aᴳ(X; Y) → ⨁ ω_aᴳ(X'; Y)` of a pointed `G`-map `f : X' → X`. -/
def pull (f : X' ⟶ X) : ClassSum X Y →+ ClassSum X' Y :=
  lift fun a ↦ (degreeClass (pairOf a)).comp (pairPull f (pairOf a))

theorem push_degreeClass (g : Y ⟶ Y') (P : DegreePair G) (z : P.Classes X Y) :
    push g (degreeClass P z) = degreeClass P (classesMap P g z) :=
  lift_degreeClass (fun P ↦ (degreeClass P).comp (classesMap P g)) (fun {P Q} h z ↦ by
    have h1 := transition_map h (𝟙 X) g z
    rw [repSmashMap_id_hom, repSmashMap_id_hom] at h1
    exact (congrArg (degreeClass Q) h1.symm).trans (degreeClass_transition h _)) P z

theorem pull_degreeClass (f : X' ⟶ X) (P : DegreePair G) (z : P.Classes X Y) :
    pull f (degreeClass P z) = degreeClass P (pairPull f P z) :=
  lift_degreeClass (fun P ↦ (degreeClass P).comp (pairPull f P)) (fun {P Q} h z ↦ by
    have h1 := transition_map h f (𝟙 Y) z
    rw [repSmashMap_id_hom, repSmashMap_id_hom] at h1
    exact (congrArg (degreeClass Q) h1.symm).trans (degreeClass_transition h _)) P z

/-- Two homomorphisms agree if they agree on the elements of stable maps. -/
theorem addHom_ext {B : Type*} [AddCommGroup B] {f g : ClassSum X Y →+ B}
    (h : ∀ (P : DegreePair G) (z : P.Classes X Y), f (degreeClass P z) = g (degreeClass P z)) :
    f = g :=
  AddMonoidHom.ext fun x ↦ induction_on x h fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

theorem push_comp (g : Z ⟶ Z') (x : ClassSum Y Z) (y : ClassSum X Y) :
    push g (comp x y) = comp (push g x) y := by
  induction x, y using induction₂ with
  | of A B D w z =>
    rw [comp_degreeClass, push_degreeClass, push_degreeClass, comp_degreeClass]
    refine congrArg _ ((StableClasses.map_compose _ _ _ _).trans ?_)
    exact congrArg (StableClasses.compose _) (StableClasses.map_id z)
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem pull_comp (f : X' ⟶ X) (x : ClassSum Y Z) (y : ClassSum X Y) :
    pull f (comp x y) = comp x (pull f y) := by
  induction x, y using induction₂ with
  | of A B D w z =>
    rw [comp_degreeClass, pull_degreeClass, pull_degreeClass, comp_degreeClass]
    refine congrArg _ ((StableClasses.map_compose _ _ _ _).trans ?_)
    exact congrArg (StableClasses.compose · _) (StableClasses.map_id w)
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem comp_push (f : Y ⟶ Y') (x : ClassSum Y' Z) (y : ClassSum X Y) :
    comp x (push f y) = comp (pull f x) y := by
  induction x using induction_on with
  | of P w =>
    induction y using induction_on with
    | of Q z =>
      obtain ⟨A, B, D, h, h'⟩ := exists_composable P Q
      rw [← degreeClass_transition h, ← degreeClass_transition h', push_degreeClass,
        pull_degreeClass, comp_degreeClass, comp_degreeClass]
      exact congrArg _ (StableClasses.compose_map _ _ _)
    | add y y' h h' => simp only [map_add, h, h']
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']

theorem pull_pull {X'' : PointedGSpace.{u} G} (f : X' ⟶ X) (f' : X'' ⟶ X') (x : ClassSum X Y) :
    pull f' (pull f x) = pull (f' ≫ f) x := by
  induction x using induction_on with
  | of P z =>
    rw [pull_degreeClass, pull_degreeClass, pull_degreeClass]
    refine congrArg _ ((StableClasses.map_map _ _ _ _ _).trans ?_)
    exact congrArg (fun k ↦ StableClasses.map k _ z) (Smash.map_ext fun _ _ ↦ rfl)
  | add x y h h' => simp only [map_add, h, h']

theorem pull_id (x : ClassSum X Y) : pull (𝟙 X) x = x := by
  induction x using induction_on with
  | of P z =>
    rw [pull_degreeClass]
    refine congrArg _ (Eq.trans ?_ (StableClasses.map_id z))
    exact congrArg (fun k ↦ StableClasses.map k _ z) (repSmashMap_id_hom X P.1)
  | add x y h h' => simp only [map_add, h, h']

theorem push_pull (f : X' ⟶ X) (g : Y ⟶ Y') (x : ClassSum X Y) :
    push g (pull f x) = pull f (push g x) := by
  induction x using induction_on with
  | of P z =>
    rw [push_degreeClass, pull_degreeClass, pull_degreeClass, push_degreeClass]
    refine congrArg _ ((StableClasses.map_map _ _ _ _ _).trans ?_)
    exact (StableClasses.map_map (.id G Smash.base) (repSmashMap _ Y'.smul_pt P.2.Space (map g))
      (repSmashMap X'.smul_pt _ P.1.Space (map f)) (.id G Smash.base) z).symm
  | add x y h h' => simp only [map_add, h, h']

end Maps

end ClassSum

/-! ### The values of a functor on stable maps of arbitrary degrees -/

namespace SuspensionFunctor

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (S : SuspensionFunctor hC F) (hF : IsHalfExact F) {X Y Z : C.FullSubcategory}

/-- **The value of `F` on the sum of the groups of stable maps**: the homomorphism
`⨁ ω_aᴳ(X; Y) → Hom(F(X), F(Y))`. -/
def total : ClassSum X.obj Y.obj →+ (F.obj X ⟶ F.obj Y) :=
  ClassSum.lift fun _ ↦ AddMonoidHom.mk' S.stableMap (S.stableMap_add hF)

theorem total_degreeClass (P : DegreePair G) (z : P.Classes X.obj Y.obj) :
    S.total hF (degreeClass P z) = S.stableMap z :=
  ClassSum.lift_degreeClass (fun P ↦ AddMonoidHom.mk' (S.stableMap (P := P) (X := X) (Y := Y))
    (S.stableMap_add hF)) (fun h z ↦ S.stableMap_transition h z) P z

/-- **The values on composites.** -/
theorem total_comp (x : ClassSum Y.obj Z.obj) (y : ClassSum X.obj Y.obj) :
    S.total hF (ClassSum.comp x y) = S.total hF y ≫ S.total hF x := by
  induction x, y using ClassSum.induction₂ with
  | of A B D w z =>
    rw [ClassSum.comp_degreeClass, total_degreeClass, total_degreeClass, total_degreeClass]
    exact S.stableMap_compose w z
  | add_left x x' y h h' =>
    simp only [map_add, AddMonoidHom.add_apply, h, h', Preadditive.comp_add]
  | add_right x y y' h h' => simp only [map_add, h, h', Preadditive.add_comp]

theorem total_id : S.total hF (ClassSum.id X.obj) = 𝟙 (F.obj X) :=
  (S.total_degreeClass hF _ _).trans (S.stableMap_id _)

theorem total_push (g : Y ⟶ Z) (x : ClassSum X.obj Y.obj) :
    S.total hF (ClassSum.push g.hom x) = S.total hF x ≫ F.map g := by
  induction x using ClassSum.induction_on with
  | of P z =>
    rw [ClassSum.push_degreeClass, total_degreeClass, total_degreeClass]
    have h1 := S.stableMap_map (𝟙 X) g z
    rw [F.map_id, Category.id_comp] at h1
    refine Eq.trans (congrArg S.stableMap ?_) h1
    exact (congrArg (fun k ↦ StableClasses.map k _ z)
      (ClassSum.repSmashMap_id_hom X.obj P.1)).symm
  | add x y h h' => simp only [map_add, h, h', Preadditive.add_comp]

theorem total_pull (f : Z ⟶ X) (x : ClassSum X.obj Y.obj) :
    S.total hF (ClassSum.pull f.hom x) = F.map f ≫ S.total hF x := by
  induction x using ClassSum.induction_on with
  | of P z =>
    rw [ClassSum.pull_degreeClass, total_degreeClass, total_degreeClass]
    have h1 := S.stableMap_map f (𝟙 Y) z
    rw [F.map_id, Category.comp_id] at h1
    refine Eq.trans (congrArg S.stableMap ?_) h1
    exact (congrArg (fun k ↦ StableClasses.map _ k z)
      (ClassSum.repSmashMap_id_hom Y.obj P.2)).symm
  | add x y h h' => simp only [map_add, h, h', Preadditive.comp_add]

end SuspensionFunctor

end TopComb

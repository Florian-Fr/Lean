module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.CapMaps
public import TopComb.EquivariantHomotopy.CohomotopyProducts.GradedComposition
public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients

/-!
# The graded ring of the stable cohomotopy of a `G`-space

Let `G` be a finite group and `X` a `G`-space. The sum of the groups of the stable maps
`S^U ∧ X⁺ → S^V` over the degrees `U - V ∈ R(G) × ℤ` is a graded ring. The product of
`x : S^B ∧ X⁺ → S^D` and `y : S^A ∧ X⁺ → S^B` is the composite of
`S^A ∧ X⁺ → S^A ∧ X⁺ ∧ X⁺ → S^B ∧ X⁺`, given by the diagonal of `X` and `y`, with `x`. This is the
stable cohomotopy ring of `X`; for a point it is the ring `CohomotopyRing G`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `SmashMap K Y Y'`: the pointed `G`-maps `Y → K ∧ Y'`.
* `ClassSum.capSum`: the homomorphism `⨁ ω_a(K; S⁰) → ⨁ ω_a(Y; Y')` of a map `Y → K ∧ Y'`.
* `ClassSum.capSum_comp`, `ClassSum.pull_capSum`: composites and naturality.
* `DiagonalMap K Y`: the maps `Y → K ∧ Y` of the form `y ↦ k(y) ∧ y`.
* `SpaceCohomotopy X`: the ring; `SpaceCohomotopy.ofPair_mul`: the product of stable maps.
* `SpaceCohomotopy.restrict`: the ring homomorphism of a `G`-map; `SpaceCohomotopy.ofPoint`: the
  ring homomorphism from the ring of a point.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

/-- The pointed `G`-maps `Y → K ∧ Y'`. -/
abbrev SmashMap (K Y Y' : PointedGSpace.{u} G) : Type u :=
  PointedEquivariantMap G Y (Smash K.smul_pt Y'.smul_pt) Y.pt Smash.base

/-- **The class of `S^A ∧ Y → S^A ∧ K ∧ Y' → S^B ∧ Y'`** for a map `Y → K ∧ Y'` and a stable map
`S^A ∧ K → S^B`, for the pair `P = (A, B)`. -/
def DegreePair.cap {K Y Y' : PointedGSpace.{u} G} (θ : SmashMap K Y Y') (P : DegreePair G) :
    P.Classes K (pointedZeroSphere G) →+ P.Classes Y Y' :=
  StableClasses.cap Y.smul_pt θ

section Finite

variable [Finite G]

namespace ClassSum

variable {K K₁ K₂ Y Y' Y₁ Y₁' : PointedGSpace.{u} G}

theorem cap_transition (θ : SmashMap K Y Y') {P Q : DegreePair G} (h : P.degree = Q.degree)
    (z : P.Classes K (pointedZeroSphere G)) :
    Q.cap θ (transition K (pointedZeroSphere G) h z) = transition Y Y' h (P.cap θ z) := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  refine eq_transition h D D' ?_
  have h1 := StableClasses.cap_shift Y.smul_pt θ D'.φ.lin D'.φ.lin_smul D'.ψ.lin D'.ψ.lin_smul
    (transition K (pointedZeroSphere G) h z)
  have h2 := StableClasses.cap_shift Y.smul_pt θ D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul z
  have h3 := transition_spec (K := K) (X := pointedZeroSphere G) h D D' z
  exact h1.symm.trans ((congrArg (N.cap θ) h3).trans h2)

/-- **The homomorphism** `⨁ ω_a(K; S⁰) → ⨁ ω_a(Y; Y')` of a pointed `G`-map `θ : Y → K ∧ Y'`. -/
def capSum (θ : SmashMap K Y Y') : ClassSum K (pointedZeroSphere G) →+ ClassSum Y Y' :=
  lift fun a ↦ (degreeClass (pairOf a)).comp ((pairOf a).cap θ)

theorem capSum_degreeClass (θ : SmashMap K Y Y') (P : DegreePair G)
    (z : P.Classes K (pointedZeroSphere G)) :
    capSum θ (degreeClass P z) = degreeClass P (P.cap θ z) :=
  lift_degreeClass (fun P ↦ (degreeClass P).comp (P.cap θ)) (fun {_ Q} h z ↦
    (congrArg (degreeClass Q) (cap_transition θ h z)).trans (degreeClass_transition h _)) P z

/-- **The rule for composites**: if `(δ ∧ 1) ∘ θ = (1 ∧ θ₂) ∘ θ₁` on points, then
`θ(x ∘ δ(y)) = θ₂(x) ∘ θ₁(y)`. -/
theorem capSum_comp {θ : SmashMap K Y Y'} {δ : SmashMap K₁ K K₂} {θ₁ : SmashMap K₁ Y Y₁}
    {θ₂ : SmashMap K₂ Y₁ Y'}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSum K₂ (pointedZeroSphere G)) (y : ClassSum K₁ (pointedZeroSphere G)) :
    capSum θ (comp x (capSum δ y)) = comp (capSum θ₂ x) (capSum θ₁ y) := by
  induction x using induction_on with
  | of P x =>
    induction y using induction_on with
    | of Q y =>
      obtain ⟨A, B, D, h₁, h₂⟩ := exists_composable P Q
      rw [← degreeClass_transition h₁, ← degreeClass_transition h₂, capSum_degreeClass,
        capSum_degreeClass, capSum_degreeClass, comp_degreeClass, comp_degreeClass,
        capSum_degreeClass]
      exact congrArg _ (StableClasses.cap_compose
        (hy₀ := Y.smul_pt) (hk₀ := K.smul_pt) (hy₁ := Y₁.smul_pt) h _ _)
    | add y y' h h' => simp only [map_add, h, h']
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']

/-- **Naturality**: if `θ₁ ∘ β = (α ∧ β') ∘ θ` on points, then `θ₁(z) ∘ β = β' ∘ θ(z ∘ α)`. -/
theorem pull_capSum {θ : SmashMap K Y Y'} {θ₁ : SmashMap K₁ Y₁ Y₁'} {α : K ⟶ K₁} {β : Y ⟶ Y₁}
    {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β).1 y) = Smash.mk ((map α).1 k) ((map β').1 y'))
    (x : ClassSum K₁ (pointedZeroSphere G)) :
    pull β (capSum θ₁ x) = push β' (capSum θ (pull α x)) := by
  induction x using induction_on with
  | of P x =>
    rw [capSum_degreeClass, pull_degreeClass, pull_degreeClass, capSum_degreeClass,
      push_degreeClass]
    exact congrArg _ (StableClasses.map_cap h x)
  | add x x' h h' => simp only [map_add, h, h']

end ClassSum

end Finite

/-! ### Diagonal maps -/

/-- The map `Y → S⁰ ∧ Y`, `y ↦ 1 ∧ y`. -/
def pointMap (Y : PointedGSpace.{u} G) : SmashMap (pointedZeroSphere G) Y Y :=
  ⟨⟨⟨fun y ↦ Smash.mk (Sum.inl PUnit.unit) y,
    Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id)⟩, fun _ _ ↦ rfl⟩,
      Smash.mk_right _⟩

/-- **A diagonal map**: a pointed `G`-map `Y → K ∧ Y` which sends each point `y` different from the
base point to `k ∧ y` for a point `k` of `K` different from the base point. The main examples are
the diagonal `X⁺ → X⁺ ∧ X⁺` of a `G`-space `X`, and the maps `C → X⁺ ∧ C` for the mapping cone `C`
or the quotient `C = X/A` of a pair `(X, A)`. -/
structure DiagonalMap (K Y : PointedGSpace.{u} G) where
  /-- The pointed `G`-map `Y → K ∧ Y`. -/
  toMap : SmashMap K Y Y
  exists_eq : ∀ y, y = Y.pt ∨ ∃ k, k ≠ K.pt ∧ toMap.1 y = Smash.mk k y

namespace DiagonalMap

variable {K Y : PointedGSpace.{u} G}

theorem exists_mk (Δ : DiagonalMap K Y) (y : Y) : ∃ k, Δ.toMap.1 y = Smash.mk k y := by
  rcases Δ.exists_eq y with rfl | ⟨k, -, h⟩
  · exact ⟨K.pt, Δ.toMap.2.trans (Smash.mk_right _).symm⟩
  · exact ⟨k, h⟩

/-- **The map `y ↦ f(y) ∧ y`** of a pointed `G`-map `f : Y → K` such that only the base point is
mapped to the base point. -/
def ofHom (f : Y ⟶ K) (hf : ∀ y, (map f).1 y = K.pt → y = Y.pt) : DiagonalMap K Y where
  toMap := ⟨⟨⟨fun y ↦ Smash.mk ((map f).1 y) y,
    Collapse.continuous_mk.comp ((map f).1.continuous.prodMk continuous_id)⟩, fun g y ↦
      congrArg (Smash.mk · (g • y)) ((map f).1.map_smul g y)⟩, Smash.mk_right _⟩
  exists_eq y := or_iff_not_imp_left.2 fun hy ↦ ⟨_, fun h ↦ hy (hf y h), rfl⟩

variable (K) in
/-- **The diagonal** `K → K ∧ K`, `k ↦ k ∧ k`. -/
def self : DiagonalMap K K := ofHom (𝟙 K) fun _ h ↦ h

theorem self_apply (k : K) : (self K).toMap.1 k = Smash.mk k k := rfl

/-- The composites `Y → K ∧ Y → (K ∧ K) ∧ Y` and `Y → K ∧ Y → K ∧ (K ∧ Y)` of the diagonal maps
agree. -/
theorem assoc (Δ : DiagonalMap K Y) (y : Y) : ∃ k l l' z y', Δ.toMap.1 y = Smash.mk k y' ∧
    (self K).toMap.1 k = Smash.mk l l' ∧ Δ.toMap.1 y = Smash.mk l z ∧
      Δ.toMap.1 z = Smash.mk l' y' :=
  let ⟨k, hk⟩ := Δ.exists_mk y
  ⟨k, k, k, y, y, hk, rfl, hk, hk⟩

end DiagonalMap

section Spaces

variable (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- **The map `X⁺ → S⁰`** of the projection of a `G`-space `X` to a point. -/
def counit : (addBasepoint X : PointedGSpace.{u} G) ⟶ pointedZeroSphere G :=
  plusHom ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, fun _ _ ↦ rfl⟩

variable {X}

theorem counit_eq (k : (addBasepoint X : PointedGSpace.{u} G))
    (hk : k ≠ (addBasepoint X : PointedGSpace.{u} G).pt) :
    (map (counit X)).1 k = Sum.inl PUnit.unit := by
  rcases k with x | x
  exacts [rfl, (hk rfl).elim]

theorem plusHom_counit {X' : Type u} [TopologicalSpace X'] [MulAction G X']
    (f : EquivariantMap G X' X) : plusHom f ≫ counit X = counit X' :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

end Spaces

section Finite

variable [Finite G]

namespace ClassSum

omit [Finite G] in
/-- The class along the map `y ↦ 1 ∧ y` is the smash product with `Y`. -/
theorem cap_pointMap (Y : PointedGSpace.{u} G) (P : DegreePair G)
    (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G)) :
    P.cap (pointMap Y) z = P.smashWith Y z := by
  have h := StableClasses.cap_counit (hy₀ := Y.smul_pt) (θ := pointMap Y)
    (ε := map (𝟙 (pointedZeroSphere G))) (fun y ↦ .inr ⟨_, rfl, rfl⟩) z
  refine Eq.trans (congrArg _ ?_) h
  refine (StableClasses.map_id z).symm.trans ?_
  exact congrArg (fun k ↦ StableClasses.map k _ z) (repSmashMap_id_hom _ P.1).symm

theorem capSum_pointMap_id (Y : PointedGSpace.{u} G) :
    capSum (pointMap Y) (id (pointedZeroSphere G)) = id Y := by
  rw [id, capSum_degreeClass, cap_pointMap]
  exact congrArg _ (StableClasses.smashSpace_classOfMap_id Y.smul_pt)

variable {Y : PointedGSpace.{u} G} {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The class along a diagonal map `Y → X⁺ ∧ Y` of a stable map which factors over the map
`X⁺ → S⁰` is the smash product with `Y`. -/
theorem capSum_pull_counit (Δ : DiagonalMap (addBasepoint X) Y) (r : CohomotopyRing G) :
    capSum Δ.toMap (pull (counit X) r) = capSum (pointMap Y) r := by
  induction r using CohomotopyRing.induction_on with
  | of P z =>
    refine (congrArg _ (pull_degreeClass (counit X) P z)).trans ?_
    refine Eq.trans ?_ (capSum_degreeClass (pointMap Y) P z).symm
    rw [capSum_degreeClass, cap_pointMap]
    refine congrArg _ (StableClasses.cap_counit (hy₀ := Y.smul_pt) (fun y ↦ ?_) z)
    exact (Δ.exists_eq y).imp_right fun ⟨k, hk, h⟩ ↦ ⟨k, h, counit_eq k hk⟩
  | add x y h h' =>
    exact (congrArg _ (map_add (pull (counit X)) x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) h h').trans (map_add (capSum (pointMap Y)) x y).symm))

/-- The composite of the class along the diagonal of `X⁺` with the map `X⁺ → S⁰`. -/
theorem push_counit_capSum (x : ClassSum (addBasepoint X) (pointedZeroSphere G)) :
    push (counit X) (capSum (DiagonalMap.self (addBasepoint X)).toMap x) = x := by
  induction x using induction_on with
  | of P z =>
    rw [capSum_degreeClass, push_degreeClass]
    refine congrArg _ (StableClasses.map_counit_cap (hk₀ := (addBasepoint X :
      PointedGSpace.{u} G).smul_pt) (fun k ↦ ?_) z)
    exact or_iff_not_imp_left.2 fun hk ↦ ⟨rfl, counit_eq k hk⟩
  | add x y h h' => rw [map_add, map_add, h, h']

end ClassSum

/-! ### The ring -/

variable (G) in
/-- **The stable cohomotopy of a `G`-space `X`**, for all degrees: the sum of the groups of the
stable maps `S^U ∧ X⁺ → S^V` over `U - V ∈ R(G) × ℤ`. -/
def SpaceCohomotopy (X : Type u) [TopologicalSpace X] [MulAction G X] : Type u :=
  ClassSum (addBasepoint X : PointedGSpace.{u} G) (pointedZeroSphere G)

namespace SpaceCohomotopy

open ClassSum

variable {X X' X'' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X'] [TopologicalSpace X''] [MulAction G X'']

instance : AddCommGroup (SpaceCohomotopy G X) :=
  inferInstanceAs (AddCommGroup (ClassSum (addBasepoint X) (pointedZeroSphere G)))

/-- The stable maps `S^U ∧ X⁺ → S^V` of a pair `P = (U, V)`. -/
abbrev Maps (X : Type u) [TopologicalSpace X] [MulAction G X] (P : DegreePair G) : Type u :=
  P.Classes (addBasepoint X) (pointedZeroSphere G)

/-- **The element of the ring of a stable map** `S^U ∧ X⁺ → S^V`. -/
def ofPair (P : DegreePair G) : Maps X P →+ SpaceCohomotopy G X := degreeClass P

theorem ofPair_transition {P Q : DegreePair G} (h : P.degree = Q.degree) (z : Maps X P) :
    ofPair Q (transition _ _ h z) = ofPair P z := degreeClass_transition h z

@[elab_as_elim]
theorem induction_on {p : SpaceCohomotopy G X → Prop} (x : SpaceCohomotopy G X)
    (of : ∀ (P : DegreePair G) (z : Maps X P), p (ofPair P z))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := ClassSum.induction_on x of add

/-- The homomorphism `⨁ ω_a(X⁺; S⁰) → ⨁ ω_a(Y; Y)` of a diagonal map `Y → X⁺ ∧ Y`. -/
def along {Y : PointedGSpace.{u} G} (Δ : DiagonalMap (addBasepoint X) Y) :
    SpaceCohomotopy G X →+ ClassSum Y Y := capSum Δ.toMap

/-- The product as a biadditive map. -/
def mulHom : SpaceCohomotopy G X →+ SpaceCohomotopy G X →+ SpaceCohomotopy G X :=
  (comp (Y := addBasepoint X)).compl₂ (along (.self _))

instance : Mul (SpaceCohomotopy G X) := ⟨fun x y ↦ mulHom x y⟩

theorem mul_def (x y : SpaceCohomotopy G X) : x * y = comp (Y := addBasepoint X) x
    (along (.self _) y) := rfl

instance : One (SpaceCohomotopy G X) :=
  ⟨pull (counit X) (ClassSum.id (pointedZeroSphere G))⟩

theorem one_def : (1 : SpaceCohomotopy G X) =
    pull (counit X) (ClassSum.id (pointedZeroSphere G)) := rfl

/-- **The homomorphisms of diagonal maps are multiplicative.** -/
theorem along_mul {Y : PointedGSpace.{u} G} (Δ : DiagonalMap (addBasepoint X) Y)
    (x y : SpaceCohomotopy G X) : along Δ (x * y) = comp (along Δ x) (along Δ y) :=
  capSum_comp Δ.assoc x y

theorem along_one {Y : PointedGSpace.{u} G} (Δ : DiagonalMap (addBasepoint X) Y) :
    along Δ (1 : SpaceCohomotopy G X) = ClassSum.id Y :=
  (capSum_pull_counit Δ (ClassSum.id (pointedZeroSphere G))).trans (capSum_pointMap_id Y)

/-- **The graded ring of the stable cohomotopy of `X`.** -/
instance : Ring (SpaceCohomotopy G X) :=
  { (inferInstance : AddCommGroup (SpaceCohomotopy G X)),
    (inferInstance : Mul (SpaceCohomotopy G X)), (inferInstance : One (SpaceCohomotopy G X)) with
    left_distrib := fun x y z ↦ map_add (mulHom x) y z
    right_distrib := fun x y z ↦ DFunLike.congr_fun (map_add mulHom x y) z
    zero_mul := fun x ↦ DFunLike.congr_fun (map_zero mulHom) x
    mul_zero := fun x ↦ map_zero (mulHom x)
    mul_assoc := fun x y z ↦ by
      rw [mul_def, mul_def, mul_def x, along_mul]
      exact comp_assoc _ _ _
    one_mul := fun x ↦ by
      refine (comp_push (counit X) (ClassSum.id (pointedZeroSphere G)) _).symm.trans ?_
      exact (id_comp _).trans (push_counit_capSum x)
    mul_one := fun x ↦ by
      rw [mul_def, along_one]
      exact comp_id _ }

/-- **The product of composable stable maps** `y : S^A ∧ X⁺ → S^B` and `x : S^B ∧ X⁺ → S^D` is the
composite of `S^A ∧ X⁺ → S^A ∧ X⁺ ∧ X⁺ → S^B ∧ X⁺` with `x`. -/
theorem ofPair_mul {A B D : GradedRep G} (x : Maps X (B, D)) (y : Maps X (A, B)) :
    ofPair (B, D) x * ofPair (A, B) y =
      ofPair (A, D) (StableClasses.compose x (cap (DiagonalMap.self _).toMap (A, B) y)) := by
  rw [mul_def]
  refine (congrArg _ (capSum_degreeClass _ _ _)).trans ?_
  exact comp_degreeClass _ _

/-- **The degrees add under multiplication.** -/
theorem exists_ofPair_mul (P Q : DegreePair G) (x : Maps X P) (y : Maps X Q) :
    ∃ (R : DegreePair G) (z : Maps X R), R.degree = P.degree + Q.degree ∧
      ofPair P x * ofPair Q y = ofPair R z := by
  obtain ⟨A, B, D, h, h'⟩ := exists_composable P Q
  have h1 : ofPair P x * ofPair Q y = _ :=
    (congrArg₂ (· * ·) (ofPair_transition h x).symm (ofPair_transition h' y).symm).trans
      (ofPair_mul _ _)
  refine ⟨(A, D), _, ?_, h1⟩
  rw [h, h', degree_mk, degree_mk, degree_mk]
  abel

/-! ### Restriction -/

/-- The map of the diagonal of `X` along a `G`-map `X' → X`. -/
theorem along_self_pull (f : EquivariantMap G X' X) (x : SpaceCohomotopy G X) :
    pull (plusHom f) (along (.self _) x) = push (plusHom f) (along (.self _)
      (pull (plusHom f) x : SpaceCohomotopy G X')) :=
  pull_capSum (fun y ↦ ⟨y, y, rfl, rfl⟩) x

/-- **The ring homomorphism** `ω(X) → ω(X')` of a `G`-map `X' → X`. -/
def restrict (f : EquivariantMap G X' X) : SpaceCohomotopy G X →+* SpaceCohomotopy G X' where
  toFun := pull (plusHom f)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := (pull_pull _ _ _).trans
    (congrArg (fun k ↦ pull k (ClassSum.id (pointedZeroSphere G))) (plusHom_counit f))
  map_mul' x y := by
    refine (pull_comp _ _ _).trans ?_
    refine (congrArg _ (along_self_pull f y)).trans ?_
    exact comp_push _ _ _

theorem restrict_ofPair (f : EquivariantMap G X' X) (P : DegreePair G) (z : Maps X P) :
    restrict f (ofPair P z) = ofPair P (pairPull (plusHom f) P z) := pull_degreeClass _ _ _

theorem restrict_id (x : SpaceCohomotopy G X) : restrict (.id G X) x = x :=
  (congrArg (fun k ↦ pull k x) plusHom_id).trans (pull_id x)

theorem restrict_restrict (f : EquivariantMap G X' X) (f' : EquivariantMap G X'' X')
    (x : SpaceCohomotopy G X) : restrict f' (restrict f x) = restrict (f.comp f') x :=
  (pull_pull _ _ _).trans (congrArg (fun k ↦ pull k x) (plusHom_comp f' f).symm)

theorem pull_counit_mul (x y : CohomotopyRing G) :
    pull (counit X) (x * y) = comp (Y := addBasepoint X) (pull (counit X) x)
      (along (.self _) (pull (counit X) y : SpaceCohomotopy G X)) := by
  have h1 := pull_comp (Y := pointedZeroSphere G) (Z := pointedZeroSphere G) (counit X) x y
  have h2 := comp_push (Z := pointedZeroSphere G) (counit X) x
    (along (.self _) (pull (counit X) y : SpaceCohomotopy G X))
  have h3 : push (counit X) (along (.self _) (pull (counit X) y : SpaceCohomotopy G X)) =
      pull (counit X) y := push_counit_capSum _
  rw [h3] at h2
  rw [← comp_eq_mul]
  exact h1.trans h2

variable (G X) in
/-- **The ring homomorphism from the stable cohomotopy of a point** to that of `X`. -/
def ofPoint : CohomotopyRing G →+* SpaceCohomotopy G X where
  toFun := pull (counit X)
  map_zero' := map_zero (pull (counit X))
  map_add' := map_add (pull (counit X))
  map_one' := rfl
  map_mul' x y := pull_counit_mul x y

theorem ofPoint_ofPair (P : DegreePair G) (z : CohomotopyRing.Maps P) :
    ofPoint G X (CohomotopyRing.ofPair P z) = ofPair P (pairPull (counit X) P z) :=
  pull_degreeClass _ _ _

theorem restrict_ofPoint (f : EquivariantMap G X' X) (r : CohomotopyRing G) :
    restrict f (ofPoint G X r) = ofPoint G X' r :=
  (pull_pull _ _ _).trans (congrArg (fun k ↦ pull k r) (plusHom_counit f))

/-- For the one-point space the ring is the ring of stable maps of spheres. -/
theorem bijective_ofPoint : Function.Bijective (ofPoint G PUnit.{u + 1}) := by
  have h : counit (G := G) PUnit.{u + 1} = 𝟙 _ := plusHom_id
  have h1 : ∀ r : CohomotopyRing G, ofPoint G PUnit.{u + 1} r = r := fun r ↦
    (congrArg (fun k ↦ pull k r) h).trans (pull_id (X := pointedZeroSphere G) r)
  exact ⟨fun r s hrs ↦ (h1 r).symm.trans (hrs.trans (h1 s)), fun r ↦ ⟨r, h1 r⟩⟩

end SpaceCohomotopy

end Finite

end TopComb

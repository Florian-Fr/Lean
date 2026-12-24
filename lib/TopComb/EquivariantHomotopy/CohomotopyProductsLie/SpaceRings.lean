module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.SpaceRings
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.CapClasses
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.GradedMaps

/-!
# The graded ring of the stable cohomotopy of a space over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and let `R` be its Grothendieck group. The stable
maps `S^U → S^V` of spheres with `U, V ∈ 𝒜` form the graded ring `⨁ ω_a`, `a = U - V ∈ R × ℤ`, of
stable equivariant cohomotopy. For a `G`-space `X` the stable maps `S^U ∧ X⁺ → S^V` form a graded
ring as well: the product of `x : S^B ∧ X⁺ → S^D` and `y : S^A ∧ X⁺ → S^B` is the composite
`S^A ∧ X⁺ → S^A ∧ X⁺ ∧ X⁺ → S^B ∧ X⁺ → S^D` of the diagonal of `X`, of `y` and of `x`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `CohomotopyRingOver 𝒜`: the graded ring of the stable maps of spheres;
  `CohomotopyRingOver.ofPair_mul`: the product is given by the composition.
* `ClassSumOver.capSum`: the products along a pointed `G`-map `Y → K ∧ Y'`.
* `SpaceCohomotopyOver 𝒜 X`: the graded ring of the stable cohomotopy of a `G`-space.
* `SpaceCohomotopyOver.restrict`: the ring homomorphism of a `G`-map `X' → X`.
* `SpaceCohomotopyOver.ofPoint`: the ring homomorphism from the ring of spheres; it is bijective for
  the one-point space.
* `SpaceCohomotopyOver.sign`, `CohomotopyRingOver.sign`: the automorphism `(-1)ⁿ` on the elements of
  the degree `(b, n)`.
* `CohomotopyRingOver.integralSubring`: the elements of integral degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver StableOver AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-! ### The ring of the stable maps of spheres -/

variable (𝒜) in
/-- **The graded ring of stable equivariant cohomotopy** over the class `𝒜`: the sum of the groups
  of
the stable maps `S^U → S^V` over `U - V ∈ R(G) × ℤ`. -/
def CohomotopyRingOver : Type _ := ClassSumOver 𝒜 (pointedZeroSphere G) (pointedZeroSphere G)

namespace CohomotopyRingOver

open ClassSumOver

instance : AddCommGroup (CohomotopyRingOver 𝒜) :=
  inferInstanceAs (AddCommGroup (ClassSumOver 𝒜 (pointedZeroSphere G) (pointedZeroSphere G)))

/-- The stable maps `S^U → S^V` of a pair `P = (U, V)`. -/
abbrev Maps (P : DegreePairOver 𝒜) : Type _ :=
  P.Classes (pointedZeroSphere G) (pointedZeroSphere G)

/-- The inclusion of the group `ω_a`. -/
def ofDegree (a : 𝒜.RepGroup × ℤ) : Maps (StableOver.pairOf a) →+ CohomotopyRingOver 𝒜 :=
  ClassSumOver.ofDegree _ _ a

/-- **The element of the ring of a stable map** `S^U → S^V`. -/
def ofPair (P : DegreePairOver 𝒜) : Maps P →+ CohomotopyRingOver 𝒜 := ClassSumOver.degreeClass P

theorem ofPair_pairOf (a : 𝒜.RepGroup × ℤ) (z : Maps (StableOver.pairOf a)) :
    ofPair (StableOver.pairOf a) z = ofDegree a z := ClassSumOver.degreeClass_pairOf a z

theorem ofPair_transition {P Q : DegreePairOver 𝒜} (h : P.degree = Q.degree) (z : Maps P) :
    ofPair Q (transition _ _ h z) = ofPair P z := ClassSumOver.degreeClass_transition h z

@[elab_as_elim]
theorem induction_on {p : CohomotopyRingOver 𝒜 → Prop} (x : CohomotopyRingOver 𝒜)
    (of : ∀ (P : DegreePairOver 𝒜) (z : Maps P), p (ofPair P z))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := ClassSumOver.induction_on x of add

instance : Mul (CohomotopyRingOver 𝒜) := ⟨fun x y ↦ ClassSumOver.comp x y⟩

instance : One (CohomotopyRingOver 𝒜) := ⟨ClassSumOver.id (pointedZeroSphere G)⟩

/-- **The graded ring structure.** The product is the composition of stable maps. -/
instance : Ring (CohomotopyRingOver 𝒜) :=
  { (inferInstance : AddCommGroup (CohomotopyRingOver 𝒜)),
    (inferInstance : Mul (CohomotopyRingOver 𝒜)), (inferInstance : One (CohomotopyRingOver 𝒜)) with
    left_distrib := fun x y z ↦ map_add (ClassSumOver.comp x) y z
    right_distrib := fun x y z ↦ DFunLike.congr_fun (map_add ClassSumOver.comp x y) z
    zero_mul := fun x ↦ DFunLike.congr_fun (map_zero ClassSumOver.comp) x
    mul_zero := fun x ↦ map_zero (ClassSumOver.comp x)
    mul_assoc := ClassSumOver.comp_assoc
    one_mul := ClassSumOver.id_comp
    mul_one := ClassSumOver.comp_id }

theorem comp_eq_mul (x y : CohomotopyRingOver 𝒜) :
    ClassSumOver.comp (X := pointedZeroSphere G) (Y := pointedZeroSphere G)
      (Z := pointedZeroSphere G) x y =
      x * y := rfl

/-- **The product of stable maps** `z : S^A → S^B` and `w : S^B → S^D` is the class of the composite
`S^A → S^D`. -/
theorem ofPair_mul {A B D : GradedRepOver 𝒜} (w : Maps (B, D)) (z : Maps (A, B)) :
    ofPair (B, D) w * ofPair (A, B) z = ofPair (A, D) (w ⊚ₛ z) := ClassSumOver.comp_degreeClass w z

/-- The unit is the class of the identity of each sphere `S^A`. -/
theorem one_eq (A : GradedRepOver 𝒜) :
    (1 : CohomotopyRingOver 𝒜) = ofPair (A, A) (StableClassesOver.one 𝒜 _) := ClassSumOver.id_eq A

/-- **The degrees add under multiplication.** -/
theorem exists_ofPair_mul (P Q : DegreePairOver 𝒜) (x : Maps P) (y : Maps Q) :
    ∃ (R : DegreePairOver 𝒜) (z : Maps R), R.degree = P.degree + Q.degree ∧
      ofPair P x * ofPair Q y = ofPair R z := by
  obtain ⟨A, B, D, h, h'⟩ := DegreePairOver.exists_composable P Q
  have h1 : ofPair P x * ofPair Q y = _ :=
    (congrArg₂ (· * ·) (ofPair_transition h x).symm (ofPair_transition h' y).symm).trans
      (ofPair_mul _ _)
  refine ⟨(A, D), _, ?_, h1⟩
  rw [h, h', DegreePairOver.degree_mk, DegreePairOver.degree_mk, DegreePairOver.degree_mk]
  abel

/-! ### Integral degrees -/

variable (𝒜) in
/-- **The elements of integral degrees**: the subring generated by the groups `ω_{(0, n)}`, `n ∈ ℤ`,
of the stable maps `S^U → S^V` with `U - V = (0, n)` in `R(G) × ℤ`. -/
def integralSubring : Subring (CohomotopyRingOver 𝒜) :=
  { AddSubgroup.closure {x | ∃ (P : DegreePairOver 𝒜) (z : Maps P), P.degree.1 = 0 ∧
      ofPair P z = x} with
    one_mem' := AddSubgroup.subset_closure
      ⟨(.zero 𝒜, .zero 𝒜), DegreePairOver.idClass _ (.zero 𝒜), sub_self _, rfl⟩
    mul_mem' := fun {x y} hx hy ↦ by
      refine AddSubgroup.closure_induction₂ (p := fun x y _ _ ↦ x * y ∈ AddSubgroup.closure _)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
      · rintro _ _ ⟨P, z, h, rfl⟩ ⟨Q, w, h', rfl⟩
        obtain ⟨R, y, hR, hy⟩ := exists_ofPair_mul P Q z w
        rw [hy]
        refine AddSubgroup.subset_closure ⟨R, y, ?_, rfl⟩
        rw [hR, Prod.fst_add, h, h', add_zero]
      · intro x _; rw [zero_mul]; exact zero_mem _
      · intro x _; rw [mul_zero]; exact zero_mem _
      · intro x y z _ _ _ h h'; rw [add_mul]; exact add_mem h h'
      · intro x y z _ _ _ h h'; rw [mul_add]; exact add_mem h h'
      · intro x y _ _ h; rw [neg_mul]; exact neg_mem h
      · intro x y _ _ h; rw [mul_neg]; exact neg_mem h }

/-- The stable maps `S^U → S^V` with `U - V = (0, n)` give elements of integral degrees. -/
theorem ofPair_mem_integralSubring {P : DegreePairOver 𝒜} (h : P.degree.1 = 0) (z : Maps P) :
    ofPair P z ∈ integralSubring 𝒜 := AddSubgroup.subset_closure ⟨P, z, h, rfl⟩

theorem ofDegree_mem_integralSubring (n : ℤ)
    (z : Maps (StableOver.pairOf ((0, n) : 𝒜.RepGroup × ℤ))) :
    ofDegree _ z ∈ integralSubring 𝒜 := by
  rw [← ofPair_pairOf]
  exact ofPair_mem_integralSubring (congrArg Prod.fst (StableOver.degree_pairOf _)) z

end CohomotopyRingOver

/-! ### Products along a map -/

/-- **The class of `S^A ∧ Y → S^A ∧ K ∧ Y' → S^B ∧ Y'`** for a map `Y → K ∧ Y'` and a stable map
`S^A ∧ K → S^B`, for the pair `P = (A, B)`. -/
def DegreePairOver.cap {K Y Y' : PointedGSpace.{u} G} (θ : SmashMap K Y Y') (P : DegreePairOver 𝒜) :
    P.Classes K (pointedZeroSphere G) →+ P.Classes Y Y' :=
  StableClassesOver.cap Y.smul_pt θ

namespace ClassSumOver

variable {K K₁ K₂ Y Y' Y₁ Y₁' : PointedGSpace.{u} G}

theorem cap_transition (θ : SmashMap K Y Y') {P Q : DegreePairOver 𝒜} (h : P.degree = Q.degree)
    (z : P.Classes K (pointedZeroSphere G)) :
    Q.cap θ (transition K (pointedZeroSphere G) h z) = transition Y Y' h (P.cap θ z) := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  refine eq_transition h D D' ?_
  have h1 := StableClassesOver.cap_shift Y.smul_pt θ D'.φ.lin D'.φ.lin_smul D'.ψ.lin D'.ψ.lin_smul
    (transition K (pointedZeroSphere G) h z)
  have h2 := StableClassesOver.cap_shift Y.smul_pt θ D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul z
  have h3 := transition_spec (K := K) (X := pointedZeroSphere G) h D D' z
  exact h1.symm.trans ((congrArg (N.cap θ) h3).trans h2)

/-- **The homomorphism** `⨁ ω_a(K; S⁰) → ⨁ ω_a(Y; Y')` of a pointed `G`-map `θ : Y → K ∧ Y'`. -/
def capSum (θ : SmashMap K Y Y') : ClassSumOver 𝒜 K (pointedZeroSphere G) →+ ClassSumOver 𝒜 Y Y' :=
  lift fun a ↦ (degreeClass (StableOver.pairOf a)).comp ((StableOver.pairOf a).cap θ)

theorem capSum_degreeClass (θ : SmashMap K Y Y') (P : DegreePairOver 𝒜)
    (z : P.Classes K (pointedZeroSphere G)) :
    capSum θ (degreeClass P z) = degreeClass P (P.cap θ z) := by
  refine lift_degreeClass (fun P ↦ (degreeClass P).comp (P.cap θ)) (fun {P Q} h z ↦ ?_) P z
  exact (congrArg (degreeClass Q) (cap_transition θ h z)).trans
    (degreeClass_transition h (P.cap θ z))

/-- **The rule for composites**: if `(δ ∧ 1) ∘ θ = (1 ∧ θ₂) ∘ θ₁` on points, then
`θ(x ∘ δ(y)) = θ₂(x) ∘ θ₁(y)`. -/
theorem capSum_comp {θ : SmashMap K Y Y'} {δ : SmashMap K₁ K K₂} {θ₁ : SmashMap K₁ Y Y₁}
    {θ₂ : SmashMap K₂ Y₁ Y'}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSumOver 𝒜 K₂ (pointedZeroSphere G)) (y : ClassSumOver 𝒜 K₁ (pointedZeroSphere G)) :
    capSum θ (comp x (capSum δ y)) = comp (capSum θ₂ x) (capSum θ₁ y) := by
  induction x using induction_on with
  | of P x =>
    induction y using induction_on with
    | of Q y =>
      obtain ⟨A, B, D, h₁, h₂⟩ := DegreePairOver.exists_composable P Q
      rw [← degreeClass_transition h₁, ← degreeClass_transition h₂, capSum_degreeClass,
        capSum_degreeClass, capSum_degreeClass, comp_degreeClass, comp_degreeClass,
        capSum_degreeClass]
      exact congrArg _ (StableClassesOver.cap_comp
        (hy₀ := Y.smul_pt) (hk₀ := K.smul_pt) (hy₁ := Y₁.smul_pt) h _ _)
    | add y y' h h' => simp only [map_add, h, h']
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']

/-- **Naturality**: if `θ₁ ∘ β = (α ∧ β') ∘ θ` on points, then `θ₁(z) ∘ β = β' ∘ θ(z ∘ α)`. -/
theorem pull_capSum {θ : SmashMap K Y Y'} {θ₁ : SmashMap K₁ Y₁ Y₁'} {α : K ⟶ K₁} {β : Y ⟶ Y₁}
    {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β).1 y) = Smash.mk ((map α).1 k) ((map β').1 y'))
    (x : ClassSumOver 𝒜 K₁ (pointedZeroSphere G)) :
    pull β (capSum θ₁ x) = push β' (capSum θ (pull α x)) := by
  induction x using induction_on with
  | of P x =>
    rw [capSum_degreeClass, pull_degreeClass, pull_degreeClass, capSum_degreeClass,
      push_degreeClass]
    exact congrArg _ (StableClassesOver.mapHom_cap h x)
  | add x x' h h' => simp only [map_add, h, h']

variable {Y : PointedGSpace.{u} G} {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The value of the homomorphism of the map `y ↦ 1 ∧ y` on the unit is the class of the
identity. -/
theorem capSum_pointMap_id (Y : PointedGSpace.{u} G) :
    capSum (𝒜 := 𝒜) (pointMap Y) (id (pointedZeroSphere G)) = id Y := by
  rw [id, capSum_degreeClass]
  refine congrArg _ (StableClassesOver.cap_ofMap Y.smul_pt (hk₀ := (pointedZeroSphere G).smul_pt)
    fun a y ↦ ?_)
  exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- The homomorphism of the map `y ↦ 1 ∧ y` is multiplicative. -/
theorem capSum_pointMap_mul (Y : PointedGSpace.{u} G) (x y : CohomotopyRingOver 𝒜) :
    capSum (pointMap Y) (x * y) = comp (capSum (pointMap Y) x) (capSum (pointMap Y) y) := by
  have h : capSum (pointMap (pointedZeroSphere G)) y = y := by
    induction y using CohomotopyRingOver.induction_on with
    | of P z =>
      refine (capSum_degreeClass _ _ _).trans (congrArg (degreeClass P) ?_)
      have h1 := StableClassesOver.mapHom_counit_cap (hk₀ := (pointedZeroSphere G).smul_pt)
        (θ := pointMap (pointedZeroSphere G)) (ε := .id G _) (fun k ↦ ?_) z
      · refine Eq.trans (Eq.symm ?_) h1
        exact DFunLike.congr_fun ((congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k)
          repSmashMap_id).trans StableClassesOver.mapHom_id) _
      · rcases k with k | k
        exacts [.inr ⟨rfl, rfl⟩, .inl rfl]
    | add x y h h' => exact (map_add _ _ _).trans (congrArg₂ (· + ·) h h')
  have h1 := capSum_comp (θ := pointMap Y) (δ := pointMap (pointedZeroSphere G))
    (θ₁ := pointMap Y) (θ₂ := pointMap Y) (fun y ↦ ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩) x y
  rwa [h] at h1

/-- The class along a diagonal map `Y → X⁺ ∧ Y` of a stable map which factors over the map
`X⁺ → S⁰` is the class along the map `y ↦ 1 ∧ y`. -/
theorem capSum_pull_counit (Δ : DiagonalMap (addBasepoint X) Y) (r : CohomotopyRingOver 𝒜) :
    capSum Δ.toMap (pull (counit X) r) = capSum (pointMap Y) r := by
  induction r using CohomotopyRingOver.induction_on with
  | of P z =>
    refine (congrArg _ (pull_degreeClass (counit X) P z)).trans ?_
    refine Eq.trans ?_ (capSum_degreeClass (pointMap Y) P z).symm
    rw [capSum_degreeClass]
    refine congrArg _ (StableClassesOver.cap_counit Y.smul_pt (fun y ↦ ?_) z)
    rcases Δ.exists_eq y with rfl | ⟨k, hk, h⟩
    · exact ⟨(addBasepoint X : PointedGSpace.{u} G).pt, Δ.toMap.2.trans (Smash.mk_right _).symm,
        (Smash.mk_right _).trans (Smash.mk_right _).symm⟩
    · exact ⟨k, h, congrArg (Smash.mk · y) (counit_eq k hk).symm⟩
  | add x y h h' =>
    exact (congrArg _ (map_add (pull (counit X)) x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) h h').trans (map_add (capSum (pointMap Y)) x y).symm))

theorem sign_capSum (θ : SmashMap K Y Y') (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) :
    sign (capSum θ x) = capSum θ (sign x) := by
  induction x using induction_on with
  | of P z => rw [capSum_degreeClass, sign_degreeClass, sign_degreeClass, map_zsmul,
      capSum_degreeClass]
  | add x y h h' => simp only [map_add, h, h']

/-- The composite of the class along the diagonal of `X⁺` with the map `X⁺ → S⁰`. -/
theorem push_counit_capSum (x : ClassSumOver 𝒜 (addBasepoint X) (pointedZeroSphere G)) :
    push (counit X) (capSum (DiagonalMap.self (addBasepoint X)).toMap x) = x := by
  induction x using induction_on with
  | of P z =>
    rw [capSum_degreeClass, push_degreeClass]
    refine congrArg _ (StableClassesOver.mapHom_counit_cap (hk₀ := (addBasepoint X :
      PointedGSpace.{u} G).smul_pt) (fun k ↦ ?_) z)
    exact or_iff_not_imp_left.2 fun hk ↦ ⟨rfl, counit_eq k hk⟩
  | add x y h h' => rw [map_add, map_add, h, h']

end ClassSumOver

/-! ### The ring -/

variable (𝒜) in
/-- **The stable cohomotopy of a `G`-space `X`**, for all degrees: the sum of the groups of the
stable maps `S^U ∧ X⁺ → S^V` over `U - V ∈ R(G) × ℤ`. -/
def SpaceCohomotopyOver (X : Type u) [TopologicalSpace X] [MulAction G X] : Type _ :=
  ClassSumOver 𝒜 (addBasepoint X : PointedGSpace.{u} G) (pointedZeroSphere G)

namespace SpaceCohomotopyOver

open ClassSumOver

variable {X X' X'' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X'] [TopologicalSpace X''] [MulAction G X'']

instance : AddCommGroup (SpaceCohomotopyOver 𝒜 X) :=
  inferInstanceAs (AddCommGroup (ClassSumOver 𝒜 (addBasepoint X) (pointedZeroSphere G)))

/-- The stable maps `S^U ∧ X⁺ → S^V` of a pair `P = (U, V)`. -/
abbrev Maps (X : Type u) [TopologicalSpace X] [MulAction G X] (P : DegreePairOver 𝒜) : Type _ :=
  P.Classes (addBasepoint X) (pointedZeroSphere G)

/-- **The element of the ring of a stable map** `S^U ∧ X⁺ → S^V`. -/
def ofPair (P : DegreePairOver 𝒜) : Maps X P →+ SpaceCohomotopyOver 𝒜 X := ClassSumOver.degreeClass
    P

theorem ofPair_transition {P Q : DegreePairOver 𝒜} (h : P.degree = Q.degree) (z : Maps X P) :
    ofPair Q (transition _ _ h z) = ofPair P z := ClassSumOver.degreeClass_transition h z

@[elab_as_elim]
theorem induction_on {p : SpaceCohomotopyOver 𝒜 X → Prop} (x : SpaceCohomotopyOver 𝒜 X)
    (of : ∀ (P : DegreePairOver 𝒜) (z : Maps X P), p (ofPair P z))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := ClassSumOver.induction_on x of add

/-- The homomorphism `⨁ ω_a(X⁺; S⁰) → ⨁ ω_a(Y; Y)` of a diagonal map `Y → X⁺ ∧ Y`. -/
def along {Y : PointedGSpace.{u} G} (Δ : DiagonalMap (addBasepoint X) Y) :
    SpaceCohomotopyOver 𝒜 X →+ ClassSumOver 𝒜 Y Y := ClassSumOver.capSum Δ.toMap

/-- The product as a biadditive map. -/
def mulHom : SpaceCohomotopyOver 𝒜 X →+ SpaceCohomotopyOver 𝒜 X →+ SpaceCohomotopyOver 𝒜 X :=
  (ClassSumOver.comp (Y := addBasepoint X)).compl₂ (along (.self _))

instance : Mul (SpaceCohomotopyOver 𝒜 X) := ⟨fun x y ↦ mulHom x y⟩

theorem mul_def (x y : SpaceCohomotopyOver 𝒜 X) : x * y = ClassSumOver.comp (Y := addBasepoint X) x
    (along (.self _) y) := rfl

instance : One (SpaceCohomotopyOver 𝒜 X) :=
  ⟨ClassSumOver.pull (counit X) (ClassSumOver.id (pointedZeroSphere G))⟩

theorem one_def : (1 : SpaceCohomotopyOver 𝒜 X) =
    ClassSumOver.pull (counit X) (ClassSumOver.id (pointedZeroSphere G)) := rfl

/-- **The homomorphisms of diagonal maps are multiplicative.** -/
theorem along_mul {Y : PointedGSpace.{u} G} (Δ : DiagonalMap (addBasepoint X) Y)
    (x y : SpaceCohomotopyOver 𝒜 X) : along Δ (x * y) = ClassSumOver.comp (along Δ x) (along Δ y) :=
  ClassSumOver.capSum_comp Δ.assoc x y

theorem along_one {Y : PointedGSpace.{u} G} (Δ : DiagonalMap (addBasepoint X) Y) :
    along Δ (1 : SpaceCohomotopyOver 𝒜 X) = ClassSumOver.id Y :=
  (ClassSumOver.capSum_pull_counit Δ (ClassSumOver.id (pointedZeroSphere G))).trans
    (ClassSumOver.capSum_pointMap_id Y)

protected theorem mul_assoc (x y z : SpaceCohomotopyOver 𝒜 X) : x * y * z = x * (y * z) :=
  (ClassSumOver.comp_assoc x (along (.self _) y) (along (.self _) z)).trans
    (congrArg (fun w ↦ ClassSumOver.comp x w) (along_mul (.self _) y z).symm)

protected theorem one_mul (x : SpaceCohomotopyOver 𝒜 X) : 1 * x = x :=
  (ClassSumOver.comp_push (counit X) (ClassSumOver.id (pointedZeroSphere G))
    (along (.self _) x)).symm.trans ((ClassSumOver.id_comp _).trans
      (ClassSumOver.push_counit_capSum x))

protected theorem mul_one (x : SpaceCohomotopyOver 𝒜 X) : x * 1 = x :=
  (congrArg (fun w ↦ ClassSumOver.comp (Y := addBasepoint X) x w) (along_one (.self _))).trans
    (ClassSumOver.comp_id _)

/-- **The graded ring of the stable cohomotopy of `X`.** -/
instance : Ring (SpaceCohomotopyOver 𝒜 X) :=
  { (inferInstance : AddCommGroup (SpaceCohomotopyOver 𝒜 X)),
    (inferInstance : Mul (SpaceCohomotopyOver 𝒜 X)),
    (inferInstance : One (SpaceCohomotopyOver 𝒜 X)) with
    left_distrib := fun x y z ↦ map_add (mulHom x) y z
    right_distrib := fun x y z ↦ DFunLike.congr_fun (map_add mulHom x y) z
    zero_mul := fun x ↦ DFunLike.congr_fun (map_zero mulHom) x
    mul_zero := fun x ↦ map_zero (mulHom x)
    mul_assoc := SpaceCohomotopyOver.mul_assoc
    one_mul := SpaceCohomotopyOver.one_mul
    mul_one := SpaceCohomotopyOver.mul_one }

/-- **The product of composable stable maps** `y : S^A ∧ X⁺ → S^B` and `x : S^B ∧ X⁺ → S^D` is the
composite of `S^A ∧ X⁺ → S^A ∧ X⁺ ∧ X⁺ → S^B ∧ X⁺` with `x`. -/
theorem ofPair_mul {A B D : GradedRepOver 𝒜} (x : Maps X (B, D)) (y : Maps X (A, B)) :
    ofPair (B, D) x * ofPair (A, B) y =
      ofPair (A, D) (x ⊚ₛ DegreePairOver.cap (DiagonalMap.self _).toMap (A, B) y) := by
  rw [mul_def]
  refine (congrArg _ (ClassSumOver.capSum_degreeClass _ _ _)).trans ?_
  exact ClassSumOver.comp_degreeClass _ _

/-- **The degrees add under multiplication.** -/
theorem exists_ofPair_mul (P Q : DegreePairOver 𝒜) (x : Maps X P) (y : Maps X Q) :
    ∃ (R : DegreePairOver 𝒜) (z : Maps X R), R.degree = P.degree + Q.degree ∧
      ofPair P x * ofPair Q y = ofPair R z := by
  obtain ⟨A, B, D, h, h'⟩ := DegreePairOver.exists_composable P Q
  have h1 : ofPair P x * ofPair Q y = _ :=
    (congrArg₂ (· * ·) (ofPair_transition h x).symm (ofPair_transition h' y).symm).trans
      (ofPair_mul _ _)
  refine ⟨(A, D), _, ?_, h1⟩
  rw [h, h', degree_mk, degree_mk, degree_mk]
  abel

/-! ### Restriction -/

/-- The map of the diagonal of `X` along a `G`-map `X' → X`. -/
theorem along_self_pull (f : EquivariantMap G X' X) (x : SpaceCohomotopyOver 𝒜 X) :
    ClassSumOver.pull (plusHom f) (along (.self _) x) = ClassSumOver.push (plusHom f)
      (along (.self _)
      (ClassSumOver.pull (plusHom f) x : SpaceCohomotopyOver 𝒜 X')) :=
  ClassSumOver.pull_capSum (fun y ↦ ⟨y, y, rfl, rfl⟩) x

/-- **The ring homomorphism** `ω(X) → ω(X')` of a `G`-map `X' → X`. -/
def restrict (f : EquivariantMap G X' X) : SpaceCohomotopyOver 𝒜 X →+* SpaceCohomotopyOver 𝒜 X'
    where
  toFun := ClassSumOver.pull (plusHom f)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := (ClassSumOver.pull_pull _ _ _).trans
    (congrArg (fun k ↦ ClassSumOver.pull k (ClassSumOver.id (pointedZeroSphere G)))
      (plusHom_counit f))
  map_mul' x y := by
    refine (ClassSumOver.pull_comp _ _ _).trans ?_
    refine (congrArg _ (along_self_pull f y)).trans ?_
    exact ClassSumOver.comp_push _ _ _

theorem restrict_ofPair (f : EquivariantMap G X' X) (P : DegreePairOver 𝒜) (z : Maps X P) :
    restrict f (ofPair P z) = ofPair P (pairPull (plusHom f) P z) := ClassSumOver.pull_degreeClass _
      _ _

theorem restrict_id (x : SpaceCohomotopyOver 𝒜 X) : restrict (.id G X) x = x :=
  (congrArg (fun k ↦ ClassSumOver.pull k x) plusHom_id).trans (ClassSumOver.pull_id x)

theorem restrict_restrict (f : EquivariantMap G X' X) (f' : EquivariantMap G X'' X')
    (x : SpaceCohomotopyOver 𝒜 X) : restrict f' (restrict f x) = restrict (f.comp f') x :=
  (ClassSumOver.pull_pull _ _ _).trans (congrArg (fun k ↦ ClassSumOver.pull k x)
    (plusHom_comp f' f).symm)

theorem pull_counit_mul (x y : CohomotopyRingOver 𝒜) :
    ClassSumOver.pull (counit X) (x * y) = ClassSumOver.comp (Y := addBasepoint X)
      (ClassSumOver.pull (counit X) x)
      (along (.self _) (ClassSumOver.pull (counit X) y : SpaceCohomotopyOver 𝒜 X)) := by
  have h1 := ClassSumOver.pull_comp (Y := pointedZeroSphere G) (Z := pointedZeroSphere G) (counit X)
    x y
  have h2 := ClassSumOver.comp_push (Z := pointedZeroSphere G) (counit X) x
    (along (.self _) (ClassSumOver.pull (counit X) y : SpaceCohomotopyOver 𝒜 X))
  have h3 : ClassSumOver.push (counit X) (along (.self _) (ClassSumOver.pull (counit X) y :
    SpaceCohomotopyOver 𝒜 X)) =
      ClassSumOver.pull (counit X) y := ClassSumOver.push_counit_capSum _
  rw [h3] at h2
  exact h1.trans h2

variable (𝒜 X) in
/-- **The ring homomorphism from the stable cohomotopy of a point** to that of `X`. -/
def ofPoint : CohomotopyRingOver 𝒜 →+* SpaceCohomotopyOver 𝒜 X where
  toFun := ClassSumOver.pull (counit X)
  map_zero' := map_zero (ClassSumOver.pull (counit X))
  map_add' := map_add (ClassSumOver.pull (counit X))
  map_one' := rfl
  map_mul' x y := pull_counit_mul x y

theorem ofPoint_ofPair (P : DegreePairOver 𝒜) (z : CohomotopyRingOver.Maps P) :
    ofPoint 𝒜 X (CohomotopyRingOver.ofPair P z) = ofPair P (pairPull (counit X) P z) :=
  ClassSumOver.pull_degreeClass _ _ _

theorem restrict_ofPoint (f : EquivariantMap G X' X) (r : CohomotopyRingOver 𝒜) :
    restrict f (ofPoint 𝒜 X r) = ofPoint 𝒜 X' r :=
  (ClassSumOver.pull_pull _ _ _).trans (congrArg (fun k ↦ ClassSumOver.pull k r) (plusHom_counit f))

/-- For the one-point space the ring is the ring of stable maps of spheres. -/
theorem bijective_ofPoint : Function.Bijective (ofPoint 𝒜 PUnit.{u + 1}) := by
  have h : counit (G := G) PUnit.{u + 1} = 𝟙 _ := plusHom_id
  have h1 : ∀ r : CohomotopyRingOver 𝒜, ofPoint 𝒜 PUnit.{u + 1} r = r := fun r ↦
    (congrArg (fun k ↦ ClassSumOver.pull k r) h).trans
      (ClassSumOver.pull_id (X := pointedZeroSphere G) r)
  exact ⟨fun r s hrs ↦ (h1 r).symm.trans (hrs.trans (h1 s)), fun r ↦ ⟨r, h1 r⟩⟩

end SpaceCohomotopyOver

/-- **The automorphism** of the stable cohomotopy ring of a space with the value `(-1)ⁿ x` on the
elements `x` of the degree `(a, n) ∈ R(G) × ℤ`. -/
def SpaceCohomotopyOver.sign {X : Type u} [TopologicalSpace X] [MulAction G X] :
    SpaceCohomotopyOver 𝒜 X →+* SpaceCohomotopyOver 𝒜 X where
  __ := (ClassSumOver.sign : SpaceCohomotopyOver 𝒜 X →+ SpaceCohomotopyOver 𝒜 X)
  map_one' := (ClassSumOver.sign_pull _ _).trans (congrArg _ ClassSumOver.sign_id)
  map_mul' x y := (ClassSumOver.sign_comp x _).trans
    (congrArg (ClassSumOver.comp (ClassSumOver.sign x))
    (ClassSumOver.sign_capSum _ y))

theorem SpaceCohomotopyOver.sign_ofPair {X : Type u} [TopologicalSpace X] [MulAction G X]
    (P : DegreePairOver 𝒜) (z : SpaceCohomotopyOver.Maps X P) :
    SpaceCohomotopyOver.sign (SpaceCohomotopyOver.ofPair P z) = P.sign • SpaceCohomotopyOver.ofPair
      P z :=
  ClassSumOver.sign_degreeClass P z

/-- **The automorphism** of the stable cohomotopy ring of a point with the value `(-1)ⁿ x` on the
elements `x` of the degree `(a, n) ∈ R(G) × ℤ`. -/
def CohomotopyRingOver.sign : CohomotopyRingOver 𝒜 →+* CohomotopyRingOver 𝒜 where
  __ := (ClassSumOver.sign : ClassSumOver 𝒜 (pointedZeroSphere G) (pointedZeroSphere G) →+ _)
  map_one' := ClassSumOver.sign_id
  map_mul' x y := (congrArg _ (CohomotopyRingOver.comp_eq_mul x y).symm).trans
    ((ClassSumOver.sign_comp _ _).trans (CohomotopyRingOver.comp_eq_mul _ _))

theorem CohomotopyRingOver.sign_ofPair (P : DegreePairOver 𝒜) (z : CohomotopyRingOver.Maps P) :
    CohomotopyRingOver.sign (CohomotopyRingOver.ofPair P z) = P.sign • CohomotopyRingOver.ofPair P
      z :=
  ClassSumOver.sign_degreeClass P z

end TopComb

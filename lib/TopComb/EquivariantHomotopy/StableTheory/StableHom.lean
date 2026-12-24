module

public import TopComb.EquivariantHomotopy.StableTheory.StableGroup

/-!
# Naturality and suspension for the groups of stable maps

For pointed `G`-maps `α : X' → X` and `β : Y → Y'` the induced map `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')` is a
homomorphism which depends only on the homotopy classes of `α` and `β`
(`TopComb.StableClasses.mapHom`), and the suspension map `σ_A` is an isomorphism of groups for each
real representation `A` (`TopComb.StableClasses.suspendEquiv`). Hence the graded sets `ω_nᴳ(X; Y)`
are abelian groups and their suspension isomorphisms are isomorphisms of groups
(`TopComb.gradedSuspendRightHom`, `TopComb.gradedSuspendLeftHom`). See T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 140–143.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G]

section Functor

variable {X X' X'' Y Y' Y'' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace X''] [MulAction G X''] {x₀'' : X''}
  {hx₀'' : ∀ g : G, g • x₀'' = x₀''} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'} [TopologicalSpace Y''] [MulAction G Y''] {y₀'' : Y''}
  {hy₀'' : ∀ g : G, g • y₀'' = y₀''}

/-! ### Functoriality on representatives -/

section Rep

variable {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]

theorem repSmashMap_mk (f : PointedEquivariantMap G X Y x₀ y₀) (v : OnePoint V) (x : X) :
    (repSmashMap hx₀ hy₀ V f).1 (Smash.mk v x) = Smash.mk v (f.1 x) := rfl

theorem repSmashMap_id : repSmashMap hx₀ hx₀ V (.id G x₀) = .id G Smash.base :=
  Smash.map_ext fun _ _ ↦ rfl

theorem repSmashMap_comp (g : PointedEquivariantMap G X' X'' x₀' x₀'')
    (f : PointedEquivariantMap G X X' x₀ x₀') : repSmashMap hx₀ hx₀'' V (g.comp f) =
      (repSmashMap hx₀' hx₀'' V g).comp (repSmashMap hx₀ hx₀' V f) :=
  Smash.map_ext fun _ _ ↦ rfl

theorem repSmashMap_const : repSmashMap hx₀ hy₀ V (.const x₀ hy₀) =
    .const Smash.base Smash.smul_base :=
  Smash.map_ext fun v _ ↦ Smash.mk_right v

theorem repSmashMap_homotopic {f f' : PointedEquivariantMap G X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (repSmashMap hx₀ hy₀ V f) (repSmashMap hx₀ hy₀ V f') :=
  Quotient.exact (congrArg (smashClasses onePoint_smul_infty hx₀ hy₀)
    (Quotient.sound h : PointedEquivariantHomotopyClasses.mk f = .mk f'))

theorem repClassesMap_mk (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) :
    (repClassesMap V α β (.mk f) : RepClasses hx₀' hy₀' V) =
      .mk ((repSmashMap hy₀ hy₀' V β).comp (f.comp (repSmashMap hx₀' hx₀ V α))) := rfl

theorem repClassesMap_id (c : RepClasses hx₀ hy₀ V) :
    repClassesMap V (.id G x₀) (.id G y₀) c = c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_id, repSmashMap_id]
    rfl

theorem repClassesMap_repClassesMap (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') (c : RepClasses hx₀ hy₀ V) :
    (repClassesMap V α' β' (repClassesMap V α β c : RepClasses hx₀' hy₀' V) :
      RepClasses hx₀'' hy₀'' V) = repClassesMap V (α.comp α') (β'.comp β) c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_comp (hx₀' := hx₀'), repSmashMap_comp (hx₀' := hy₀')]
    rfl

theorem repClassesMap_congr {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') (c : RepClasses hx₀ hy₀ V) :
    (repClassesMap V α β c : RepClasses hx₀' hy₀' V) = repClassesMap V α' β' c := by
  induction c using Quotient.inductionOn with
  | h f =>
    exact Quotient.sound ((repSmashMap_homotopic hβ).comp
      ((PointedEquivariantHomotopic.refl f).comp (repSmashMap_homotopic hα)))

end Rep

/-! ### Functoriality of the groups of stable maps -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

namespace StableClasses

/-- The induced map on representatives, for an arbitrary complex representation `V`. -/
theorem map_stableClass_of (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (c : RepClasses hx₀ hy₀ V) :
    StableClasses.map α β (stableClass c : StableClasses hx₀ hy₀) =
      (stableClass (repClassesMap V α β c) : StableClasses hx₀' hy₀') := by
  obtain ⟨M, e, he⟩ := exists_complexModule G V
  let φ : (PUnit.{1} × V) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  rw [← stableClass_stab hφ c, ← stableClass_stab hφ (repClassesMap V α β c), map_stableClass]
  exact congrArg stableClass (stabClasses_repClassesMap (φ.restrictScalars ℝ) hφ α β c).symm

theorem map_id (z : StableClasses hx₀ hy₀) :
    StableClasses.map (.id G x₀) (.id G y₀) z = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, repClassesMap_id]

theorem map_map (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α' β' (StableClasses.map α β z : StableClasses hx₀' hy₀') :
      StableClasses hx₀'' hy₀'') = StableClasses.map (α.comp α') (β'.comp β) z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, map_stableClass, map_stableClass, repClassesMap_repClassesMap]

/-- The induced maps depend only on the homotopy classes. -/
theorem map_congr {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α β z : StableClasses hx₀' hy₀') = StableClasses.map α' β' z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, map_stableClass, repClassesMap_congr hα hβ]

/-- **The induced maps are additive.** -/
theorem map_add (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z w : StableClasses hx₀ hy₀) :
    (StableClasses.map α β (z + w) : StableClasses hx₀' hy₀') =
      StableClasses.map α β z + StableClasses.map α β w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  rw [← stableClass_toLine c, ← stableClass_toLine d, ← stableClass_add, map_stableClass_of,
    map_stableClass_of, map_stableClass_of, ← stableClass_add]
  refine congrArg stableClass ?_
  generalize toLine c = c
  generalize toLine d = d
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (comp_pinchAdd_comp (complexPinch G M.Space) OnePoint.isClosed_infty Smash.smul_base
        Smash.smul_base (repSmashMap hy₀ hy₀' _ β) α f g)

/-- **The homomorphism `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')`** of pointed `G`-maps `α : X' → X` and
`β : Y → Y'`. -/
def mapHom (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    StableClasses hx₀ hy₀ →+ StableClasses hx₀' hy₀' :=
  AddMonoidHom.mk' (StableClasses.map α β) (map_add α β)

theorem mapHom_apply (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClasses hx₀ hy₀) :
    (mapHom α β z : StableClasses hx₀' hy₀') = StableClasses.map α β z := rfl

theorem mapHom_id : mapHom (.id G x₀) (.id G y₀) = AddMonoidHom.id (StableClasses hx₀ hy₀) :=
  AddMonoidHom.ext map_id

theorem mapHom_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') :
    (mapHom α' β' : StableClasses hx₀' hy₀' →+ StableClasses hx₀'' hy₀'').comp
      (mapHom α β : StableClasses hx₀ hy₀ →+ _) = mapHom (α.comp α') (β'.comp β) :=
  AddMonoidHom.ext (map_map α β α' β')

theorem mapHom_congr {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') :
    (mapHom α β : StableClasses hx₀ hy₀ →+ StableClasses hx₀' hy₀') = mapHom α' β' :=
  AddMonoidHom.ext (map_congr hα hβ)

/-- The constant map `Y → Y'` induces zero. -/
theorem map_const_right (α : PointedEquivariantMap G X' X x₀' x₀) (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α (.const y₀ hy₀') z : StableClasses hx₀' hy₀') = 0 := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, ← stableClass_zeroClass (V := M.Space)]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_const]
    rfl

/-- The constant map `X' → X` induces zero. -/
theorem map_const_left (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClasses hx₀ hy₀) :
    (StableClasses.map (.const x₀' hx₀) β z : StableClasses hx₀' hy₀') = 0 := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, ← stableClass_zeroClass (V := M.Space)]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_const]
    exact Smash.map_ext fun _ _ ↦ (congrArg _ f.2).trans (repSmashMap hy₀ hy₀' M.Space β).2

/-- The isomorphism of groups given by pointed `G`-homeomorphisms, or more generally by pointed
`G`-homotopy equivalences, `α : X' → X` and `β : Y → Y'` with homotopy inverses `α'` and `β'`. -/
def mapAddEquiv (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (α' : PointedEquivariantMap G X X' x₀ x₀') (β' : PointedEquivariantMap G Y' Y y₀' y₀)
    (hα : PointedEquivariantHomotopic (α.comp α') (.id G x₀))
    (hα' : PointedEquivariantHomotopic (α'.comp α) (.id G x₀'))
    (hβ : PointedEquivariantHomotopic (β'.comp β) (.id G y₀))
    (hβ' : PointedEquivariantHomotopic (β.comp β') (.id G y₀')) :
    StableClasses hx₀ hy₀ ≃+ StableClasses hx₀' hy₀' where
  toFun := StableClasses.map α β
  invFun := StableClasses.map α' β'
  left_inv z := by rw [map_map, map_congr hα hβ, map_id]
  right_inv z := by rw [map_map, map_congr hα' hβ', map_id]
  map_add' := map_add α β

end StableClasses

end Functor

/-! ### Additivity of the suspension maps -/

section Suspend

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction G A]

variable {A} in
theorem insertPoint_mk_onePoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] (a : A) (v : OnePoint V) (x : X) :
    insertPoint hx₀ a (Smash.mk v x) = Smash.mk v (Smash.mk (a : OnePoint A) x) := by
  cases v with
  | infty => rw [Smash.mk_left, insertPoint_base, Smash.mk_left]
  | coe v => exact insertPoint_mk hx₀ a v x

variable {A} in
/-- `S^V ∧ S^A ∧ γ` is compatible with the inclusions of `S^V ∧ {a} ∧ X`. -/
theorem repSmashMap_insertPoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] (γ : PointedEquivariantMap G X Y x₀ y₀) (a : A)
    (w : RepSuspension G V hx₀) :
    (repSmashMap (suspBase A hx₀) (suspBase A hy₀) V (repSmashMap hx₀ hy₀ A γ)).1
      (insertPoint hx₀ a w) = insertPoint hy₀ a ((repSmashMap hx₀ hy₀ V γ).1 w) := by
  induction w using RepSuspension.induction with
  | hbase => rw [insertPoint_base, (repSmashMap (suspBase A hx₀) _ V _).2,
      (repSmashMap hx₀ hy₀ V γ).2, insertPoint_base]
  | hmk v x => rw [insertPoint_mk, repSmashMap_mk, repSmashMap_mk, repSmashMap_mk, insertPoint_mk]

theorem suspendMap_pinchAdd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] (P : Pinch G (∞ : OnePoint V))
    (f g : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) :
    suspendMap A (pinchAdd P OnePoint.isClosed_infty Smash.smul_base f g) =
      pinchAdd P OnePoint.isClosed_infty Smash.smul_base (suspendMap A f) (suspendMap A g) := by
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  obtain ⟨a, z, rfl⟩ := exists_insertPoint_eq hx₀ y
  rw [suspendMap_insertPoint]
  induction z using RepSuspension.induction with
  | hbase =>
    rw [insertPoint_base, (pinchAdd P _ _ f g).2, insertPoint_base, (pinchAdd P _ _ _ _).2]
  | hmk v x =>
    rw [insertPoint_mk]
    rcases P.disj (v : OnePoint V) with h | h
    · rw [pinchAdd_of_left P _ _ _ _ h, pinchAdd_of_left P _ _ _ _ h, ← insertPoint_mk_onePoint,
        suspendMap_insertPoint]
    · rw [pinchAdd_of_right P _ _ _ _ h, pinchAdd_of_right P _ _ _ _ h, ← insertPoint_mk_onePoint,
        suspendMap_insertPoint]

/-- **The suspension maps `σ_A` are additive** (T. tom Dieck, *Transformation Groups*, p. 143). -/
theorem StableClasses.suspend_add (z w : StableClasses hx₀ hy₀) :
    StableClasses.suspend A (z + w) = StableClasses.suspend A z + StableClasses.suspend A w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  rw [← stableClass_toLine c, ← stableClass_toLine d, ← stableClass_add, suspend_stableClass,
    suspend_stableClass, suspend_stableClass, ← stableClass_add]
  refine congrArg stableClass ?_
  generalize toLine c = c
  generalize toLine d = d
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (suspendMap_pinchAdd A (complexPinch G M.Space) f g)

/-- **The isomorphism of groups** `σ_A : ω₀ᴳ(X; Y) ≅ ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` of a real
representation `A` (T. tom Dieck, *Transformation Groups*, Proposition (6.4), p. 143). -/
def StableClasses.suspendEquiv [SMulCommClass G ℝ A] :
    StableClasses hx₀ hy₀ ≃+ StableClasses (suspBase A hx₀) (suspBase A hy₀) where
  __ := Equiv.ofBijective _ (StableClasses.bijective_suspend A)
  map_add' := StableClasses.suspend_add A

variable {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- **Naturality of the suspension maps**: `σ_A ω(α; β) = ω(S^A ∧ α; S^A ∧ β) σ_A`. -/
theorem StableClasses.suspend_map (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClasses hx₀ hy₀) :
    StableClasses.suspend A (StableClasses.map α β z : StableClasses hx₀' hy₀') =
      StableClasses.map (repSmashMap hx₀' hx₀ A α) (repSmashMap hy₀ hy₀' A β)
        (StableClasses.suspend A z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, suspend_stableClass, suspend_stableClass, map_stableClass]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_))
    obtain ⟨a, z, rfl⟩ := exists_insertPoint_eq hx₀' y
    exact (suspendMap_insertPoint _ a z).trans ((repSmashMap_insertPoint β a _).symm.trans
      (congrArg (repSmashMap (suspBase A hy₀) (suspBase A hy₀') M.Space
        (repSmashMap hy₀ hy₀' A β)).1 ((suspendMap_insertPoint f a _).symm.trans
          (congrArg (suspendMap A f).1 (repSmashMap_insertPoint α a z).symm))))

end Suspend

/-! ### The graded groups -/

section Graded

variable {X Y X' Y' X'' Y'' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} [TopologicalSpace X''] [MulAction G X'']
  {x₀'' : X''} [TopologicalSpace Y''] [MulAction G Y''] {y₀'' : Y''}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) (hx₀' : ∀ g : G, g • x₀' = x₀')
  (hy₀' : ∀ g : G, g • y₀' = y₀') (hx₀'' : ∀ g : G, g • x₀'' = x₀'')
  (hy₀'' : ∀ g : G, g • y₀'' = y₀'')

/-- **The abelian groups `ω_nᴳ(X; Y)`** (T. tom Dieck, *Transformation Groups*, p. 140–141). -/
instance instAddCommGroupGraded : ∀ n : ℤ, AddCommGroup (GradedStableClasses hx₀ hy₀ n)
  | .ofNat 0 => inferInstanceAs (AddCommGroup (StableClasses hx₀ hy₀))
  | .ofNat (n + 1) => inferInstanceAs (AddCommGroup (StableClasses (trivialBase (n + 1) hx₀) hy₀))
  | .negSucc n => inferInstanceAs (AddCommGroup (StableClasses hx₀ (trivialBase (n + 1) hy₀)))

/-- **The suspension isomorphism of groups** `σ : ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` (T. tom Dieck,
*Transformation Groups*, (6.5), p. 143). -/
def gradedSuspendRightHom (n : ℤ) :
    GradedStableClasses hx₀ hy₀ n ≃+ GradedStableClasses hx₀ (trivialBase 1 hy₀) (n + 1) where
  __ := gradedSuspendRight hx₀ hy₀ n
  map_add' := match n with
    | .ofNat 0 => StableClasses.suspend_add (TrivialRep G 1)
    | .ofNat (_ + 1) => fun z w ↦ (congrArg (StableClasses.map _ _)
        (StableClasses.suspend_add (TrivialRep G 1) z w)).trans (StableClasses.map_add _ _ _ _)
    | .negSucc 0 => fun _ _ ↦ rfl
    | .negSucc (_ + 1) => StableClasses.map_add _ _

/-- **The suspension isomorphism of groups** `ω_{n+1}ᴳ(X; Y) ≅ ω_nᴳ(S¹ ∧ X; Y)` (T. tom Dieck,
*Transformation Groups*, (6.6), p. 143). -/
def gradedSuspendLeftHom (n : ℤ) :
    GradedStableClasses hx₀ hy₀ (n + 1) ≃+ GradedStableClasses (trivialBase 1 hx₀) hy₀ n where
  __ := gradedSuspendLeft hx₀ hy₀ n
  map_add' := match n with
    | .ofNat 0 => fun _ _ ↦ rfl
    | .ofNat (_ + 1) => StableClasses.map_add _ _
    | .negSucc 0 => StableClasses.suspend_add (TrivialRep G 1)
    | .negSucc (_ + 1) => fun z w ↦ (congrArg (StableClasses.map _ _)
        (StableClasses.suspend_add (TrivialRep G 1) z w)).trans (StableClasses.map_add _ _ _ _)

variable {hx₀ hy₀ hx₀' hy₀' hx₀'' hy₀''}

/-- **The homomorphism `ω_nᴳ(X; Y) → ω_nᴳ(X'; Y')`** of pointed `G`-maps `α : X' → X` and
`β : Y → Y'`. -/
def gradedMapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    ∀ n : ℤ, GradedStableClasses hx₀ hy₀ n →+ GradedStableClasses hx₀' hy₀' n
  | .ofNat 0 => StableClasses.mapHom α β
  | .ofNat (n + 1) => StableClasses.mapHom (repSmashMap hx₀' hx₀ (TrivialRep G (n + 1)) α) β
  | .negSucc n => StableClasses.mapHom α (repSmashMap hy₀ hy₀' (TrivialRep G (n + 1)) β)

theorem gradedMapHom_id (n : ℤ) : gradedMapHom (.id G x₀) (.id G y₀) n =
    AddMonoidHom.id (GradedStableClasses hx₀ hy₀ n) :=
  match n with
  | .ofNat 0 => StableClasses.mapHom_id
  | .ofNat (_ + 1) =>
    (congrArg (StableClasses.mapHom · (.id G y₀)) repSmashMap_id).trans StableClasses.mapHom_id
  | .negSucc _ =>
    (congrArg (StableClasses.mapHom (.id G x₀)) repSmashMap_id).trans StableClasses.mapHom_id

theorem gradedMapHom_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') (n : ℤ) :
    (gradedMapHom α' β' n : GradedStableClasses hx₀' hy₀' n →+ GradedStableClasses hx₀'' hy₀''
        n).comp
      (gradedMapHom α β n : GradedStableClasses hx₀ hy₀ n →+ _) =
        gradedMapHom (α.comp α') (β'.comp β) n :=
  match n with
  | .ofNat 0 => StableClasses.mapHom_comp α β α' β'
  | .ofNat (_ + 1) => (StableClasses.mapHom_comp _ β _ β').trans
      (congrArg (StableClasses.mapHom · _) (repSmashMap_comp _ _).symm)
  | .negSucc _ => (StableClasses.mapHom_comp α _ α' _).trans
      (congrArg (StableClasses.mapHom _) (repSmashMap_comp _ _).symm)

theorem gradedMapHom_congr {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') (n : ℤ) :
    (gradedMapHom α β n : GradedStableClasses hx₀ hy₀ n →+ GradedStableClasses hx₀' hy₀' n) =
      gradedMapHom α' β' n :=
  match n with
  | .ofNat 0 => StableClasses.mapHom_congr hα hβ
  | .ofNat (_ + 1) => StableClasses.mapHom_congr (repSmashMap_homotopic hα) hβ
  | .negSucc _ => StableClasses.mapHom_congr hα (repSmashMap_homotopic hβ)

end Graded

end TopComb

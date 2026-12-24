module

public import TopComb.EquivariantHomotopy.StableTheory.InducedModules
public import TopComb.EquivariantHomotopy.StableTheory.StableExact

/-!
# Restriction of stable equivariant maps to a subgroup

Let `H` be a subgroup of `G`. A pointed `G`-map `S^V ∧ X → S^V ∧ Y` is also an `H`-map; this gives
the restriction homomorphism `ω₀ᴳ(X; Y) → ω₀ᴴ(X; Y)` (`TopComb.StableClasses.resHom`). See T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 146.

For a finite group `G` a homomorphism from `ω₀ᴳ(X; Y)` to a group `ω₀ᴴ(X'; Y')` which is given by
compatible bijections `[S^V ∧ X, S^V ∧ Y]⁰_G ≅ [S^V ∧ X', S^V ∧ Y']⁰_H` for the representations `V`
of `G` is bijective (`TopComb.StableClasses.bijective_of_rep`), since each representation of `H` is
a summand of a restricted representation of `G`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] (H : Subgroup G)

/-! ### Restriction of maps and homotopies -/

section Maps

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y}

omit [TopologicalSpace X] in
/-- A base point which is fixed by `G` is fixed by `H`. -/
theorem resFix (hx₀ : ∀ g : G, g • x₀ = x₀) (h : H) : h • x₀ = x₀ := hx₀ h

/-- A pointed `G`-map, considered as a pointed `H`-map. -/
def PointedEquivariantMap.res (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantMap H X Y x₀ y₀ :=
  ⟨⟨f.1.toContinuousMap, fun h x ↦ f.1.map_smul h x⟩, f.2⟩

theorem PointedEquivariantMap.res_apply (f : PointedEquivariantMap G X Y x₀ y₀) (x : X) :
    (f.res H).1 x = f.1 x := rfl

theorem PointedEquivariantHomotopic.res {f f' : PointedEquivariantMap G X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (f.res H) (f'.res H) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨{
    toFun := K
    continuous_toFun := K.continuous
    map_zero_left := K.apply_zero
    map_one_left := K.apply_one
    prop' := fun t h x ↦ K.map_smul t h x }, hK⟩

end Maps

/-! ### Restriction of suspensions -/

section Rep

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)
  (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]

/-- The identification of the `G`-space `S^V ∧ X` with the `H`-space `S^V ∧ X`. -/
def toRes : PointedEquivariantMap H (RepSuspension G V hx₀) (RepSuspension H V (resFix H hx₀))
    Smash.base Smash.base :=
  ⟨⟨AdjunctionSpace.desc ⟨fun p ↦ Smash.mk p.1 p.2, Collapse.continuous_mk⟩
      (ContinuousMap.const _ Smash.base) (fun a ↦ Collapse.mk_of_mem a.2),
    fun h z ↦ by
      induction z using RepSuspension.induction with
      | hbase => rfl
      | hmk v x => rfl⟩, rfl⟩

/-- The inverse identification. -/
def ofRes : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀)) (RepSuspension G V hx₀)
    Smash.base Smash.base :=
  ⟨⟨AdjunctionSpace.desc ⟨fun p ↦ Smash.mk p.1 p.2, Collapse.continuous_mk⟩
      (ContinuousMap.const _ Smash.base) (fun a ↦ Collapse.mk_of_mem a.2),
    fun h z ↦ by
      induction z using RepSuspension.induction with
      | hbase => rfl
      | hmk v x => rfl⟩, rfl⟩

variable {V}

theorem toRes_mk (v : OnePoint V) (x : X) :
    (toRes H hx₀ V).1 (Smash.mk v x) = Smash.mk v x := rfl

theorem ofRes_mk (v : OnePoint V) (x : X) :
    (ofRes H hx₀ V).1 (Smash.mk v x) = Smash.mk v x := rfl

theorem toRes_ofRes (z) : (toRes H hx₀ V).1 ((ofRes H hx₀ V).1 z) = z := by
  induction z using Smash.mk_induction with
  | h v x => rfl

theorem ofRes_toRes (z) : (ofRes H hx₀ V).1 ((toRes H hx₀ V).1 z) = z := by
  induction z using Smash.mk_induction with
  | h v x => rfl

variable {hx₀ hy₀}

/-- The `H`-map `S^V ∧ X → S^V ∧ Y` of a `G`-map. -/
def resMap (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base) : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
      (RepSuspension H V (resFix H hy₀)) Smash.base Smash.base :=
  (toRes H hy₀ V).comp ((f.res H).comp (ofRes H hx₀ V))

theorem resMap_toRes (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base) (z) :
    (resMap H f).1 ((toRes H hx₀ V).1 z) = (toRes H hy₀ V).1 (f.1 z) :=
  congrArg (fun z ↦ (toRes H hy₀ V).1 (f.1 z)) (ofRes_toRes H hx₀ z)

theorem resMap_mk (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base) (v : OnePoint V) (x : X) :
    (resMap H f).1 (Smash.mk v x) = (toRes H hy₀ V).1 (f.1 (Smash.mk v x)) := rfl

/-- **Restriction to `H`** on homotopy classes, `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`. -/
def resRep : RepClasses hx₀ hy₀ V → RepClasses (resFix H hx₀) (resFix H hy₀) V :=
  Quotient.map (resMap H) fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
    ((h.res H).comp (PointedEquivariantHomotopic.refl _))

theorem resRep_mk (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base) : resRep H (.mk f) = .mk (resMap H f) := rfl

end Rep

section RealStab

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}
  {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]

theorem toRes_translate (φ : (U × V) ≃ₗ[ℝ] W) (u : U) (z : RepSuspension G V hx₀) :
    (toRes H hx₀ W).1 (translate hx₀ φ u z) =
      translate (resFix H hx₀) φ u ((toRes H hx₀ V).1 z) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [translate_base, (toRes H hx₀ W).2, (toRes H hx₀ V).2]
    exact (translate_base (resFix H hx₀) φ u).symm
  | hmk v x =>
    rw [translate_mk]
    exact (translate_mk (resFix H hx₀) φ u v x).symm

/-- Restriction is compatible with the stabilization maps. -/
theorem resRep_stabClasses (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) : resRep H (stabClasses hx₀ hy₀ φ hφ c) =
      stabClasses (resFix H hx₀) (resFix H hy₀) φ (fun h p ↦ hφ h p) (resRep H c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate (resFix H hx₀) (resFix H hy₀) φ _ _ fun u z ↦ ?_)
    obtain ⟨z, rfl⟩ : ∃ z', (toRes H hx₀ V).1 z' = z := ⟨_, toRes_ofRes H hx₀ z⟩
    rw [← toRes_translate, resMap_toRes, resMap_toRes, ← toRes_translate, stabMap_translate]

/-- Restriction is compatible with the stabilization maps of complex representations. -/
theorem resRep_stab {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [DistribMulAction G U] [DistribMulAction G V]
    [DistribMulAction G W] {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) :
    resRep H (stab φ hφ c) = stab (G := H) (hx₀ := resFix H hx₀) (hy₀ := resFix H hy₀) φ
      (fun h p ↦ hφ h p) (resRep H c) :=
  resRep_stabClasses H (φ.restrictScalars ℝ) hφ c

end RealStab

/-! ### Restriction of stable maps -/

section Stable

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

namespace StableClasses

/-- **The restriction map** `ω₀ᴳ(X; Y) → ω₀ᴴ(X; Y)` (T. tom Dieck, *Transformation Groups*,
p. 146). -/
def res : StableClasses hx₀ hy₀ → StableClasses (resFix H hx₀) (resFix H hy₀) :=
  StableClasses.lift (fun M c ↦ stableClass (V := M.Space) (resRep H c)) fun _ _ _ _ hφ c ↦
    (congrArg stableClass (resRep_stab H hφ c)).trans (stableClass_stab _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

theorem res_stableClass (c : RepClasses hx₀ hy₀ V) :
    res H (stableClass c : StableClasses hx₀ hy₀) = stableClass (resRep H c) := by
  obtain ⟨M, e, he⟩ := exists_complexModule G V
  let φ : (PUnit.{1} × V) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  rw [← stableClass_stab hφ c]
  refine (StableClasses.lift_stableClass _ _ _ _).trans ?_
  exact (congrArg stableClass (resRep_stab H hφ c)).trans (stableClass_stab _ _)

/-- The restriction of the pinch of `S^{ℂ ⊕ V}` to `H`. -/
def _root_.TopComb.Pinch.res {S : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S}
    (P : Pinch G s₀) : Pinch H s₀ where
  left := P.left.res H
  right := P.right.res H
  disj := P.disj

/-- **The restriction map is additive.** -/
theorem res_add (z w : StableClasses hx₀ hy₀) : res H (z + w) = res H z + res H w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  rw [← stableClass_toLine c, ← stableClass_toLine d, ← stableClass_add, res_stableClass,
    res_stableClass, res_stableClass]
  generalize toLine c = c
  generalize toLine d = d
  let φ : (PUnit.{1} × (TrivialLine G × M.Space)) ≃ₗ[ℂ] (TrivialLine H × M.Space) :=
    { (LinearEquiv.uniqueProd : (PUnit.{1} × (TrivialLine G × M.Space)) ≃ₗ[ℂ] _) with }
  have hφ : ∀ (h : H) p, φ (h • p) = h • φ p := fun _ _ ↦ rfl
  have hr : ∀ (r : OnePoint (TrivialRep G 1)) (p : TrivialLine G × M.Space),
      (r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im p.1⟩ : ℂ), p.2) : TrivialLine H × M.Space) :
        OnePoint (TrivialLine H × M.Space))) =
      sphereAdd (φ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}),
        r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im p.1⟩ : ℂ), p.2) : TrivialLine G × M.Space) :
          OnePoint (TrivialLine G × M.Space))) := fun r p ↦ by
    cases r <;> rfl
  rw [← stableClass_stab hφ (resRep H (c + d)), ← stableClass_stab hφ (resRep H c),
    ← stableClass_stab hφ (resRep H d), ← stableClass_add]
  refine congrArg stableClass (Eq.trans (congrArg (stab φ hφ) ?_)
    (stabClasses_pinchAddClasses (φ.restrictScalars ℝ) hφ ((complexPinch G M.Space).res H)
      (complexPinch H M.Space) (fun _ p ↦ ?_) (fun _ p ↦ ?_) (resRep H c) (resRep H d)))
  · induction c using Quotient.inductionOn with
    | h f =>
    induction d using Quotient.inductionOn with
    | h g =>
      refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
      refine (resMap_mk H _ v x).trans ?_
      rcases (complexPinch G M.Space).disj v with h | h
      · refine (congrArg _ (pinchAdd_of_left (complexPinch G M.Space) _ _ f g h x)).trans ?_
        exact (pinchAdd_of_left ((complexPinch G M.Space).res H) OnePoint.isClosed_infty
          Smash.smul_base (resMap H f) (resMap H g) h x).symm
      · refine (congrArg _ (pinchAdd_of_right (complexPinch G M.Space) _ _ f g h x)).trans ?_
        exact (pinchAdd_of_right ((complexPinch G M.Space).res H) OnePoint.isClosed_infty
          Smash.smul_base (resMap H f) (resMap H g) h x).symm
  · refine (complexPinch_left_coe H M.Space p.1 p.2).trans (Eq.trans ?_
      (congrArg (fun v ↦ sphereAdd (φ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), v))
        (complexPinch_left_coe G M.Space p.1 p.2)).symm)
    exact hr _ p
  · refine (complexPinch_right_coe H M.Space p.1 p.2).trans (Eq.trans ?_
      (congrArg (fun v ↦ sphereAdd (φ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), v))
        (complexPinch_right_coe G M.Space p.1 p.2)).symm)
    exact hr _ p

/-- **The restriction homomorphism** `ω₀ᴳ(X; Y) → ω₀ᴴ(X; Y)`. -/
def resHom : StableClasses hx₀ hy₀ →+ StableClasses (resFix H hx₀) (resFix H hy₀) :=
  AddMonoidHom.mk' (res H) (res_add H)

variable {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- Restriction is natural in both variables. -/
theorem res_map (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (z : StableClasses hx₀ hy₀) :
    res H (StableClasses.map α β z : StableClasses hx₀' hy₀') =
      StableClasses.map (α.res H) (β.res H) (res H z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, res_stableClass, res_stableClass]
  refine Eq.trans (congrArg stableClass ?_) (map_stableClass_of (V := M.Space) _ _ _).symm
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
    have h : ∀ z, (toRes H hy₀' M.Space).1 ((repSmashMap hy₀ hy₀' M.Space β).1 z) =
        (repSmashMap (resFix H hy₀) (resFix H hy₀') M.Space (β.res H)).1
          ((toRes H hy₀ M.Space).1 z) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h v y => rfl
    exact h _

end StableClasses

/-! ### Comparison of the groups for `G` and `H` -/

section Compare

variable [Finite G] {X' Y' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
  {hx₀' : ∀ h : H, h • x₀' = x₀'} [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'}
  {hy₀' : ∀ h : H, h • y₀' = y₀'}

variable {H}

/-- Each stable `H`-map is represented over the restriction of a representation of `G`. -/
theorem StableClasses.exists_restricted (z : StableClasses hx₀' hy₀') :
    ∃ (M : ComplexModule G) (c : RepClasses hx₀' hy₀' M.Space), stableClass c = z := by
  obtain ⟨U, d, rfl⟩ := exists_stableClass_eq z
  obtain ⟨V, U', φ, hφ⟩ := exists_restricted_summand (G := G) (H := H) U.Space
  exact ⟨V, stab φ hφ d, stableClass_stab hφ d⟩

/-- Two classes over the restriction of a representation `V` of `G` which represent the same stable
`H`-map become equal after suspension with a representation of `G`. -/
theorem exists_stab_eq_restricted {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    {c d : RepClasses hx₀' hy₀' V} (h : stableClass c = stableClass d) :
    ∃ U : ComplexModule G, stab (LinearEquiv.refl ℂ (U.Space × V)) (fun (_ : H) _ ↦ rfl) c =
      stab (LinearEquiv.refl ℂ (U.Space × V)) (fun (_ : H) _ ↦ rfl) d := by
  obtain ⟨U, hU⟩ := exists_stab_eq h
  obtain ⟨W, U', φ, hφ⟩ := exists_restricted_summand (G := G) (H := H) U.Space
  exact ⟨W, stab_eq_of_stab_eq hU φ hφ fun _ _ ↦ rfl⟩

/-- A map from `ω₀ᴳ(X; Y)` to `ω₀ᴴ(X'; Y')` which is given by injective maps
`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ X', S^V ∧ Y']⁰_H`, compatible with the stabilization maps, is
injective. -/
theorem StableClasses.injective_of_rep (Ψ : StableClasses hx₀ hy₀ → StableClasses hx₀' hy₀')
    (Φ : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V], RepClasses hx₀ hy₀ V → RepClasses hx₀' hy₀' V)
    (hΨ : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V] (c : RepClasses hx₀ hy₀ V),
      Ψ (stableClass c) = stableClass (Φ V c))
    (hΦ : ∀ (U V : ComplexModule G) (c : RepClasses hx₀ hy₀ V.Space),
      Φ (U.Space × V.Space) (stab (LinearEquiv.refl ℂ (U.Space × V.Space)) (fun _ _ ↦ rfl) c) =
        stab (LinearEquiv.refl ℂ (U.Space × V.Space)) (fun (_ : H) _ ↦ rfl) (Φ V.Space c))
    (hinj : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V] (c d : RepClasses hx₀ hy₀ V), Φ V c = Φ V d →
        (stableClass c : StableClasses hx₀ hy₀) = stableClass d) :
    Function.Injective Ψ := by
  intro z w h
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  rw [hΨ, hΨ] at h
  obtain ⟨U, hU⟩ := exists_stab_eq_restricted (G := G) h
  have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (U.Space × M.Space) (g • p) =
    g • LinearEquiv.refl ℂ (U.Space × M.Space) p := fun _ _ ↦ rfl
  rw [← stableClass_stab hr c, ← stableClass_stab hr d]
  exact hinj _ _ _ (by rw [hΦ, hΦ, hU])

/-- **Comparison of stable homotopy groups for `G` and `H`**: a map from `ω₀ᴳ(X; Y)` to
`ω₀ᴴ(X'; Y')` which is given by bijections `[S^V ∧ X, S^V ∧ Y]⁰_G ≅ [S^V ∧ X', S^V ∧ Y']⁰_H`,
compatible with the stabilization maps, is bijective. -/
theorem StableClasses.bijective_of_rep (Ψ : StableClasses hx₀ hy₀ → StableClasses hx₀' hy₀')
    (Φ : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V], RepClasses hx₀ hy₀ V → RepClasses hx₀' hy₀' V)
    (hΨ : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V] (c : RepClasses hx₀ hy₀ V),
      Ψ (stableClass c) = stableClass (Φ V c))
    (hΦ : ∀ (U V : ComplexModule G) (c : RepClasses hx₀ hy₀ V.Space),
      Φ (U.Space × V.Space) (stab (LinearEquiv.refl ℂ (U.Space × V.Space)) (fun _ _ ↦ rfl) c) =
        stab (LinearEquiv.refl ℂ (U.Space × V.Space)) (fun (_ : H) _ ↦ rfl) (Φ V.Space c))
    (hbij : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V],
      Function.Bijective (Φ V : RepClasses hx₀ hy₀ V → _)) :
    Function.Bijective Ψ := by
  refine ⟨injective_of_rep Ψ Φ hΨ hΦ fun V _ _ _ _ _ c d h ↦
    congrArg stableClass ((hbij V).1 h), fun z ↦ ?_⟩
  obtain ⟨M, d, rfl⟩ := exists_restricted (G := G) z
  obtain ⟨c, rfl⟩ := (hbij M.Space).2 d
  exact ⟨stableClass c, hΨ _ c⟩

end Compare

end Stable

end TopComb

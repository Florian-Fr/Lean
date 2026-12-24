module

public import TopComb.EquivariantHomotopy.AdmissibleStable.Composition
public import TopComb.EquivariantHomotopy.StableSplitting.Inflation

/-!
# Change of the group for stable groups over classes of representations

Let `φ : H → G` be a homomorphism of groups, `𝒜` a class of representations of `G` and `ℬ` a class
of representations of `H` such that `φ^*V ∈ ℬ` for each `V ∈ 𝒜`
(`𝒜 ≤ ℬ.comap φ`). For the continuous representations this holds if `φ` is continuous
(`TopComb.AdmissibleReps.continuous_le_comap`). Then a stable `G`-map is also a stable `H`-map:

* `TopComb.StableClassesOver.inflHom φ h : ω₀ᴳ(X; Y) → ω₀ᴴ(φ^*X; φ^*Y)` is the homomorphism for the
  `H`-spaces `φ^*X`, `φ^*Y` (`TopComb.Inflated`).
* `TopComb.StableClassesOver.changeHom φ h α β : ω₀ᴳ(X; Y) → ω₀ᴴ(X'; Y')` is its composition with
  the homomorphism of pointed `H`-maps `α : X' → φ^*X` and `β : φ^*Y → Y'`. These homomorphisms are
  natural, compatible with the composition of homomorphisms of groups
  (`TopComb.StableClassesOver.changeHom_changeHom`), with the composition of stable maps and with
  suspensions.
* `TopComb.StableClassesOver.resHom` is the case of spaces `X`, `Y` with actions of both groups such
  that `h • x = φ(h) • x`, for example the restriction to a subgroup (T. tom Dieck, *Transformation
  Groups*, de Gruyter, 1987, p. 146).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v v' v''

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

variable {G : Type v} [Group G] {H : Type v'} [Group H] (φ : H →* G)

/-! ### Inflation on representatives -/

section Rep

variable {X X' Y Y' Z : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ g : G, g • x₀' = x₀'} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {hy₀' : ∀ g : G, g • y₀' = y₀'} {hz₀ : ∀ g : G, g • z₀ = z₀}

/-- The map `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H` for a representation `V` of `G`, with
values in the classes for the representation `φ^*V`. -/
def inflClass (V : ComplexRep G) (c : RepClasses hx₀ hy₀ V) :
    RepClasses (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀) (V.res φ) :=
  inflRep (V := V.carrier) φ c

/-- Inflation is compatible with the stabilization maps. -/
theorem inflClass_stab {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c : RepClasses hx₀ hy₀ V) :
    inflClass φ W (stab e.toEquiv e.map_smul c) =
      stab (e.resSum φ).toEquiv (e.resSum φ).map_smul (inflClass φ V c) :=
  inflRep_stab φ e.map_smul c

/-- The projection `0 ⊕ φ^*(ℂ ⊕ V) ≅ ℂ ⊕ φ^*V`. -/
def ComplexRep.lineResIso (V : ComplexRep G) :
    ((ComplexRep.zero H).prod (((line G).prod V).res φ)).Iso ((line H).prod (V.res φ)) :=
  ⟨{ (LinearEquiv.uniqueProd : (PUnit.{1} × (TrivialLine G × V)) ≃ₗ[ℂ] _) with },
    fun _ _ ↦ rfl⟩

/-- Inflation for the representation `ℂ ⊕ V`, with values in the classes for `ℂ ⊕ φ^*V`. -/
def lineInfl (V : ComplexRep G) (c : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    RepClasses (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀)
      (TrivialLine H × Inflated φ V) :=
  stab (lineResIso φ V).toEquiv (lineResIso φ V).map_smul (inflClass φ ((line G).prod V) c)

/-- **Inflation is additive on representatives**, up to the identification of `φ^*(ℂ ⊕ V)` with
`ℂ ⊕ φ^*V`. -/
theorem lineInfl_add (V : ComplexRep G) (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    lineInfl φ V (c + d) = lineInfl φ V c + lineInfl φ V d := by
  let ψ : (PUnit.{1} × Inflated φ (TrivialLine G × V)) ≃ₗ[ℂ] (TrivialLine H × Inflated φ V) :=
    (lineResIso φ V).toEquiv
  have hψ : ∀ (h : H) p, ψ (h • p) = h • ψ p := (lineResIso φ V).map_smul
  have hr : ∀ (r : OnePoint (TrivialRep G 1)) (p : TrivialLine G × V),
      (r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im p.1⟩ : ℂ), p.2) : TrivialLine H × Inflated φ V) :
        OnePoint (TrivialLine H × Inflated φ V))) =
      sphereAdd (ψ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}),
        (r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im p.1⟩ : ℂ), p.2) : TrivialLine G × V) :
          OnePoint (TrivialLine G × V)) :
            OnePoint (Inflated φ (TrivialLine G × V)))) := fun r p ↦ by
    cases r <;> rfl
  refine Eq.trans (congrArg (stab ψ hψ) ?_)
    (stabClasses_pinchAddClasses (ψ.restrictScalars ℝ) hψ ((complexPinch G V).infl φ)
      (complexPinch H (Inflated φ V)) (fun _ p ↦ ?_) (fun _ p ↦ ?_) (inflRep φ c)
      (inflRep φ d))
  · induction c using Quotient.inductionOn with
    | h f =>
    induction d using Quotient.inductionOn with
    | h g =>
      refine congrArg PointedEquivariantHomotopyClasses.mk
        (Smash.map_ext fun (v : OnePoint (TrivialLine G × V)) (x : X) ↦ ?_)
      refine (inflMap_mk φ _ v x).trans ?_
      rcases (complexPinch G V).disj v with h | h
      · refine (congrArg _ (pinchAdd_of_left (complexPinch G V) _ _ f g h x)).trans ?_
        exact (pinchAdd_of_left ((complexPinch G V).infl φ) OnePoint.isClosed_infty
          Smash.smul_base (inflMap φ f) (inflMap φ g) h x).symm
      · refine (congrArg _ (pinchAdd_of_right (complexPinch G V) _ _ f g h x)).trans ?_
        exact (pinchAdd_of_right ((complexPinch G V).infl φ) OnePoint.isClosed_infty
          Smash.smul_base (inflMap φ f) (inflMap φ g) h x).symm
  · refine (complexPinch_left_coe H (Inflated φ V) p.1 p.2).trans (Eq.trans ?_
      (congrArg (fun v ↦ sphereAdd (ψ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), v))
        (complexPinch_left_coe G V p.1 p.2)).symm)
    exact hr _ p
  · refine (complexPinch_right_coe H (Inflated φ V) p.1 p.2).trans (Eq.trans ?_
      (congrArg (fun v ↦ sphereAdd (ψ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), v))
        (complexPinch_right_coe G V p.1 p.2)).symm)
    exact hr _ p

/-- Inflation is compatible with the maps induced by pointed `G`-maps. -/
theorem inflClass_repClassesMap (V : ComplexRep G) (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (c : RepClasses hx₀ hy₀ V) :
    inflClass φ V (repClassesMap V α β c : RepClasses hx₀' hy₀' V) =
      repClassesMap (V.res φ) (α.infl φ) (β.infl φ) (inflClass φ V c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
    have h : ∀ z : RepSuspension G V hy₀, (toInfl φ hy₀' V).1
        (Inflated.of φ ((repSmashMap hy₀ hy₀' V β).1 z)) =
        (repSmashMap (Inflated.fix (φ := φ) hy₀) (Inflated.fix (φ := φ) hy₀') (Inflated φ V)
          (β.infl φ)).1 ((toInfl φ hy₀ V).1 (Inflated.of φ z)) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h v y => rfl
    exact h _

/-- Inflation is compatible with composition. -/
theorem inflClass_composeRep (V : ComplexRep G) (d : RepClasses hy₀ hz₀ V)
    (c : RepClasses hx₀ hy₀ V) :
    inflClass φ V (composeRep d c) = composeRep (inflClass φ V d) (inflClass φ V c) := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
    exact (inflMap_toInfl φ g (f.1 (Smash.mk (v : OnePoint V) (x : X)))).symm

end Rep

/-! ### Inflation of stable maps -/

namespace StableClassesOver

section Inflation

variable {X X' Y Y' Z : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ g : G, g • x₀' = x₀'} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {hy₀' : ∀ g : G, g • y₀' = y₀'} {hz₀ : ∀ g : G, g • z₀ = z₀}
  {𝒜 𝒜' : AdmissibleReps G} {ℬ ℬ' : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap φ) {V : ComplexRep G}

/-- **The homomorphism `ω₀ᴳ(X; Y) → ω₀ᴴ(φ^*X; φ^*Y)`** of a homomorphism of groups `φ : H → G` with
`φ^*V ∈ ℬ` for `V ∈ 𝒜`. -/
def inflHom : StableClassesOver 𝒜 hx₀ hy₀ →+
    StableClassesOver ℬ (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀) :=
  liftHom (T := stableMapSystem hx₀ hy₀)
    (fun V hV (c : RepClasses hx₀ hy₀ V) ↦
      stableClassOver (V := V.res φ) (mem_comap.1 (h hV)) (inflClass φ V c))
    (fun {U V W} hV hW e (c : RepClasses hx₀ hy₀ V) ↦
      (congrArg (stableClassOver (V := W.res φ) _) (inflClass_stab φ e c)).trans
        (stableClassOver_stab (W := W.res φ) (mem_comap.1 (h hW)) (Iso.resSum φ e)
          (inflClass φ V c)))
    fun V hV (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) ↦ by
      have hV' : V.res φ ∈ ℬ := mem_comap.1 (h (right_mem (.refl _) hV))
      have key : ∀ c : RepClasses hx₀ hy₀ (TrivialLine G × V),
          (stableClassOver (V := ((line G).prod V).res φ) (mem_comap.1 (h hV))
            (inflClass φ ((line G).prod V) c) :
              StableClassesOver ℬ (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀)) =
          stableClassOver (V := (line H).prod (V.res φ)) (line_prod_mem hV') (lineInfl φ V c) :=
        fun c ↦ (stableClassOver_stab (line_prod_mem hV') (lineResIso φ V) _).symm
      refine (key (c + d)).trans (Eq.trans ?_ (congrArg₂ (· + ·) (key c) (key d)).symm)
      exact (congrArg _ (lineInfl_add φ V c d)).trans (stableClassOver_add hV' _ _)

@[simp]
theorem inflHom_stableClassOver (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) :
    inflHom φ h (stableClassOver hV c) =
      stableClassOver (V := V.res φ) (mem_comap.1 (h hV)) (inflClass φ V c) :=
  liftHom_clsOver (T := stableMapSystem hx₀ hy₀)
    (fun V hV (c : RepClasses hx₀ hy₀ V) ↦
      stableClassOver (V := V.res φ) (mem_comap.1 (h hV)) (inflClass φ V c)) _ _ hV c

/-- **Naturality of the inflation** in both variables. -/
theorem inflHom_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    inflHom φ h (mapHom α β z : StableClassesOver 𝒜 hx₀' hy₀') =
      mapHom (α.infl φ) (β.infl φ) (inflHom φ h z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [mapHom_stableClassOver, inflHom_stableClassOver, inflHom_stableClassOver,
    inflClass_repClassesMap]
  exact (mapHom_stableClassOver (V := V.res φ) _ _ _ _).symm

/-- **Inflation is compatible with the composition of stable maps.** -/
theorem inflHom_comp (z : StableClassesOver 𝒜 hy₀ hz₀) (w : StableClassesOver 𝒜 hx₀ hy₀) :
    inflHom φ h (z ⊚ₛ w) = inflHom φ h z ⊚ₛ inflHom φ h w := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep z w
  rw [comp_stableClassOver, inflHom_stableClassOver, inflHom_stableClassOver,
    inflHom_stableClassOver, inflClass_composeRep]
  exact (comp_stableClassOver (V := V.res φ) _ _ _).symm

theorem inflHom_ofMap (f : PointedEquivariantMap G X Y x₀ y₀) :
    inflHom φ h (ofMap 𝒜 hx₀ hy₀ f) = ofMap ℬ _ _ (f.infl φ) := by
  rw [ofMap, inflHom_stableClassOver, ← stableClassOver_mk_repSmashMap (V := (line G).res φ)]
  refine congrArg _ (congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ rfl))

theorem inclusion_inflHom (hℬ : ℬ ≤ ℬ') (h' : 𝒜 ≤ ℬ'.comap φ) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    inclusion hℬ (inflHom φ h z) = inflHom φ h' z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [inflHom_stableClassOver, inflHom_stableClassOver, inclusion_stableClassOver]

theorem inflHom_inclusion (h𝒜 : 𝒜' ≤ 𝒜) (h' : 𝒜' ≤ ℬ.comap φ)
    (z : StableClassesOver 𝒜' hx₀ hy₀) : inflHom φ h (inclusion h𝒜 z) = inflHom φ h' z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [inclusion_stableClassOver, inflHom_stableClassOver, inflHom_stableClassOver]

/-- Over all representations the homomorphism is the inflation `TopComb.StableClasses.infl`. -/
theorem toStableClasses_inflHom (z : StableClassesOver 𝒜 hx₀ hy₀) :
    toStableClasses ℬ _ _ (inflHom φ h z) =
      StableClasses.infl φ (toStableClasses 𝒜 hx₀ hy₀ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [inflHom_stableClassOver, toStableClasses_stableClassOver, toStableClasses_stableClassOver,
    StableClasses.infl_stableClass]
  rfl

end Inflation

end StableClassesOver

/-! ### Change of the group with maps of the spaces -/

section Change

variable {φ} {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y} {X' Y' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
  [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {hx₀' : ∀ h : H, h • x₀' = x₀'} {hy₀' : ∀ h : H, h • y₀' = y₀'}

/-- A linear isomorphism as a map of one-point compactifications. -/
def sphereEquivMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (k : V ≃ₗ[ℝ] W) : C(OnePoint V, OnePoint W) :=
  letI := k.finiteDimensional
  ⟨_, k.toContinuousLinearEquiv.toHomeomorph.onePointCongr.continuous⟩

theorem sphereEquivMap_coe {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (k : V ≃ₗ[ℝ] W) (v : V) :
    sphereEquivMap k (v : OnePoint V) = (k v : W) := rfl

theorem sphereEquivMap_infty {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (k : V ≃ₗ[ℝ] W) :
    sphereEquivMap k ∞ = ∞ := rfl

section Susp

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [DistribMulAction H B] (k : A ≃ₗ[ℝ] B) (hk : ∀ (h : H) (a : A), k (φ h • a) = h • k a)

/-- The pointed `H`-map `S^B ∧ X' → φ^*(S^A ∧ X)` of a pointed `H`-map `X' → φ^*X` and an
isomorphism `φ^*A ≅ B`. -/
def suspSource (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀)) :
    PointedEquivariantMap H (RepSuspension H B hx₀') (Inflated φ (RepSuspension G A hx₀))
      Smash.base (Inflated.of φ Smash.base) :=
  ⟨⟨smashFun (G := H) (K := G) (X' := X) hx₀' hx₀ (sphereEquivMap k.symm) α.1.toContinuousMap rfl
      α.2, fun h z ↦ by
    induction z using RepSuspension.induction with
    | hbase => exact (Inflated.fix (φ := φ) (Q := RepSuspension G A hx₀) Smash.smul_base h).symm
    | hmk b x =>
      have hb : k.symm (h • b) = φ h • k.symm b := by
        rw [LinearEquiv.symm_apply_eq, hk, LinearEquiv.apply_symm_apply]
      have hx : (show X from α.1 (h • x)) = φ h • (show X from α.1 x) := α.1.map_smul h x
      change (Smash.mk ((k.symm (h • b) : A) : OnePoint A) (show X from α.1 (h • x)) :
        RepSuspension G A hx₀) =
          φ h • Smash.mk ((k.symm b : A) : OnePoint A) (show X from α.1 x)
      rw [hb, hx]
      rfl⟩, rfl⟩

/-- The pointed `H`-map `φ^*(S^A ∧ Y) → S^B ∧ Y'` of a pointed `H`-map `φ^*Y → Y'` and an
isomorphism `φ^*A ≅ B`. -/
def suspTarget (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    PointedEquivariantMap H (Inflated φ (RepSuspension G A hy₀)) (RepSuspension H B hy₀')
      (Inflated.of φ Smash.base) Smash.base :=
  ⟨⟨smashFun (G := G) (K := H) (X := Y) hy₀ hy₀' (sphereEquivMap k) β.1.toContinuousMap rfl β.2,
    fun h (z : RepSuspension G A hy₀) ↦ by
    induction z using RepSuspension.induction with
    | hbase =>
      exact (congrArg _ (Smash.smul_base (φ h))).trans (Smash.smul_base h).symm
    | hmk a y =>
      have hy : β.1 (Inflated.of φ (φ h • y)) = h • β.1 (Inflated.of φ y) :=
        β.1.map_smul h (Inflated.of φ y)
      change (Smash.mk ((k (φ h • a) : B) : OnePoint B) (β.1 (Inflated.of φ (φ h • y))) :
        RepSuspension H B hy₀') =
          h • Smash.mk ((k a : B) : OnePoint B) (β.1 (Inflated.of φ y))
      rw [hk, hy]
      rfl⟩, rfl⟩

omit [FiniteDimensional ℝ A] in
theorem suspSource_mk (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀))
    (a : A) (x : X') : (suspSource (hx₀ := hx₀) (hx₀' := hx₀') k hk α).1
      (Smash.mk ((k a : B) : OnePoint B) x) =
        Inflated.of φ (Smash.mk (a : OnePoint A) (show X from α.1 x)) :=
  congrArg (fun a : A ↦ Inflated.of φ
    (Smash.mk (a : OnePoint A) (show X from α.1 x) : RepSuspension G A hx₀)) (k.symm_apply_apply a)

omit [FiniteDimensional ℝ B] in
theorem suspTarget_mk (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀')
    (a : A) (y : Y) : (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k hk β).1
      (Inflated.of φ (Smash.mk (a : OnePoint A) y)) =
        Smash.mk ((k a : B) : OnePoint B) (β.1 (Inflated.of φ y)) := rfl

omit [FiniteDimensional ℝ B] in
theorem suspTarget_base (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k hk β).1 (Inflated.of φ Smash.base) = Smash.base :=
  rfl

end Susp

namespace StableClassesOver

variable {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H}

variable (φ) in
/-- **The homomorphism `ω₀ᴳ(X; Y) → ω₀ᴴ(X'; Y')`** of a homomorphism `φ : H → G` and pointed
`H`-maps `α : X' → φ^*X` and `β : φ^*Y → Y'`. -/
def changeHom (h : 𝒜 ≤ ℬ.comap φ)
    (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀))
    (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver ℬ hx₀' hy₀' :=
  (mapHom α β).comp (inflHom φ h)

variable (h : 𝒜 ≤ ℬ.comap φ)
  (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀))
  (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀')

theorem changeHom_apply (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (changeHom φ h α β z : StableClassesOver ℬ hx₀' hy₀') = mapHom α β (inflHom φ h z) := rfl

/-- **The homomorphism on representatives.** Let `f : S^V ∧ X → S^V ∧ Y` be a `G`-map, `e : V ≅ W`
an isomorphism of `φ^*V` with a representation `W ∈ ℬ` and `F : S^W ∧ X' → S^W ∧ Y'` an `H`-map
with `F(e(v) ∧ x) = (e ∧ β)(f(v ∧ α(x)))`. Then the image of the class of `f` is the class
of `F`. -/
theorem changeHom_eq_of_forall {V : ComplexRep G} (hV : V ∈ 𝒜) {W : ComplexRep H} (hW : W ∈ ℬ)
    (e : V ≃ₗ[ℂ] W) (he : ∀ (h : H) (v : V), e (φ h • v) = h • e v)
    (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base)
    (F : PointedEquivariantMap H (RepSuspension H W hx₀') (RepSuspension H W hy₀') Smash.base
      Smash.base)
    (hF : ∀ (v : V) (x : X'), F.1 (Smash.mk ((e v : W) : OnePoint W) x) =
      (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') (e.restrictScalars ℝ) he β).1 (Inflated.of φ
        (f.1 (Smash.mk (v : OnePoint V) (show X from α.1 x))))) :
    (changeHom φ h α β (stableClassOver hV (.mk f)) : StableClassesOver ℬ hx₀' hy₀') =
      stableClassOver hW (.mk F) := by
  let e' : ((ComplexRep.zero H).prod (V.res φ)).Iso W :=
    ⟨(LinearEquiv.uniqueProd : (PUnit.{1} × V.res φ) ≃ₗ[ℂ] V.res φ).trans e,
      fun h p ↦ he h p.2⟩
  rw [changeHom_apply, inflHom_stableClassOver, mapHom_stableClassOver,
    ← stableClassOver_stab hW e']
  refine congrArg _ (congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate hx₀' hy₀' e'.real e'.map_smul _ fun u z ↦ ?_).symm)
  induction z using RepSuspension.induction with
  | hbase =>
    exact (congrArg F.1 (translate_base hx₀' e'.real u)).trans (F.2.trans
      ((translate_base hy₀' e'.real u).symm.trans (congrArg (translate hy₀' e'.real u)
        ((repSmashMap (Inflated.fix (φ := φ) hy₀) hy₀' (V.res φ) β).comp
          ((inflMap φ f).comp (repSmashMap hx₀' (Inflated.fix (φ := φ) hx₀) (V.res φ) α))).2.symm)))
  | hmk v x =>
    refine (congrArg F.1 (translate_mk hx₀' e'.real u v x)).trans ((hF v x).trans ?_)
    have key : ∀ w : RepSuspension G V hy₀,
        (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') (e.restrictScalars ℝ) he β).1 (Inflated.of φ w) =
          translate hy₀' e'.real u ((repSmashMap (Inflated.fix (φ := φ) hy₀) hy₀' (V.res φ) β).1
            ((toInfl φ hy₀ V).1 (Inflated.of φ w))) := fun w ↦ by
      induction w using RepSuspension.induction with
      | hbase => exact (translate_base hy₀' e'.real u).symm
      | hmk v y => exact (translate_mk hy₀' e'.real u v _).symm
    exact key _

/-! ### Naturality -/

section Natural

variable {X₁ Y₁ : Type*} [TopologicalSpace X₁] [MulAction G X₁] {x₁ : X₁} [TopologicalSpace Y₁]
  [MulAction G Y₁] {y₁ : Y₁} {X₁' Y₁' : Type*} [TopologicalSpace X₁'] [MulAction H X₁'] {x₁' : X₁'}
  [TopologicalSpace Y₁'] [MulAction H Y₁'] {y₁' : Y₁'}
  {hx₁ : ∀ g : G, g • x₁ = x₁} {hy₁ : ∀ g : G, g • y₁ = y₁}
  {hx₁' : ∀ h : H, h • x₁' = x₁'} {hy₁' : ∀ h : H, h • y₁' = y₁'}

/-- Naturality for pointed `G`-maps. -/
theorem changeHom_mapHom (γ : PointedEquivariantMap G X X₁ x₀ x₁)
    (δ : PointedEquivariantMap G Y₁ Y y₁ y₀) (z : StableClassesOver 𝒜 hx₁ hy₁) :
    (changeHom φ h α β (mapHom γ δ z : StableClassesOver 𝒜 hx₀ hy₀) :
      StableClassesOver ℬ hx₀' hy₀') =
        changeHom φ h ((γ.infl φ).comp α) (β.comp (δ.infl φ)) z := by
  rw [changeHom_apply, inflHom_mapHom, mapHom_mapHom]
  rfl

/-- Naturality for pointed `H`-maps. -/
theorem mapHom_changeHom (γ : PointedEquivariantMap H X₁' X' x₁' x₀')
    (δ : PointedEquivariantMap H Y' Y₁' y₀' y₁') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom γ δ (changeHom φ h α β z : StableClassesOver ℬ hx₀' hy₀') :
      StableClassesOver ℬ hx₁' hy₁') = changeHom φ h (α.comp γ) (δ.comp β) z := by
  rw [changeHom_apply, mapHom_mapHom]
  rfl

end Natural

/-- The homomorphisms depend only on the homotopy classes of the maps of spaces. -/
theorem changeHom_congr {α' : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀)}
    {β' : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀'}
    (hα : PointedEquivariantHomotopic α α') (hβ : PointedEquivariantHomotopic β β') :
    (changeHom φ h α β : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver ℬ hx₀' hy₀') =
      changeHom φ h α' β' := by
  rw [changeHom, mapHom_congr hα hβ, changeHom]

/-- **The identity homomorphism of `G`** induces the identity. -/
theorem changeHom_id {𝒜 : AdmissibleReps G} (h : 𝒜 ≤ 𝒜.comap (MonoidHom.id G))
    (α : PointedEquivariantMap G X (Inflated (MonoidHom.id G) X) x₀ (Inflated.of _ x₀))
    (β : PointedEquivariantMap G (Inflated (MonoidHom.id G) Y) Y (Inflated.of _ y₀) y₀)
    (hα : ∀ x, α.1 x = Inflated.of _ x) (hβ : ∀ y, β.1 (Inflated.of _ y) = y)
    (z : StableClassesOver 𝒜 hx₀ hy₀) : changeHom (MonoidHom.id G) h α β z = z := by
  induction z using stableClassOver_induction with | _ V hV c
  induction c using Quotient.inductionOn with
  | h f =>
    refine changeHom_eq_of_forall h α β hV hV (.refl ℂ _) (fun _ _ ↦ rfl) f f fun v x ↦ ?_
    have key : ∀ w : RepSuspension G V hy₀, w = (suspTarget (hy₀ := hy₀) (hy₀' := hy₀)
        ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl) β).1
          (Inflated.of (MonoidHom.id G) w) := fun w ↦ by
      induction w using RepSuspension.induction with
      | hbase => rfl
      | hmk v y => exact congrArg (Smash.mk (v : OnePoint V)) (hβ y).symm
    exact (congrArg (fun x : X ↦ f.1 (Smash.mk (v : OnePoint V) x)) (hα x).symm).trans (key _)

/-- **Composition of homomorphisms** `ψ : K → H` and `φ : H → G`: the change from `G` to `H`
followed by the change from `H` to `K` is the change along `φ ∘ ψ`. -/
theorem changeHom_changeHom {K : Type v''} [Group K] {ψ : K →* H} {𝒞 : AdmissibleReps K}
    (h' : ℬ ≤ 𝒞.comap ψ) (h'' : 𝒜 ≤ 𝒞.comap (φ.comp ψ))
    {X'' Y'' : Type*} [TopologicalSpace X''] [MulAction K X''] {x₀'' : X''} [TopologicalSpace Y'']
    [MulAction K Y''] {y₀'' : Y''} {hx₀'' : ∀ k : K, k • x₀'' = x₀''}
    {hy₀'' : ∀ k : K, k • y₀'' = y₀''}
    (α' : PointedEquivariantMap K X'' (Inflated ψ X') x₀'' (Inflated.of ψ x₀'))
    (β' : PointedEquivariantMap K (Inflated ψ Y') Y'' (Inflated.of ψ y₀') y₀'')
    (α'' : PointedEquivariantMap K X'' (Inflated (φ.comp ψ) X) x₀'' (Inflated.of _ x₀))
    (β'' : PointedEquivariantMap K (Inflated (φ.comp ψ) Y) Y'' (Inflated.of _ y₀) y₀'')
    (hα : ∀ x, (show X from α''.1 x) = α.1 (show X' from α'.1 x))
    (hβ : ∀ y : Y, β''.1 (Inflated.of _ y) = β'.1 (Inflated.of ψ (β.1 (Inflated.of φ y))))
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (changeHom ψ h' α' β' (changeHom φ h α β z : StableClassesOver ℬ hx₀' hy₀') :
      StableClassesOver 𝒞 hx₀'' hy₀'') = changeHom (φ.comp ψ) h'' α'' β'' z := by
  induction z using stableClassOver_induction with | _ V hV c
  induction c using Quotient.inductionOn with
  | h f =>
    let F : PointedEquivariantMap H (RepSuspension H (V.res φ) hx₀')
        (RepSuspension H (V.res φ) hy₀') Smash.base Smash.base :=
      (repSmashMap (Inflated.fix (φ := φ) hy₀) hy₀' (V.res φ) β).comp
        ((inflMap φ f).comp (repSmashMap hx₀' (Inflated.fix (φ := φ) hx₀) (V.res φ) α))
    let F' : PointedEquivariantMap K (RepSuspension K ((V.res φ).res ψ) hx₀'')
        (RepSuspension K ((V.res φ).res ψ) hy₀'') Smash.base Smash.base :=
      (repSmashMap (Inflated.fix (φ := ψ) hy₀') hy₀'' ((V.res φ).res ψ) β').comp
        ((inflMap ψ F).comp (repSmashMap hx₀'' (Inflated.fix (φ := ψ) hx₀') ((V.res φ).res ψ) α'))
    have hV' : V.res φ ∈ ℬ := mem_comap.1 (h hV)
    have hV'' : (V.res φ).res ψ ∈ 𝒞 := mem_comap.1 (h' hV')
    have h₁ : (changeHom φ h α β (stableClassOver hV (.mk f)) : StableClassesOver ℬ hx₀' hy₀') =
        stableClassOver hV' (.mk F) := by
      rw [changeHom_apply, inflHom_stableClassOver, mapHom_stableClassOver]
      rfl
    have h₂ : (changeHom ψ h' α' β' (stableClassOver hV' (.mk F)) :
        StableClassesOver 𝒞 hx₀'' hy₀'') = stableClassOver hV'' (.mk F') := by
      rw [changeHom_apply, inflHom_stableClassOver, mapHom_stableClassOver]
      rfl
    refine (congrArg _ h₁).trans (h₂.trans (Eq.symm ?_))
    refine changeHom_eq_of_forall h'' α'' β'' hV hV'' (.refl ℂ V) (fun _ _ ↦ rfl) f F'
      fun v x ↦ ?_
    have key : ∀ w : RepSuspension G V hy₀,
        (repSmashMap (Inflated.fix (φ := ψ) hy₀') hy₀'' ((V.res φ).res ψ) β').1
          ((toInfl ψ hy₀' (V.res φ)).1 (Inflated.of ψ
            ((repSmashMap (Inflated.fix (φ := φ) hy₀) hy₀' (V.res φ) β).1
              ((toInfl φ hy₀ V).1 (Inflated.of φ w))))) =
        (suspTarget (B := (V.res φ).res ψ) (hy₀ := hy₀) (hy₀' := hy₀'')
          ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl) β'').1
            (Inflated.of (φ.comp ψ) w) := fun w ↦ by
      induction w using RepSuspension.induction with
      | hbase => rfl
      | hmk v y =>
        exact congrArg (Smash.mk (((show (V.res φ).res ψ from v) : OnePoint ((V.res φ).res ψ))))
          (hβ y).symm
    exact (key _).trans (congrArg (fun x : X ↦ (suspTarget (B := (V.res φ).res ψ) (hy₀ := hy₀)
      (hy₀' := hy₀'') ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl) β'').1
        (Inflated.of (φ.comp ψ) (f.1 (Smash.mk (v : OnePoint V) x)))) (hα x).symm)

/-- **Change of the group is compatible with suspensions**: for an isomorphism `k : φ^*A ≅ B` of
real representations the square with `σ_A` and `σ_B` commutes. -/
theorem suspendHom_changeHom {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [DistribMulAction H B] (k : A ≃ₗ[ℝ] B)
    (hk : ∀ (h : H) (a : A), k (φ h • a) = h • k a) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    suspendHom B (changeHom φ h α β z : StableClassesOver ℬ hx₀' hy₀') =
      changeHom φ h (suspSource k hk α) (suspTarget k hk β) (suspendHom A z) := by
  induction z using stableClassOver_induction with | _ V hV c
  induction c using Quotient.inductionOn with
  | h f =>
    let F : PointedEquivariantMap H (RepSuspension H (V.res φ) hx₀')
        (RepSuspension H (V.res φ) hy₀') Smash.base Smash.base :=
      (repSmashMap (Inflated.fix (φ := φ) hy₀) hy₀' (V.res φ) β).comp
        ((inflMap φ f).comp (repSmashMap hx₀' (Inflated.fix (φ := φ) hx₀) (V.res φ) α))
    have hV' : V.res φ ∈ ℬ := mem_comap.1 (h hV)
    have h₁ : (changeHom φ h α β (stableClassOver hV (.mk f)) : StableClassesOver ℬ hx₀' hy₀') =
        stableClassOver hV' (.mk F) := by
      rw [changeHom_apply, inflHom_stableClassOver, mapHom_stableClassOver]
      rfl
    refine (congrArg (suspendHom B) h₁).trans ((suspendHom_stableClassOver B hV' _).trans ?_)
    refine Eq.trans ?_ (congrArg (changeHom φ h (suspSource k hk α) (suspTarget k hk β))
      (suspendHom_stableClassOver A hV (.mk f))).symm
    refine (changeHom_eq_of_forall h _ _ hV hV' (.refl ℂ V) (fun _ _ ↦ rfl) (suspendMap A f)
      (suspendMap B F) fun v y ↦ ?_).symm
    have key : ∀ (a : A) (w : RepSuspension G V hy₀),
        (suspTarget (B := V.res φ) (hy₀ := suspBase A hy₀) (hy₀' := suspBase B hy₀')
          ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl) (suspTarget k hk β)).1
            (Inflated.of φ (insertPoint hy₀ a w)) =
          insertPoint hy₀' (k a) ((repSmashMap (Inflated.fix (φ := φ) hy₀) hy₀' (V.res φ) β).1
            ((toInfl φ hy₀ V).1 (Inflated.of φ w))) := fun a w ↦ by
      induction w using RepSuspension.induction with
      | hbase =>
        refine Eq.trans ?_ (insertPoint_base (V := V.res φ) hy₀' (k a)).symm
        rw [insertPoint_base]
        rfl
      | hmk v y =>
        refine Eq.trans ?_ (insertPoint_mk (V := V.res φ) hy₀' (k a) v _).symm
        rw [insertPoint_mk]
        rfl
    induction y using RepSuspension.induction with
    | hbase =>
      refine (congrArg (suspendMap B F).1 (Smash.mk_right _)).trans ((suspendMap B F).2.trans ?_)
      refine (congrArg (suspTarget (B := V.res φ) (hy₀ := suspBase A hy₀)
        (hy₀' := suspBase B hy₀') ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl)
          (suspTarget k hk β)).1 ((congrArg (suspendMap A f).1
            (Smash.mk_right (v : OnePoint V))).trans (suspendMap A f).2)).symm
    | hmk b x =>
      obtain ⟨a, rfl⟩ := k.surjective b
      refine (congrArg (suspendMap B F).1 (insertPoint_mk (V := V.res φ) hx₀' (k a) v x).symm).trans
        ((suspendMap_insertPoint F (k a) _).trans ((key a _).symm.trans ?_))
      refine congrArg (suspTarget (B := V.res φ) (hy₀ := suspBase A hy₀)
        (hy₀' := suspBase B hy₀') ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl)
          (suspTarget k hk β)).1 ((suspendMap_insertPoint f a _).symm.trans
            (congrArg (suspendMap A f).1 ((insertPoint_mk hx₀ a v _).trans
              (congrArg (Smash.mk (v : OnePoint V)) (suspSource_mk k hk α a x).symm))))

end StableClassesOver

end Change

end TopComb

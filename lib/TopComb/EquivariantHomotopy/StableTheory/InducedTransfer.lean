module

public import TopComb.EquivariantHomotopy.StableTheory.OrbitCollapse

/-!
# The transfer for maps into an induced space

Let `H` be a subgroup of a finite group `G`, `X` a pointed `G`-space and `Y` a pointed `H`-space.
The `H`-map `p : G₊ ∧_H Y → Y`, `p[g, y] = gy` for `g ∈ H` and `p[g, y] = *` otherwise
(`TopComb.inducedProjection`), gives the map
`[S^V ∧ X, S^V ∧ (G₊ ∧_H Y)]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`, restriction to `H` followed by `p`
(`TopComb.projectedRep`). In the other direction the collapse of the sphere of a representation `A`
onto a ball about a point with isotropy group `H` gives the map
`[S^V ∧ X, S^V ∧ Y]⁰_H → [S^{A ⊕ V} ∧ X, S^{A ⊕ V} ∧ (G₊ ∧_H Y)]⁰_G` (`TopComb.transferRep`). Both
compositions are stabilization maps (`TopComb.projectedRep_transferRep`,
`TopComb.transferRep_projectedRep`). See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
pp. 148–149.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G}
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y] {y₀ : Y}

/-! ### The projection of an induced space -/

section Projection

open Classical in
/-- The function `(g, y) ↦ gy` for `g ∈ H`, and `(g, y) ↦ y₀` otherwise. -/
def projectionAux (y₀ : Y) (g : G) (y : Y) : Y :=
  if h : g ∈ H then (⟨g, h⟩ : H) • y else y₀

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace Y]
  [ContinuousConstSMul (↥H) Y] in
theorem projectionAux_of_mem (y₀ : Y) (h : H) (y : Y) :
    projectionAux (H := H) y₀ (h : G) y = h • y := dite_eq_left h.2

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace Y]
  [ContinuousConstSMul (↥H) Y] in
theorem projectionAux_of_notMem (y₀ : Y) {g : G} (h : g ∉ H) (y : Y) :
    projectionAux (H := H) y₀ g y = y₀ := dite_eq_right h

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace Y]
  [ContinuousConstSMul (↥H) Y] in
theorem projectionAux_mul (y₀ : Y) (g : G) (h : H) (y : Y) :
    projectionAux (H := H) y₀ (g * h) y = projectionAux (H := H) y₀ g (h • y) := by
  by_cases hg : g ∈ H
  · refine (projectionAux_of_mem y₀ (⟨g, hg⟩ * h) y).trans ?_
    exact (mul_smul _ h y).trans (projectionAux_of_mem y₀ ⟨g, hg⟩ (h • y)).symm
  · rw [projectionAux_of_notMem y₀ hg,
      projectionAux_of_notMem y₀ fun h' ↦ hg ((H.mul_mem_cancel_right h.2).1 h')]

theorem continuous_projectionAux (y₀ : Y) :
    Continuous fun p : G × Y ↦ projectionAux (H := H) y₀ p.1 p.2 := by
  refine continuous_prod_of_discrete_left.2 fun g ↦ ?_
  by_cases hg : g ∈ H
  · exact (continuous_const_smul (⟨g, hg⟩ : H)).congr fun y ↦
      (projectionAux_of_mem y₀ ⟨g, hg⟩ y).symm
  · exact continuous_const.congr fun y ↦ (projectionAux_of_notMem y₀ hg y).symm

variable (hy₀ : ∀ h : H, h • y₀ = y₀)

/-- The map `G ×_H Y → Y`, `[g, y] ↦ gy` for `g ∈ H`, and `[g, y] ↦ y₀` otherwise. -/
def projectionMap (y₀ : Y) : C(TwistedProduct H Y, Y) :=
  ⟨TwistedProduct.lift (projectionAux (H := H) y₀) (projectionAux_mul y₀),
    TwistedProduct.continuous_lift (continuous_projectionAux y₀)⟩

theorem projectionMap_mk (y₀ : Y) (g : G) (y : Y) :
    projectionMap (H := H) y₀ (TwistedProduct.mk g y) = projectionAux (H := H) y₀ g y :=
  TwistedProduct.lift_mk (projectionAux (H := H) y₀) (projectionAux_mul y₀) g y

include hy₀ in
theorem projectionMap_of_mem (a : (basepointOrbit (H := H) y₀ : Set (TwistedProduct H Y))) :
    projectionMap (H := H) y₀ a = y₀ := by
  obtain ⟨_, g, rfl⟩ := a
  refine (projectionMap_mk y₀ g y₀).trans ?_
  by_cases hg : g ∈ H
  · exact (projectionAux_of_mem y₀ ⟨g, hg⟩ y₀).trans (hy₀ _)
  · exact projectionAux_of_notMem y₀ hg y₀

/-- The map `p : G₊ ∧_H Y → Y`, `[g, y] ↦ gy` for `g ∈ H`, and `[g, y] ↦ *` otherwise. -/
def projectionFun : C(PointedInduced (H := H) y₀, Y) :=
  AdjunctionSpace.desc (projectionMap (H := H) y₀) (ContinuousMap.const _ y₀)
    (projectionMap_of_mem hy₀)

theorem projectionFun_mk (g : G) (y : Y) :
    projectionFun hy₀ (PointedInduced.mk g y) = projectionAux (H := H) y₀ g y :=
  projectionMap_mk y₀ g y

/-- **The `H`-map** `p : G₊ ∧_H Y → Y`, `p[g, y] = gy` for `g ∈ H` and `p[g, y] = *` otherwise
(T. tom Dieck, *Transformation Groups*, p. 148). -/
def inducedProjection :
    PointedEquivariantMap H (PointedInduced (H := H) y₀) Y PointedInduced.base y₀ :=
  ⟨⟨projectionFun hy₀, fun h z ↦ by
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g y =>
        refine (congrArg (projectionFun hy₀) (PointedInduced.smul_mk (h : G) g y)).trans ?_
        refine (projectionFun_mk hy₀ _ y).trans
          (Eq.trans ?_ (congrArg (h • ·) (projectionFun_mk hy₀ g y)).symm)
        by_cases hg : g ∈ H
        · refine (projectionAux_of_mem y₀ (h * ⟨g, hg⟩) y).trans ?_
          exact (mul_smul h _ y).trans
            (congrArg (h • ·) (projectionAux_of_mem y₀ ⟨g, hg⟩ y)).symm
        · refine (projectionAux_of_notMem y₀
            (fun h' ↦ hg ((H.mul_mem_cancel_left h.2).1 h')) y).trans ?_
          exact ((congrArg (h • ·) (projectionAux_of_notMem y₀ hg y)).trans (hy₀ h)).symm
    | hpt =>
      exact (congrArg (projectionFun hy₀) (PointedInduced.smul_base (h : G))).trans
        (hy₀ h).symm⟩, rfl⟩

theorem inducedProjection_mk_of_mem (h : H) (y : Y) :
    (inducedProjection hy₀).1 (PointedInduced.mk (h : G) y) = h • y :=
  (projectionFun_mk hy₀ _ y).trans (projectionAux_of_mem y₀ h y)

theorem inducedProjection_mk_of_notMem {g : G} (hg : g ∉ H) (y : Y) :
    (inducedProjection hy₀).1 (PointedInduced.mk g y) = y₀ :=
  (projectionFun_mk hy₀ _ y).trans (projectionAux_of_notMem y₀ hg y)

theorem inducedProjection_inducedUnit (y : Y) :
    (inducedProjection hy₀).1 ((inducedUnit (H := H) y₀).1 y) = y :=
  (inducedProjection_mk_of_mem hy₀ 1 y).trans (one_smul H y)

/-- `p(g i(y)) = *` for `g ∉ H`. -/
theorem inducedProjection_smul_inducedUnit {g : G} (hg : g ∉ H) (y : Y) :
    (inducedProjection hy₀).1 (g • (inducedUnit (H := H) y₀).1 y) = y₀ := by
  refine (congrArg (inducedProjection hy₀).1 (PointedInduced.smul_mk g 1 y)).trans ?_
  rw [mul_one]
  exact inducedProjection_mk_of_notMem hy₀ hg y

end Projection

/-! ### The projection and the unit on suspensions -/

section Suspension

variable (hy₀ : ∀ h : H, h • y₀ = y₀) (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]

/-- The `H`-map `p : S^V ∧ (G₊ ∧_H Y) → S^V ∧ Y`. -/
def smashProjection : PointedEquivariantMap H
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) (RepSuspension H V hy₀)
      Smash.base Smash.base :=
  (repSmashMap (resFix H PointedInduced.smul_base) hy₀ V (inducedProjection hy₀)).comp
    (toRes H PointedInduced.smul_base V)

theorem smashProjection_mk (v : OnePoint V) (z : PointedInduced (H := H) y₀) :
    (smashProjection hy₀ V).1 (Smash.mk v z) = Smash.mk v ((inducedProjection hy₀).1 z) := rfl

theorem smashProjection_smashInducedUnit (z : RepSuspension H V hy₀) :
    (smashProjection hy₀ V).1 ((smashInducedUnit hy₀ V).1 z) = z := by
  induction z using Smash.mk_induction with
  | h v y => exact congrArg (Smash.mk v) (inducedProjection_inducedUnit hy₀ y)

theorem smashProjection_smul_smashInducedUnit {g : G} (hg : g ∉ H) (z : RepSuspension H V hy₀) :
    (smashProjection hy₀ V).1 (g • (smashInducedUnit hy₀ V).1 z) = Smash.base := by
  induction z using Smash.mk_induction with
  | h v y =>
    exact (congrArg (Smash.mk (g • v)) (inducedProjection_smul_inducedUnit hy₀ hg y)).trans
      (Smash.mk_right _)

end Suspension

/-! ### Restriction followed by the projection -/

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}
  {hy₀ : ∀ h : H, h • y₀ = y₀}

/-- The map `[S^V ∧ X, S^V ∧ (G₊ ∧_H Y)]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`: restriction to `H` followed by
composition with `p`. -/
def projectedRep (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    RepClasses (resFix H hx₀) hy₀ V :=
  repClassesMap V (.id H x₀) (inducedProjection hy₀) (resRep H c)

/-- The map `p ∘ res F : S^V ∧ X → S^V ∧ Y`. -/
def projectedMap {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]
    (F : PointedEquivariantMap G (RepSuspension G V hx₀)
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base) :
    PointedEquivariantMap H (RepSuspension H V (resFix H hx₀)) (RepSuspension H V hy₀)
      Smash.base Smash.base :=
  (smashProjection hy₀ V).comp ((F.res H).comp (ofRes H hx₀ V))

theorem projectedRep_mk {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]
    (F : PointedEquivariantMap G (RepSuspension G V hx₀)
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base) :
    (projectedRep V (.mk F) : RepClasses (resFix H hx₀) hy₀ V) = .mk (projectedMap F) :=
  congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun _ _ ↦ rfl)

/-! ### The transfer -/

section Transfer

variable {A V W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G A] [DistribMulAction G V] [DistribMulAction G W]
  (P : CollapseMap H (∞ : OnePoint A)) (φ : (A × V) ≃ₗ[ℝ] W)
  (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The `H`-map `id ∧ if : S^A ∧ (S^V ∧ X) → S^A ∧ (S^V ∧ (G₊ ∧_H Y))` of an `H`-map
`f : S^V ∧ X → S^V ∧ Y`. -/
def transferInput (f : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
    (RepSuspension H V hy₀) Smash.base Smash.base) :
    PointedEquivariantMap H (RepSuspension H A (resFix H (Smash.smul_base (hx₀ :=
      (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)) (hy₀ := hx₀))))
      (RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base
        Smash.base :=
  (ofRes H Smash.smul_base A).comp (repSmashMap _ (resFix H Smash.smul_base) A
    ((smashInducedUnit hy₀ V).comp (f.comp (toRes H hx₀ V))))

omit [ContinuousConstSMul (↥H) Y] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] in
theorem transferInput_mk (f : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
    (RepSuspension H V hy₀) Smash.base Smash.base) (a : OnePoint A) (z : RepSuspension G V hx₀) :
    (transferInput (A := A) f).1 (Smash.mk a z) =
      Smash.mk a ((smashInducedUnit hy₀ V).1 (f.1 ((toRes H hx₀ V).1 z))) := rfl

variable [Finite G] [ContinuousConstSMul G X] [ContinuousConstSMul G A] [ContinuousConstSMul G V]

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Finite G] in
theorem continuousConstSMul_repSuspension₂ {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀) :
    ContinuousConstSMul G (RepSuspension₂ G A V hz₀) :=
  have := continuousSMul_repSuspension V hz₀
  have := continuousSMul_repSuspension A (Smash.smul_base (hx₀ :=
      (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)) (hy₀ := hz₀))
  inferInstance

/-- The `G`-map `S^A ∧ (S^V ∧ X) → S^A ∧ (S^V ∧ (G₊ ∧_H Y))` given by the transfer of an `H`-map
`f : S^V ∧ X → S^V ∧ Y`: `a ∧ z ↦ ga' ∧ g i(f(g⁻¹z))`, `a' = q(g⁻¹a)`, for `a ∈ g K`, and
`a ∧ z ↦ *` if `a` is in no set `g K`. -/
def transferMap₂ (f : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
    (RepSuspension H V hy₀) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension₂ G A V hx₀)
      (RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base
        Smash.base :=
  have := continuousConstSMul_onePoint (G := G) A
  have := continuousSMul_repSuspension V hx₀
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  P.transfer onePoint_smul_infty Smash.smul_base Smash.smul_base (transferInput f)

/-- **The transfer** of an `H`-map `f : S^V ∧ X → S^V ∧ Y`, a `G`-map
`S^W ∧ X → S^W ∧ (G₊ ∧_H Y)`, `W ≅ A ⊕ V`. -/
def transferMap (f : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
    (RepSuspension H V hy₀) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G W hx₀)
      (RepSuspension G W (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  (sphereSumMap _ φ hφ).comp ((transferMap₂ P f).comp (sphereSumInv hx₀ φ hφ))

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem transferMap₂_homotopic {f f' : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
    (RepSuspension H V hy₀) Smash.base Smash.base} (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (transferMap₂ (hx₀ := hx₀) P f) (transferMap₂ P f') := by
  have := continuousConstSMul_onePoint (G := G) A
  have := continuousSMul_repSuspension V hx₀
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  exact P.transfer_homotopic _ _ _ ((PointedEquivariantHomotopic.refl _).comp
    (repSmashMap_homotopic ((PointedEquivariantHomotopic.refl _).comp (h.comp (.refl _)))))

/-- The transfer on homotopy classes. -/
def transferRep : RepClasses (resFix H hx₀) hy₀ V →
    RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) W :=
  Quotient.map (transferMap P φ hφ) fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
    ((transferMap₂_homotopic P h).comp (PointedEquivariantHomotopic.refl _))

/-! ### The projection of the transfer -/

section ProjectionTransfer

variable (hy₀) (A V) in
/-- The `H`-map `id ∧ id ∧ p : S^A ∧ (S^V ∧ (G₊ ∧_H Y)) → S^A ∧ (S^V ∧ Y)`. -/
def smashProjection₂ : PointedEquivariantMap H
    (RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀)))
    (RepSuspension₂ H A V hy₀) Smash.base Smash.base :=
  (repSmashMap (resFix H Smash.smul_base) Smash.smul_base A (smashProjection hy₀ V)).comp
    (toRes H Smash.smul_base A)

omit [Finite G] [ContinuousConstSMul G A] [ContinuousConstSMul G V] in
theorem smashProjection_sphereSum
    (z : RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
    (smashProjection hy₀ W).1 (sphereSumHomeomorph PointedInduced.smul_base φ z) =
      sphereSumHomeomorph hy₀ φ ((smashProjection₂ hy₀ A V).1 z) := by
  induction z using Smash.mk_induction with
  | h a z =>
    induction z using Smash.mk_induction with
    | h v y =>
      refine (congrArg (smashProjection hy₀ W).1 (sphereSumHomeomorph_mk _ φ a v y)).trans ?_
      exact (sphereSumHomeomorph_mk hy₀ φ a v _).symm

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] [ContinuousConstSMul G X]
  [ContinuousConstSMul G A] [ContinuousConstSMul G V] in
theorem ofRes_sphereSum (a : OnePoint A) (z : RepSuspension H V (resFix H hx₀)) :
    (ofRes H hx₀ W).1 (sphereSumHomeomorph (resFix H hx₀) φ (Smash.mk a z)) =
      sphereSumHomeomorph hx₀ φ (Smash.mk a ((ofRes H hx₀ V).1 z)) := by
  induction z using Smash.mk_induction with
  | h v x =>
    refine (congrArg (ofRes H hx₀ W).1 (sphereSumHomeomorph_mk (resFix H hx₀) φ a v x)).trans ?_
    exact (sphereSumHomeomorph_mk hx₀ φ a v x).symm

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smashProjection₂_transferMap₂ (f : PointedEquivariantMap H
    (RepSuspension H V (resFix H hx₀)) (RepSuspension H V hy₀) Smash.base Smash.base)
    (a : OnePoint A) (z : RepSuspension G V hx₀) :
    (smashProjection₂ hy₀ A V).1 ((transferMap₂ P f).1 (Smash.mk a z)) =
      Smash.mk (P.map.1 a) (f.1 ((toRes H hx₀ V).1 z)) := by
  have := continuousConstSMul_onePoint (G := G) A
  have := continuousSMul_repSuspension V hx₀
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  refine (P.comp_transfer_mk _ _ _ (transferInput f) (smashProjection₂ hy₀ A V).1
    (smashProjection₂ hy₀ A V).2 (fun g hg w ↦ ?_) a z).trans ?_
  · induction w using Smash.mk_induction with
    | h a z =>
      exact (congrArg (Smash.mk (g • a)) (smashProjection_smul_smashInducedUnit hy₀ V hg _)).trans
        (Smash.mk_right _)
  · exact congrArg (Smash.mk (P.map.1 a)) (smashProjection_smashInducedUnit hy₀ V _)

/-- The composition of the transfer of `f` with restriction and the projection `p` is `q ∧ f`. -/
theorem projectedMap_transferMap (f : PointedEquivariantMap H (RepSuspension H V (resFix H hx₀))
    (RepSuspension H V hy₀) Smash.base Smash.base) :
    projectedMap (hx₀ := hx₀) (hy₀ := hy₀) (transferMap (hx₀ := hx₀) P φ hφ f) =
      (sphereSumMap hy₀ φ fun h p ↦ hφ h p).comp
        ((smashLeft onePoint_smul_infty onePoint_smul_infty Smash.smul_base P.map).comp
          ((repSmashMap Smash.smul_base Smash.smul_base A f).comp
            (sphereSumInv (resFix H hx₀) φ fun h p ↦ hφ h p))) := by
  refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := (sphereSumHomeomorph (resFix H hx₀) φ).surjective w
  induction z using Smash.mk_induction with
  | h a z =>
    have h1 : (sphereSumInv (resFix H hx₀) φ fun (h : H) p ↦ hφ h p).1
        (sphereSumHomeomorph (resFix H hx₀) φ (Smash.mk a z)) = Smash.mk a z :=
      Homeomorph.symm_apply_apply _ _
    have h2 : (sphereSumInv hx₀ φ hφ).1 ((ofRes H hx₀ W).1
        (sphereSumHomeomorph (resFix H hx₀) φ (Smash.mk a z))) =
          Smash.mk a ((ofRes H hx₀ V).1 z) :=
      (congrArg _ (ofRes_sphereSum φ a z)).trans (Homeomorph.symm_apply_apply _ _)
    refine (congrArg (fun u ↦ (smashProjection hy₀ W).1 (sphereSumHomeomorph
      PointedInduced.smul_base φ ((transferMap₂ P f).1 u))) h2).trans ?_
    refine Eq.trans ?_ (congrArg (fun u ↦ sphereSumHomeomorph hy₀ φ
      ((smashLeft onePoint_smul_infty onePoint_smul_infty Smash.smul_base P.map).1
        ((repSmashMap Smash.smul_base Smash.smul_base A f).1 u))) h1).symm
    refine (smashProjection_sphereSum φ _).trans (congrArg (sphereSumHomeomorph hy₀ φ) ?_)
    refine (smashProjection₂_transferMap₂ P f a _).trans ?_
    exact congrArg (fun z ↦ Smash.mk (P.map.1 a) (f.1 z)) (toRes_ofRes H hx₀ z)

variable {P} (hP : PointedEquivariantHomotopic P.map (.id H ∞))

include hP in
/-- **The transfer followed by restriction and projection is the stabilization map.** -/
theorem projectedRep_transferRep (c : RepClasses (resFix H hx₀) hy₀ V) :
    projectedRep W (transferRep (hx₀ := hx₀) P φ hφ c) =
      stabClasses (resFix H hx₀) hy₀ φ (fun h p ↦ hφ h p) c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine (projectedRep_mk _).trans ((congrArg PointedEquivariantHomotopyClasses.mk
      (projectedMap_transferMap P φ hφ f)).trans (Quotient.sound ?_))
    refine (PointedEquivariantHomotopic.refl _).comp ?_
    have h1 := (smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty
      (Smash.smul_base : ∀ h : H, h • (Smash.base : RepSuspension H V hy₀) = Smash.base) hP).comp
        (.refl ((repSmashMap Smash.smul_base Smash.smul_base A f).comp
            (sphereSumInv (resFix H hx₀) φ fun h p ↦ hφ h p)))
    have h2 : (smashLeft onePoint_smul_infty onePoint_smul_infty (Smash.smul_base : ∀ h : H,
        h • (Smash.base : RepSuspension H V hy₀) = Smash.base) (.id H (∞ : OnePoint A))) =
          .id H Smash.base := Smash.map_ext fun _ _ ↦ rfl
    rw [h2] at h1
    exact h1

end ProjectionTransfer

/-! ### The transfer of the projection -/

section TransferProjection

variable (A V) in
/-- The `H`-map `id ∧ ip : S^A ∧ (S^V ∧ (G₊ ∧_H Y)) → S^A ∧ (S^V ∧ (G₊ ∧_H Y))`. -/
def unitProjection (hy₀ : ∀ h : H, h • y₀ = y₀) : PointedEquivariantMap H
    (RepSuspension H A (resFix H (Smash.smul_base (hx₀ :=
      (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞))
        (hy₀ := PointedInduced.smul_base (H := H) (x₀ := y₀)))))
    (RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  (ofRes H Smash.smul_base A).comp (repSmashMap _ (resFix H Smash.smul_base) A
    ((smashInducedUnit hy₀ V).comp (smashProjection hy₀ V)))

/-- The transfer `E` of `id ∧ ip`. -/
def transferUnit (hy₀ : ∀ h : H, h • y₀ = y₀) : PointedEquivariantMap G
    (RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀)))
    (RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  have := continuousConstSMul_onePoint (G := G) A
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousSMul_repSuspension V (PointedInduced.smul_base (H := H) (x₀ := y₀))
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  P.transfer onePoint_smul_infty Smash.smul_base Smash.smul_base (unitProjection A V hy₀)

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- `E(a ∧ v ∧ [e, y]) = q(a) ∧ v ∧ [e, y]`. -/
theorem transferUnit_mk (a : OnePoint A) (v : OnePoint V) (y : Y) :
    (transferUnit P hy₀).1 (Smash.mk a (Smash.mk v (PointedInduced.mk (1 : G) y))) =
      Smash.mk (P.map.1 a) (Smash.mk v (PointedInduced.mk (1 : G) y)) := by
  have := continuousConstSMul_onePoint (G := G) A
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousSMul_repSuspension V (PointedInduced.smul_base (H := H) (x₀ := y₀))
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  refine (P.transfer_mk_of_forall _ _ _ (unitProjection A V hy₀) _ (fun g hg b ↦ ?_) a).trans ?_
  · have h1 : (smashProjection hy₀ V).1 (g • (smashInducedUnit hy₀ V).1 (Smash.mk v y)) =
        Smash.base := smashProjection_smul_smashInducedUnit hy₀ V hg _
    refine (congrArg (fun z ↦ (Smash.mk b ((smashInducedUnit hy₀ V).1 z) :
      RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀)))) h1).trans ?_
    exact (congrArg (Smash.mk b) (smashInducedUnit hy₀ V).2).trans (Smash.mk_right b)
  · have h1 : (smashProjection hy₀ V).1 ((smashInducedUnit hy₀ V).1 (Smash.mk v y)) =
        Smash.mk v y := smashProjection_smashInducedUnit hy₀ V _
    exact congrArg (fun z ↦ (Smash.mk (P.map.1 a) ((smashInducedUnit hy₀ V).1 z) :
      RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀)))) h1

variable {P} (hP : PointedEquivariantHomotopic P.map (.id H ∞))

include hP in
/-- The transfer of `id ∧ ip` is homotopic to the identity. -/
theorem transferUnit_homotopic :
    PointedEquivariantHomotopic (transferUnit (A := A) (V := V) P hy₀) (.id G Smash.base) := by
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  let φ : (A × V) ≃ₗ[ℝ] (A × V) := .refl ℝ (A × V)
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  let B := RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))
  let Θ : PointedEquivariantMap G _ B Smash.base Smash.base := sphereSumInv _ φ hφ
  let L : PointedEquivariantMap H B B Smash.base Smash.base :=
    (ofRes H Smash.smul_base A).comp ((smashLeft onePoint_smul_infty onePoint_smul_infty
      (resFix H Smash.smul_base) P.map).comp (toRes H Smash.smul_base A))
  have hL : PointedEquivariantHomotopic L (.id H Smash.base) := by
    have h1 := (PointedEquivariantHomotopic.refl (ofRes H Smash.smul_base A)).comp
      ((smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty
        (resFix H (Smash.smul_base (hx₀ := (onePoint_smul_infty : ∀ g : G,
          g • (∞ : OnePoint V) = ∞)) (hy₀ := PointedInduced.smul_base (H := H) (x₀ := y₀))))
              hP).comp
            (.refl (toRes H Smash.smul_base A)))
    refine h1.trans ?_
    have h2 : (ofRes H Smash.smul_base A).comp ((smashLeft onePoint_smul_infty onePoint_smul_infty
      (resFix H (Smash.smul_base (hx₀ := (onePoint_smul_infty : ∀ g : G,
          g • (∞ : OnePoint V) = ∞)) (hy₀ := PointedInduced.smul_base (H := H) (x₀ := y₀))))
            (.id H (∞ : OnePoint A))).comp (toRes H Smash.smul_base A)) = .id H Smash.base := by
      refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
      induction z using Smash.mk_induction with
      | h a z => rfl
    exact h2 ▸ .refl _
  have h1 : inducedRestrict (B := B) hy₀ (A × V) (.mk ((transferUnit P hy₀).comp Θ)) =
      inducedRestrict (B := B) hy₀ (A × V) (.mk Θ) := by
    refine Quotient.sound ?_
    have h2 : (((transferUnit P hy₀).comp Θ).res H).comp (smashInducedUnit hy₀ (A × V)) =
        L.comp ((Θ.res H).comp (smashInducedUnit hy₀ (A × V))) := by
      refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
      obtain ⟨z, rfl⟩ := (sphereSumHomeomorph hy₀ φ).surjective w
      induction z using Smash.mk_induction with
      | h a z =>
        induction z using Smash.mk_induction with
        | h v y =>
          have h3 : Θ.1 ((smashInducedUnit hy₀ (A × V)).1 (sphereSumHomeomorph hy₀ φ
              (Smash.mk a (Smash.mk v y)))) =
                Smash.mk a (Smash.mk v (PointedInduced.mk (1 : G) y)) := by
            refine (Homeomorph.symm_apply_eq _).2 ?_
            refine (congrArg (smashInducedUnit hy₀ (A × V)).1
                (sphereSumHomeomorph_mk hy₀ φ a v y)).trans
              ?_
            exact (sphereSumHomeomorph_mk _ φ a v _).symm
          refine (congrArg (transferUnit P hy₀).1 h3).trans ?_
          refine Eq.trans ?_ (congrArg L.1 h3).symm
          exact transferUnit_mk P a v y
    change PointedEquivariantHomotopic (((transferUnit P hy₀).comp Θ).res H |>.comp
      (smashInducedUnit hy₀ (A × V))) ((Θ.res H).comp (smashInducedUnit hy₀ (A × V)))
    rw [h2]
    exact hL.comp (.refl ((Θ.res H).comp (smashInducedUnit hy₀ (A × V))))
  have h2 : PointedEquivariantHomotopic ((transferUnit P hy₀).comp Θ) Θ :=
    Quotient.exact ((bijective_inducedRestrict (B := B) hy₀ (A × V) Smash.smul_base).1 h1)
  have h3 := h2.comp (.refl (sphereSumMap (PointedInduced.smul_base (H := H) (x₀ := y₀)) φ hφ))
  have h4 : Θ.comp (sphereSumMap (PointedInduced.smul_base (H := H) (x₀ := y₀)) φ hφ) =
      .id G Smash.base :=
    Subtype.ext (EquivariantMap.ext fun z ↦ Homeomorph.symm_apply_apply
      (sphereSumHomeomorph (PointedInduced.smul_base (H := H) (x₀ := y₀)) φ) z)
  have h5 : ((transferUnit P hy₀).comp Θ).comp
      (sphereSumMap (PointedInduced.smul_base (H := H) (x₀ := y₀)) φ hφ) =
        (transferUnit P hy₀).comp (Θ.comp
          (sphereSumMap (PointedInduced.smul_base (H := H) (x₀ := y₀)) φ hφ)) := rfl
  rw [h5, h4] at h3
  exact h3

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem transferMap₂_projectedMap (F : PointedEquivariantMap G (RepSuspension G V hx₀)
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base) :
    transferMap₂ P (projectedMap (hy₀ := hy₀) F) =
      (transferUnit P hy₀).comp (smashMap onePoint_smul_infty Smash.smul_base Smash.smul_base F) :=
  by
  have := continuousConstSMul_onePoint (G := G) A
  have := continuousSMul_repSuspension V hx₀
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := y₀)
  have := continuousSMul_repSuspension V (PointedInduced.smul_base (H := H) (x₀ := y₀))
  have := continuousConstSMul_repSuspension₂ (A := A) (V := V)
    (PointedInduced.smul_base (H := H) (x₀ := y₀))
  refine Eq.trans ?_ (P.transfer_comp_smashMap onePoint_smul_infty Smash.smul_base
    Smash.smul_base (unitProjection A V hy₀) Smash.smul_base F)
  refine congrArg (P.transfer onePoint_smul_infty Smash.smul_base Smash.smul_base)
    (Smash.map_ext fun a z ↦ ?_)
  exact congrArg (fun z ↦ (Smash.mk a ((smashInducedUnit hy₀ V).1 ((smashProjection hy₀ V).1
    (F.1 z))) : RepSuspension₂ G A V (PointedInduced.smul_base (H := H) (x₀ := y₀))))
      (ofRes_toRes H hx₀ z)

include hP in
/-- **Restriction and projection followed by the transfer is the stabilization map.** -/
theorem transferRep_projectedRep
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    transferRep P φ hφ (projectedRep V c : RepClasses (resFix H hx₀) hy₀ V) =
      stabClasses hx₀ PointedInduced.smul_base φ hφ c := by
  induction c using Quotient.inductionOn with
  | h F =>
    refine (congrArg (transferRep P φ hφ) (projectedRep_mk F)).trans (Quotient.sound ?_)
    refine (PointedEquivariantHomotopic.refl _).comp ?_
    rw [transferMap₂_projectedMap]
    exact (transferUnit_homotopic hP).comp (.refl ((smashMap onePoint_smul_infty
      Smash.smul_base Smash.smul_base F).comp (sphereSumInv hx₀ φ hφ)))

end TransferProjection

end Transfer

end TopComb

module

public import TopComb.EquivariantHomotopy.StableTheory.InducedTransfer

/-!
# Stable maps into an induced space

Let `H` be a subgroup of a finite group `G`, `X` a pointed `G`-space and `Y` a pointed `H`-space.
Restriction to `H` followed by the map of `p : G₊ ∧_H Y → Y` is an isomorphism
`ω₀ᴳ(X; G₊ ∧_H Y) ≅ ω₀ᴴ(X; Y)` (`TopComb.StableClasses.projectedEquiv`). The inverse is the map
`w` which is given on representatives by the Pontrjagin–Thom construction for an embedding of the
orbit `G/H` into a representation (`TopComb.StableClasses.wirthmuller`,
`TopComb.StableClasses.wirthmullerEquiv`). See T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, II.(6.12)–(6.14), pp. 148–149. No condition on the dimension of `X` is needed here.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G}
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y] {y₀ : Y}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}
  {hy₀ : ∀ h : H, h • y₀ = y₀}

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem continuousConstSMul_of_complex (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] :
    ContinuousConstSMul G V :=
  ⟨fun g ↦ (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩

namespace StableClasses

/-- **The homomorphism of T. tom Dieck, *Transformation Groups*, II.(6.12)**:
`ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; Y)`, restriction to `H` followed by the map of `p : G₊ ∧_H Y → Y`. -/
def projectedHom : (StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) →+
    StableClasses (resFix H hx₀) hy₀ :=
  (mapHom (.id H x₀) (inducedProjection hy₀)).comp (resHom H)

theorem projectedHom_stableClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    (projectedHom (stableClass c) : StableClasses (resFix H hx₀) hy₀) =
      stableClass (projectedRep V c) :=
  (congrArg (StableClasses.map (.id H x₀) (inducedProjection hy₀)) (res_stableClass H c)).trans
    (map_stableClass_of _ _ _)

variable [Finite G] [ContinuousConstSMul G X]

/-- The transfer `[S^V ∧ X, S^V ∧ Y]⁰_H → [S^{A ⊕ V} ∧ X, S^{A ⊕ V} ∧ (G₊ ∧_H Y)]⁰_G` for the
permutation representation `A = ℂ^{G/H}`. -/
def orbitTransfer (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] (c : RepClasses (resFix H hx₀) hy₀ V) :
    RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) (OrbitRep H × V) :=
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  transferRep (orbitCollapse H) ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
    (fun _ _ ↦ rfl) c

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

theorem projectedRep_orbitTransfer (c : RepClasses (resFix H hx₀) hy₀ V) :
    projectedRep _ (orbitTransfer (hx₀ := hx₀) V c) =
      stab (LinearEquiv.refl ℂ (OrbitRep H × V)) (fun (_ : H) _ ↦ rfl) c :=
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  projectedRep_transferRep _ _ (orbitCollapse_homotopic H) c

theorem orbitTransfer_projectedRep
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    orbitTransfer V (projectedRep V c : RepClasses (resFix H hx₀) hy₀ V) =
      stab (LinearEquiv.refl ℂ (OrbitRep H × V)) (fun _ _ ↦ rfl) c :=
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  transferRep_projectedRep _ _ (orbitCollapse_homotopic H) c

/-- The transfer followed by `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; Y)` is the identity. -/
theorem projectedHom_orbitTransfer (c : RepClasses (resFix H hx₀) hy₀ V) :
    projectedHom (stableClass (orbitTransfer (hx₀ := hx₀) V c)) = stableClass c := by
  rw [projectedHom_stableClass, projectedRep_orbitTransfer]
  exact stableClass_stab _ c

end

/-- **T. tom Dieck, *Transformation Groups*, Proposition II.(6.12), the stable form**: the map
`ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; Y)` is bijective, for a finite group `G` and each pointed `G`-space
`X`. -/
theorem bijective_projectedHom :
    Function.Bijective (projectedHom (H := H) (hx₀ := hx₀) (hy₀ := hy₀)) := by
  refine ⟨injective_of_rep _ (fun V _ _ _ _ _ ↦ projectedRep V)
    (fun V _ _ _ _ _ c ↦ projectedHom_stableClass c) (fun U V c ↦ ?_)
      fun V _ _ _ _ _ c d h ↦ ?_, fun z ↦ ?_⟩
  · refine (congrArg (repClassesMap _ _ _) (resRep_stab H _ c)).trans ?_
    exact (stabClasses_repClassesMap _ _ _ _ _).symm
  · have h1 := congrArg (orbitTransfer (hx₀ := hx₀) V) h
    rw [orbitTransfer_projectedRep, orbitTransfer_projectedRep] at h1
    exact (stableClass_stab _ c).symm.trans ((congrArg stableClass h1).trans (stableClass_stab _ d))
  · obtain ⟨M, d, rfl⟩ := exists_restricted (G := G) z
    exact ⟨_, projectedHom_orbitTransfer d⟩

/-- **The isomorphism** `ω₀ᴳ(X; G₊ ∧_H Y) ≅ ω₀ᴴ(X; Y)` of T. tom Dieck, *Transformation Groups*,
Proposition II.(6.12), p. 148. -/
def projectedEquiv : (StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) ≃+
    StableClasses (resFix H hx₀) hy₀ :=
  AddEquiv.ofBijective projectedHom bijective_projectedHom

theorem projectedEquiv_apply
    (z : StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
    (projectedEquiv z : StableClasses (resFix H hx₀) hy₀) =
      StableClasses.map (.id H x₀) (inducedProjection hy₀) (res H z) := rfl

/-! ### The Wirthmüller map -/

variable (H) in
/-- **The map** `w : ω₀ᴴ(X; Y) → ω₀ᴳ(X; G₊ ∧_H Y)` of T. tom Dieck, *Transformation Groups*,
II.(6.13), p. 148, for a finite group `G`: a stable `H`-map which is represented by
`f : S^V ∧ X → S^V ∧ Y`, `V` a representation of `G`, is sent to the class of the `G`-map
`S^A ∧ S^V ∧ X → S^A ∧ S^V ∧ (G₊ ∧_H Y)`, which is `a ∧ z ↦ g (q(g⁻¹a) ∧ i f(g⁻¹z))` on the ball
about `g v₀ ∈ A = ℂ^{G/H}` and constant outside these balls. -/
def wirthmuller (z : StableClasses (resFix H hx₀) hy₀) :
    StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  stableClass (orbitTransfer _ (exists_restricted (G := G) z).choose_spec.choose)

/-- The maps `w` and `p_* res` are inverse to each other. -/
theorem projectedEquiv_wirthmuller (z : StableClasses (resFix H hx₀) hy₀) :
    projectedEquiv (wirthmuller H (hx₀ := hx₀) z) = z :=
  (projectedHom_orbitTransfer _).trans (exists_restricted (G := G) z).choose_spec.choose_spec

theorem wirthmuller_eq_symm :
    wirthmuller H = (projectedEquiv (H := H) (hx₀ := hx₀) (hy₀ := hy₀)).symm :=
  funext fun z ↦ (AddEquiv.eq_symm_apply _).2 (projectedEquiv_wirthmuller z)

/-- The map `w` does not depend on the choice of the representative. -/
theorem wirthmuller_stableClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (c : RepClasses (resFix H hx₀) hy₀ V) :
    wirthmuller H (hx₀ := hx₀) (stableClass c) = stableClass (orbitTransfer V c) :=
  projectedEquiv.injective
    ((projectedEquiv_wirthmuller _).trans (projectedHom_orbitTransfer c).symm)

/-- **T. tom Dieck, *Transformation Groups*, Proposition II.(6.14)**, p. 148, for a finite group
`G`: the map `w` is an isomorphism. -/
def wirthmullerEquiv : StableClasses (resFix H hx₀) hy₀ ≃+
    StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  projectedEquiv.symm

theorem wirthmullerEquiv_apply (z : StableClasses (resFix H hx₀) hy₀) :
    (wirthmullerEquiv z : StableClasses hx₀ _) = wirthmuller H z :=
  (congrFun wirthmuller_eq_symm z).symm

/-! ### Naturality -/

section Naturality

variable {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X'] [ContinuousConstSMul G X']
  {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction H Y'] [ContinuousConstSMul H Y']
  {y₀' : Y'} {hy₀' : ∀ h : H, h • y₀' = y₀'}

omit [Finite G] in
/-- The projection is natural: `p (G₊ ∧_H β) = β p`. -/
theorem inducedProjection_comp_inducedMap (β : PointedEquivariantMap H Y Y' y₀ y₀') :
    (inducedProjection hy₀').comp ((inducedMap (G := G) β).res H) =
      β.comp (inducedProjection hy₀) := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using Collapse.induction with
  | hmk z =>
    induction z using TwistedProduct.ind with
    | hp g y =>
      refine (congrArg (inducedProjection hy₀').1 (inducedMap_mk β g y)).trans ?_
      by_cases hg : g ∈ H
      · refine (inducedProjection_mk_of_mem hy₀' ⟨g, hg⟩ (β.1 y)).trans ?_
        refine (β.1.map_smul ⟨g, hg⟩ y).symm.trans ?_
        exact congrArg β.1 (inducedProjection_mk_of_mem hy₀ ⟨g, hg⟩ y).symm
      · refine (inducedProjection_mk_of_notMem hy₀' hg (β.1 y)).trans ?_
        exact ((congrArg β.1 (inducedProjection_mk_of_notMem hy₀ hg y)).trans β.2).symm
  | hpt =>
    exact ((congrArg (inducedProjection hy₀').1 (inducedMap (G := G) β).2).trans
      (inducedProjection hy₀').2).trans
        ((congrArg β.1 (inducedProjection hy₀).2).trans β.2).symm

/-- The isomorphism II.(6.12) is natural in `X` and in `Y`. -/
theorem projectedEquiv_map (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap H Y Y' y₀ y₀')
    (z : StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
    (projectedEquiv (StableClasses.map α (inducedMap (G := G) β) z :
      StableClasses hx₀' (PointedInduced.smul_base (H := H) (x₀ := y₀'))) :
        StableClasses (resFix H hx₀') hy₀') =
      StableClasses.map (α.res H) β (projectedEquiv z : StableClasses (resFix H hx₀) hy₀) := by
  rw [projectedEquiv_apply, projectedEquiv_apply, res_map]
  refine (map_map _ _ _ _ _).trans (Eq.trans ?_ (map_map _ _ _ _ _).symm)
  rw [inducedProjection_comp_inducedMap (hy₀ := hy₀)]
  rfl

/-- The map `w` is natural in `X` and in `Y`. -/
theorem wirthmuller_map (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap H Y Y' y₀ y₀') (z : StableClasses (resFix H hx₀) hy₀) :
    wirthmuller H (hx₀ := hx₀') (StableClasses.map (α.res H) β z :
      StableClasses (resFix H hx₀') hy₀') =
        StableClasses.map α (inducedMap (G := G) β) (wirthmuller H (hx₀ := hx₀) z) := by
  refine projectedEquiv.injective ((projectedEquiv_wirthmuller _).trans ?_)
  rw [projectedEquiv_map (hy₀ := hy₀), projectedEquiv_wirthmuller]

end Naturality

end StableClasses

end TopComb

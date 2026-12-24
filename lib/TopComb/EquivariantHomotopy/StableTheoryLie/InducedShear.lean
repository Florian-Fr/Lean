module

public import TopComb.EquivariantHomotopy.StableTheory.ChangeOfGroups
public import TopComb.EquivariantHomotopy.StableTheoryLie.PairTheory

/-!
# Suspensions of induced spaces for compact groups

Let `H` be a subgroup of a compact topological group `G`, `X` a pointed `H`-space and `V` a real
representation of `G` with continuous action. There is a `G`-homeomorphism
`S^V ∧ (G₊ ∧_H X) ≅ G₊ ∧_H (S^V ∧ X)`, `v ∧ [g, x] ↦ [g, g⁻¹v ∧ x]`
(`TopComb.InducedSpace.smashInducedHomeomorph`). Hence for a pointed `G`-space `B` restriction to
`H` followed by the map induced by `i : X → G₊ ∧_H X`, `x ↦ [e, x]`, is a bijection
`[S^V ∧ (G₊ ∧_H X), B]⁰_G ≅ [S^V ∧ X, B]⁰_H` (`TopComb.InducedSpace.bijective_inducedRestrict`),
and for a pointed `G`-space `Y` one obtains
`[S^V ∧ (G₊ ∧_H X), S^V ∧ Y]⁰_G ≅ [S^V ∧ X, S^V ∧ Y]⁰_H`
(`TopComb.InducedSpace.bijective_inducedRep`).

For finite groups the statements are in `TopComb.EquivariantHomotopy.StableTheory.ChangeOfGroups`.
See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 146.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb.InducedSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} {X : Type*} [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X]
  {x₀ : X}

/-! ### The shearing homeomorphism -/

section Shear

variable (x₀) in
/-- The `H`-map `i : X → G₊ ∧_H X`, `x ↦ [e, x]`. -/
def unit : PointedEquivariantMap H X (PointedInduced (H := H) x₀) x₀ PointedInduced.base :=
  ⟨⟨⟨fun x ↦ PointedInduced.mk 1 x, PointedInduced.continuous_mk_one⟩,
    fun h x ↦ PointedInduced.mk_one_smul h x⟩, PointedInduced.mk_basepoint 1⟩

omit [CompactSpace G] [ContinuousConstSMul (↥H) X] in
theorem unit_apply (x : X) : (unit (H := H) x₀).1 x = PointedInduced.mk (1 : G) x := rfl

variable (hx₀ : ∀ h : H, h • x₀ = x₀) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [ContinuousSMul G V]

omit [CompactSpace G] in
theorem continuous_induced_mk₂ {Z : Type*} [TopologicalSpace Z] [MulAction H Z] {z₀ : Z} :
    Continuous fun p : G × Z ↦ (PointedInduced.mk p.1 p.2 : PointedInduced (H := H) z₀) :=
  Collapse.continuous_mk.comp TwistedProduct.continuous_mk'

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [ContinuousConstSMul (↥H) X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ContinuousSMul G V] in
theorem shearAux_wd (v : OnePoint V) (g : G) (h : H) (x : X) :
    (PointedInduced.mk (g * h) (Smash.mk ((g * h)⁻¹ • v) x : RepSuspension H V hx₀) :
      PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀)) =
      PointedInduced.mk g (Smash.mk (g⁻¹ • v) (h • x) : RepSuspension H V hx₀) := by
  rw [PointedInduced.mk_mul_smul, mul_inv_rev, mul_smul]
  refine congrArg (PointedInduced.mk g) ?_
  exact congrArg (fun w ↦ (Smash.mk w (h • x) : RepSuspension H V hx₀))
    (smul_inv_smul (h : G) (g⁻¹ • v))

/-- The map `[g, x] ↦ [g, g⁻¹v ∧ x]` on `G ×_H X` for a fixed point `v ∈ S^V`. -/
def shearAuxInduced (v : OnePoint V) : C(TwistedProduct H X,
    PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀)) :=
  ⟨TwistedProduct.lift
      (fun g x ↦ PointedInduced.mk g (Smash.mk (g⁻¹ • v) x : RepSuspension H V hx₀))
      (shearAux_wd hx₀ V v),
    TwistedProduct.continuous_lift (continuous_induced_mk₂.comp (continuous_fst.prodMk
      (Collapse.continuous_mk.comp ((continuous_fst.inv.smul continuous_const).prodMk
        continuous_snd))))⟩

omit [ContinuousConstSMul (↥H) X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem shearAuxInduced_mk (v : OnePoint V) (g : G) (x : X) :
    shearAuxInduced hx₀ V v (TwistedProduct.mk g x) =
      PointedInduced.mk g (Smash.mk (g⁻¹ • v) x : RepSuspension H V hx₀) :=
  TwistedProduct.lift_mk (H := H) (A := X) (fun g x ↦ (PointedInduced.mk g (Smash.mk (g⁻¹ • v) x :
    RepSuspension H V hx₀) : PointedInduced (H := H) Smash.base)) (shearAux_wd hx₀ V v) g x

omit [ContinuousConstSMul (↥H) X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem shearAuxInduced_of_mem (v : OnePoint V)
    (a : (basepointOrbit (H := H) x₀ : Set (TwistedProduct H X))) :
    shearAuxInduced hx₀ V v a = PointedInduced.base := by
  obtain ⟨_, g, rfl⟩ := a
  refine (shearAuxInduced_mk hx₀ V v g x₀).trans ?_
  exact (congrArg (fun z : RepSuspension H V hx₀ ↦ PointedInduced.mk g z)
    (Smash.mk_right _)).trans (PointedInduced.mk_basepoint g)

/-- The map `[g, x] ↦ [g, g⁻¹v ∧ x]` for a fixed point `v ∈ S^V`. -/
def shearAux (v : OnePoint V) : C(PointedInduced (H := H) x₀,
    PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀)) :=
  AdjunctionSpace.desc (shearAuxInduced hx₀ V v) (ContinuousMap.const _ PointedInduced.base)
    (shearAuxInduced_of_mem hx₀ V v)

omit [ContinuousConstSMul (↥H) X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem shearAux_base (v : OnePoint V) :
    shearAux hx₀ V v PointedInduced.base = PointedInduced.base := rfl

omit [ContinuousConstSMul (↥H) X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem shearAux_mk (v : OnePoint V) (g : G) (x : X) :
    shearAux hx₀ V v (PointedInduced.mk g x) =
      PointedInduced.mk g (Smash.mk (g⁻¹ • v) x : RepSuspension H V hx₀) :=
  shearAuxInduced_mk hx₀ V v g x

/-- The `G`-map `S^V ∧ (G₊ ∧_H X) → G₊ ∧_H (S^V ∧ X)`, `v ∧ [g, x] ↦ [g, g⁻¹v ∧ x]`. -/
def smashInduced : PointedEquivariantMap G
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := x₀)))
    (PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀)) Smash.base PointedInduced.base :=
  Smash.desc _ _ PointedInduced.smul_base (fun v z ↦ shearAux hx₀ V v z)
    (AdjunctionSpace.continuous_prod_iff.2 ⟨TwistedProduct.continuous_prod_iff.2 (by
      have h : Continuous fun p : G × (OnePoint V × X) ↦
          (PointedInduced.mk p.1 (Smash.mk (p.1⁻¹ • p.2.1) p.2.2 : RepSuspension H V hx₀) :
            PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀)) :=
        continuous_induced_mk₂.comp (continuous_fst.prodMk (Collapse.continuous_mk.comp
          ((continuous_fst.inv.smul (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd))))
      refine (h.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun p ↦ ?_
      exact (shearAux_mk hx₀ V p.1 p.2.1 p.2.2).symm), continuous_const⟩)
    (fun g v z ↦ by
      induction z using Collapse.induction with
      | hmk z =>
        induction z using TwistedProduct.ind with
        | hp g' x =>
          refine (congrArg (shearAux hx₀ V (g • v)) (PointedInduced.smul_mk g g' x)).trans ?_
          rw [shearAux_mk]
          refine Eq.trans ?_ (congrArg (g • ·) (shearAux_mk hx₀ V v g' x)).symm
          rw [PointedInduced.smul_mk, mul_inv_rev, mul_smul, inv_smul_smul]
      | hpt =>
        exact (congrArg (shearAux hx₀ V (g • v)) (PointedInduced.smul_base g)).trans
          (PointedInduced.smul_base g).symm)
    (fun z ↦ by
      induction z using Collapse.induction with
      | hmk z =>
        induction z using TwistedProduct.ind with
        | hp g x =>
          refine (shearAux_mk hx₀ V ∞ g x).trans ?_
          rw [onePoint_smul_infty, Smash.mk_left]
          exact PointedInduced.mk_basepoint g
      | hpt => exact shearAux_base hx₀ V ∞)
    (shearAux_base hx₀ V)

theorem smashInduced_mk (v : OnePoint V) (g : G) (x : X) :
    (smashInduced hx₀ V).1 (Smash.mk v (PointedInduced.mk g x)) =
      PointedInduced.mk g (Smash.mk (g⁻¹ • v) x : RepSuspension H V hx₀) :=
  shearAux_mk hx₀ V v g x

/-- The `H`-map `S^V ∧ X → S^V ∧ (G₊ ∧_H X)`, `v ∧ x ↦ v ∧ [e, x]`. -/
def smashInducedUnit : PointedEquivariantMap H (RepSuspension H V hx₀)
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := x₀))) Smash.base Smash.base :=
  (ofRes H PointedInduced.smul_base V).comp
    (repSmashMap hx₀ (resFix H PointedInduced.smul_base) V (unit x₀))

omit [CompactSpace G] [ContinuousConstSMul (↥H) X] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ContinuousSMul G V] in
theorem smashInducedUnit_mk (v : OnePoint V) (x : X) :
    (smashInducedUnit hx₀ V).1 (Smash.mk v x) = Smash.mk v (PointedInduced.mk (1 : G) x) := rfl

theorem smashInduced_smashInducedUnit (z : RepSuspension H V hx₀) :
    (smashInduced hx₀ V).1 ((smashInducedUnit hx₀ V).1 z) = PointedInduced.mk (1 : G) z := by
  induction z using Smash.mk_induction with
  | h v x =>
    refine (smashInduced_mk hx₀ V v 1 x).trans ?_
    rw [inv_one, one_smul]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem continuousConstSMul_repSuspension : ContinuousConstSMul H (RepSuspension H V hx₀) :=
  have : ContinuousConstSMul H (OnePoint V) :=
    ⟨fun h ↦ continuous_const_smul (T := OnePoint V) (h : G)⟩
  ⟨fun h ↦ (Smash.isCollapse_mk (onePoint_smul_infty (G := H)
      (X := V)) hx₀).isQuotientMap.continuous_iff.2
    (Collapse.continuous_mk.comp (continuous_const_smul h))⟩

/-- The `G`-map `G₊ ∧_H (S^V ∧ X) → S^V ∧ (G₊ ∧_H X)`, `[g, v ∧ x] ↦ gv ∧ [g, x]`. -/
def inducedSmash : PointedEquivariantMap G
    (PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀))
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := x₀))) PointedInduced.base
      Smash.base :=
  have := StableOver.continuousSMul_repSuspension_of_compactGroup V
    (PointedInduced.smul_base (H := H) (x₀ := x₀))
  PointedInduced.extend Smash.smul_base (smashInducedUnit hx₀ V)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem inducedSmash_mk (g : G) (z : RepSuspension H V hx₀) :
    (inducedSmash hx₀ V).1 (PointedInduced.mk g z) = g • (smashInducedUnit hx₀ V).1 z :=
  have := StableOver.continuousSMul_repSuspension_of_compactGroup V
    (PointedInduced.smul_base (H := H) (x₀ := x₀))
  PointedInduced.extend_apply Smash.smul_base (smashInducedUnit hx₀ V) g z

theorem smashInduced_inducedSmash (w) :
    (smashInduced hx₀ V).1 ((inducedSmash hx₀ V).1 w) = w := by
  induction w using Collapse.induction with
  | hmk w =>
    induction w using TwistedProduct.ind with
    | hp g z =>
      refine (congrArg (smashInduced hx₀ V).1 (inducedSmash_mk hx₀ V g z)).trans ?_
      refine ((smashInduced hx₀ V).1.map_smul g _).trans ?_
      refine (congrArg (g • ·) (smashInduced_smashInducedUnit hx₀ V z)).trans ?_
      exact (PointedInduced.smul_mk g 1 z).trans (by rw [mul_one])
  | hpt =>
    exact (congrArg (smashInduced hx₀ V).1 (inducedSmash hx₀ V).2).trans (smashInduced hx₀ V).2

theorem inducedSmash_smashInduced (z) :
    (inducedSmash hx₀ V).1 ((smashInduced hx₀ V).1 z) = z := by
  induction z using Smash.mk_induction with
  | h v w =>
    induction w using Collapse.induction with
    | hmk w =>
      induction w using TwistedProduct.ind with
      | hp g x =>
        refine (congrArg (inducedSmash hx₀ V).1 (smashInduced_mk hx₀ V v g x)).trans ?_
        refine (inducedSmash_mk hx₀ V g _).trans ?_
        refine (congrArg (g • ·) (smashInducedUnit_mk hx₀ V (g⁻¹ • v) x)).trans ?_
        refine (Smash.smul_mk g (g⁻¹ • v) (PointedInduced.mk 1 x)).trans ?_
        rw [smul_inv_smul, PointedInduced.smul_mk, mul_one]
    | hpt =>
      refine (congrArg (fun z ↦ (inducedSmash hx₀ V).1 ((smashInduced hx₀ V).1 z))
        (Smash.mk_right v)).trans ?_
      exact ((congrArg (inducedSmash hx₀ V).1 (smashInduced hx₀ V).2).trans
        (inducedSmash hx₀ V).2).trans (Smash.mk_right v).symm

/-- **The `G`-homeomorphism** `S^V ∧ (G₊ ∧_H X) ≅ G₊ ∧_H (S^V ∧ X)`,
`v ∧ [g, x] ↦ [g, g⁻¹v ∧ x]`, for a representation `V` of the compact group `G` and a pointed
`H`-space `X`. -/
def smashInducedHomeomorph : RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := x₀)) ≃ₜ
    PointedInduced (H := H) (Smash.base : RepSuspension H V hx₀) where
  toFun := (smashInduced hx₀ V).1
  invFun := (inducedSmash hx₀ V).1
  left_inv := inducedSmash_smashInduced hx₀ V
  right_inv := smashInduced_inducedSmash hx₀ V
  continuous_toFun := (smashInduced hx₀ V).1.continuous
  continuous_invFun := (inducedSmash hx₀ V).1.continuous

theorem smashInducedHomeomorph_mk (v : OnePoint V) (g : G) (x : X) :
    smashInducedHomeomorph hx₀ V (Smash.mk v (PointedInduced.mk g x)) =
      PointedInduced.mk g (Smash.mk (g⁻¹ • v) x : RepSuspension H V hx₀) :=
  smashInduced_mk hx₀ V v g x

theorem smashInducedHomeomorph_smul (g : G) (z) :
    smashInducedHomeomorph hx₀ V (g • z) = g • smashInducedHomeomorph hx₀ V z :=
  (smashInduced hx₀ V).1.map_smul g z

/-! ### Homotopy classes -/

variable {B : Type*} [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] {b₀ : B}

/-- Restriction to `H` followed by the map induced by `i : S^V ∧ X → S^V ∧ (G₊ ∧_H X)`,
`v ∧ x ↦ v ∧ [e, x]`. -/
def inducedRestrict :
    PointedEquivariantHomotopyClasses G
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := x₀))) B Smash.base b₀ →
    PointedEquivariantHomotopyClasses H (RepSuspension H V hx₀) B Smash.base b₀ :=
  Quotient.map (fun F ↦ (F.res H).comp (smashInducedUnit hx₀ V))
    fun _ _ h ↦ (h.res H).comp (PointedEquivariantHomotopic.refl _)

/-- **The adjunction for a suspension of an induced space**:
`[S^V ∧ (G₊ ∧_H X), B]⁰_G → [S^V ∧ X, B]⁰_H` is a bijection (T. tom Dieck, *Transformation Groups*,
p. 146). -/
theorem bijective_inducedRestrict (hb₀ : ∀ g : G, g • b₀ = b₀) :
    Function.Bijective (inducedRestrict (B := B) (b₀ := b₀) hx₀ V) := by
  have := continuousConstSMul_repSuspension hx₀ V
  constructor
  · intro c d hcd
    induction c using Quotient.inductionOn with
    | h F =>
    induction d using Quotient.inductionOn with
    | h F' =>
      have h1 : PointedEquivariantHomotopic ((F.res H).comp (smashInducedUnit hx₀ V))
        ((F'.res H).comp (smashInducedUnit hx₀ V)) := Quotient.exact hcd
      have h2 : ∀ F : PointedEquivariantMap G _ B Smash.base b₀,
          PointedInduced.restrict (F.comp (inducedSmash hx₀ V)) =
            (F.res H).comp (smashInducedUnit hx₀ V) := fun F ↦
        Subtype.ext (EquivariantMap.ext fun z ↦ congrArg F.1
          ((inducedSmash_mk hx₀ V 1 z).trans (one_smul G _)))
      rw [← h2, ← h2] at h1
      have h3 := (PointedInduced.homotopic_of_restrict hb₀ h1).comp (.refl (smashInduced hx₀ V))
      have h4 : ∀ F : PointedEquivariantMap G _ B Smash.base b₀,
          (F.comp (inducedSmash hx₀ V)).comp (smashInduced hx₀ V) = F := fun F ↦
        Subtype.ext (EquivariantMap.ext fun z ↦
          congrArg F.1 (inducedSmash_smashInduced hx₀ V z))
      rw [h4, h4] at h3
      exact Quotient.sound h3
  · intro c
    induction c using Quotient.inductionOn with
    | h f =>
      refine ⟨.mk ((PointedInduced.extend hb₀ f).comp (smashInduced hx₀ V)), ?_⟩
      refine congrArg PointedEquivariantHomotopyClasses.mk
        (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
      refine (congrArg (PointedInduced.extend hb₀ f).1
        (smashInduced_smashInducedUnit hx₀ V z)).trans ?_
      exact (PointedInduced.extend_apply hb₀ f 1 z).trans (one_smul G _)

end Shear

/-! ### Representatives of stable maps out of an induced space -/

section Stable

variable {hx₀ : ∀ h : H, h • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- The map `[S^V ∧ (G₊ ∧_H X), S^V ∧ Y]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`: restriction to `H` followed by
the map induced by `i(x) = [e, x]`. -/
def inducedRep (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]
    (c : RepClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ V) :
    RepClasses hx₀ (resFix H hy₀) V :=
  repClassesMap V (unit x₀) (.id H y₀) (resRep H c)

/-- The map `[S^V ∧ (G₊ ∧_H X), S^V ∧ Y]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H` is a bijection. -/
theorem bijective_inducedRep (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [ContinuousSMul G V] :
    Function.Bijective (inducedRep (H := H) (x₀ := x₀) (hx₀ := hx₀) (hy₀ := hy₀) V) := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup V hy₀
  let e : PointedEquivariantHomotopyClasses H (RepSuspension H V hx₀) (RepSuspension G V hy₀)
      Smash.base Smash.base → RepClasses hx₀ (resFix H hy₀) V :=
    Quotient.map (fun f ↦ (toRes H hy₀ V).comp f) fun _ _ h ↦ (PointedEquivariantHomotopic.refl
      _).comp h
  let e' : RepClasses hx₀ (resFix H hy₀) V → PointedEquivariantHomotopyClasses H
      (RepSuspension H V hx₀) (RepSuspension G V hy₀) Smash.base Smash.base :=
    Quotient.map (fun f ↦ (ofRes H hy₀ V).comp f) fun _ _ h ↦ (PointedEquivariantHomotopic.refl
      _).comp h
  have he : Function.Bijective e := by
    refine Function.bijective_iff_has_inverse.2 ⟨e', fun c ↦ ?_, fun c ↦ ?_⟩
    · induction c using Quotient.inductionOn with
      | h f =>
        exact congrArg PointedEquivariantHomotopyClasses.mk
          (Subtype.ext (EquivariantMap.ext fun z ↦ ofRes_toRes H hy₀ (f.1 z)))
    · induction c using Quotient.inductionOn with
      | h f =>
        exact congrArg PointedEquivariantHomotopyClasses.mk
          (Subtype.ext (EquivariantMap.ext fun z ↦ toRes_ofRes H hy₀ (f.1 z)))
  have h : inducedRep V = e ∘ inducedRestrict (B := RepSuspension G V hy₀) hx₀ V := by
    funext c
    induction c using Quotient.inductionOn with
    | h F =>
      refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
      exact congrArg (fun r : PointedEquivariantMap H (RepSuspension H V (resFix H hy₀))
        (RepSuspension H V (resFix H hy₀)) Smash.base Smash.base ↦
          r.1 ((toRes H hy₀ V).1 (F.1 (Smash.mk v (PointedInduced.mk 1 x)))))
        (repSmashMap_id (hx₀ := resFix H hy₀))
  rw [h]
  exact he.comp (bijective_inducedRestrict (B := RepSuspension G V hy₀) hx₀ V Smash.smul_base)

end Stable

end TopComb.InducedSpace

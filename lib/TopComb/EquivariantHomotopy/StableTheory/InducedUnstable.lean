module

public import TopComb.GCW.Induced
public import TopComb.GCW.Quotient
public import TopComb.GCW.Discrete
public import TopComb.TransformationGroups.Coinduction
public import TopComb.EquivariantHomotopy.PointedCoinduction
public import TopComb.EquivariantHomotopy.StableTheory.StableRange
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller

/-!
# Maps into an induced space in the stable range

Let `H` be a subgroup of a finite group `G`, `X` a pointed `G`-complex of dimension at most `N` and
`Y` a pointed `H`-complex. For a complex representation `V` of `G` which is large with respect to
`N`, restriction to `H` followed by the map of `p : G₊ ∧_H Y → Y` is a bijection
`[S^V ∧ X, S^V ∧ (G₊ ∧_H Y)]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`
(`TopComb.bijective_projectedRep_of_isLargeRep`). This is the first statement of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, Proposition II.(6.12), p. 148. It is derived here from
the stable statement and the stable range for `G` and for `H`.

The `G`-map `j : G₊ ∧_H B → Top_H(G, B)`, `j[g, b](g₁) = g₁gb` for `g₁g ∈ H` and `*` otherwise
(II.(6.11), p. 147), is `TopComb.inducedToCoinduced`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G}

/-! ### The induced complex -/

/-- For a pointed `H`-complex `Y` the space `G₊ ∧_H Y` is a pointed `G`-complex. -/
theorem nonempty_relGCWComplex_pointedInduced {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
    [ContinuousSMul H Y] {y₀ : Y} (K : RelGCWComplex H (univ : Set Y) {y₀}) :
    Nonempty (RelGCWComplex G (univ : Set (PointedInduced (H := H) y₀)) {PointedInduced.base}) := by
  have h1 : (basepointOrbit (H := H) y₀ : Set (TwistedProduct H Y)) =
      TwistedProduct.induced H {y₀} := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, y₀, rfl, rfl⟩
    · rintro ⟨g, _, rfl, rfl⟩
      exact ⟨g, rfl⟩
  have K₁ : RelGCWComplex G (univ : Set (TwistedProduct H Y))
      (basepointOrbit (H := H) y₀ : Set (TwistedProduct H Y)) := by
    rw [h1, ← TwistedProduct.induced_univ]
    exact K.induce (isClosed_discrete _)
  have hE : K₁.IsSubcomplex (basepointOrbit (H := H) y₀ : Set (TwistedProduct H Y))
      (basepointOrbit (H := H) y₀ : Set (TwistedProduct H Y)) := by
    have h2 := K₁.isSubcomplex_skeletonLT 0
    rwa [K₁.skeletonLT_zero] at h2
  exact ⟨RelGCWComplex.quotient hE⟩

/-! ### The unstable form of II.(6.12) -/

section Unstable

variable [Finite G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [SMulCommClass G ℝ V]

/-- **T. tom Dieck, *Transformation Groups*, Proposition II.(6.12)**, p. 148: let `X` be a pointed
`G`-complex of dimension at most `N`, `Y` a pointed `H`-complex and `V` a complex representation
which is large with respect to `N`. Restriction to `H` followed by the map of `p` is a bijection
`[S^V ∧ X, S^V ∧ (G₊ ∧_H Y)]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`. -/
theorem bijective_projectedRep_of_isLargeRep {N : ℕ} (KX : RelGCWComplex G (univ : Set X) {x₀})
    (hX : KX.DimLE fun _ ↦ (N : ℕ∞)) (KY : RelGCWComplex H (univ : Set Y) {y₀})
    (hV : IsLargeRep G V N) :
    Function.Bijective (projectedRep (H := H) (hx₀ := hx₀) (hy₀ := hy₀) V) := by
  obtain ⟨KI⟩ := nonempty_relGCWComplex_pointedInduced (G := G) KY
  have hG := bijective_stableClass_of_isLargeRep (hx₀ := hx₀)
    (hy₀ := PointedInduced.smul_base (H := H) (x₀ := y₀)) KX hX KI hV
  have : ContinuousSMul H X := continuousSMul_of_discreteTopology H X
  have : SMulCommClass H ℝ V := ⟨fun h r v ↦ smul_comm (h : G) r v⟩
  have hH := bijective_stableClass_of_isLargeRep (hx₀ := resFix H hx₀) (hy₀ := hy₀) (V := V)
    (KX.restrict H) (fun n x hx hx' ↦ hX n x hx hx') KY (hV.restrict H)
  refine (Function.Bijective.of_comp_iff' hH _).1 ?_
  have h1 : (stableClass : RepClasses (resFix H hx₀) hy₀ V → _) ∘
      projectedRep (hx₀ := hx₀) (hy₀ := hy₀) V =
        StableClasses.projectedHom (hx₀ := hx₀) (hy₀ := hy₀) ∘ stableClass (V := V) :=
    funext fun c ↦ (StableClasses.projectedHom_stableClass c).symm
  rw [h1]
  exact StableClasses.bijective_projectedHom.comp hG

end Unstable

/-! ### Coinduction on pointed homotopy classes -/

section Coinduced

variable {A B : Type*} [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] {a₀ : A}
  [TopologicalSpace B] [MulAction H B] {b₀ : B} (hb₀ : ∀ h : H, h • b₀ = b₀)

/-- The `H`-map `A → B`, `a ↦ F(a)(e)`, of a `G`-map `F : A → Top_H(G, B)`. -/
def coinducedRestrict (F : PointedEquivariantMap G A (Coinduced H B) a₀
    (Coinduced.constPt H b₀ hb₀)) : PointedEquivariantMap H A B a₀ b₀ :=
  ⟨Coinduced.restrictCoinduced F.1, congrArg (fun f : Coinduced H B ↦ f 1) F.2⟩

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G A] in
theorem coinducedRestrict_apply (F : PointedEquivariantMap G A (Coinduced H B) a₀
    (Coinduced.constPt H b₀ hb₀)) (a : A) : (coinducedRestrict hb₀ F).1 a = F.1 a 1 := rfl

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G A] in
theorem apply_eq_coinducedRestrict (F : PointedEquivariantMap G A (Coinduced H B) a₀
    (Coinduced.constPt H b₀ hb₀)) (a : A) (g : G) :
    F.1 a g = (coinducedRestrict hb₀ F).1 (g • a) := by
  rw [coinducedRestrict_apply, F.1.map_smul, Coinduced.smul_apply, one_mul]

/-- The map `[A, Top_H(G, B)]⁰_G → [A, B]⁰_H`, `[F] ↦ [a ↦ F(a)(e)]`. -/
def coinducedClasses : PointedEquivariantHomotopyClasses G A (Coinduced H B) a₀
    (Coinduced.constPt H b₀ hb₀) → PointedEquivariantHomotopyClasses H A B a₀ b₀ :=
  Quotient.map (coinducedRestrict hb₀) fun F F' ⟨K, hK⟩ ↦ ⟨{
    toFun := fun p ↦ K p 1
    continuous_toFun := (Coinduced.continuous_apply 1).comp K.continuous
    map_zero_left := fun a ↦ congrArg (fun f : Coinduced H B ↦ f 1) (K.apply_zero a)
    map_one_left := fun a ↦ congrArg (fun f : Coinduced H B ↦ f 1) (K.apply_one a)
    prop' := fun t h a ↦ by
      have h1 : K (t, (h : G) • a) = (h : G) • K (t, a) := K.map_smul t (h : G) a
      change K (t, (h : G) • a) 1 = h • K (t, a) 1
      rw [h1, Coinduced.smul_apply, one_mul, ← mul_one (h : G), Coinduced.map_mul] },
    fun t ↦ congrArg (fun f : Coinduced H B ↦ f 1) (hK t)⟩

omit [DiscreteTopology G] in
/-- **Coinduction on pointed homotopy classes** (T. tom Dieck, *Transformation Groups*, II.(6.10),
p. 147): `[A, Top_H(G, B)]⁰_G ≅ [A, B]⁰_H`. -/
theorem bijective_coinducedClasses (ha₀ : ∀ g : G, g • a₀ = a₀) :
    Function.Bijective (coinducedClasses (A := A) (a₀ := a₀) hb₀) := by
  constructor
  · intro c d hcd
    induction c using Quotient.inductionOn with
    | h F =>
    induction d using Quotient.inductionOn with
    | h F' =>
      obtain ⟨K, hK⟩ : PointedEquivariantHomotopic (coinducedRestrict hb₀ F)
        (coinducedRestrict hb₀ F') := Quotient.exact hcd
      refine Quotient.sound ⟨{
        toFun := fun p ↦ ⟨fun g ↦ K (p.1, g • p.2), fun h g ↦ by
          rw [mul_smul]
          exact K.map_smul p.1 h (g • p.2)⟩
        continuous_toFun := Coinduced.continuous_iff.2 fun g ↦ K.continuous.comp
          (continuous_fst.prodMk ((continuous_const_smul g).comp continuous_snd))
        map_zero_left := fun a ↦ Coinduced.ext fun g ↦
          (K.apply_zero (g • a)).trans (apply_eq_coinducedRestrict hb₀ F a g).symm
        map_one_left := fun a ↦ Coinduced.ext fun g ↦
          (K.apply_one (g • a)).trans (apply_eq_coinducedRestrict hb₀ F' a g).symm
        prop' := fun t g a ↦ Coinduced.ext fun g' ↦
          congrArg (fun a ↦ K (t, a)) (mul_smul g' g a).symm }, fun t ↦ Coinduced.ext fun g ↦ ?_⟩
      exact (congrArg (fun a ↦ K (t, a)) (ha₀ g)).trans (hK t)
  · intro c
    induction c using Quotient.inductionOn with
    | h f =>
      refine ⟨.mk ⟨Coinduced.extendCoinduced f.1, Coinduced.ext fun g ↦
        (congrArg f.1 (ha₀ g)).trans f.2⟩, ?_⟩
      exact congrArg PointedEquivariantHomotopyClasses.mk
        (Subtype.ext (EquivariantMap.ext fun a ↦ congrArg f.1 (one_smul G a)))

end Coinduced

/-! ### The map from induction to coinduction -/

section InducedCoinduced

variable {B : Type*} [TopologicalSpace B] [MulAction H B] [ContinuousConstSMul H B] {b₀ : B}
  (hb₀ : ∀ h : H, h • b₀ = b₀)

/-- **The `G`-map** `j : G₊ ∧_H B → Top_H(G, B)` of T. tom Dieck, *Transformation Groups*,
II.(6.11), p. 147: `j(z)(g₁) = p(g₁ z)`. -/
def inducedToCoinduced : PointedEquivariantMap G (PointedInduced (H := H) b₀) (Coinduced H B)
    PointedInduced.base (Coinduced.constPt H b₀ hb₀) :=
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := b₀)
  have := continuousSMul_of_discreteTopology G (PointedInduced (H := H) b₀)
  ⟨Coinduced.extendCoinduced (inducedProjection hb₀).1, Coinduced.ext fun g ↦
    (congrArg (inducedProjection hb₀).1 (PointedInduced.smul_base g)).trans
      (inducedProjection hb₀).2⟩

/-- `j[g, b](g₁) = g₁gb` for `g₁g ∈ H`. -/
theorem inducedToCoinduced_of_mem {g g₁ : G} (h : g₁ * g ∈ H) (b : B) :
    (inducedToCoinduced hb₀).1 (PointedInduced.mk g b) g₁ = (⟨g₁ * g, h⟩ : H) • b :=
  (congrArg (inducedProjection hb₀).1 (PointedInduced.smul_mk g₁ g b)).trans
    (inducedProjection_mk_of_mem hb₀ ⟨g₁ * g, h⟩ b)

/-- `j[g, b](g₁) = *` for `g₁g ∉ H`. -/
theorem inducedToCoinduced_of_notMem {g g₁ : G} (h : g₁ * g ∉ H) (b : B) :
    (inducedToCoinduced hb₀).1 (PointedInduced.mk g b) g₁ = b₀ :=
  (congrArg (inducedProjection hb₀).1 (PointedInduced.smul_mk g₁ g b)).trans
    (inducedProjection_mk_of_notMem hb₀ h b)

variable [Finite G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [SMulCommClass G ℝ V]

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
/-- Composition with a pointed `G`-homeomorphism is a bijection of homotopy classes. -/
theorem bijective_pointedPostcomp_of_inverse {A C D : Type*} [TopologicalSpace A] [MulAction G A]
    {a₀ : A} [TopologicalSpace C] [MulAction G C] {c₀ : C} [TopologicalSpace D] [MulAction G D]
    {d₀ : D} (h : PointedEquivariantMap G C D c₀ d₀) (k : PointedEquivariantMap G D C d₀ c₀)
    (hk : ∀ c, k.1 (h.1 c) = c) (hh : ∀ d, h.1 (k.1 d) = d) :
    Function.Bijective (pointedPostcomp (X := A) (x₀ := a₀) h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨pointedPostcomp k, fun c ↦ ?_, fun c ↦ ?_⟩
  · induction c using Quotient.inductionOn with
    | h f =>
      exact congrArg PointedEquivariantHomotopyClasses.mk
        (Subtype.ext (EquivariantMap.ext fun a ↦ hk (f.1 a)))
  · induction c using Quotient.inductionOn with
    | h f =>
      exact congrArg PointedEquivariantHomotopyClasses.mk
        (Subtype.ext (EquivariantMap.ext fun a ↦ hh (f.1 a)))

omit [SMulCommClass G ℂ V] [SMulCommClass G ℝ V] in
/-- The projection `G₊ ∧_H (S^V ∧ Y) → S^V ∧ Y` corresponds to `id ∧ p`. -/
theorem inducedProjection_smashInduced [ContinuousConstSMul G V] (w) :
    (inducedProjection (G := G) (H := H) (y₀ := (Smash.base : RepSuspension H V hy₀))
      Smash.smul_base).1 ((smashInduced hy₀ V).1 w) = (smashProjection hy₀ V).1 w := by
  induction w using Smash.mk_induction with
  | h v z =>
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g y =>
        refine (congrArg (inducedProjection (G := G) (H := H)
          (y₀ := (Smash.base : RepSuspension H V hy₀)) Smash.smul_base).1
            (smashInduced_mk hy₀ V v g y)).trans ?_
        by_cases hg : g ∈ H
        · refine (inducedProjection_mk_of_mem _ ⟨g, hg⟩ _).trans ?_
          refine Eq.trans ?_ (congrArg (Smash.mk v)
            (inducedProjection_mk_of_mem hy₀ ⟨g, hg⟩ y)).symm
          exact congrArg (fun v ↦ (Smash.mk v ((⟨g, hg⟩ : H) • y) : RepSuspension H V hy₀))
            (smul_inv_smul g v)
        · refine (inducedProjection_mk_of_notMem _ hg _).trans ?_
          exact ((congrArg (Smash.mk v) (inducedProjection_mk_of_notMem hy₀ hg y)).trans
            (Smash.mk_right v)).symm
    | hpt =>
      refine (congrArg (fun w ↦ (inducedProjection (G := G) (H := H)
        (y₀ := (Smash.base : RepSuspension H V hy₀)) Smash.smul_base).1
          ((smashInduced hy₀ V).1 w)) (Smash.mk_right v)).trans ?_
      refine ((congrArg (inducedProjection (G := G) (H := H)
        (y₀ := (Smash.base : RepSuspension H V hy₀)) Smash.smul_base).1
          (smashInduced hy₀ V).2).trans (inducedProjection _).2).trans ?_
      exact ((congrArg (smashProjection hy₀ V).1 (Smash.mk_right v)).trans
        (smashProjection hy₀ V).2).symm

/-- **The map** `j_* : [S^V ∧ X, G₊ ∧_H (S^V ∧ Y)]⁰_G → [S^V ∧ X, Top_H(G, S^V ∧ Y)]⁰_G` **is
bijective** for a pointed `G`-complex `X` of dimension at most `N`, a pointed `H`-complex `Y` and a
representation `V` which is large with respect to `N` (T. tom Dieck, *Transformation Groups*,
p. 147). -/
theorem bijective_postcomp_inducedToCoinduced {N : ℕ} (KX : RelGCWComplex G (univ : Set X) {x₀})
    (hX : KX.DimLE fun _ ↦ (N : ℕ∞)) (KY : RelGCWComplex H (univ : Set Y) {y₀})
    (hV : IsLargeRep G V N) :
    have := continuousConstSMul_of_complex (G := G) V
    have := continuousConstSMul_repSuspension (G := G) hy₀ V
    Function.Bijective (pointedPostcomp (X := RepSuspension G V hx₀) (x₀ := Smash.base)
      (inducedToCoinduced (G := G) (B := RepSuspension H V hy₀) Smash.smul_base)) := by
  intro _ _
  have := continuousSMul_repSuspension V hx₀
  have := continuousConstSMul_of_complex (G := G) V
  have h1 := bijective_pointedPostcomp_of_inverse (A := RepSuspension G V hx₀) (a₀ := Smash.base)
    (smashInduced hy₀ V) (inducedSmash hy₀ V) (inducedSmash_smashInduced hy₀ V)
      (smashInduced_inducedSmash hy₀ V)
  have h2 := bijective_coinducedClasses (G := G) (A := RepSuspension G V hx₀) (a₀ := Smash.base)
    (Smash.smul_base : ∀ h : H, h • (Smash.base : RepSuspension H V hy₀) = Smash.base)
      Smash.smul_base
  let t : PointedEquivariantHomotopyClasses H (RepSuspension G V hx₀) (RepSuspension H V hy₀)
      Smash.base Smash.base → RepClasses (resFix H hx₀) hy₀ V :=
    Quotient.map (fun f ↦ f.comp (ofRes H hx₀ V)) fun _ _ h ↦ h.comp (.refl _)
  have ht : Function.Injective t := fun c d hcd ↦ by
    induction c using Quotient.inductionOn with
    | h f =>
    induction d using Quotient.inductionOn with
    | h f' =>
      have h3 : PointedEquivariantHomotopic (f.comp (ofRes H hx₀ V)) (f'.comp (ofRes H hx₀ V)) :=
        Quotient.exact hcd
      have h4 := h3.comp (.refl (toRes H hx₀ V))
      have h5 : ∀ f : PointedEquivariantMap H (RepSuspension G V hx₀) (RepSuspension H V hy₀)
          Smash.base Smash.base, (f.comp (ofRes H hx₀ V)).comp (toRes H hx₀ V) = f := fun f ↦
        Subtype.ext (EquivariantMap.ext fun z ↦ congrArg f.1 (ofRes_toRes H hx₀ z))
      rw [h5, h5] at h4
      exact Quotient.sound h4
  have h3 : t ∘ coinducedClasses Smash.smul_base ∘ pointedPostcomp (X := RepSuspension G V hx₀)
      (x₀ := Smash.base) (inducedToCoinduced (G := G) (B := RepSuspension H V hy₀)
        Smash.smul_base) ∘ pointedPostcomp (smashInduced hy₀ V) = projectedRep V := by
    funext c
    induction c using Quotient.inductionOn with
    | h F =>
      refine Eq.trans ?_ (projectedRep_mk F).symm
      refine congrArg PointedEquivariantHomotopyClasses.mk
        (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
      refine Eq.trans ?_ (inducedProjection_smashInduced (F.1 ((ofRes H hx₀ V).1 z)))
      exact congrArg (inducedProjection (G := G) (H := H)
        (y₀ := (Smash.base : RepSuspension H V hy₀)) Smash.smul_base).1 (one_smul G _)
  have h4 : Function.Bijective (t ∘ coinducedClasses Smash.smul_base ∘
      pointedPostcomp (X := RepSuspension G V hx₀)
        (x₀ := Smash.base) (inducedToCoinduced (G := G) (B := RepSuspension H V hy₀)
          Smash.smul_base) ∘ pointedPostcomp (smashInduced hy₀ V)) :=
    h3 ▸ bijective_projectedRep_of_isLargeRep KX hX KY hV
  have ht' : Function.Bijective t := ⟨ht, fun c ↦ (h4.2 c).imp' _ fun _ h ↦ h⟩
  have h5 := (Function.Bijective.of_comp_iff' h2 _).1 ((Function.Bijective.of_comp_iff' ht' _).1 h4)
  exact (Function.Bijective.of_comp_iff _ h1).1 h5

end InducedCoinduced

end TopComb

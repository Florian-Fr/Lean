module

public import TopComb.EquivariantHomotopy.WirthmullerLie.UnstableInverse
public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedShear

/-!
# The Wirthmüller map on representatives of stable maps

Let `H` be a closed subgroup of a compact group `G` with a local section `s : L → G`, let `V` be a
representation of `G` with a tube around an orbit `G/H`, and let `U` be a further representation of
`G`. For a pointed `G`-space `X` and a pointed `H`-space `Y` a pointed `H`-map
`f : S^U ∧ X → S^U ∧ (S^L ∧ Y)` defines the pointed `G`-map

`S^V ∧ (S^U ∧ X) → S^V ∧ (G₊ ∧_H (S^U ∧ Y)) ≅ S^V ∧ (S^U ∧ (G₊ ∧_H Y))`

(`TopComb.OrbitTube.suspendedMap f`), the map (6.13) of T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 148. We transfer the results of
`TopComb.EquivariantHomotopy.WirthmullerLie.UnstableInverse` to this map. Let
`p : G₊ ∧_H Y → S^L ∧ Y` be the projection.

* `TopComb.LocalSection.project_smashInduced_homotopic`: the projection for `S^U ∧ Y` corresponds to
  `id ∧ p`, up to homotopy.
* `TopComb.OrbitTube.project_suspendedMap_homotopic`: `(id ∧ id ∧ p) ∘ suspendedMap f` is
  `H`-homotopic to `id ∧ (id ∧ (-1)) f`.
* `TopComb.OrbitTube.suspendedMap_project_homotopic`: for a pointed `G`-map
  `f : S^U ∧ X → S^U ∧ (G₊ ∧_H Y)` the map `suspendedMap ((id ∧ p) f)` is `G`-homotopic to the
  composite of `id ∧ f` with an involution of `S^V ∧ (S^U ∧ (G₊ ∧_H Y))`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval

namespace TopComb

/-! ### The exchange of two spheres -/

section Exchange

variable {G : Type*} [Group G] {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) (U A : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction G A]

/-- The pointed `G`-homeomorphism `S^U ∧ (S^A ∧ Y) → S^A ∧ (S^U ∧ Y)`, `u ∧ a ∧ y ↦ a ∧ u ∧ y`. -/
def exchange : PointedEquivariantMap G (RepSuspension G U (suspBase A hy₀))
    (RepSuspension G A (suspBase U hy₀)) Smash.base Smash.base :=
  (assocInv hy₀).comp (sphereSumMap hy₀ (LinearEquiv.prodComm ℝ U A) fun _ _ ↦ rfl)

theorem exchange_mk (u : OnePoint U) (a : OnePoint A) (y : Y) :
    (exchange hy₀ U A).1 (Smash.mk u (Smash.mk a y)) = Smash.mk a (Smash.mk u y) := by
  refine (Homeomorph.symm_apply_eq (sphereSumHomeomorph hy₀ (LinearEquiv.refl ℝ (A × U)))).2 ?_
  refine (sphereSumHomeomorph_mk hy₀ (LinearEquiv.prodComm ℝ U A) u a y).trans
    (Eq.trans ?_ (sphereSumHomeomorph_mk hy₀ (LinearEquiv.refl ℝ (A × U)) a u y).symm)
  refine congrArg (fun b ↦ (Smash.mk b y : RepSuspension G (A × U) hy₀)) ?_
  cases u with
  | infty => rw [sphereAdd_infty_left, sphereAdd_infty_right]
  | coe u =>
    cases a with
    | infty => rw [sphereAdd_infty_left, sphereAdd_infty_right]
    | coe a => rfl

theorem exchange_exchange (z : RepSuspension G U (suspBase A hy₀)) :
    (exchange hy₀ A U).1 ((exchange hy₀ U A).1 z) = z := by
  induction z using smash₂_induction with
  | h u a y => rw [exchange_mk, exchange_mk]

/-- The exchange is compatible with the reflection of `S^A`. -/
theorem exchange_negSmash_exchange (z : RepSuspension G U (suspBase A hy₀)) :
    (exchange hy₀ A U).1 ((negSmash (suspBase U hy₀) A).1 ((exchange hy₀ U A).1 z)) =
      (repSmashMap (suspBase A hy₀) (suspBase A hy₀) U (negSmash hy₀ A)).1 z := by
  induction z using smash₂_induction with
  | h u a y =>
    rw [exchange_mk, negSmash_mk, exchange_mk]
    exact congrArg (Smash.mk u) (negSmash_mk hy₀ a y).symm

end Exchange

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  (hy₀ : ∀ h : H, h • y₀ = y₀)
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [DistribMulAction G U] [ContinuousSMul G U]

/-! ### The projection for a suspension -/

/-- **The projection for a suspension**: under the homeomorphism
`S^U ∧ (G₊ ∧_H Y) ≅ G₊ ∧_H (S^U ∧ Y)` the projection `G₊ ∧_H (S^U ∧ Y) → S^L ∧ (S^U ∧ Y)`
corresponds to the map `id ∧ p`, up to homotopy. -/
theorem LocalSection.project_smashInduced_homotopic [SMulCommClass H ℝ L] (s : LocalSection H L)
    [ContinuousSMul H (RepSuspension H U hy₀)] :
    PointedEquivariantHomotopic
      ((s.project (suspBase U hy₀)).comp ((InducedSpace.smashInduced hy₀ U).res H))
      ((exchange hy₀ U L).comp ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U
        (s.project hy₀)).comp (toRes H PointedInduced.smul_base U))) := by
  have : ProperSpace U := FiniteDimensional.proper_real U
  let F : I × OnePoint U → L → Y → RepSuspension H L (suspBase U hy₀) := fun p l y ↦
    Smash.mk (ballExpand l) (Smash.mk ((s (((1 - (p.1 : ℝ))) • l))⁻¹ • p.2) y)
  have hF₀ : ∀ p l y, 1 ≤ ‖l‖ → F p l y = Smash.base := fun p l y hl ↦ by
    simp only [F]
    rw [ballExpand_of_le hl, Smash.mk_left]
  have hFy : ∀ p l, F p l y₀ = Smash.base := fun p l ↦
    (congrArg (Smash.mk _) (Smash.mk_right _)).trans (Smash.mk_right _)
  have hcont : Continuous fun p : (I × OnePoint U) × (UnitBall L × Y) ↦ F p.1 p.2.1 p.2.2 := by
    have h1 : Continuous fun p : (I × OnePoint U) × (UnitBall L × Y) ↦
        s ((1 - (p.1.1 : ℝ)) • (p.2.1 : L)) := s.continuous.comp (by fun_prop)
    exact Collapse.continuous_mk.comp ((continuous_ballExpand.comp (by fun_prop)).prodMk
      (Collapse.continuous_mk.comp ((h1.inv.smul (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd))))
  have hlift : ∀ p g y, PointedInduced.lift (s.sectionExtend (F p) Smash.base)
      (PointedInduced.mk g y : PointedInduced (H := H) y₀) = s.sectionExtend (F p) Smash.base g y :=
    fun p ↦ PointedInduced.lift_mk (s.sectionExtend_mul (hF₀ p))
      (s.sectionExtend_base hy₀ (hF₀ p) (hFy p))
  suffices h : PointedEquivariantHomotopic
      (((s.project (suspBase U hy₀)).comp ((InducedSpace.smashInduced hy₀ U).res H)).comp
        (ofRes H PointedInduced.smul_base U))
      ((exchange hy₀ U L).comp (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U
        (s.project hy₀))) by
    have h1 := h.comp (.refl (toRes H PointedInduced.smul_base U))
    have h2 : (((s.project (suspBase U hy₀)).comp ((InducedSpace.smashInduced hy₀ U).res H)).comp
        (ofRes H PointedInduced.smul_base U)).comp (toRes H PointedInduced.smul_base U) =
          (s.project (suspBase U hy₀)).comp ((InducedSpace.smashInduced hy₀ U).res H) :=
      Subtype.ext (EquivariantMap.ext fun z ↦ congrArg ((s.project (suspBase U hy₀)).comp
        ((InducedSpace.smashInduced hy₀ U).res H)).1 (ofRes_toRes H PointedInduced.smul_base z))
    rwa [h2] at h1
  refine Smash.homotopic_of Smash.smul_base
    (fun t u z ↦ PointedInduced.lift (s.sectionExtend (F (t, u)) Smash.base) z) ?_
    (fun h t u z ↦ ?_) (fun t z ↦ ?_) (fun t u ↦ ?_) (fun u z ↦ ?_) fun u z ↦ ?_
  · exact (PointedInduced.continuous_lift_prod (S := I × OnePoint U)
      (F := fun p ↦ s.sectionExtend (F p) Smash.base) (s.continuous_sectionExtend hcont hF₀)
        (fun p ↦ s.sectionExtend_mul (hF₀ p)) fun p ↦ s.sectionExtend_base hy₀ (hF₀ p)
          (hFy p)).comp (f := fun p : I × (OnePoint U × PointedInduced (H := H) y₀) ↦
            ((p.1, p.2.1), p.2.2)) (by fun_prop)
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (congrArg _ (PointedInduced.smul_mk (h : G) g y)).trans ((hlift _ _ _).trans
      ((s.sectionExtend_smul (k := (h • ·)) (hF₀ _) (hF₀ (t, u)) (Smash.smul_base h)
        (fun l y ↦ ?_) g y).trans (congrArg (h • ·) (hlift (t, u) g y)).symm))
    simp only [F]
    rw [ballExpand_smul (s.norm_smul h l), Smash.smul_mk, Smash.smul_mk,
      ← smul_comm h (1 - (t : ℝ)) l, s.map_smul]
    refine congrArg (fun a : OnePoint U ↦ (Smash.mk (h • ballExpand l) (Smash.mk a (h • y)) :
      RepSuspension H L (suspBase U hy₀))) ?_
    change ((h : G) * s ((1 - (t : ℝ)) • l) * (h : G)⁻¹)⁻¹ • (h : G) • u =
      (h : G) • (s ((1 - (t : ℝ)) • l))⁻¹ • u
    rw [← mul_smul, ← mul_smul]
    congr 1
    group
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (hlift _ _ _).trans ?_
    rcases s.section_cases (Y := Y) (B := RepSuspension H L (suspBase U hy₀)) g with
      ⟨l, k, hl, rfl⟩ | ⟨-, h2⟩
    · rw [s.sectionExtend_apply (hF₀ _) hl.le]
      simp only [F]
      rw [onePoint_smul_infty, Smash.mk_left, Smash.mk_right]
    · exact h2 _ _ _
  · exact PointedInduced.lift_base (s.sectionExtend_mul (hF₀ _))
      (s.sectionExtend_base hy₀ (hF₀ _) (hFy _))
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (hlift _ _ _).trans (Eq.trans ?_ (congrArg (s.project (suspBase U hy₀)).1
      (InducedSpace.smashInduced_mk hy₀ U u g y)).symm)
    rcases s.section_cases (Y := Y) (B := RepSuspension H L (suspBase U hy₀)) g with
      ⟨l, k, hl, rfl⟩ | ⟨h1, h2⟩
    · rw [s.sectionExtend_apply (hF₀ _) hl.le, s.project_mk _ hl.le, Smash.smul_mk]
      simp only [F, Icc.coe_zero, sub_zero, one_smul]
      refine congrArg (fun a : OnePoint U ↦ (Smash.mk (ballExpand l) (Smash.mk a (k • y)) :
        RepSuspension H L (suspBase U hy₀))) ?_
      change _ = (k : G) • (s l * (k : G))⁻¹ • u
      rw [mul_inv_rev, mul_smul, smul_inv_smul]
    · rw [h2, s.project_of_forall_ne _ h1]
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (hlift _ _ _).trans ?_
    change _ = (exchange hy₀ U L).1 (Smash.mk u ((s.project hy₀).1 (PointedInduced.mk g y)))
    rcases s.section_cases (Y := Y) (B := RepSuspension H L (suspBase U hy₀)) g with
      ⟨l, k, hl, rfl⟩ | ⟨h1, h2⟩
    · rw [s.sectionExtend_apply (hF₀ _) hl.le, s.project_mk _ hl.le, exchange_mk]
      simp only [F, Icc.coe_one, sub_self, zero_smul, s.map_zero, inv_one, one_smul]
    · rw [h2, s.project_of_forall_ne _ h1, Smash.mk_right]
      exact (exchange hy₀ U L).2.symm

/-! ### The Wirthmüller map on representatives -/

namespace OrbitTube

variable {s : LocalSection H L} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W]
  (T : OrbitTube s V W) [FiniteDimensional ℝ W] [ContinuousSMul G V] [SMulCommClass H ℝ W]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The Wirthmüller map on representatives**: the pointed `G`-map
`S^V ∧ (S^U ∧ X) → S^V ∧ (G₊ ∧_H (S^U ∧ Y)) ≅ S^V ∧ (S^U ∧ (G₊ ∧_H Y))` of a pointed `H`-map
`f : S^U ∧ X → S^U ∧ (S^L ∧ Y)` (T. tom Dieck, *Transformation Groups*, (6.13), p. 148). -/
def suspendedMap (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G V (suspBase U hx₀))
      (RepSuspension G V (suspBase U (PointedInduced.smul_base (H := H) (x₀ := y₀)))) Smash.base
        Smash.base :=
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  (repSmashMap PointedInduced.smul_base (suspBase U PointedInduced.smul_base) V
    (InducedSpace.inducedSmash hy₀ U)).comp (T.wirthmullerMap (suspBase U hy₀) (suspBase U hx₀)
      ((exchange hy₀ U L).comp (f.comp (toRes H hx₀ U))))

omit [T2Space G] in
/-- The homotopy class of `suspendedMap f` depends only on the homotopy class of `f`. -/
theorem suspendedMap_homotopic {f f' : PointedEquivariantMap H
      (RepSuspension H U (resFix H hx₀)) (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (T.suspendedMap hy₀ hx₀ f) (T.suspendedMap hy₀ hx₀ f') :=
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  (PointedEquivariantHomotopic.refl _).comp (T.wirthmullerMap_homotopic _ _
    ((PointedEquivariantHomotopic.refl _).comp (h.comp (.refl _))))

variable [SMulCommClass H ℝ L] [SMulCommClass G ℝ V]

/-- The composite of `suspendedMap f` with the projection `p : G₊ ∧_H Y → S^L ∧ Y` is `H`-homotopic
to `id ∧ (id ∧ (-1)) f`, where `-1` is the reflection of `S^L`. -/
theorem project_suspendedMap_homotopic (f : PointedEquivariantMap H
      (RepSuspension H U (resFix H hx₀)) (RepSuspension H U (suspBase L hy₀)) Smash.base
        Smash.base) :
    PointedEquivariantHomotopic
      ((repSmashMap (resFix H (suspBase U PointedInduced.smul_base)) (suspBase U (suspBase L hy₀)) V
        ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
          (toRes H PointedInduced.smul_base U))).comp (resMap H (T.suspendedMap hy₀ hx₀ f)))
      (repSmashMap (resFix H (suspBase U hx₀)) (suspBase U (suspBase L hy₀)) V
        ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U (negSmash hy₀ L)).comp
          (f.comp (toRes H hx₀ U)))) := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  have h1 := T.project_wirthmullerMap_homotopic (suspBase U hy₀) (suspBase U hx₀)
    ((exchange hy₀ U L).comp (f.comp (toRes H hx₀ U)))
  have h2 := (repSmashMap_homotopic (hx₀ := suspBase L (suspBase U hy₀))
    (hy₀ := suspBase U (suspBase L hy₀)) (V := V) (.refl (exchange hy₀ L U))).comp h1
  have h3 := (repSmashMap_homotopic (hx₀ := resFix H (suspBase U PointedInduced.smul_base))
    (hy₀ := suspBase U (suspBase L hy₀)) (V := V) ((PointedEquivariantHomotopic.refl
      (exchange hy₀ L U)).comp (s.project_smashInduced_homotopic hy₀ (U := U)))).comp
        (.refl (resMap H (T.suspendedMap hy₀ hx₀ f)))
  -- the source and the target of the homotopies
  have e1 : (repSmashMap (resFix H (suspBase U hx₀)) (suspBase U (suspBase L hy₀)) V
      ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U (negSmash hy₀ L)).comp
        (f.comp (toRes H hx₀ U)))) = (repSmashMap (suspBase L (suspBase U hy₀))
          (suspBase U (suspBase L hy₀)) V (exchange hy₀ L U)).comp
            (repSmashMap (resFix H (suspBase U hx₀)) (suspBase L (suspBase U hy₀)) V
              ((negSmash (suspBase U hy₀) L).comp ((exchange hy₀ U L).comp
                (f.comp (toRes H hx₀ U))))) := Smash.map_ext fun v z ↦
    congrArg (Smash.mk v) (exchange_negSmash_exchange hy₀ U L (f.1 ((toRes H hx₀ U).1 z))).symm
  have e2 : (repSmashMap (resFix H (suspBase U PointedInduced.smul_base))
      (suspBase U (suspBase L hy₀)) V ((exchange hy₀ L U).comp ((exchange hy₀ U L).comp
        ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
          (toRes H PointedInduced.smul_base U))))) =
      repSmashMap (resFix H (suspBase U PointedInduced.smul_base)) (suspBase U (suspBase L hy₀)) V
        ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
          (toRes H PointedInduced.smul_base U)) := Smash.map_ext fun v z ↦
    congrArg (Smash.mk v) (exchange_exchange hy₀ U L _)
  rw [e2] at h3
  rw [e1]
  refine h3.symm.trans (PointedEquivariantHomotopic.trans ?_ h2)
  have key : ∀ z : RepSuspension G V (PointedInduced.smul_base (H := H)
      (x₀ := (Smash.base : RepSuspension H U hy₀))),
      (repSmashMap (resFix H (suspBase U PointedInduced.smul_base)) (suspBase U (suspBase L hy₀)) V
        ((exchange hy₀ L U).comp ((s.project (suspBase U hy₀)).comp
          ((InducedSpace.smashInduced hy₀ U).res H)))).1 ((toRes H (suspBase U
            PointedInduced.smul_base) V).1 ((repSmashMap PointedInduced.smul_base
              (suspBase U PointedInduced.smul_base) V (InducedSpace.inducedSmash hy₀ U)).1 z)) =
      (repSmashMap (suspBase L (suspBase U hy₀)) (suspBase U (suspBase L hy₀)) V
        (exchange hy₀ L U)).1 ((repSmashMap (resFix H PointedInduced.smul_base)
          (suspBase L (suspBase U hy₀)) V (s.project (suspBase U hy₀))).1
            ((toRes H PointedInduced.smul_base V).1 z)) := fun z ↦ by
    induction z using Smash.mk_induction with
    | h v w =>
      exact congrArg (fun w ↦ Smash.mk v ((exchange hy₀ L U).1
        ((s.project (suspBase U hy₀)).1 w))) (InducedSpace.smashInduced_inducedSmash hy₀ U w)
  rw [show (repSmashMap (resFix H (suspBase U PointedInduced.smul_base))
      (suspBase U (suspBase L hy₀)) V ((exchange hy₀ L U).comp ((s.project (suspBase U hy₀)).comp
        ((InducedSpace.smashInduced hy₀ U).res H)))).comp (resMap H (T.suspendedMap hy₀ hx₀ f)) =
    (repSmashMap (suspBase L (suspBase U hy₀)) (suspBase U (suspBase L hy₀)) V
      (exchange hy₀ L U)).comp ((repSmashMap (resFix H PointedInduced.smul_base)
        (suspBase L (suspBase U hy₀)) V (s.project (suspBase U hy₀))).comp
          (resMap H (T.wirthmullerMap (suspBase U hy₀) (suspBase U hx₀)
            ((exchange hy₀ U L).comp (f.comp (toRes H hx₀ U)))))) from
    Subtype.ext (EquivariantMap.ext fun z ↦ key _)]
  exact .refl _

/-- The involution of `S^V ∧ (S^U ∧ (G₊ ∧_H Y))` which corresponds to `TopComb.OrbitTube.twist`. -/
def suspendedTwist (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [DistribMulAction G U] [ContinuousSMul G U] : PointedEquivariantMap G
      (RepSuspension G V (suspBase U (PointedInduced.smul_base (H := H) (x₀ := y₀))))
      (RepSuspension G V (suspBase U (PointedInduced.smul_base (H := H) (x₀ := y₀)))) Smash.base
        Smash.base :=
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  (repSmashMap PointedInduced.smul_base (suspBase U PointedInduced.smul_base) V
    (InducedSpace.inducedSmash hy₀ U)).comp ((T.twist (suspBase U hy₀)).comp
      (repSmashMap (suspBase U PointedInduced.smul_base) PointedInduced.smul_base V
        (InducedSpace.smashInduced hy₀ U)))

omit [T2Space G] [SMulCommClass H ℝ W] [SMulCommClass H ℝ L] [SMulCommClass G ℝ V] in
theorem suspendedTwist_suspendedTwist (z) :
    (T.suspendedTwist hy₀ U).1 ((T.suspendedTwist hy₀ U).1 z) = z := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  let a := repSmashMap (G := G) PointedInduced.smul_base (suspBase U PointedInduced.smul_base) V
    (InducedSpace.inducedSmash hy₀ U)
  let b := repSmashMap (G := G) (suspBase U PointedInduced.smul_base) PointedInduced.smul_base V
    (InducedSpace.smashInduced hy₀ U)
  have h1 : ∀ z, a.1 (b.1 z) = z := fun z ↦ by
    induction z using Smash.mk_induction with
    | h v w => exact congrArg (Smash.mk v) (InducedSpace.inducedSmash_smashInduced hy₀ U w)
  have h2 : ∀ z, b.1 (a.1 z) = z := fun z ↦ by
    induction z using Smash.mk_induction with
    | h v w => exact congrArg (Smash.mk v) (InducedSpace.smashInduced_inducedSmash hy₀ U w)
  change a.1 ((T.twist (suspBase U hy₀)).1 (b.1 (a.1 ((T.twist (suspBase U hy₀)).1 (b.1 z))))) = z
  rw [h2, twist_twist, h1]

/-- For a pointed `G`-map `f : S^U ∧ X → S^U ∧ (G₊ ∧_H Y)` the map `suspendedMap ((id ∧ p) f)` is
`G`-homotopic to `id ∧ f`, up to an involution of `S^V ∧ (S^U ∧ (G₊ ∧_H Y))`. -/
theorem suspendedMap_project_homotopic (f : PointedEquivariantMap G (RepSuspension G U hx₀)
      (RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base) :
    PointedEquivariantHomotopic
      (T.suspendedMap hy₀ hx₀ ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U
        (s.project hy₀)).comp (resMap H f)))
      ((T.suspendedTwist hy₀ U).comp (repSmashMap (suspBase U hx₀)
        (suspBase U PointedInduced.smul_base) V f)) := by
  have := StableOver.continuousSMul_repSuspension_of_compactGroup (G := H) U hy₀
  have := StableOver.continuousSMul_repSuspension_of_compactGroup U hx₀
  have h1 := (s.project_smashInduced_homotopic hy₀ (U := U)).symm.comp (.refl (f.res H))
  have h2 := T.wirthmullerMap_homotopic (suspBase U hy₀) (suspBase U hx₀) h1
  have h3 := (T.wirthmullerMap_project_homotopic (suspBase U hy₀)).comp (.refl
    (repSmashMap (suspBase U hx₀) PointedInduced.smul_base V
      ((InducedSpace.smashInduced hy₀ U).comp f)))
  rw [← T.wirthmullerMap_comp] at h3
  have h4 := (PointedEquivariantHomotopic.refl (repSmashMap (G := G) PointedInduced.smul_base
    (suspBase U PointedInduced.smul_base) V (InducedSpace.inducedSmash hy₀ U))).comp (h2.trans h3)
  have e1 : (repSmashMap (suspBase U hx₀) PointedInduced.smul_base V
      ((InducedSpace.smashInduced hy₀ U).comp f)) =
      (repSmashMap (suspBase U PointedInduced.smul_base) PointedInduced.smul_base V
        (InducedSpace.smashInduced hy₀ U)).comp (repSmashMap (suspBase U hx₀)
          (suspBase U PointedInduced.smul_base) V f) := Smash.map_ext fun _ _ ↦ rfl
  rw [e1] at h4
  have e2 : (exchange hy₀ U L).comp (((repSmashMap (resFix H PointedInduced.smul_base)
      (suspBase L hy₀) U (s.project hy₀)).comp (resMap H f)).comp (toRes H hx₀ U)) =
      ((exchange hy₀ U L).comp ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U
        (s.project hy₀)).comp (toRes H PointedInduced.smul_base U))).comp (f.res H) :=
    Subtype.ext (EquivariantMap.ext fun z ↦ congrArg (fun z ↦ (exchange hy₀ U L).1
      ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).1 z))
        (resMap_toRes H f z))
  rw [suspendedMap, e2]
  exact h4

end OrbitTube

end TopComb

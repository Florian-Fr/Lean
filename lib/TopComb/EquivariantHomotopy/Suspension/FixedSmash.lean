module

public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.EquivariantHomotopy.Suspension.SmashAdjunction
public import TopComb.EquivariantHomotopy.Suspension.Iterated
public import TopComb.GCW.FixedPoints
public import TauCeti.Topology.Homotopy.Cube.OnePoint

/-!
# Fixed point sets of the smash product with the sphere of a representation

Let a group `G` act linearly on the finite dimensional real vector space `V`, let `H` be a subgroup
of `G` and `k = dim V^H`. Collapsing the boundary of the cube gives a map from `Iᵏ` to the fixed
sphere `S^{V^H} = (S^V)^H` (`TopComb.fixedCube`), and the fixed point set `(S^V ∧ Y)^H` is the
quotient of `Iᵏ × Y^H` by `∂Iᵏ × Y^H ∪ Iᵏ × {y₀}` (`TopComb.isRelSmash_fixedSmash`), an iterated
suspension of `Y^H`. Compare T. tom Dieck, *Transformation Groups*, p. 109.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module Filter OnePoint unitInterval TauCeti
open scoped Topology.Homotopy

universe u v

namespace TopComb

/-! ### Collapsing a closed subset of a compact space -/

section Collapse

variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  [CompactSpace P] [T2Space E]

/-- Let `c : P → E` be a map from a compact space which is injective outside the preimage of `e₀`
and whose image together with `e₀` is `E`. Composition with `c` identifies the maps `E → X` which
send `e₀` to `x₀` with the maps `P → X` which send the preimage of `e₀` to `x₀`. -/
def relMapsCollapse [LocallyCompactSpace P] (c : C(P, E)) (e₀ : E) {B : Set P}
    (hB : ∀ p, p ∈ B ↔ c p = e₀) (hc : ∀ e, e = e₀ ∨ ∃ p, c p = e)
    (hinj : ∀ p p', c p = c p' → p = p' ∨ c p = e₀) (x₀ : X) :
    RelMaps ({e₀} : Set E) (fun _ ↦ x₀) ≃ₜ RelMaps B (fun _ ↦ x₀) := by
  classical
  -- The function on `E` defined by a function on `P`.
  let r : RelMaps B (fun _ ↦ x₀) → E → X := fun w e ↦
    if h : e = e₀ then x₀ else w.1 ((hc e).resolve_left h).choose
  have hr0 : ∀ w, r w e₀ = x₀ := fun w ↦ by simp only [r, dite_eq_left]
  have hr : ∀ w p, r w (c p) = w.1 p := fun w p ↦ by
    by_cases h : c p = e₀
    · rw [h, hr0]
      exact (w.2 ((hB p).2 h)).symm
    · simp only [r, dite_eq_right h]
      have h1 := ((hc (c p)).resolve_left h).choose_spec
      exact congrArg w.1 ((hinj _ _ h1).resolve_right fun h2 ↦ h (h1.symm.trans h2))
  have hcont : Continuous fun q : RelMaps B (fun _ ↦ x₀) × E ↦ r q.1 q.2 := by
    let c' : P ⊕ Unit → E := Sum.elim c fun _ ↦ e₀
    have hc' : Continuous c' := c.continuous.sumElim continuous_const
    have hq : IsQuotientMap (Prod.map (id : RelMaps B (fun _ ↦ x₀) → _) c') := by
      refine IsClosedMap.isQuotientMap ?_ (continuous_id.prodMap hc') ?_
      · exact (isProperMap_id.prodMap hc'.isProperMap).isClosedMap
      · refine Function.surjective_id.prodMap fun e ↦ ?_
        rcases hc e with rfl | ⟨p, rfl⟩
        exacts [⟨.inr (), rfl⟩, ⟨.inl p, rfl⟩]
    refine hq.continuous_iff.2 ?_
    rw [← (Homeomorph.prodSumDistrib :
      RelMaps B (fun _ ↦ x₀) × (P ⊕ Unit) ≃ₜ _).symm.comp_continuous_iff',
      continuous_sum_dom]
    constructor
    · have h1 : Continuous fun q : RelMaps B (fun _ ↦ x₀) × P ↦ q.1.1 q.2 :=
        (continuous_subtype_val.comp continuous_fst).eval continuous_snd
      exact h1.congr fun q ↦ (hr q.1 q.2).symm
    · exact continuous_const.congr fun q ↦ (hr0 q.1).symm
  exact {
    toFun := fun w ↦ ⟨w.1.comp c, fun p hp ↦ w.2 ((hB p).1 hp)⟩
    invFun := fun w ↦ ⟨⟨r w, hcont.comp (continuous_const.prodMk continuous_id)⟩, fun e he ↦ by
      obtain rfl := he
      exact hr0 w⟩
    left_inv := fun w ↦ Subtype.ext (ContinuousMap.ext fun e ↦ by
      rcases hc e with rfl | ⟨p, rfl⟩
      exacts [(hr0 _).trans (w.2 rfl).symm, hr _ p])
    right_inv := fun w ↦ Subtype.ext (ContinuousMap.ext fun p ↦ hr w p)
    continuous_toFun := Continuous.subtype_mk
      ((ContinuousMap.continuous_precomp c).comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (ContinuousMap.curry ⟨_, hcont⟩).continuous _ }

theorem relMapsCollapse_apply [LocallyCompactSpace P] (c : C(P, E)) (e₀ : E) {B : Set P}
    (hB : ∀ p, p ∈ B ↔ c p = e₀) (hc : ∀ e, e = e₀ ∨ ∃ p, c p = e)
    (hinj : ∀ p p', c p = c p' → p = p' ∨ c p = e₀) (x₀ : X)
    (w : RelMaps ({e₀} : Set E) fun _ ↦ x₀) (p : P) :
    (relMapsCollapse c e₀ hB hc hinj x₀ w).1 p = w.1 (c p) := rfl

end Collapse

/-! ### The fixed sphere as a quotient of a cube -/

section FixedCube

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] (H : Subgroup G)

variable (V) in
/-- The coordinates `ℝᵏ → V` of the fixed space `V^H`, `k = dim V^H`. -/
def fixedCoord : (Fin (finrank ℝ (repFixed V H)) → ℝ) →ₗ[ℝ] V :=
  (repFixed V H).subtype.comp (finBasis ℝ (repFixed V H)).equivFun.symm.toLinearMap

theorem fixedCoord_injective : Function.Injective (fixedCoord V H) :=
  Subtype.val_injective.comp (finBasis ℝ (repFixed V H)).equivFun.symm.injective

theorem exists_fixedCoord_eq {v : V} (hv : ∀ g ∈ H, g • v = v) : ∃ x, fixedCoord V H x = v :=
  ⟨(finBasis ℝ (repFixed V H)).equivFun ⟨v, hv⟩, by simp [fixedCoord]⟩

theorem smul_fixedCoord {g : G} (hg : g ∈ H) (x) : g • fixedCoord V H x = fixedCoord V H x :=
  ((finBasis ℝ (repFixed V H)).equivFun.symm x).2 g hg

theorem isClosedEmbedding_fixedCoord : IsClosedEmbedding (fixedCoord V H) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (fixedCoord_injective H))

variable (V) in
/-- The map from the cube `Iᵏ`, `k = dim V^H`, to the fixed point set of `H` in `S^V` which
collapses the boundary to the point at infinity. -/
def fixedCube : C(Fin (finrank ℝ (repFixed V H)) → I, MulAction.fixedPoints H (OnePoint V)) where
  toFun z := ⟨OnePoint.map (fixedCoord V H) (cubeToOnePoint _ z), fun g ↦ by
    generalize cubeToOnePoint _ z = p
    cases p with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (smul_fixedCoord H g.2 x)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((OnePoint.continuous_map
      (isClosedEmbedding_fixedCoord H).continuous ?_).comp (cubeToOnePoint _).continuous) _
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    exact (isClosedEmbedding_fixedCoord H).tendsto_cocompact

/-- The point at infinity as a fixed point. -/
def fixedInfty : MulAction.fixedPoints H (OnePoint V) := ⟨∞, fun _ ↦ rfl⟩

theorem fixedCube_eq_infty_iff (z) :
    fixedCube V H z = fixedInfty H ↔ z ∈ Cube.boundary (Fin (finrank ℝ (repFixed V H))) := by
  rw [← cubeToOnePoint_eq_infty_iff]
  refine Subtype.ext_iff.trans ?_
  change OnePoint.map (fixedCoord V H) (cubeToOnePoint _ z) = ∞ ↔ _
  generalize cubeToOnePoint _ z = p
  cases p with
  | infty => exact iff_of_true rfl rfl
  | coe x => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

theorem fixedCube_eq {z z'} (h : fixedCube V H z = fixedCube V H z') :
    z = z' ∨ fixedCube V H z = fixedInfty H := by
  rw [fixedCube_eq_infty_iff]
  have hinj : Function.Injective (OnePoint.map (fixedCoord V H)) :=
    Option.map_injective (fixedCoord_injective H)
  exact (eq_or_mem_boundary_of_cubeToOnePoint_eq (hinj (congrArg Subtype.val h))).imp id And.left

theorem eq_fixedInfty_or_exists (p : MulAction.fixedPoints H (OnePoint V)) :
    p = fixedInfty H ∨ ∃ z, fixedCube V H z = p := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | infty => exact .inl rfl
  | coe v =>
    refine .inr ?_
    obtain ⟨x, hx⟩ := exists_fixedCoord_eq H (v := v) fun g hg ↦
      OnePoint.coe_injective (hp ⟨g, hg⟩)
    have : ∃ z, cubeToOnePoint _ z = (x : OnePoint (Fin (finrank ℝ (repFixed V H)) → ℝ)) := by
      rcases isEmpty_or_nonempty (Fin (finrank ℝ (repFixed V H))) with he | he
      · refine ⟨fun _ ↦ 0, ?_⟩
        have h1 : cubeToOnePoint (Fin (finrank ℝ (repFixed V H))) (fun _ ↦ 0) ≠ ∞ := by
          rw [Ne, cubeToOnePoint_eq_infty_iff]
          rintro ⟨i, -⟩
          exact he.elim i
        obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 h1
        rw [← hy]
        exact congrArg _ (Subsingleton.elim _ _)
      · exact cubeToOnePoint_surjective _
    obtain ⟨z, hz⟩ := this
    refine ⟨z, Subtype.ext ?_⟩
    change OnePoint.map (fixedCoord V H) (cubeToOnePoint _ z) = (v : OnePoint V)
    rw [hz, ← hx]
    rfl

end FixedCube

/-! ### The fixed point set of the smash product -/

/-- The quotient map onto a smash product of spaces with closed base points is closed. -/
theorem Smash.isClosedMap_mk {G S Y : Type*} [Group G] [MulAction G S] [MulAction G Y]
    [TopologicalSpace S] [TopologicalSpace Y] {s₀ : S} {y₀ : Y} {hs₀ : ∀ g : G, g • s₀ = s₀}
    {hy₀ : ∀ g : G, g • y₀ = y₀} (hs : IsClosed ({s₀} : Set S)) (hy : IsClosed ({y₀} : Set Y)) :
    IsClosedMap fun p : S × Y ↦ (Smash.mk p.1 p.2 : Smash hs₀ hy₀) := by
  intro C hC
  have hW : IsClosed {p : S × Y | p.1 = s₀ ∨ p.2 = y₀} :=
    (hs.preimage continuous_fst).union (hy.preimage continuous_snd)
  refine Collapse.isClosed_iff.2 ?_
  by_cases h : ∃ p ∈ C, p.1 = s₀ ∨ p.2 = y₀
  · obtain ⟨p, hpC, hp⟩ := h
    convert hC.union hW using 1
    ext q
    constructor
    · rintro ⟨p', hp', h1⟩
      by_cases h2 : p' ∈ wedgeSubMulAction hs₀ hy₀
      · exact .inr (Collapse.mk_eq_pt_iff.1 (h1.symm.trans (Collapse.mk_of_mem h2)))
      · exact .inl ((Collapse.mk_eq_mk_iff h2).1 h1 ▸ hp')
    · rintro (hq | hq)
      · exact ⟨q, hq, rfl⟩
      · exact ⟨p, hpC, (Collapse.mk_of_mem hp).trans (Collapse.mk_of_mem hq).symm⟩
  · convert hC using 1
    ext q
    constructor
    · rintro ⟨p', hp', h1⟩
      exact (Collapse.mk_eq_mk_iff (E := wedgeSubMulAction hs₀ hy₀)
        fun h2 ↦ h ⟨p', hp', h2⟩).1 h1 ▸ hp'
    · exact fun hq ↦ ⟨q, hq, rfl⟩

section FixedSmash

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] (H : Subgroup G)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

variable (G V) in
/-- The sphere `S^V` smashed with `Y`: the suspension `Σ^V Y = S^V ∧ Y`. -/
abbrev RepSuspension : Type _ :=
  Smash (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞) hy₀

/-- The base point of the fixed point set `Y^H`. -/
def fixedBase : MulAction.fixedPoints H Y := ⟨y₀, fun g ↦ hy₀ g⟩

variable (V) in
/-- The map `Iᵏ × Y^H → (S^V ∧ Y)^H`, `k = dim V^H`, given by the collapse `Iᵏ → S^{V^H}`. -/
def fixedSmash : C((Fin (finrank ℝ (repFixed V H)) → I) × MulAction.fixedPoints H Y,
    MulAction.fixedPoints H (RepSuspension G V hy₀)) where
  toFun p := ⟨Smash.mk (fixedCube V H p.1).1 p.2.1, fun g ↦ by
    change Smash.mk (g • (fixedCube V H p.1).1) (g • p.2.1) = _
    rw [(fixedCube V H p.1).2 g, p.2.2 g]⟩
  continuous_toFun := Continuous.subtype_mk (Collapse.continuous_mk.comp (by fun_prop)) _

theorem isRelSmash_fixedSmash [T2Space Y] [TopologicalSpace G] [ContinuousSMul G Y] :
    IsRelSmash (Cube.boundary (Fin (finrank ℝ (repFixed V H)))) (fixedBase H hy₀)
      (fixedSmash V H hy₀) (⟨Smash.base, fun g ↦ Smash.smul_base (g : G)⟩ :
        MulAction.fixedPoints H (RepSuspension G V hy₀)) where
  isQuotientMap := by
    refine IsClosedMap.isQuotientMap ?_ (fixedSmash V H hy₀).continuous ?_
    · have h1 : IsClosed (MulAction.fixedPoints H Y) := isClosed_fixedPoints_of_subgroup H
      have h2 : IsProperMap fun z ↦ (fixedCube V H z).1 :=
        (continuous_subtype_val.comp (fixedCube V H).continuous).isProperMap
      have h3 : IsClosedMap (Prod.map (fun z ↦ (fixedCube V H z).1)
          (Subtype.val : MulAction.fixedPoints H Y → Y)) :=
        (h2.prodMap h1.isClosedEmbedding_subtypeVal.isProperMap).isClosedMap
      have h4 := (Smash.isClosedMap_mk (hs₀ := (onePoint_smul_infty : ∀ g : G,
        g • (∞ : OnePoint V) = ∞)) (hy₀ := hy₀) isClosed_singleton isClosed_singleton).comp h3
      intro C hC
      refine isClosed_induced_iff.2 ⟨_, h4 C hC, ?_⟩
      ext z
      constructor
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, Subtype.ext h⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
    · rintro ⟨z, hz⟩
      have hbase : ∃ p, fixedSmash V H hy₀ p = ⟨Smash.base, fun g ↦ Smash.smul_base (g : G)⟩ :=
        ⟨(fun _ ↦ 0, fixedBase H hy₀), Subtype.ext (Smash.mk_right _)⟩
      rcases Collapse.mk_or_pt z with ⟨⟨s, y⟩, rfl⟩ | rfl
      · by_cases hw : (s, y) ∈ wedgeSubMulAction (onePoint_smul_infty : ∀ g : G,
            g • (∞ : OnePoint V) = ∞) hy₀
        · obtain ⟨p, hp⟩ := hbase
          exact ⟨p, hp.trans (Subtype.ext (Collapse.mk_of_mem hw).symm)⟩
        · have h1 : ∀ g : H, g • s = s ∧ g • y = y := fun g ↦
            Prod.mk.inj ((Collapse.mk_eq_mk_iff hw).1 (hz g).symm).symm
          rcases eq_fixedInfty_or_exists H ⟨s, fun g ↦ (h1 g).1⟩ with h2 | ⟨c, h2⟩
          · exact (hw (.inl (congrArg Subtype.val h2))).elim
          · refine ⟨(c, ⟨y, fun g ↦ (h1 g).2⟩), Subtype.ext ?_⟩
            exact congrArg (fun q : MulAction.fixedPoints H (OnePoint V) ↦
              (Smash.mk q.1 y : RepSuspension G V hy₀)) h2
      · exact hbase
  map_eq p hp := by
    refine Subtype.ext ?_
    rcases hp with hp | hp
    · rw [← fixedCube_eq_infty_iff] at hp
      change Smash.mk (fixedCube V H p.1).1 p.2.1 = _
      rw [hp]
      exact Smash.mk_left _
    · change Smash.mk (fixedCube V H p.1).1 p.2.1 = _
      rw [hp]
      exact Smash.mk_right _
  eq_of_map_eq p q h := by
    have h1 : (Smash.mk (fixedCube V H p.1).1 p.2.1 : RepSuspension G V hy₀) =
      Smash.mk (fixedCube V H q.1).1 q.2.1 := congrArg Subtype.val h
    have h2 : ∀ p : (Fin (finrank ℝ (repFixed V H)) → I) × MulAction.fixedPoints H Y,
        ((fixedCube V H p.1).1, p.2.1) ∈ wedgeSubMulAction (onePoint_smul_infty : ∀ g : G,
          g • (∞ : OnePoint V) = ∞) hy₀ →
        p.1 ∈ Cube.boundary (Fin (finrank ℝ (repFixed V H))) ∨ p.2 = fixedBase H hy₀ := by
      rintro p (hp | hp)
      · exact .inl ((fixedCube_eq_infty_iff H p.1).1 (Subtype.ext hp))
      · exact .inr (Subtype.ext hp)
    by_cases hp : ((fixedCube V H p.1).1, p.2.1) ∈ wedgeSubMulAction (onePoint_smul_infty :
      ∀ g : G, g • (∞ : OnePoint V) = ∞) hy₀
    · refine .inr ⟨h2 p hp, h2 q ?_⟩
      exact Collapse.mk_eq_pt_iff.1 (h1.symm.trans (Collapse.mk_of_mem hp))
    · obtain ⟨h3, h4⟩ := Prod.mk.inj ((Collapse.mk_eq_mk_iff hp).1 h1)
      refine .inl (Prod.ext ((fixedCube_eq H (Subtype.ext h3)).resolve_right fun h5 ↦ hp (.inl ?_))
        (Subtype.ext h4))
      exact congrArg Subtype.val h5

end FixedSmash

end TopComb

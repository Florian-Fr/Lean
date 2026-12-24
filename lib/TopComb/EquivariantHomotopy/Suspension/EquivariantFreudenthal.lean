module

public import TopComb.EquivariantHomotopy.Suspension.FixedSmash
public import TopComb.EquivariantHomotopy.Suspension.LoopRestriction

/-!
# The equivariant suspension theorem

Let a finite group `G` act linearly on the finite dimensional real vector space `V`, and let `Y` be
a Hausdorff pointed `G`-space. Let `η : Y → Ω^V Σ^V Y` be the `G`-map adjoint to the identity of
`Σ^V Y = S^V ∧ Y`. If

* `n(H) ≤ 2 Hur(Y^H) - 1` for all subgroups `H` with `dim V^H > 0`, and
* `n(H) ≤ Hur(Y^K) - 1` for all subgroups `K ≤ H` with `dim V^K > dim V^H`,

then `η^H : Y^H → (Ω^V Σ^V Y)^H` is `n(H)`-connected for all `H`
(`TopComb.isNuEquivalence_smashUnit`). Here `Hur(B)` is the largest `k` such that `π_i(B) = 0` for
`i < k` (`TopComb.hurewiczIndex`). This is the equivariant Freudenthal suspension theorem,
II.(2.10) of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 109, for finite groups.

The base point of each fixed point set is assumed to have the homotopy extension property.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module Filter OnePoint unitInterval TauCeti
open scoped Topology.Homotopy

universe u v w

namespace TopComb

/-! ### The Hurewicz index -/

/-- The number `Hur(B)`, the largest `k ∈ {0, 1, …, ∞}` such that `B` is non-empty and
`π_i(B) = 0` for all `i < k` and all base points (tom Dieck, *Transformation Groups*, p. 108). -/
def hurewiczIndex (B : Type*) [TopologicalSpace B] : ℕ∞ :=
  ⨆ (k : ℕ) (_ : PiVanishBelow k B), (k : ℕ∞)

theorem piVanishBelow_zero (B : Type*) [TopologicalSpace B] [Nonempty B] : PiVanishBelow 0 B :=
  ⟨inferInstance, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩

/-- `k ≤ Hur(B)` if and only if the homotopy groups of `B` vanish below `k`. -/
theorem le_hurewiczIndex_iff {B : Type*} [TopologicalSpace B] [Nonempty B] {k : ℕ} :
    (k : ℕ∞) ≤ hurewiczIndex B ↔ PiVanishBelow k B := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact piVanishBelow_zero B
    · have h1 : ((k - 1 : ℕ) : ℕ∞) < hurewiczIndex B :=
        lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hk one_pos) h
      obtain ⟨m, hm⟩ := lt_iSup_iff.1 h1
      obtain ⟨hB, hm⟩ := lt_iSup_iff.1 hm
      exact hB.mono (by
        have : k - 1 < m := by exact_mod_cast hm
        omega)
  · exact fun h ↦ le_iSup₂_of_le k h le_rfl

/-! ### The unit on fixed point sets -/

/-- For a one-point space `P` and `B = ∅` the map `Y → Map(P, Z)` adjoint to `μ` is a
homeomorphism, so that it is `n`-connected for all `n`. -/
theorem IsRelSmash.isNConnected_adj_of_unique {P Y Z : Type*} [TopologicalSpace P] [Unique P]
    [TopologicalSpace Y] [TopologicalSpace Z] {y₀ : Y} {μ : C(P × Y, Z)} {z₀ : Z}
    {B : Set P} (h : IsRelSmash B y₀ μ z₀) (hB : B = ∅) (n : ℕ) : h.adj.IsNConnected n := by
  subst hB
  have hinj : Function.Injective μ := fun p q hpq ↦ by
    rcases h.eq_of_map_eq p q hpq with h1 | ⟨h1, h2⟩
    · exact h1
    · exact Prod.ext (Subsingleton.elim _ _) ((h1.resolve_left (notMem_empty _)).trans
        (h2.resolve_left (notMem_empty _)).symm)
  let ν : Z → P × Y := Function.surjInv h.isQuotientMap.surjective
  have hν : ∀ z, μ (ν z) = z := Function.surjInv_eq h.isQuotientMap.surjective
  have hνc : Continuous ν := h.isQuotientMap.continuous_iff.2
    (continuous_id.congr fun p ↦ (hinj (hν (μ p))).symm)
  refine isNConnected_of_hasDiskLifting fun q _ a b hab ↦ ?_
  have hb : ∀ x, h.adj (ν ((b x).1 default)).2 = b x := fun x ↦ by
    refine Subtype.ext (ContinuousMap.ext fun p ↦ ?_)
    rw [h.adj_apply, Subsingleton.elim p default]
    have h1 : ((default : P), (ν ((b x).1 default)).2) = ν ((b x).1 default) :=
      Prod.ext (Subsingleton.elim _ _) rfl
    exact (congrArg μ h1).trans (hν _)
  have hb' : Continuous fun x ↦ (b x).1 default :=
    (continuous_eval_const default).comp (continuous_subtype_val.comp b.continuous)
  refine ⟨⟨fun x ↦ (ν ((b x).1 default)).2, continuous_snd.comp (hνc.comp hb')⟩, fun x ↦ ?_,
    b.comp ContinuousMap.snd, fun _ ↦ rfl, fun x ↦ (hb x).symm, fun _ _ ↦ rfl⟩
  have h1 : ν ((b x).1 default) = (default, a x) := hinj ((hν _).trans (by
    rw [hab x]
    rfl))
  exact congrArg Prod.snd h1

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

variable [T2Space Y] [TopologicalSpace G] [DiscreteTopology G] [Finite G] [ContinuousSMul G Y]
  [ContinuousConstSMul G V]

variable (G V) in
/-- The space `Ω^V Σ^V Y` of pointed maps `S^V → S^V ∧ Y`. -/
abbrev RepLoopSuspension : Type _ :=
  PointedMaps (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)
    (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base)

instance : ContinuousConstSMul G (OnePoint V) :=
  have : ContinuousSMul G V := continuousSMul_of_discreteTopology G V
  inferInstance

instance : ContinuousSMul G (OnePoint V) := continuousSMul_of_discreteTopology G _

variable (G V) in
/-- The unit `η : Y → Ω^V Σ^V Y`, `η(y)(s) = s ∧ y`, as a continuous map. -/
def repUnit : C(Y, RepLoopSuspension G V hy₀) :=
  (smashUnit onePoint_smul_infty hy₀).1.toContinuousMap

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [T2Space Y] in
theorem repUnit_smul (g : G) (y : Y) : repUnit G V hy₀ (g • y) = g • repUnit G V hy₀ y :=
  (smashUnit onePoint_smul_infty hy₀).1.map_smul g y

omit [FiniteDimensional ℝ V] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [ContinuousConstSMul G V] in
theorem repFixed_map (H : Subgroup G) (J : Subgroup H) :
    repFixed V J = repFixed V (J.map H.subtype) := by
  ext v
  rw [mem_repFixed, mem_repFixed]
  constructor
  · rintro h _ ⟨g, hg, rfl⟩
    exact h g hg
  · exact fun h g hg ↦ h g ⟨g, hg, rfl⟩

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
theorem fixedPoints_map (H : Subgroup G) (J : Subgroup H) (X : Type*) [MulAction G X] :
    MulAction.fixedPoints J X = MulAction.fixedPoints (J.map H.subtype) X := by
  ext x
  constructor
  · rintro h ⟨_, g, hg, rfl⟩
    exact h ⟨g, hg⟩
  · exact fun h g ↦ h ⟨g.1, g, g.2, rfl⟩

omit [DiscreteTopology G] [Finite G]
  [ContinuousConstSMul G V] in
/-- The homotopy groups of `(Σ^V Y)^H` vanish below `Hur(Y^H) + dim V^H`. -/
theorem piVanishBelow_repSuspension (H : Subgroup G) {m : ℕ}
    (h : HasHomotopyExtensionProperty ({fixedBase H hy₀} : Set (MulAction.fixedPoints H Y)))
    (hY : PiVanishBelow m (MulAction.fixedPoints H Y)) :
    PiVanishBelow (m + finrank ℝ (repFixed V H))
      (MulAction.fixedPoints H (RepSuspension G V hy₀)) :=
  (isRelSmash_fixedSmash H hy₀).piVanishBelow (.cube _) isClosed_singleton h hY

/-- **The equivariant suspension theorem of Freudenthal for one subgroup.** -/
theorem isNConnected_fixedSetMap_repUnit (H : Subgroup G) {n : ℕ}
    (hc : ∀ K ≤ H, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : 0 < finrank ℝ (repFixed V H) →
      ∃ m, PiVanishBelow m (MulAction.fixedPoints H Y) ∧ n < 2 * m)
    (h2 : ∀ K ≤ H, finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K) →
      PiVanishBelow (n + 1) (MulAction.fixedPoints K Y)) :
    (fixedSetMap (repUnit G V hy₀) (repUnit_smul hy₀) H).IsNConnected n := by
  -- The restriction to the fixed sphere, and its description by the cube.
  let e := relMapsCollapse (fixedCube V H) (fixedInfty H)
    (fun z ↦ (fixedCube_eq_infty_iff H z).symm) (eq_fixedInfty_or_exists H)
    (fun _ _ ↦ fixedCube_eq H) (⟨Smash.base, fun g ↦ Smash.smul_base (g : G)⟩ :
        MulAction.fixedPoints H (RepSuspension G V hy₀))
  let ρ := LoopRestriction.restrictFixed (B := RepSuspension G V hy₀) (s₀ := (∞ : OnePoint V))
    onePoint_smul_infty Smash.smul_base H
  have hadj : (isRelSmash_fixedSmash (V := V) H hy₀).adj.IsNConnected n := by
    rcases Nat.eq_zero_or_pos (finrank ℝ (repFixed V H)) with h0 | h0
    · have : IsEmpty (Fin (finrank ℝ (repFixed V H))) := by
        rw [h0]
        infer_instance
      have hB : Cube.boundary (Fin (finrank ℝ (repFixed V H))) = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦ hz.elim fun i _ ↦ isEmptyElim i
      exact (isRelSmash_fixedSmash H hy₀).isNConnected_adj_of_unique hB n
    · obtain ⟨m, hm, hn⟩ := h1 h0
      exact (isRelSmash_fixedSmash H hy₀).isNConnected_adj (.cube _) isClosed_singleton
        (hc H le_rfl) hm hn
  let e' : C(RelMaps ({fixedInfty H} : Set (MulAction.fixedPoints H (OnePoint V))) _,
      RelMaps (Cube.boundary (Fin (finrank ℝ (repFixed V H)))) fun _ ↦
        (⟨Smash.base, fun g ↦ Smash.smul_base (g : G)⟩ :
          MulAction.fixedPoints H (RepSuspension G V hy₀))) := ⟨e, e.continuous⟩
  have hcomp : (e'.comp ρ).comp (fixedSetMap (repUnit G V hy₀) (repUnit_smul hy₀) H) =
      (isRelSmash_fixedSmash (V := V) H hy₀).adj :=
    ContinuousMap.ext fun y ↦ Subtype.ext (ContinuousMap.ext fun z ↦ Subtype.ext rfl)
  refine isNConnected_of_comp (g := e'.comp ρ) (hcomp ▸ hadj)
    (isNConnected_of_hasDiskLifting fun q hq ↦ ?_)
  have : ContinuousConstSMul H V := ⟨fun g ↦ continuous_const_smul (g : G)⟩
  obtain ⟨K, hK⟩ := RepSphere.exists_relGCWComplex_onePoint H V
  have hρ : HasDiskLifting ρ q := by
    refine LoopRestriction.hasDiskLifting_restrictFixed H K fun j c ↦ ?_
    obtain ⟨h3, h4⟩ := hK j c
    have h5 : repFixed V (⊤ : Subgroup H) = repFixed V H := by
      rw [repFixed_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [h5, repFixed_map] at h4
    rw [repFixed_map] at h3
    have hle : (K.isotropy j c).map H.subtype ≤ H := Subgroup.map_subtype_le _
    have h6 := piVanishBelow_repSuspension (V := V) hy₀ _ (hc _ hle) (h2 _ hle h4)
    rw [fixedPoints_map]
    exact h6.mono (by omega)
  exact hρ.homeomorph_comp (Homeomorph.refl _) e

/-- **The equivariant suspension theorem of Freudenthal** (tom Dieck, *Transformation Groups*,
II.(2.10), p. 109). Let a finite group `G` act linearly on `V` and let `Y` be a Hausdorff pointed
`G`-space such that the base point has the homotopy extension property in each fixed point set.
If `ν(H) ≤ 2 Hur(Y^H) - 1` whenever `dim V^H > 0`, and `ν(H) ≤ Hur(Y^K) - 1` whenever `K ≤ H` and
`dim V^K > dim V^H`, then `η : Y → Ω^V Σ^V Y` is a `ν`-equivalence. -/
theorem isNuEquivalence_repUnit {ν : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, 0 < finrank ℝ (repFixed V H) →
      ν H + 1 ≤ 2 * hurewiczIndex (MulAction.fixedPoints H Y))
    (h2 : ∀ K H : Subgroup G, K ≤ H → finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K) →
      ν H + 1 ≤ hurewiczIndex (MulAction.fixedPoints K Y)) :
    IsNuEquivalence (repUnit G V hy₀) (repUnit_smul hy₀) ν := by
  intro H _ n hn
  have hne : ∀ K : Subgroup G, Nonempty (MulAction.fixedPoints K Y) := fun K ↦ ⟨fixedBase K hy₀⟩
  have hn1 : ((n + 1 : ℕ) : ℕ∞) ≤ ν H + 1 := by
    push_cast
    gcongr
  refine isNConnected_fixedSetMap_repUnit hy₀ H (fun K _ ↦ hc K) (fun h0 ↦ ?_) fun K hK hlt ↦
    le_hurewiczIndex_iff.1 (hn1.trans (h2 K H hK hlt))
  have h3 := hn1.trans (h1 H h0)
  generalize hk : hurewiczIndex (MulAction.fixedPoints H Y) = k at h3
  cases k with
  | top => exact ⟨n + 1, le_hurewiczIndex_iff.1 (hk ▸ le_top), by omega⟩
  | coe k =>
    refine ⟨k, le_hurewiczIndex_iff.1 hk.ge, ?_⟩
    have : n + 1 ≤ 2 * k := by exact_mod_cast h3
    omega

end TopComb

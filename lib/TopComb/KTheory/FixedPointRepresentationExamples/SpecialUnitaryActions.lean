module

public import TopComb.Cohomology.LieGroups.SpecialUnitaryBlocks
public import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumConnectivity
public import TopComb.KTheory.FixedPointRepresentationExamples.LieGroupFramings
public import TopComb.KTheory.FixedPointRepresentationExamples.OddOrderCohomology
public import TopComb.KTheory.FixedPointRepresentationExamples.SpecialUnitaryManifold
public import TopComb.KTheory.FixedPointRepresentationExamples.UnitaryOddHomotopy
public import TopComb.TransformationGroups.FixedPointRepresentationsProducts

@[expose] public section

/-!
# Actions of the group of order 3 on the special unitary groups

* `TopComb.simplyConnectedSpace_specialUnitaryGroup`: `SU(n)`, `n ≥ 1`, is simply connected;
* `TopComb.subsingleton_homotopyGroup_specialUnitaryGroup`: `π_{2j}(SU(n)) = 0` for `1 ≤ j < n`;
* `TopComb.exists_injective_homotopyGroup_specialUnitaryGroup`: `π_{2j-1}(SU(n))`, `1 ≤ j ≤ n`, is
  isomorphic to a subgroup of `ℤ`;
* `TopComb.nonempty_tangentRep_iso_of_trivial_tangentBundle`: a criterion for the equivalence of the
  representations at the fixed points of actions of the group of order 3 on manifolds with a stably
  trivial tangent bundle;
* `TopComb.nonempty_tangentRep_iso_of_homeomorph_specialUnitaryGroup`: the criterion for manifolds
  which are homeomorphic to `SU(n)`, `n ≠ 3, 5`;
* `TopComb.nonempty_tangentRep_iso_specialUnitaryGroup`: the representations at the fixed points of
  a smooth action of the group of order 3 on `SU(n)`, `n ≠ 3, 5`, are equivalent.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Exercise VI.11 (p. 367).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction Module Matrix
open TopologicalSpace (IsNConnected isNConnected_iff)
open scoped Manifold ContDiff Topology.Homotopy

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle _root_.TopComb.Geometry

/-! ### Homotopy groups of the special unitary groups -/

section Homotopy

/-- **The special unitary groups are simply connected.** -/
theorem simplyConnectedSpace_specialUnitaryGroup {n : ℕ} (hn : n ≠ 0) :
    SimplyConnectedSpace (specialUnitaryGroup (Fin n) ℂ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have : Subsingleton (specialUnitaryGroup (Fin 1) ℂ) := ⟨fun A B => Subtype.ext <| by
    have h : ∀ C : specialUnitaryGroup (Fin 1) ℂ, C.1 = 1 := fun C => by
      ext i j
      have h1 := (mem_specialUnitaryGroup_iff.1 C.2).2
      rw [det_fin_one] at h1
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1, one_apply_eq]
    rw [h A, h B]⟩
  have h1 : IsNConnected 1 (specialUnitaryGroup (Fin 1) ℂ) := by
    refine isNConnected_iff.2 ⟨⟨1⟩, fun k _ x => ⟨fun a b => ?_⟩⟩
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q => exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)
  have h2 := (special_unitary_blocks_connected r 1 one_pos).mono (show 1 ≤ 2 * 1 by omega)
  exact (isNConnected_target h2 h1).simplyConnectedSpace le_rfl

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The homotopy groups of a space `M` which is homeomorphic to `SU(n)` are isomorphic to subgroups
of the homotopy groups of `U(n)`. -/
theorem exists_injective_homotopyGroup_hom (hn : n ≠ 0) (e : M ≃ₜ specialUnitaryGroup (Fin n) ℂ)
    (x : M) (k : ℕ) [NeZero k] :
    ∃ Φ : HomotopyGroup (Fin k) M x →* HomotopyGroup (Fin k) (unitaryGroup (Fin n) ℂ) 1,
      Injective Φ := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let f : C(M, unitaryGroup (Fin n) ℂ) := (suInclusion n).comp ⟨fun y => (e x)⁻¹ * e y, by fun_prop⟩
  let g : C(unitaryGroup (Fin n) ℂ, M) :=
    (⟨fun A => e.symm (e x * A), by fun_prop⟩ : C(specialUnitaryGroup (Fin n) ℂ, M)).comp
      (specialUnitaryRetraction i)
  have hf : f x = 1 := by
    refine Subtype.ext ?_
    change ((e x)⁻¹ * e x : specialUnitaryGroup (Fin n) ℂ).1 = 1
    rw [inv_mul_cancel]
    rfl
  have hgf : ∀ y, g (f y) = y := fun y => by
    change e.symm (e x * specialUnitaryRetraction i (suInclusion n ((e x)⁻¹ * e y))) = y
    rw [specialPart_inclusion, mul_inv_cancel_left, e.symm_apply_apply]
  have : Nonempty (Fin k) := ⟨0⟩
  exact ⟨HomotopyGroup.mapHom f hf, LeftInverse.injective (g := HomotopyGroup.map g
    (hf ▸ hgf x)) fun a => HomotopyGroup.map_map_of_comp_eq_id g f hf _ (ContinuousMap.ext hgf) a⟩

/-- **The homotopy groups of the special unitary groups in even degrees**: `π_{2j}(SU(n)) = 0` for
`1 ≤ j < n`, for every space homeomorphic to `SU(n)`. -/
theorem subsingleton_homotopyGroup_specialUnitaryGroup (e : M ≃ₜ specialUnitaryGroup (Fin n) ℂ)
    (x : M) {j k : ℕ} [NeZero j] (hk : k = 2 * j) (hj : j < n) :
    Subsingleton (HomotopyGroup (Fin k) M x) := by
  subst hk
  obtain ⟨Φ, hΦ⟩ := exists_injective_homotopyGroup_hom (by omega) e x (2 * j)
  have := subsingleton_homotopyGroup_unitaryGroup hj (1 : unitaryGroup (Fin n) ℂ)
  exact hΦ.subsingleton

/-- **The homotopy groups of the special unitary groups in odd degrees**: `π_k(SU(n))`,
`k = 2j - 1`, `1 ≤ j ≤ n`, is isomorphic to a subgroup of `ℤ`, for every space homeomorphic to
`SU(n)`. -/
theorem exists_injective_homotopyGroup_specialUnitaryGroup
    (e : M ≃ₜ specialUnitaryGroup (Fin n) ℂ) (x : M) {j k : ℕ} [NeZero k] (hk : k + 1 = 2 * j)
    (hj : j ≤ n) : ∃ Φ : Additive (HomotopyGroup (Fin k) M x) →+ ℤ, Injective Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_injective_homotopyGroup_hom (by omega) e x k
  obtain ⟨Ψ, hΨ⟩ := exists_injective_homotopyGroup_unitaryGroup hk hj
  exact ⟨Ψ.comp (MonoidHom.toAdditive Φ), hΨ.comp hΦ⟩

end Homotopy

/-! ### Actions of the group of order 3 -/

section Actions

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]

/-- **Actions of the group of order 3 on manifolds with a stably trivial tangent bundle.** Let the
group `G` of order 3 act smoothly on a simply connected manifold `M` whose tangent bundle is stably
trivial, let `x` and `y` be fixed points, and let `n ≥ 1`. Assume that `π_i(M, x) = 0` for even `i`
and that `π_i(M, x)` is isomorphic to a subgroup of `ℤ` for odd `i`, `2 ≤ i ≤ 2n - 1`, and that the
dimension of `M` is less than `2 · 3^[n/2]`. Then the representations of `G` on the tangent spaces
at `x` and at `y` are equivalent. -/
theorem nonempty_tangentRep_iso_of_trivial_tangentBundle (h3 : Nat.card G = 3)
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [SimplyConnectedSpace M] (hT : (tangentBundleOf IM M).IsStablyTrivial)
    [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {n : ℕ} (hn : n ≠ 0)
    (h0 : ∀ i, i + 2 ≤ 2 * n - 1 → Even i → Subsingleton (HomotopyGroup (Fin (i + 2)) M x))
    (h1 : ∀ i, i + 2 ≤ 2 * n - 1 → Odd i →
      ∃ Φ : Additive (HomotopyGroup (Fin (i + 2)) M x) →+ ℤ, Injective Φ)
    (hd : finrank ℝ EM < 2 * 3 ^ (n / 2)) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : IsCyclic G := have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    isCyclic_of_prime_card h3
  obtain ⟨χ, hχ⟩ := exists_injective_character G
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  refine nonempty_tangentRep_iso_of_isStablyDivisible J IM hx hy h3 hχ hn (fun i hi => ?_)
    (fun ψ => (hT.isStablyDivisible (by omega)).pullback ψ) hd
  obtain h | h := Nat.even_or_odd i
  · have := h0 i hi h
    exact subsingleton_groupCohomology_homotopyRep hx
  · obtain ⟨Φ, hΦ⟩ := h1 i hi h
    exact subsingleton_groupCohomology_homotopyRep_of_injective (by rw [h3]; decide) hx h Φ hΦ

/-- The numerical condition of the exercise: `n² - 1 < 2 · 3^[n/2]` for all `n ≥ 1` except `3` and
`5`. -/
theorem sq_le_two_mul_three_pow {n : ℕ} (hn : n ≠ 0) (h3 : n ≠ 3) (h5 : n ≠ 5) :
    n ^ 2 ≤ 2 * 3 ^ (n / 2) := by
  have h : ∀ k, (2 * k + 7) ^ 2 ≤ 2 * 3 ^ (k + 3) := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : (2 * (k + 1) + 7) ^ 2 ≤ 3 * (2 * k + 7) ^ 2 :=
        Nat.le.intro (k := 8 * k ^ 2 + 48 * k + 66) (by ring)
      rw [show k + 1 + 3 = k + 3 + 1 by ring, pow_succ 3 (k + 3)]
      linarith
  obtain hn6 | hn6 := lt_or_ge n 6
  · interval_cases n <;> simp_all
  · obtain ⟨k, hk⟩ : ∃ k, n / 2 = k + 3 := ⟨n / 2 - 3, by omega⟩
    rw [hk]
    exact (Nat.pow_le_pow_left (by omega) 2).trans (h k)

/-- **Actions of the group of order 3 on manifolds homeomorphic to `SU(n)`**: let `M` be a smooth
manifold which is homeomorphic to `SU(n)`, `n ≠ 3, 5`, and whose tangent bundle is stably trivial.
Then the representations of the group `G` of order 3 at any two fixed points of a smooth action on
`M` are equivalent. -/
theorem nonempty_tangentRep_iso_of_homeomorph_specialUnitaryGroup (h3 : Nat.card G = 3) {n : ℕ}
    (hn3 : n ≠ 3) (hn5 : n ≠ 5)
    {M : Type} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (e : M ≃ₜ specialUnitaryGroup (Fin n) ℂ) (hT : (tangentBundleOf 𝓘(ℝ, EM) M).IsStablyTrivial)
    [MulAction G M] [ContMDiffSMul J 𝓘(ℝ, EM) ∞ G M] {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J 𝓘(ℝ, EM) hx ≅ tangentRep J 𝓘(ℝ, EM) hy) := by
  obtain rfl | hn := eq_or_ne n 0
  · obtain rfl : x = y := e.injective (Subtype.ext (Subsingleton.elim _ _))
    exact ⟨Iso.refl _⟩
  have := simplyConnectedSpace_specialUnitaryGroup hn
  have : SimplyConnectedSpace M := e.toHomotopyEquiv.simplyConnectedSpace
  refine nonempty_tangentRep_iso_of_trivial_tangentBundle J h3 𝓘(ℝ, EM) hT hx hy hn
    (fun i hi h => ?_) (fun i hi h => ?_) ?_
  · obtain ⟨j, hj⟩ := h
    exact subsingleton_homotopyGroup_specialUnitaryGroup e x (j := j + 1) (by omega) (by omega)
  · obtain ⟨j, hj⟩ := h
    exact exists_injective_homotopyGroup_specialUnitaryGroup e x (j := j + 2) (by omega) (by omega)
  · have h1 := finrank_add_one_le_of_homeomorph_specialUnitaryGroup (E := EM) hn e
    have h2 := sq_le_two_mul_three_pow hn hn3 hn5
    omega

/-- **Actions of the group of order 3 on the special unitary groups**: the representations of the
group `G` of order 3 at any two fixed points of a smooth action on the underlying manifold of the
Lie group `SU(n)`, `n ≠ 3, 5`, are equivalent (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Exercise VI.11 (p. 367)). The charts of `SU(n)` are any charts for which `SU(n)` is a Lie
group. -/
theorem nonempty_tangentRep_iso_specialUnitaryGroup (h3 : Nat.card G = 3) {n : ℕ}
    (hn3 : n ≠ 3) (hn5 : n ≠ 5) [ChartedSpace EM (specialUnitaryGroup (Fin n) ℂ)]
    [LieGroup 𝓘(ℝ, EM) ∞ (specialUnitaryGroup (Fin n) ℂ)]
    [MulAction G (specialUnitaryGroup (Fin n) ℂ)]
    [ContMDiffSMul J 𝓘(ℝ, EM) ∞ G (specialUnitaryGroup (Fin n) ℂ)]
    {x y : specialUnitaryGroup (Fin n) ℂ}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J 𝓘(ℝ, EM) hx ≅ tangentRep J 𝓘(ℝ, EM) hy) := by
  have : IsManifold 𝓘(ℝ, EM) 1 (specialUnitaryGroup (Fin n) ℂ) := .of_le (n := ∞) (by simp)
  exact nonempty_tangentRep_iso_of_homeomorph_specialUnitaryGroup J h3 hn3 hn5 (.refl _)
    hasFraming_lieGroup.isStablyTrivial hx hy

end Actions

end TopComb

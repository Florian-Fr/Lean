module

public import TopComb.Cech.NewmanManifold

@[expose] public section

/-!
# Orbits of large diameter: Corollaries III.9.6 and III.9.7

Bredon, *Introduction to Compact Transformation Groups*, Corollaries III.9.6 and III.9.7
(p. 158), consequences of Theorem III.9.4 (`Cech/NewmanManifold.lean`) for effective actions of
nontrivial compact Lie groups.

* `Cech.exists_pos_forall_exists_lt_diam_orbit`: **Corollary III.9.6**, on a connected metric
  `n`-manifold there is `ε > 0` such that every such action has an orbit of diameter `> ε`.
* `Cech.not_exists_forall_diam_orbit_le`: **Corollary III.9.7**, on `ℝⁿ` with the euclidean
  metric no such action has orbits of uniformly bounded diameter (conjugation by the dilation
  `x ↦ t x`, through `Cech.false_of_forall_dist_le`).
-/

noncomputable section

open Set Metric Topology MulAction
open scoped OnePoint Pointwise

namespace TopComb.Cech

universe u

/-- **Corollary III.9.6** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.9.6, p. 158). Let `M` be a connected `n`-manifold with a metric. There is `ε > 0`
such that every effective action of a nontrivial compact Lie group `G` on `M` has an orbit of
diameter larger than `ε`. Proof as printed: `ε` is a third of a Lebesgue number of the covering of
Theorem III.9.4 on the compact set `M − U₀`, where `∞ ∈ U₀`. -/
theorem exists_pos_forall_exists_lt_diam_orbit {n : ℕ} {M : Type u} [MetricSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ ε > 0, ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [Nontrivial G],
      TopologicalGroup.IsFiniteDimRealLieGroup G →
      ∀ [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M],
        ∃ y : M, ε < diam (orbit G y) := by
  obtain ⟨ι, _, U, hUo, hUc, hU⟩ :=
    exists_finite_covering_not_forall_orbit_subset (n := n) (M := M)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hUc ▸ mem_univ (∞ : OnePoint M))
  have hK : IsCompact ((↑) ⁻¹' U i₀ : Set M)ᶜ := ((OnePoint.isOpen_iff_of_mem hi₀).1 (hUo i₀)).2
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i => ((↑) ⁻¹' U i : Set M)) (fun i => (hUo i).preimage OnePoint.continuous_coe)
    fun y _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hUc ▸ mem_univ (y : OnePoint M))
      exact mem_iUnion.2 ⟨i, hi⟩
  refine ⟨δ / 3, by positivity, fun G _ _ _ _ hG _ _ _ => ?_⟩
  by_contra h
  push Not at h
  refine hU G hG fun x => ?_
  have hb : Bornology.IsBounded (orbit G x) :=
    (isCompact_range (continuous_id.smul continuous_const :
      Continuous fun g : G => g • x)).isBounded
  have hdist : ∀ g : G, dist (g • x) x ≤ δ / 3 := fun g =>
    (dist_le_diam_of_mem hb (mem_orbit x g) (mem_orbit_self x)).trans (h x)
  by_cases hz : ∃ z ∈ ((↑) ⁻¹' U i₀ : Set M)ᶜ, dist z x ≤ δ / 3
  · obtain ⟨z, hzK, hzx⟩ := hz
    obtain ⟨i, hi⟩ := hδU z hzK
    refine ⟨i, ?_⟩
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine hi ?_
    rw [mem_ball]
    calc dist (g • x) z ≤ dist (g • x) x + dist x z := dist_triangle _ _ _
      _ ≤ δ / 3 + δ / 3 := add_le_add (hdist g) (by rw [dist_comm]; exact hzx)
      _ < δ := by linarith
  · push Not at hz
    refine ⟨i₀, ?_⟩
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    by_contra hg
    exact absurd (hdist g) (not_le.2 (hz _ hg))

/-- **Conjugating an action by a dilation** (Bredon, p. 158, proof of Corollary III.9.7): if
an effective action of a nontrivial compact Lie group on `ℝⁿ`, given by `f`, moves no point by
more than `C` within its orbit, then `x ↦ t⁻¹ f(g, t x)` with `t = (C + 1)/ε` has all orbits of
diameter `≤ t⁻¹ C < ε`, against Corollary III.9.6. The action is an explicit function here, so
that the conjugated action is the only `MulAction` instance in the proof. -/
theorem false_of_forall_dist_le {n : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [Nontrivial G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : G → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf1 : ∀ x, f 1 x = x)
    (hfm : ∀ g h x, f (g * h) x = f g (f h x)) (hfc : Continuous fun p : G × _ => f p.1 p.2)
    (hff : ∀ g h, (∀ x, f g x = f h x) → g = h) (C : ℝ)
    (hC : ∀ y g h, dist (f g y) (f h y) ≤ C) : False := by
  obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_exists_lt_diam_orbit (n := n)
    (M := EuclideanSpace ℝ (Fin n))
  have hC0 : 0 ≤ C := (dist_self _).symm.le.trans (hC 0 1 1)
  set t := (C + 1) / ε
  have ht : 0 < t := by positivity
  -- the conjugated action `x ↦ t⁻¹ (g (t x))`
  let _ : MulAction G (EuclideanSpace ℝ (Fin n)) :=
    { smul := fun g x => t⁻¹ • f g (t • x)
      one_smul := fun x => by
        change t⁻¹ • f 1 (t • x) = x
        rw [hf1, inv_smul_smul₀ ht.ne']
      mul_smul := fun g h x => by
        change t⁻¹ • f (g * h) (t • x) = t⁻¹ • f g (t • (t⁻¹ • f h (t • x)))
        rw [smul_inv_smul₀ ht.ne', hfm] }
  have : ContinuousSMul G (EuclideanSpace ℝ (Fin n)) := ⟨by
    change Continuous fun p : G × EuclideanSpace ℝ (Fin n) => t⁻¹ • f p.1 (t • p.2)
    exact (hfc.comp (continuous_fst.prodMk (continuous_snd.const_smul t))).const_smul t⁻¹⟩
  have : FaithfulSMul G (EuclideanSpace ℝ (Fin n)) := ⟨fun {g h} hgh => hff g h fun x => by
    have := hgh (t⁻¹ • x)
    change t⁻¹ • f g (t • (t⁻¹ • x)) = t⁻¹ • f h (t • (t⁻¹ • x)) at this
    rw [smul_inv_smul₀ ht.ne'] at this
    exact smul_right_injective _ (inv_ne_zero ht.ne') this⟩
  obtain ⟨y, hy⟩ := hε' G hG
  -- its orbits have diameter at most `t⁻¹ C < ε`
  have hle : diam (orbit G y) ≤ t⁻¹ * C := by
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    change dist (t⁻¹ • f g (t • y)) (t⁻¹ • f h (t • y)) ≤ _
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact mul_le_mul_of_nonneg_left (hC _ _ _) (inv_nonneg.2 ht.le)
  have hlt : t⁻¹ * C < ε := by
    rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Corollary III.9.7** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.9.7, p. 158). Let `ℝⁿ` have the euclidean metric. An effective action of a
nontrivial compact Lie group `G` on `ℝⁿ` cannot have orbits of uniformly bounded diameter. Proof
as printed, by conjugating with the dilation `x ↦ t x` (`Cech.false_of_forall_dist_le`). -/
theorem not_exists_forall_diam_orbit_le {n : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [Nontrivial G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
    [FaithfulSMul G (EuclideanSpace ℝ (Fin n))] :
    ¬ ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), diam (orbit G y) ≤ C := by
  rintro ⟨C, hC⟩
  refine false_of_forall_dist_le (n := n) G hG (· • ·) (one_smul G) mul_smul continuous_smul
    (fun g h hgh => FaithfulSMul.eq_of_smul_eq_smul hgh) C fun y g h => ?_
  have hb : Bornology.IsBounded (orbit G y) := (isCompact_range
    (continuous_id.smul continuous_const : Continuous fun g : G => g • y)).isBounded
  exact (dist_le_diam_of_mem hb (mem_orbit _ g) (mem_orbit _ h)).trans (hC y)

end TopComb.Cech

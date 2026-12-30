module

public import TopComb.Rips.Plateau.SimplexRecovery
public import TopComb.Index.SphereJoinGluing
import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-!
# An odd map from the thickening above the critical scale to the join

Let `m ≥ 1`. This file contains Proposition 2.8 of S. Lim, F. Mémoli, Q. Wang, *The first plateau
for the Vietoris–Rips coindex of spheres*, arXiv:2612.10355: for some `ε > 0` with `ζ_m + ε < π`
there is an odd map from the Vietoris–Rips metric thickening `VR^m(S^m; ζ_m + ε)` to the join
`J_m = S^m ∗ F_m` of the sphere with the space of inscribed regular simplices.

* `diamLESet m t` is the closed set of the Borel probability measures on `S^m` whose support has
  diameter at most `ζ_m + t`, the set `K_t` of the paper.
* `exists_odd_measures_to_join`: the odd map on `diamLESet m ε`. It is the direction of the mean
  where the norm of the mean is at least `δ`, it is the simplex `P` at the uniform measure of `P`,
  and it uses both coordinates of the join between.
* `exists_odd_thickening_to_join`: its restriction to the finitely supported measures.

The number `ε` comes from the compactness of the space of Borel probability measures; no value is
given.
-/

noncomputable section

open MeasureTheory Set Topology Real TopComb.Discontinuity TopComb.CriticalSphere
open TopComb.AlexandrovSpaces

namespace TopComb.Rips.Plateau

/-- The critical scale is less than `π` for `m ≥ 1`. -/
theorem simplexAngle_lt_pi {m : ℕ} (hm : 1 ≤ m) : simplexAngle m < π := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  rw [simplexAngle, Real.arccos_lt_pi, lt_div_iff₀ (by positivity)]
  linarith

section Measures

variable {m : ℕ} [MeasurableSpace (AngSphere (SphereAmbient m))]
  [BorelSpace (AngSphere (SphereAmbient m))]

variable (m) in
/-- The Borel probability measures on `S^m` whose support has geodesic diameter at most `ζ_m + t`,
the set `K_t` in the proof of Proposition 2.8 of arXiv:2612.10355. -/
def diamLESet (t : ℝ) : Set (ProbabilityMeasure (AngSphere (SphereAmbient m))) :=
  {μ | ∀ x ∈ (μ : Measure (AngSphere (SphereAmbient m))).support,
    ∀ y ∈ (μ : Measure (AngSphere (SphereAmbient m))).support, dist x y ≤ simplexAngle m + t}

theorem isClosed_diamLESet (t : ℝ) : IsClosed (diamLESet m t) :=
  isClosed_setOf_support_dist_le _

omit [BorelSpace (AngSphere (SphereAmbient m))] in
theorem diamLESet_mono {s t : ℝ} (h : s ≤ t) : diamLESet m s ⊆ diamLESet m t :=
  fun _ hμ x hx y hy => (hμ x hx y hy).trans (by gcongr)

theorem smul_mem_diamLESet (t : ℝ) (g : ℤˣ) (μ : ProbabilityMeasure (AngSphere (SphereAmbient m)))
    (hμ : μ ∈ diamLESet m t) : g • μ ∈ diamLESet m t := fun x hx y hy => by
  rw [← dist_smul g x y]
  exact hμ _ ((support_smul_probabilityMeasure g μ x).1 hx) _
    ((support_smul_probabilityMeasure g μ y).1 hy)

omit [BorelSpace (AngSphere (SphereAmbient m))] in
theorem iInter_diamLESet {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ⋂ t ∈ Ioc 0 t₀, diamLESet m t = diamLESet m 0 := by
  refine Subset.antisymm (fun μ hμ x hx y hy => ?_)
    (subset_iInter₂ fun t ht => diamLESet_mono ht.1.le)
  rw [mem_iInter₂] at hμ
  rw [add_zero]
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact (hμ (min η t₀) ⟨lt_min hη ht₀, min_le_right _ _⟩ x hx y hy).trans
    (by gcongr; exact min_le_left _ _)

/-- **Proposition 2.8 of arXiv:2612.10355 for Borel probability measures.** For every `t₀ > 0` there
are `0 < ε ≤ t₀` and `δ > 0` and an odd map `Ψ` to the join `J_m` from the space of the Borel
probability measures on `S^m` whose support has diameter at most `ζ_m + ε`. It is the direction of
the mean where the norm of the mean is at least `δ`, and it sends the uniform measure of a simplex
`P` to the point `P` of the join. -/
theorem exists_odd_measures_to_join (hm : 1 ≤ m) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (ε : ℝ) (_ : ε ∈ Ioc 0 t₀) (δ : ℝ) (_ : 0 < δ) (Ψ : C(diamLESet m ε, SimplexJoin m)),
      (∀ (g : ℤˣ) (μ : diamLESet m ε),
        Ψ ⟨g • (μ : ProbabilityMeasure (AngSphere (SphereAmbient m))),
          smul_mem_diamLESet (m := m) ε g μ.1 μ.2⟩ = g • Ψ μ) ∧
      (∀ (P : SimplexSpace m) (h : empirical P ∈ diamLESet m ε) (x : AngSphere (SphereAmbient m)),
        Ψ ⟨empirical P, h⟩ = QuotientJoin.mk (x, P, 0)) ∧
      ∀ (μ : diamLESet m ε)
        (h : ∫ x, (x : SphereAmbient m) ∂(μ.1 : Measure (AngSphere (SphereAmbient m))) ≠ 0),
        δ ≤ ‖∫ x, (x : SphereAmbient m) ∂(μ.1 : Measure (AngSphere (SphereAmbient m)))‖ →
          ∀ P : SimplexSpace m, Ψ μ = QuotientJoin.mk (AngSphere.normalize _ h, P, 1) := by
  obtain ⟨U, hU, hUi, θ, hθ, hP⟩ := exists_odd_simplex_recovery (m := m) hm
  have hr := range_empirical (E := SphereAmbient m) (by simp)
  let b (μ : ProbabilityMeasure (AngSphere (SphereAmbient m))) : SphereAmbient m :=
    ∫ x, (x : SphereAmbient m) ∂(μ : Measure (AngSphere (SphereAmbient m)))
  have hb : Continuous b := continuous_integral_of_finiteDimensional AngSphere.continuous_coe
  have hZ : diamLESet m 0 ∩ b ⁻¹' {0} ⊆ U := by
    rintro μ ⟨hμ, h0⟩
    have hz : μ ∈ zeroMeanMeasures (SphereAmbient m) := by
      refine ⟨Metric.diam_le_of_forall_dist_le (arccos_nonneg _) fun x hx y hy => ?_, h0⟩
      rw [regularSimplexAngle_eq]
      simpa using hμ x hx y hy
    obtain ⟨P, rfl⟩ := hr.ge hz
    exact (hP P).choose
  obtain ⟨ε, hε, δ, hδ, -, Ψ, hΨ, h0, -, h1⟩ := exists_odd_map_quotientJoin
    (B := ProbabilityMeasure (AngSphere (SphereAmbient m))) (b := b) hb integral_coe_smul ht₀
    (K := diamLESet m) (fun t _ => isClosed_diamLESet t)
    (fun t _ => smul_mem_diamLESet t) (fun s t _ h _ => diamLESet_mono h) (iInter_diamLESet ht₀)
    hU hUi hZ θ hθ
  refine ⟨ε, hε, δ, hδ, Ψ, hΨ, fun P h x => ?_, h1⟩
  obtain ⟨hPU, hP'⟩ := hP P
  rw [h0 ⟨empirical P, h⟩ hPU (empirical_mem P).2 x, hP']

end Measures

/-- **Proposition 2.8 of arXiv:2612.10355.** For every `m ≥ 1` there are `ε > 0` with `ζ_m + ε < π`
and an odd map from the Vietoris–Rips metric thickening `VR^m(S^m; ζ_m + ε)` to the join of `S^m`
with the space of regular `(m+1)`-simplices inscribed in `S^m`. -/
theorem exists_odd_thickening_to_join {m : ℕ} (hm : 1 ≤ m) :
    ∃ ε > 0, simplexAngle m + ε < π ∧
      ∃ Ψ : C(SphereThickening m (simplexAngle m + ε), SimplexJoin m),
        ∀ (g : ℤˣ) (μ : SphereThickening m (simplexAngle m + ε)), Ψ (g • μ) = g • Ψ μ := by
  let : MeasurableSpace (AngSphere (SphereAmbient m)) := borel _
  have : BorelSpace (AngSphere (SphereAmbient m)) := ⟨rfl⟩
  have hπ := sub_pos.2 (simplexAngle_lt_pi hm)
  obtain ⟨ε, hε, δ, hδ, Ψ, hΨ, -⟩ := exists_odd_measures_to_join hm (half_pos hπ)
  refine ⟨ε, hε.1, by linarith [hε.2], ?_⟩
  have hmem (μ : SphereThickening m (simplexAngle m + ε)) :
      μ.toFiniteProbability.toProbabilityMeasure ∈ diamLESet m ε := by
    intro x hx y hy
    rw [FiniteProbability.coe_toProbabilityMeasure, FiniteProbability.support_toMeasure] at hx hy
    exact μ.dist_le x hx y hy
  refine ⟨Ψ.comp ⟨fun μ => ⟨μ.toFiniteProbability.toProbabilityMeasure, hmem μ⟩,
    (FiniteProbability.continuous_toProbabilityMeasure.comp
      MetricThickening.isometry_toFiniteProbability.continuous).subtype_mk _⟩, fun g μ => ?_⟩
  exact (congrArg Ψ (Subtype.ext (toProbabilityMeasure_smul g μ.toFiniteProbability))).trans
    (hΨ g ⟨_, hmem μ⟩)

end TopComb.Rips.Plateau

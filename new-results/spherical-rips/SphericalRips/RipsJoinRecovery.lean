import TopComb.Rips.Plateau.ThickeningToJoin
import TopComb.Rips.Plateau.HausdorffTopology
import TopComb.MetricThickening.WeakTopology

/-!
# Recovering a regular simplex from a law slightly above the simplex scale

Let `m ≥ 1`, `ζ = ζ_m` and `S = S^m`. A finitely supported probability law `μ` on `S` with support
of diameter at most `ζ + ε` and mean of norm at most `ε` is close to the uniform law on an inscribed
regular simplex. We choose this simplex continuously (`exists_recovery`): there are `ε > 0` and a
map `R` from laws to the space `F_m` of inscribed regular simplices with

* `R(unif P) = P` for every inscribed regular simplex `P`;
* every vertex of `R μ` lies within a prescribed distance `η` of a support point of `μ`;
* `R` is continuous at every such `μ`.

The map is the third-moment recovery of Lim, Mémoli and Wang (`exists_odd_simplex_recovery`,
Lemma 2.5 of arXiv:2612.10355), restricted to an open set of Borel probability measures on which
every vertex of the recovered simplex carries mass within distance `η`. This open set contains the
uniform laws of the regular simplices, by the portmanteau theorem and the continuity of the vertex
sets in the Hausdorff distance; the number `ε` comes from compactness
(`exists_inter_norm_le_subset`).
-/

noncomputable section

open MeasureTheory Set Topology Filter Metric TopComb TopComb.CriticalSphere
open TopComb.AlexandrovSpaces TopComb.Rips.Plateau TopComb.Discontinuity TopComb.Rips

namespace SphericalRips.JoinPlateau

open Classical in
/-- A map defined by a continuous map on an open set, and by a constant outside, is continuous at
the points of the open set. -/
theorem continuousAt_dite_of_isOpen {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    {U : Set B} (hU : IsOpen U) (θ : C(U, Y)) (y₀ : Y) {b : B} (hb : b ∈ U) :
    ContinuousAt (fun ν => if h : ν ∈ U then θ ⟨ν, h⟩ else y₀) b := by
  classical
  have hc : ContinuousOn (fun ν => if h : ν ∈ U then θ ⟨ν, h⟩ else y₀) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict (fun ν => if h : ν ∈ U then θ ⟨ν, h⟩ else y₀) = θ := by
      funext ν
      simp [Set.domRestrict, ν.2]
    rw [this]
    exact θ.continuous
  exact hc.continuousAt (hU.mem_nhds hb)

variable {m : ℕ}

/-- The support of a law has geodesic diameter at most `t`. -/
def DiamLE (μ : FiniteProbability (AngSphere (SphereAmbient m))) (t : ℝ) : Prop :=
  ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ t

/-- A set of positive measure for a finite law meets its support. -/
theorem exists_mem_support_of_measure_pos {X : Type*} [MeasurableSpace X]
    (μ : FiniteProbability X) {s : Set X} (hs : MeasurableSet s) (h : 0 < μ.toMeasure s) :
    ∃ x ∈ μ.weights.support, x ∈ s := by
  classical
  by_contra hne
  push Not at hne
  rw [FiniteProbability.toMeasure_apply μ hs, Finsupp.sum,
    Finset.sum_eq_zero fun x hx => by simp [hne x hx], ENNReal.ofReal_zero] at h
  exact lt_irrefl _ h

/-- **Recovery of a regular simplex.** For `m ≥ 1`, `η > 0` and `t₀ > 0` there are `ε ∈ (0, t₀]`
and a map `R` from the finite laws on `S^m` to the space of inscribed regular simplices with
`R(unif P) = P`, such that for every law `μ` of support diameter at most `ζ_m + ε` and mean of norm
at most `ε` every vertex of `R μ` lies within `η` of a support point of `μ`, and `R` is continuous
at `μ`. -/
theorem exists_recovery (hm : 1 ≤ m) {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀) :
    ∃ ε ∈ Ioc 0 t₀, ∃ R : FiniteProbability (AngSphere (SphereAmbient m)) → SimplexSpace m,
      (∀ P : SimplexSpace m, R P.1.1 = P) ∧
      ∀ μ, DiamLE μ (simplexAngle m + ε) → ‖sphereMean μ‖ ≤ ε →
        (∀ a ∈ (R μ).1.1.weights.support, ∃ x ∈ μ.weights.support, dist x a < η) ∧
          ContinuousAt R μ := by
  classical
  let _ : MeasurableSpace (AngSphere (SphereAmbient m)) := borel _
  have : BorelSpace (AngSphere (SphereAmbient m)) := ⟨rfl⟩
  obtain ⟨U₀, hU₀, -, θ, -, hθP⟩ := exists_odd_simplex_recovery (m := m) hm
  let P₀ : SimplexSpace m := referenceUniformLaw m
  let Rm : ProbabilityMeasure (AngSphere (SphereAmbient m)) → SimplexSpace m :=
    fun ν => if h : ν ∈ U₀ then θ ⟨ν, h⟩ else P₀
  have hRm : ∀ ν ∈ U₀, ContinuousAt Rm ν := fun ν hν => continuousAt_dite_of_isOpen hU₀ θ P₀ hν
  have hRP : ∀ P : SimplexSpace m, Rm (empirical P) = P := fun P => by
    obtain ⟨h, hP⟩ := hθP P
    simp only [Rm, h, dite_true, hP]
  let V : Set (ProbabilityMeasure (AngSphere (SphereAmbient m))) :=
    {ν | ν ∈ U₀ ∧ ∀ a ∈ (Rm ν).1.1.weights.support,
      0 < (ν : Measure (AngSphere (SphereAmbient m))) (ball a η)}
  have hV : ∀ P : SimplexSpace m, V ∈ 𝓝 (empirical P) := by
    intro P
    have h0 : U₀ ∈ 𝓝 (empirical P) := hU₀.mem_nhds (hθP P).1
    have h1 : ∀ᶠ ν : ProbabilityMeasure (AngSphere (SphereAmbient m)) in 𝓝 (empirical P),
        ∀ v ∈ P.1.1.weights.support,
        0 < (ν : Measure (AngSphere (SphereAmbient m))) (ball v (η / 2)) := by
      refine (Finset.eventually_all _).2 fun v hv => ?_
      refine (isOpen_setOf_measure_pos isOpen_ball).mem_nhds ?_
      change 0 < P.1.1.toMeasure (ball v (η / 2))
      refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.2 (mem_ball_self
        (half_pos hη))))
      rw [FiniteProbability.toMeasure_singleton, ENNReal.ofReal_pos]
      exact lt_of_le_of_ne (P.1.1.nonneg v) (Finsupp.mem_support_iff.1 hv).symm
    have hc : ContinuousAt (fun ν => vertexImage id (Rm ν)) (empirical P) :=
      (continuous_vertexImage continuous_id).continuousAt.comp (hRm _ (hθP P).1)
    have h2 : ∀ᶠ ν : ProbabilityMeasure (AngSphere (SphereAmbient m)) in 𝓝 (empirical P),
        dist (vertexImage id (Rm ν)) (vertexImage (m := m) id P) < η / 2 := by
      have := hc.eventually (ball_mem_nhds _ (half_pos hη))
      simpa [hRP P] using this
    filter_upwards [h0, h1, h2] with ν hν hpos hd
    refine ⟨hν, fun a ha => ?_⟩
    have ha' : a ∈ (vertexImage id (Rm ν) : Set (AngSphere (SphereAmbient m))) := by
      rw [coe_vertexImage, image_id]; exact ha
    rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hd
    obtain ⟨v, hv, hav⟩ := exists_dist_lt_of_hausdorffDist_lt ha' hd
      (hausdorffEDist_ne_top_of_nonempty_of_bounded
        (vertexImage id (Rm ν)).nonempty (vertexImage (m := m) id P).nonempty
        (vertexImage id (Rm ν)).isCompact.isBounded (vertexImage (m := m) id P).isCompact.isBounded)
    rw [coe_vertexImage, image_id] at hv
    refine (hpos v hv).trans_le (measure_mono fun z hz => ?_)
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z v a, dist_comm a v]
  let b : ProbabilityMeasure (AngSphere (SphereAmbient m)) → SphereAmbient m :=
    fun ν => ∫ x, (x : SphereAmbient m) ∂(ν : Measure (AngSphere (SphereAmbient m)))
  have hb : Continuous b := continuous_integral_of_finiteDimensional AngSphere.continuous_coe
  have hr := range_empirical (E := SphereAmbient m) (by simp)
  have hZ : (⋂ t ∈ Ioc 0 t₀, diamLESet m t) ∩ b ⁻¹' {0} ⊆ interior V := by
    rw [iInter_diamLESet ht₀]
    rintro μ ⟨hμ, h0⟩
    have hz : μ ∈ zeroMeanMeasures (SphereAmbient m) := by
      refine ⟨Metric.diam_le_of_forall_dist_le (Real.arccos_nonneg _) fun x hx y hy => ?_, h0⟩
      rw [regularSimplexAngle_eq]
      simpa using hμ x hx y hy
    obtain ⟨P, rfl⟩ := hr.ge hz
    exact mem_interior_iff_mem_nhds.2 (hV P)
  obtain ⟨ε, hε, hsub⟩ := exists_inter_norm_le_subset (B := ProbabilityMeasure _) hb ht₀
    (K := diamLESet m) (fun t _ => isClosed_diamLESet t) (fun s t _ h _ => diamLESet_mono h)
    isOpen_interior hZ
  refine ⟨ε, hε, fun μ => Rm μ.toProbabilityMeasure, fun P => hRP P, fun μ hμ hμm => ?_⟩
  have hK : μ.toProbabilityMeasure ∈ diamLESet m ε := by
    intro x hx y hy
    rw [FiniteProbability.coe_toProbabilityMeasure, FiniteProbability.support_toMeasure] at hx hy
    exact hμ x hx y hy
  have hbμ : b μ.toProbabilityMeasure = sphereMean μ := by
    simp only [b, FiniteProbability.coe_toProbabilityMeasure, FiniteProbability.integral_toMeasure]
    rfl
  have hVμ : μ.toProbabilityMeasure ∈ V :=
    interior_subset (hsub ⟨hK, by rw [mem_ofPred_eq, hbμ]; exact hμm⟩)
  refine ⟨fun a ha => ?_, (hRm _ hVμ.1).comp
    FiniteProbability.continuous_toProbabilityMeasure.continuousAt⟩
  obtain ⟨x, hx, hxa⟩ := exists_mem_support_of_measure_pos μ measurableSet_ball (hVμ.2 a ha)
  exact ⟨x, hx, hxa⟩

end SphericalRips.JoinPlateau

module

public import MetricReconstruction.LatschevGeneralMetric
public import MetricReconstruction.OpenRipsWeakEquivalence

@[expose] public section

/-!
# The closed Rips comparison on metric approximations

The ordinary and metric reconstructions give two maps from the manifold to the
metric thickening. Their supports lie in a common Rips face at each point, so
straight-line interpolation compares the maps.
-/

noncomputable section

open AbstractSimplicialComplex AlgebraicTopology Bundle CategoryTheory GromovHausdorff Metric Real
  Set TopComb TauCeti
  TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- For sufficiently close metric approximants of a compact Riemannian manifold,
the canonical map from the ordinary closed Rips realization to the metric
thickening is a homotopy equivalence throughout `(R / 2, R]`. -/
theorem toThickening_closedRips_homotopyEquiv_of_edistortion_lt_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρ : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y] {S : Set (M × Y)}, IsCorrespondence S →
      edistortion S < ENNReal.ofReal ε →
        ∃ e : Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ
          ComplexThickening (vietorisRipsLe Y r),
          e.toFun = ComplexThickening.toThickening _ := by
  obtain ⟨εo, hεo, hoR, ho⟩ :=
    closedRips_realization_reconstruction_with_local_section_of_lt_hemisphereRadius hκ hK hR hρ hRκ
  obtain ⟨εm, hεm, hmR, hm⟩ :=
    metricApprox_openClosedRips_thickening_reconstruction_with_local_sections_of_lt_hemisphereRadius
      hκ hK hR hρ hRκ
  let ε := min εo εm
  have hε : 0 < ε := lt_min hεo hεm
  refine ⟨ε, hε, fun {r} hlow hupp Y _ S hS hdS => ?_⟩
  obtain ⟨eo, heo⟩ := ho hlow hupp Y hS (hdS.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  obtain ⟨em, hem⟩ :=
    (hm hlow hupp Y hS (hdS.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))).2
  let K := vietorisRipsLeComplex Y ((half_pos hR).trans hlow).le
  let q := ComplexThickening.toThickening (vietorisRipsLeComplex Y ((half_pos hR).trans hlow).le)
  have hsections : (q.comp eo.invFun).Homotopic em.invFun := by
    classical
    apply complexThickening_homotopic_of_support_union
    intro x
    let A := (eo.invFun x).1.support
    let B := (em.invFun x).1.weights.support
    change A ∪ B ∈ vietorisRipsLe Y r
    have hA : A ∈ vietorisRipsLe Y r := support_mem K (eo.invFun x)
    have hB : B ∈ vietorisRipsLe Y r := (em.invFun x).2
    have hcross (a b : Y) (ha : a ∈ A) (hb : b ∈ B) : dist a b ≤ r := by
      obtain ⟨u, hu, hux⟩ := heo x a ha
      obtain ⟨v, hv, hvx⟩ := hem x b hb
      have hab : |dist u v - dist a b| < ε := by
        apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
        rw [← Real.dist_eq, ← edist_dist]
        exact (edist_dist_le_edistortion hu hv).trans_lt hdS
      have hεle : ε ≤ εo := min_le_left _ _
      have hxv : dist x v < εm := (dist_comm x v).trans_lt hvx
      linarith [dist_triangle u x v, (abs_lt.mp hab).1]
    refine ⟨hA.1.mono Finset.subset_union_left, fun a ha b hb => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hA.2 a ha b hb
    · exact hcross a b ha hb
    · rw [dist_comm]
      exact hcross b a hb ha
    · exact hB.2 a ha b hb
  let e := eo.trans em.symm
  have hq : q.Homotopic e.toFun := by
    change q.Homotopic (em.invFun.comp eo.toFun)
    have hfirst : q.Homotopic (q.comp (eo.invFun.comp eo.toFun)) := by
      simpa only [ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl q).comp eo.left_inv.symm
    have hsecond := hsections.comp (ContinuousMap.Homotopic.refl eo.toFun)
    rw [ContinuousMap.comp_assoc] at hsecond
    exact hfirst.trans hsecond
  exact ⟨⟨q, e.invFun, ((ContinuousMap.Homotopic.refl e.invFun).comp hq).trans e.left_inv,
    (hq.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩, rfl⟩

/-- Small extended Gromov–Hausdorff distance from a compact Riemannian manifold is
sufficient for the canonical closed Rips comparison below the convexity and
hemisphere radii. -/
theorem toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρ : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        ∃ e : Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ
          ComplexThickening (vietorisRipsLe Y r),
          e.toFun = ComplexThickening.toThickening _ := by
  obtain ⟨ε, hε, hrec⟩ :=
    toThickening_closedRips_homotopyEquiv_of_edistortion_lt_of_lt_hemisphereRadius hκ hK hR hρ hRκ
  refine ⟨ε / 2, half_pos hε, fun {r} hlow hupp Y _ hGH => ?_⟩
  rw [correspondenceEGHDist_def,
    ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (half_pos hε).le,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hGH
  obtain ⟨S, hS⟩ := iInf_lt_iff.mp hGH
  obtain ⟨hS', hSd⟩ := iInf_lt_iff.mp hS
  exact hrec hlow hupp Y hS' hSd

/-- The canonical closed Rips comparison for nonempty compact approximants
under the ordinary Gromov–Hausdorff distance. -/
theorem toThickening_closedRips_homotopyEquiv_of_ghDist_of_lt_hemisphereRadius
    [Nonempty M] {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρ : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y], ghDist M Y < η →
        ∃ e : Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ
          ComplexThickening (vietorisRipsLe Y r),
          e.toFun = ComplexThickening.toThickening _ := by
  obtain ⟨η, hη, hrec⟩ :=
    toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius hκ hK hR hρ hRκ
  refine ⟨η, hη, fun hlow hupp Y _ _ _ hGH => hrec hlow hupp Y ?_⟩
  rw [correspondenceEGHDist_eq_ofReal_ghDist]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hGH

/-- The canonical closed Rips comparison on a compact Riemannian manifold is a
homotopy equivalence at every positive scale below both bounds. -/
theorem toThickening_closedRips_homotopyEquiv_of_lt_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ e : Realization (vietorisRipsLeComplex M hr.le) ≃ₕ ComplexThickening (vietorisRipsLe M r),
      e.toFun = ComplexThickening.toThickening _ := by
  obtain ⟨ε, hε, hrec⟩ :=
    toThickening_closedRips_homotopyEquiv_of_edistortion_lt_of_lt_hemisphereRadius hκ hK hr hρ hrκ
  exact hrec (r := r) (by linarith) le_rfl M isCorrespondence_diagonal
    (by simpa only [edistortion_diagonal] using ENNReal.ofReal_pos.mpr hε)

universe u v

/-- Closed Rips complexes restricted to the scale band `(R / 2, R]`. -/
def closedRipsBandFiltration (Y : Type u) [MetricSpace Y] {R : ℝ} (hR : 0 < R) :
    Set.Ioc (R / 2) R → AbstractSimplicialComplex Y :=
  fun r => vietorisRipsLeComplex Y ((half_pos hR).trans r.2.1).le

theorem monotone_closedRipsBandFiltration (Y : Type u) [MetricSpace Y] {R : ℝ} (hR : 0 < R) :
    Monotone (closedRipsBandFiltration Y hR) :=
  fun _ _ h _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans h⟩

/-- The canonical maps give a natural isomorphism on closed Rips persistent homology
on the scale band for sufficiently close metric approximants. -/
theorem closedRipsRealizationPersistentHomologyIso_of_correspondenceEGHDist_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρ : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2)
    (k : Type v) [Ring k] (A : ModuleCat.{u} k) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type u) [MetricSpace Y],
      correspondenceEGHDist M Y < ENNReal.ofReal η →
      Nonempty (realizationFunctor _ (monotone_closedRipsBandFiltration Y hR) ⋙
          (singularHomologyFunctor (ModuleCat.{u} k) n).obj A ≅
        thickeningFunctor _ (monotone_closedRipsBandFiltration Y hR) ⋙
          (singularHomologyFunctor (ModuleCat.{u} k) n).obj A) := by
  obtain ⟨η, hη, hrec⟩ :=
    toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius hκ hK hR hρ hRκ
  refine ⟨η, hη, fun Y _ hGH => ⟨weakEquivalencePersistentHomologyIso
    (closedRipsBandFiltration Y hR) (monotone_closedRipsBandFiltration Y hR) ?_ k A n⟩⟩
  intro r
  obtain ⟨e, he⟩ := hrec r.2.1 r.2.2 Y hGH
  exact he ▸ e.isWeakHomotopyEquivalence

end MetricReconstruction

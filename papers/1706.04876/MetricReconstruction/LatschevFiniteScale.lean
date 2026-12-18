module

public import MetricReconstruction.LatschevFinite

public section

/-!
# Open Rips reconstruction at finite scales

A finite metric space has only finitely many pairwise distances. A strict Rips
complex therefore coincides with a closed Rips complex at a sufficiently nearby
smaller scale. The uniform reconstruction on a closed-scale band then gives
open and closed reconstruction under the same Gromov–Hausdorff distance bound.
-/

noncomputable section

open Metric TopComb
open scoped Classical

namespace MetricReconstruction

/-- For any cutoff strictly below `r`, the open Rips complex of a finite space at `r`
is a closed Rips complex at a scale between that cutoff and `r`. -/
theorem exists_vietorisRipsLe_eq_vietorisRipsLt_of_lt {Y : Type*} [MetricSpace Y] [Finite Y]
    {a r : ℝ} (ha : a < r) :
    ∃ s, a ≤ s ∧ s < r ∧ vietorisRipsLe Y s = vietorisRipsLt Y r := by
  let := Fintype.ofFinite Y
  let pairs := (Finset.univ : Finset (Y × Y)).filter fun p => dist p.1 p.2 < r
  let values := insert a (pairs.image fun p => dist p.1 p.2)
  have hne : values.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  let s := values.max' hne
  have hs : s < r := by
    change values.max' hne < r
    rcases Finset.mem_insert.mp (Finset.max'_mem values hne) with h | h
    · rwa [h]
    · obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp h
      rw [← hp']
      exact (Finset.mem_filter.mp hp).2
  have hdist (x y : Y) (h : dist x y < r) : dist x y ≤ s :=
    Finset.le_max' values _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), h⟩)))
  refine ⟨s, Finset.le_max' _ _ (Finset.mem_insert_self _ _), hs, SetLike.ext ?_⟩
  intro σ
  rw [mem_vietorisRipsLe, mem_vietorisRipsLt]
  exact and_congr_right fun _ =>
    ⟨fun h x hx y hy => (h x hx y hy).trans_lt hs, fun h x hx y hy => hdist x y (h x hx y hy)⟩

/-- The closed scale for the open complex can be chosen strictly above half the given scale. -/
theorem finite_vietorisRips_scale_cutoff {Y : Type*} [MetricSpace Y] [Finite Y] {r : ℝ}
    (hr : 0 < r) :
    ∃ s, r / 2 < s ∧ s < r ∧ vietorisRipsLe Y s = vietorisRipsLt Y r := by
  obtain ⟨s, ha, hs, heq⟩ := exists_vietorisRipsLe_eq_vietorisRipsLt_of_lt (Y := Y)
    (show 3 * r / 4 < r by linarith)
  exact ⟨s, by linarith, hs, heq⟩


section Reconstruction

open Bundle GromovHausdorff Real Set TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- The same distortion threshold reconstructs a compact Riemannian manifold from
both Rips conventions on a finite approximating space. -/
theorem finiteApprox_openClosedRips_thickening_reconstruction {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type*) [MetricSpace Y] [Finite Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨ε, hε, hclosed⟩ := finiteApprox_closedRips_thickening_reconstruction hκ hK hr hρ hsmall
  refine ⟨ε, hε, fun Y _ _ S hS hdS => ?_⟩
  obtain ⟨s, hs₁, hs₂, heq⟩ := finite_vietorisRips_scale_cutoff (Y := Y) hr
  refine ⟨?_, hclosed (by linarith : r / 2 < r) le_rfl Y hS hdS⟩
  rw [← heq]
  exact hclosed hs₁ hs₂.le Y hS hdS

/-- Corollary 6.8 for finite approximating spaces under sufficient radius bounds.
Both Rips metric thickenings recover the homotopy type of the target manifold
when the Gromov–Hausdorff distance is sufficiently small. -/
theorem corollary_6_8_finiteApprox_of_ghDist [Nonempty M] {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y],
      ghDist M Y < η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨ε, hε, hreconstruct⟩ :=
    finiteApprox_openClosedRips_thickening_reconstruction hκ hK hr hρ hsmall
  refine ⟨ε / 2, half_pos hε, fun Y _ _ _ hGH => ?_⟩
  let : CompactSpace Y := ⟨(Set.toFinite (univ : Set Y)).isCompact⟩
  refine hreconstruct Y (isCorrespondence_optimalCorrespondence M Y) ?_
  rw [edistortion_optimalCorrespondence]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)


/-- A compact Riemannian manifold with positive convexity radius and a positive upper
curvature bound has a positive scale interval for finite open and closed Rips
reconstruction. -/
theorem exists_finiteApprox_openClosedRips_reconstruction_scale [Nonempty M] {κ : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : 0 < convexityRadius M) :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R, ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y], ghDist M Y < η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨b, hb, hbρ⟩ := exists_between hρ
  have hbTop : b ≠ ⊤ := hbρ.ne_top
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos (ne_of_gt hb) hbTop
  let R := min (b.toReal / 3) (1 / (4 * √κ))
  refine ⟨R, lt_min (by positivity) (by positivity), ?_⟩
  intro r hr
  have hbr : r < b.toReal / 3 := hr.2.trans_le (min_le_left _ _)
  have hρr : ENNReal.ofReal (3 * r) < convexityRadius M := by
    have h := (ENNReal.ofReal_lt_ofReal_iff hbReal).mpr (show 3 * r < b.toReal by linarith)
    rw [ENNReal.ofReal_toReal hbTop] at h
    exact h.trans hbρ
  have hcr : r < 1 / (4 * √κ) := hr.2.trans_le (min_le_right _ _)
  have hκr : √κ * (2 * r) ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < 4 * √κ by positivity)).mp hcr
    nlinarith
  exact corollary_6_8_finiteApprox_of_ghDist hκ hK hr.1 hρr hκr

end Reconstruction

end MetricReconstruction

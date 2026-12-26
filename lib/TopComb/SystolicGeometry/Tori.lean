module

public import TopComb.PeriodicMetrics.PeriodicMetric
public import TopComb.MetricCoverings.LiftedMetric
public import TopComb.SystolicGeometry.LipschitzVolume
public import TopComb.SystolicGeometry.Systole
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TopComb.SystolicGeometry.VolumeGrowth
import TopComb.PeriodicMetrics.Plane
import TopComb.PeriodicMetrics.IntegerLattice
import TopComb.MetricCoverings.Examples

/-!
# Volumes of tori

Let `p : V → M` be a covering of a length space `M` by a vector space `V` of dimension `n` whose
fibres are the cosets of a lattice `L`; so `M` is a torus with a length metric. The metric of `M`
lifts to a periodic metric on `V`.

* `liftPeriodicMetric`: the lifted metric.
* `ofReal_div_pow_le_of_le_stableNorm`: **the stable systolic inequality for tori**. If the stable
  norm of the lifted metric is at least `s` on the nonzero vectors of `L`, then the volume of `M` is
  at least `(s / n)ⁿ`.
* `systole_sq_le_of_lattice_covering`, `systole_sq_le_of_homeomorph_torus`: **the systolic
  inequality for tori of dimension two**, `sys(M)² ≤ 4 area(M)`.

The volume is the `n`-dimensional Hausdorff measure, and it is assumed that it has a Lipschitz
volume bound, as in the case of Riemannian manifolds. In dimension two the stable norm of a lattice
vector is its least displacement, which is at least the systole. The best constant in dimension two
is `2 / √3` in place of `4` (theorem of Loewner); it is not proved here.
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti MeasureTheory
open TopComb.PeriodicMetrics TopComb.MetricVolume TopComb.MetricCoverings
open scoped ENNReal NNReal MeasureTheory

namespace TopComb.SystolicGeometry

/-! ### Lifted metrics and volumes -/

section General

variable {X M : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [EMetricSpace M]
  [IsLengthSpace M] {p : X → M} (hp : IsCoveringMap p)

theorem isometry_liftMetricSpace_of_comp_eq {e : X ≃ₜ X} (he : p ∘ e = p) :
    letI := liftMetricSpace p hp.isLocalHomeomorph
    Isometry e := by
  let := liftMetricSpace p hp.isLocalHomeomorph
  have := isLengthSpace_liftMetricSpace hp.isLocalHomeomorph
  have hiso := (isLocalIsometry_liftMetricSpace hp.isLocalHomeomorph).isArcwiseIsometry
  exact isometry_of_comp_eq hiso hiso he

/-- Two points over the same point have distance at least the systole in the lifted metric. -/
theorem systole_le_ofReal_dist_lift {x y : X} (h : p x = p y) (hne : x ≠ y) :
    letI := liftMetricSpace p hp.isLocalHomeomorph
    systole M ≤ ENNReal.ofReal (dist x y) := by
  let := liftMetricSpace p hp.isLocalHomeomorph
  have := isLengthSpace_liftMetricSpace hp.isLocalHomeomorph
  rw [← edist_dist]
  exact systole_le_edist hp
    (isLocalIsometry_liftMetricSpace hp.isLocalHomeomorph).isArcwiseIsometry h hne

variable [MeasurableSpace X] [BorelSpace X]

/-- The `n`-dimensional Hausdorff measure of the lifted metric. -/
noncomputable def liftedVolume (n : ℕ) : Measure X :=
  letI := liftMetricSpace p hp.isLocalHomeomorph
  μHE[n]

/-- Homeomorphisms over the base preserve the lifted volume. -/
theorem liftedVolume_image_eq {e : X ≃ₜ X} (he : p ∘ e = p) (n : ℕ) (s : Set X) :
    liftedVolume hp n (e '' s) = liftedVolume hp n s := by
  have h := isometry_liftMetricSpace_of_comp_eq hp he
  let := liftMetricSpace p hp.isLocalHomeomorph
  exact euclideanHausdorffMeasure_image_eq (fun x _ y _ ↦ h x y) n

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology X]

theorem liftedVolume_le_univ_of_injOn {s : Set X} (hs : MeasurableSet s) (hinj : InjOn p s)
    (n : ℕ) :
    liftedVolume hp n s ≤ (μHE[n] : Measure M) univ := by
  let := liftMetricSpace p hp.isLocalHomeomorph
  exact euclideanHausdorffMeasure_le_univ_of_injOn
    (isLocalIsometry_liftMetricSpace hp.isLocalHomeomorph) n hs hinj

theorem isFiniteMeasureOnCompacts_liftedVolume {n : ℕ} (hM : (μHE[n] : Measure M) univ ≠ ∞) :
    IsFiniteMeasureOnCompacts (liftedVolume hp n) := by
  have : IsLocallyFiniteMeasure (liftedVolume hp n) := ⟨fun x ↦ by
    obtain ⟨e, hx, he⟩ := hp.isLocalHomeomorph x
    refine ⟨e.source, e.open_source.mem_nhds hx, ?_⟩
    exact (liftedVolume_le_univ_of_injOn hp e.open_source.measurableSet (he ▸ e.injOn) n).trans_lt
      hM.lt_top⟩
  infer_instance

/-- The lifted volume has a Lipschitz volume bound for the lifted metric if the volume of the base
has one. -/
theorem hasLipschitzVolumeBound_liftedVolume {n : ℕ}
    (hM : HasLipschitzVolumeBound n (μHE[n] : Measure M)) :
    letI := liftMetricSpace p hp.isLocalHomeomorph
    HasLipschitzVolumeBound n (liftedVolume hp n) := by
  let := liftMetricSpace p hp.isLocalHomeomorph
  exact hM.of_isLocalIsometry (isLocalIsometry_liftMetricSpace hp.isLocalHomeomorph)

end General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}
  {M : Type*} [EMetricSpace M] [IsLengthSpace M] {p : V → M}

/-- **The lift of the metric of a torus**: the length metric on `V` for which a covering `p : V → M`
that is invariant under the lattice `L` is a local isometry, as a periodic metric. -/
noncomputable def liftPeriodicMetric (hp : IsCoveringMap p) (hL : ∀ g ∈ L, ∀ x, p (x + g) = p x) :
    PeriodicMetric L where
  toMetricSpace := liftMetricSpace p hp.isLocalHomeomorph
  topology_eq := rfl
  dist_add_right' g hg x y := by
    have h := isometry_liftMetricSpace_of_comp_eq hp (e := Homeomorph.addRight g)
      (funext (hL g hg))
    exact @Isometry.dist_eq V V (liftMetricSpace p hp.isLocalHomeomorph).toPseudoMetricSpace
      (liftMetricSpace p hp.isLocalHomeomorph).toPseudoMetricSpace _ h x y

section Lift

variable (hp : IsCoveringMap p) (hL : ∀ g ∈ L, ∀ x, p (x + g) = p x)

instance isLengthSpace_liftPeriodicMetric : IsLengthSpace (liftPeriodicMetric hp hL).Space :=
  isLengthSpace_liftMetricSpace hp.isLocalHomeomorph

/-- The projection is a local isometry for the lifted metric. -/
theorem isLocalIsometry_liftPeriodicMetric :
    @IsLocalIsometry V M (liftPeriodicMetric hp hL).toMetricSpace.toPseudoEMetricSpace _ p :=
  isLocalIsometry_liftMetricSpace hp.isLocalHomeomorph

/-- The displacement of a point by a nonzero lattice vector is at least the systole. -/
theorem systole_le_ofReal_dist (x : V) {v : V} (hv : v ∈ L) (hv0 : v ≠ 0) :
    systole M ≤ ENNReal.ofReal ((liftPeriodicMetric hp hL).dist x (x + v)) :=
  systole_le_ofReal_dist_lift hp (hL v hv x).symm (by simpa using hv0)

include hL in
theorem vaddInvariantMeasure_liftedVolume [MeasurableSpace V] [BorelSpace V] (n : ℕ) :
    VAddInvariantMeasure L V (liftedVolume hp n) := by
  refine ⟨fun g s _ ↦ ?_⟩
  have h1 : (fun x : V ↦ g +ᵥ x) ⁻¹' s = Homeomorph.addRight ((-g : L) : V) '' s := by
    ext x
    constructor
    · intro hx
      refine ⟨g +ᵥ x, hx, ?_⟩
      change (g : V) + x + -(g : V) = x
      abel
    · rintro ⟨y, hy, rfl⟩
      change (g : V) + (y + -(g : V)) ∈ s
      rwa [add_comm (g : V), neg_add_cancel_right]
  rw [h1]
  exact liftedVolume_image_eq hp (e := Homeomorph.addRight ((-g : L) : V))
    (funext (hL _ (-g).2)) n s

end Lift

/-! ### Systolic inequalities -/

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace M]
  [BorelSpace M]

/-- **The stable systolic inequality for tori.** Let `p : V → M` be a covering of a length space `M`
by a vector space of dimension `n`, whose fibres are the cosets of a lattice `L`, and let the
`n`-dimensional Hausdorff measure of `M` have a Lipschitz volume bound. If the stable norm of the
lifted metric is at least `s ≥ 0` on the nonzero vectors of `L`, then the volume of `M` is at least
`(s / n)ⁿ`. -/
theorem ofReal_div_pow_le_of_le_stableNorm (hp : IsCoveringMap p)
    (hL : ∀ g ∈ L, ∀ x, p (x + g) = p x) (hL' : ∀ x y, p x = p y → y - x ∈ L)
    (hM : HasLipschitzVolumeBound (finrank ℝ V) (μHE[finrank ℝ V] : Measure M)) {s : ℝ}
    (hs : 0 ≤ s) (hsL : ∀ g ∈ L, g ≠ 0 → s ≤ (liftPeriodicMetric hp hL).stableNorm g) :
    ENNReal.ofReal ((s / finrank ℝ V) ^ finrank ℝ V) ≤ (μHE[finrank ℝ V] : Measure M) univ := by
  borelize V
  by_cases hfin : (μHE[finrank ℝ V] : Measure M) univ = ∞
  · rw [hfin]
    exact le_top
  have := isFiniteMeasureOnCompacts_liftedVolume hp hfin
  have := vaddInvariantMeasure_liftedVolume hp hL (finrank ℝ V)
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  let F := ZSpan.fundamentalDomain b
  have hF : IsAddFundamentalDomain L F (liftedVolume hp (finrank ℝ V)) :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) _
  have hFb : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded _
  have h1 := div_pow_le_measureReal_of_le_stableNorm (liftPeriodicMetric hp hL)
    (hasLipschitzVolumeBound_liftedVolume hp hM) hF hFb hs hsL
  have hinj : InjOn p F := fun x hx y hy hxy ↦ by
    have h2 : ZSpan.fract b x = ZSpan.fract b y := by
      rw [ZSpan.fract_eq_fract, (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ,
        neg_add_eq_sub]
      exact hL' x y hxy
    rwa [ZSpan.fract_eq_self.2 hx, ZSpan.fract_eq_self.2 hy] at h2
  have h2 := liftedVolume_le_univ_of_injOn hp (ZSpan.fundamentalDomain_measurableSet b) hinj
    (finrank ℝ V)
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_trans ?_ h2)
  exact ENNReal.ofReal_toReal_le

/-- **The systolic inequality for tori of dimension two**: if `p : V → M` is a covering of a length
space by a plane whose fibres are the cosets of a lattice, and the two-dimensional Hausdorff measure
of `M` has a Lipschitz volume bound, then `sys(M)² ≤ 4 area(M)`. -/
theorem systole_sq_le_of_lattice_covering (hV : finrank ℝ V = 2) (hp : IsCoveringMap p)
    (hL : ∀ g ∈ L, ∀ x, p (x + g) = p x) (hL' : ∀ x y, p x = p y → y - x ∈ L)
    (hM : HasLipschitzVolumeBound 2 (μHE[2] : Measure M)) :
    systole M ^ 2 ≤ 4 * (μHE[2] : Measure M) univ := by
  let d := liftPeriodicMetric hp hL
  have hne : ∃ g ∈ L, g ≠ 0 := by
    by_contra! h
    have h1 := IsZLattice.span_top (K := ℝ) (L := L)
    have h2 : (L : Set V) ⊆ {0} := fun g hg ↦ h g hg
    have h3 : Submodule.span ℝ (L : Set V) = ⊥ := le_bot_iff.1 (Submodule.span_le.2 h2)
    have h4 := finrank_top ℝ V
    rw [← h1, h3, finrank_bot, hV] at h4
    exact absurd h4 (by norm_num)
  have hsys : systole M ≠ ∞ := by
    obtain ⟨g, hg, hg0⟩ := hne
    exact ((systole_le_ofReal_dist hp hL 0 hg hg0).trans_lt ENNReal.ofReal_lt_top).ne
  have key := ofReal_div_pow_le_of_le_stableNorm hp hL hL' (by rwa [hV])
    (s := (systole M).toReal) ENNReal.toReal_nonneg fun g hg hg0 ↦ by
      rw [d.stableNorm_eq_translationLength hV hg]
      refine le_ciInf fun x ↦ ?_
      exact ENNReal.toReal_le_of_le_ofReal (d.dist_nonneg _ _)
        (systole_le_ofReal_dist hp hL x hg hg0)
  rw [hV] at key
  calc systole M ^ 2 = 4 * ENNReal.ofReal (((systole M).toReal / (2 : ℕ)) ^ 2) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        conv_lhs => rw [← ENNReal.ofReal_toReal hsys, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        congr 1
        push_cast
        ring
    _ ≤ _ := by gcongr

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] [NormedAddCommGroup V] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The systolic inequality for the torus**: for a length space `M` homeomorphic to the torus
`S¹ × S¹` whose two-dimensional Hausdorff measure has a Lipschitz volume bound, for example a
Riemannian manifold, `sys(M)² ≤ 4 area(M)`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 5.6.14.) -/
theorem systole_sq_le_of_homeomorph_torus (hM : HasLipschitzVolumeBound 2 (μHE[2] : Measure M))
    (e : M ≃ₜ Circle × Circle) : systole M ^ 2 ≤ 4 * (μHE[2] : Measure M) univ := by
  let c : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
    (Homeomorph.finTwoArrow).trans
      ((Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).prodCongr
        (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)))
  let q : (Fin 2 → ℝ) → M :=
    e.symm ∘ (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) ∘ c
  have hq (x : Fin 2 → ℝ) : q x =
      e.symm (Circle.exp (2 * Real.pi * x 0), Circle.exp (2 * Real.pi * x 1)) := rfl
  have hcov : IsCoveringMap q := (isCoveringMap_torus.comp_homeomorph c).homeomorph_comp e.symm
  have hexp (x y : ℝ) : Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔
      ∃ m : ℤ, (m : ℝ) = y - x := by
    rw [Circle.exp_eq_exp]
    have hpi := Real.pi_ne_zero
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      have : 2 * Real.pi * x = 2 * Real.pi * (y + m) := by rw [hm]; ring
      have := mul_left_cancel₀ (by positivity) this
      push_cast
      linarith
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      push_cast
      rw [hm]
      ring
  refine systole_sq_le_of_lattice_covering (L := integerLattice 2) (finrank_fin_fun ℝ) hcov
    (fun g hg x ↦ ?_) (fun x y h ↦ ?_) hM
  · have hg' := mem_integerLattice_iff.1 hg
    rw [hq, hq]
    refine congrArg e.symm (Prod.ext ((hexp _ _).2 ?_) ((hexp _ _).2 ?_))
    · obtain ⟨m, hm⟩ := hg' 0
      exact ⟨-m, by push_cast; rw [hm, Pi.add_apply]; ring⟩
    · obtain ⟨m, hm⟩ := hg' 1
      exact ⟨-m, by push_cast; rw [hm, Pi.add_apply]; ring⟩
  · rw [hq, hq] at h
    have h' := e.symm.injective h
    rw [mem_integerLattice_iff]
    intro i
    fin_cases i
    · exact (hexp _ _).1 (congrArg Prod.fst h')
    · exact (hexp _ _).1 (congrArg Prod.snd h')

end TopComb.SystolicGeometry

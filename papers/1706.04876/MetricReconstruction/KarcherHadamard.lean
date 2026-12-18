module

public import MetricReconstruction.KarcherCATZero
public import TopComb.Convex.CATZero

import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

/-!
# Karcher means in complete CAT(0) spaces

Strong convexity makes every minimizing sequence Cauchy. Completeness
supplies a unique minimizer, and the quadrilateral inequality makes its
dependence on the law 1-Lipschitz for the first Wasserstein metric.
-/

noncomputable section

open Filter Metric Set TopComb TauCeti
open scoped Topology NNReal

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

/-- A finite law on a complete CAT(0) space attains its minimum squared-distance energy. -/
theorem exists_karcherMinimizer_of_complete_catZero [CompleteSpace X] (μ : FiniteProbability X) :
    ∃ y, ∀ z, karcherFun μ y ≤ karcherFun μ z := by
  let F := karcherFun μ
  let q := sInf (range F)
  have hne : (range F).Nonempty := by
    obtain ⟨x, _⟩ := μ.support_nonempty
    exact ⟨F x, mem_range_self x⟩
  have hb : BddBelow (range F) := ⟨0, fun _ ⟨x, hx⟩ => hx ▸ karcherFun_nonneg μ x⟩
  obtain ⟨u, hu, hulim, hmem⟩ := exists_seq_tendsto_sInf hne hb
  choose f hf using hmem
  have hc : CauchySeq f := by
    let R (n : ℕ) := Real.sqrt (4 * (u n - q))
    refine cauchySeq_of_le_tendsto_0 R (fun n m N hNn hNm => ?_) ?_
    · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (f n) (f m)
      have hmid := karcherFun_geodesic_le μ hγ (t := 1 / 2) (by norm_num)
      change F (γ (1 / 2)) ≤ _ at hmid
      rw [show karcherFun μ (f n) = u n from hf n,
        show karcherFun μ (f m) = u m from hf m] at hmid
      have hlow : q ≤ F (γ (1 / 2)) := csInf_le hb (mem_range_self _)
      have hN : q ≤ u N := by rw [← hf N]; exact csInf_le hb (mem_range_self _)
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      change _ ≤ (Real.sqrt (4 * (u N - q))) ^ 2
      rw [Real.sq_sqrt (by linarith only [hN])]
      linarith only [hmid, hlow, hu hNn, hu hNm]
    · have hsub : Tendsto (fun n => u n - q) atTop (𝓝 (q - q)) := hulim.sub tendsto_const_nhds
      have hlim : Tendsto (fun n => 4 * (u n - q)) atTop (𝓝 0) := by
        have hm : Tendsto (fun n => 4 * (u n - q)) atTop (𝓝 (4 * (q - q))) :=
          tendsto_const_nhds.mul hsub
        simpa only [sub_self, mul_zero] using hm
      have hsqrt : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.comp hlim
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hyq : F y = q := tendsto_nhds_unique ((continuous_karcherFun_right μ).continuousAt.tendsto.comp hy)
    (hulim.congr (fun n => (hf n).symm))
  refine ⟨y, fun z => ?_⟩
  change F y ≤ F z
  rw [hyq]
  exact csInf_le hb (mem_range_self z)

/-- The Karcher mean of a finite law in a complete CAT(0) space. -/
@[no_expose] def catZeroKarcherMean [CompleteSpace X] (μ : FiniteProbability X) : X :=
  (exists_karcherMinimizer_of_complete_catZero μ).choose

/-- The CAT(0) Karcher mean minimizes the squared-distance energy. -/
theorem catZeroKarcherMean_minimizes [CompleteSpace X] (μ : FiniteProbability X) (z : X) :
    karcherFun μ (catZeroKarcherMean μ) ≤ karcherFun μ z :=
  (exists_karcherMinimizer_of_complete_catZero μ).choose_spec z

private theorem karcherFun_difference_le_cost {μ ν : FiniteProbability X} (π : FiniteProbability.Coupling μ ν)
    (y z : X) :
    karcherFun μ z + karcherFun ν y - (karcherFun μ y + karcherFun ν z) ≤
      2 * dist y z * π.cost := by
  have ha (w : X) : karcherFun μ w = π.weights.sum (fun xy a => a * dist w xy.1 ^ 2) := by
    simp [karcherFun, FiniteProbability.linearExt, ← π.fst_eq, Finsupp.sum_mapDomain_index, add_mul]
  have hb (w : X) : karcherFun ν w = π.weights.sum (fun xy a => a * dist w xy.2 ^ 2) := by
    simp [karcherFun, FiniteProbability.linearExt, ← π.snd_eq, Finsupp.sum_mapDomain_index, add_mul]
  rw [ha z, ha y, hb z, hb y]
  simp only [Finsupp.sum, FiniteProbability.Coupling.cost]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun xy _ => ?_
  have hq := catZero_quadrilateral_inequality z y xy.2 xy.1
  rw [dist_comm z y, dist_comm xy.2 xy.1] at hq
  have hq' := mul_le_mul_of_nonneg_left hq (π.nonneg xy)
  linarith only [hq', show 2 * dist y z * (π.weights xy * dist xy.1 xy.2) =
    π.weights xy * (2 * dist y z * dist xy.1 xy.2) by ring]

/-- The barycenter map of a complete CAT(0) space is nonexpansive for the
first Wasserstein metric on finite laws. -/
theorem lipschitzWith_catZeroKarcherMean [CompleteSpace X] :
    LipschitzWith 1 (catZeroKarcherMean : FiniteProbability X → X) := by
  apply LipschitzWith.of_dist_le_mul
  intro μ ν
  change dist (catZeroKarcherMean μ) (catZeroKarcherMean ν) ≤ 1 * dist μ ν
  apply FiniteProbability.le_mul_dist_of_forall_coupling zero_le_one
  intro π
  rw [one_mul]
  let y := catZeroKarcherMean μ
  let z := catZeroKarcherMean ν
  by_cases hyz : y = z
  · change dist y z ≤ π.cost
    rw [hyz, dist_self]
    exact π.cost_nonneg
  have hd : 0 < dist y z := dist_pos.mpr hyz
  have hy := karcherFun_add_dist_sq_le_of_catZero μ (catZeroKarcherMean_minimizes μ) z
  have hz := karcherFun_add_dist_sq_le_of_catZero ν (catZeroKarcherMean_minimizes ν) y
  change karcherFun μ y + dist y z ^ 2 ≤ karcherFun μ z at hy
  change karcherFun ν z + dist z y ^ 2 ≤ karcherFun ν y at hz
  rw [dist_comm z y] at hz
  change dist y z ≤ π.cost
  apply le_of_mul_le_mul_left _ (show 0 < 2 * dist y z by positivity)
  have h := karcherFun_difference_le_cost π y z
  nlinarith only [hy, hz, h]

/-- The CAT(0) barycenter of a point mass is its point. -/
@[simp] theorem catZeroKarcherMean_dirac [CompleteSpace X] (x : X) :
    catZeroKarcherMean (FiniteProbability.dirac x) = x := by
  have h := catZeroKarcherMean_minimizes (FiniteProbability.dirac x) x
  simp only [karcherFun, FiniteProbability.linearExt_dirac, dist_self, zero_pow two_ne_zero] at h
  exact dist_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by simpa only [zero_pow two_ne_zero] using h) le_rfl) dist_nonneg)

/-- The CAT(0) mean of a finite law is the unique Fréchet barycenter of exponent two. -/
theorem isFrechetBarycenter_two_iff_eq_catZeroKarcherMean [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : FiniteProbability X) (x : X) :
    IsFrechetBarycenter 2 μ.toMeasure x ↔ x = catZeroKarcherMean μ := by
  rw [isFrechetBarycenter_two_iff]
  refine ⟨fun h => ?_, fun he => he ▸ catZeroKarcherMean_minimizes μ⟩
  have hv := karcherFun_add_dist_sq_le_of_catZero μ h (catZeroKarcherMean μ)
  apply dist_eq_zero.mp
  exact le_antisymm (le_of_sq_le_sq (by
    linarith [catZeroKarcherMean_minimizes μ x] :
      dist x (catZeroKarcherMean μ) ^ 2 ≤ 0 ^ 2) le_rfl) dist_nonneg

section Reconstruction

open scoped ContinuousMap Classical

variable [CompleteSpace X]

/-- When adjoining the CAT(0) barycenter preserves every face, the barycenter
and Dirac embedding give a homotopy equivalence. -/
def catZeroKarcherHomotopyEquiv_of_face (K : PreAbstractSimplicialComplex X)
    (hsing : ∀ x : X, {x} ∈ K)
    (hface : ∀ μ : ComplexThickening K, μ.1.weights.support ∪ {catZeroKarcherMean μ.1} ∈ K) :
    ComplexThickening K ≃ₕ X :=
  retractionHomotopyEquiv K hsing ⟨fun μ => catZeroKarcherMean μ.1,
    lipschitzWith_catZeroKarcherMean.continuous.comp continuous_subtype_val⟩
    catZeroKarcherMean_dirac hface

/-- The barycenter retracts the open Rips thickening of a complete CAT(0) space
at every positive scale. -/
def vietorisRipsLt_karcher_of_complete_catZero {r : ℝ} (hr : 0 < r) :
    ComplexThickening (vietorisRipsLt X r) ≃ₕ X :=
  catZeroKarcherHomotopyEquiv_of_face _ (singleton_mem_vietorisRipsLt hr) fun μ => by
    have h (x : X) (hx : x ∈ μ.1.weights.support) : dist x (catZeroKarcherMean μ.1) < r := by
      have hm := karcherMinimizer_mem_ball_of_catZero μ.1 (catZeroKarcherMean_minimizes μ.1)
        (fun z hz => mem_ball.mpr (μ.2.2 z hz x hx))
      simpa only [mem_ball, dist_comm x (catZeroKarcherMean μ.1)] using hm
    refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, ?_⟩
    exact forall_mem_union_singleton (R := fun x y => dist x y < r)
      (fun _ _ hxy => by rwa [dist_comm]) (by rwa [dist_self]) μ.2.2 h

/-- The barycenter retracts the closed Rips thickening of a complete CAT(0) space
at every nonnegative scale. -/
def vietorisRipsLe_karcher_of_complete_catZero {r : ℝ} (hr : 0 ≤ r) :
    ComplexThickening (vietorisRipsLe X r) ≃ₕ X :=
  catZeroKarcherHomotopyEquiv_of_face _ (singleton_mem_vietorisRipsLe hr) fun μ => by
    have h (x : X) (hx : x ∈ μ.1.weights.support) : dist (catZeroKarcherMean μ.1) x ≤ r :=
      mem_closedBall.mp (karcherMinimizer_mem_closedBall_of_catZero μ.1
        (catZeroKarcherMean_minimizes μ.1) hr (fun z hz => mem_closedBall.mpr (μ.2.2 z hz x hx)))
    refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, ?_⟩
    exact forall_mem_union_singleton (R := fun x y => dist x y ≤ r)
      (fun _ _ hxy => by rwa [dist_comm]) (by rwa [dist_self]) μ.2.2
      (fun x hx => by rw [dist_comm]; exact h x hx)

/-- The barycenter retracts the open Čech thickening of a complete CAT(0) space
at every positive scale. -/
def cechLt_karcher_of_complete_catZero {r : ℝ} (hr : 0 < r) :
    ComplexThickening (cechLt X r) ≃ₕ X :=
  catZeroKarcherHomotopyEquiv_of_face _ (singleton_mem_cechLt hr) fun μ => by
    obtain ⟨c, hc⟩ := μ.2.2
    have h := karcherMinimizer_mem_ball_of_catZero μ.1 (catZeroKarcherMean_minimizes μ.1)
      (fun x hx => by simpa only [mem_ball, dist_comm c x] using hc x hx)
    refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, c, fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hc x hx
    · obtain rfl := Finset.mem_singleton.mp hx
      simpa only [mem_ball, dist_comm c (catZeroKarcherMean μ.1)] using h

/-- The barycenter retracts the closed Čech thickening of a complete CAT(0) space
at every positive scale. -/
def cechLe_karcher_of_complete_catZero {r : ℝ} (hr : 0 < r) :
    ComplexThickening (cechLe X r) ≃ₕ X :=
  catZeroKarcherHomotopyEquiv_of_face _ (singleton_mem_cechLe hr) fun μ => by
    obtain ⟨c, hc⟩ := μ.2.2
    have h := karcherMinimizer_mem_closedBall_of_catZero μ.1 (catZeroKarcherMean_minimizes μ.1)
      hr.le (fun x hx => by
        simpa only [mem_closedBall, dist_comm c x] using closure_ball_subset_closedBall (hc x hx))
    refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, c, fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hc x hx
    · obtain rfl := Finset.mem_singleton.mp hx
      rw [closure_ball_eq_closedBall_of_isGeodesicSpace _ hr]
      simpa only [mem_closedBall, dist_comm c (catZeroKarcherMean μ.1)] using h

end Reconstruction

end MetricReconstruction

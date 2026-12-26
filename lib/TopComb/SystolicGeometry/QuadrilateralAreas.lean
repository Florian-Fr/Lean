module

public import TopComb.SystolicGeometry.LipschitzVolume
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.MetricSpace.Length
import TopComb.SystolicGeometry.Quadrilaterals
import TopComb.MetricVolume.Besikovitch
import TopComb.LengthSpaces.HopfRinow
import TopComb.LengthStructures.FiniteDistance
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The area of simply connected surfaces with a quadrilateral

Let `X` be a simply connected metric space with a measure `ν` that has a Lipschitz volume bound in
dimension two, for example a simply connected Riemannian surface with its area. Let four paths form
a closed quadrilateral in `X` with opposite sides at distance at least `r₁` and `r₂`.

* `mul_le_of_quadrilateral`: the total measure of `X` is at least `r₁ r₂`.
* `two_mul_le_of_quadrilateral`: it is at least `2 r₁ r₂` if the complement of every point of `X` is
  simply connected, for example if `X` is homeomorphic to the sphere of dimension two.
* `ofReal_mul_le_of_homeomorph_sphere`: **four points on a sphere**. For points `a, b, c, d` of a
  surface homeomorphic to the sphere of dimension two let `s = |ac| + |bd| - |ab| - |cd|` and `t =
  |ac| + |bd| - |bc| - |da|` be nonnegative. Then the area is at least `s t / 2`.
-/

@[expose] public section

open MeasureTheory Set Metric TauCeti TopComb.MetricVolume
open scoped ENNReal NNReal unitInterval

namespace TopComb.SystolicGeometry

section Areas

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] {ν : Measure X}
  {a b c d : X}

omit [MeasurableSpace X] in
private theorem exists_functions [PathConnectedSpace X] {r₁ r₂ : ℝ≥0∞} (α : Path a b)
    (β : Path b c) (γ : Path c d) (δ : Path d a) (h₁ : ∀ s t, r₁ ≤ edist (δ s) (β t))
    (h₂ : ∀ s t, r₂ ≤ edist (α s) (γ t)) :
    r₁ ≠ ∞ ∧ r₂ ≠ ∞ ∧ ∃ f : X → Fin 2 → ℝ, (∀ i, LipschitzWith 1 fun x ↦ f x i) ∧
      (∀ t, f (α t) 1 ≤ 0) ∧ (∀ t, r₁.toReal ≤ f (β t) 0) ∧ (∀ t, r₂.toReal ≤ f (γ t) 1) ∧
      ∀ t, f (δ t) 0 ≤ 0 := by
  have hfin (x y : X) : edist x y ≠ ∞ :=
    LengthStructures.edist_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)
  have hr₁ : r₁ ≠ ∞ := ((h₁ 0 0).trans_lt (hfin _ _).lt_top).ne
  have hr₂ : r₂ ≠ ∞ := ((h₂ 0 0).trans_lt (hfin _ _).lt_top).ne
  refine ⟨hr₁, hr₂, fun x ↦ ![(min r₁ (infEDist x (range δ))).toReal,
    (min r₂ (infEDist x (range α))).toReal], fun i ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · fin_cases i
    · exact lipschitzWith_toReal_min_infEDist hr₁ _
    · exact lipschitzWith_toReal_min_infEDist hr₂ _
  · change (min r₂ (infEDist (α t) (range α))).toReal ≤ 0
    rw [infEDist_zero_of_mem (mem_range_self t)]
    simp
  · change r₁.toReal ≤ (min r₁ (infEDist (β t) (range δ))).toReal
    rw [min_eq_left]
    refine le_infEDist.2 ?_
    rintro _ ⟨s, rfl⟩
    rw [edist_comm]
    exact h₁ s t
  · change r₂.toReal ≤ (min r₂ (infEDist (γ t) (range α))).toReal
    rw [min_eq_left]
    refine le_infEDist.2 ?_
    rintro _ ⟨s, rfl⟩
    rw [edist_comm]
    exact h₂ s t
  · change (min r₁ (infEDist (δ t) (range δ))).toReal ≤ 0
    rw [infEDist_zero_of_mem (mem_range_self t)]
    simp

private theorem volume_rectangle {r₁ r₂ : ℝ≥0∞} (h₁ : r₁ ≠ ∞) (h₂ : r₂ ≠ ∞) :
    volume (univ.pi fun i : Fin 2 ↦ Ioo 0 (![r₁, r₂] i).toReal) = r₁ * r₂ := by
  rw [volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Ioo, ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂]

private theorem measurableSet_rectangle {r₁ r₂ : ℝ≥0∞} :
    MeasurableSet (univ.pi fun i : Fin 2 ↦ Ioo 0 (![r₁, r₂] i).toReal) :=
  .univ_pi fun _ ↦ measurableSet_Ioo

/-- **The area of a simply connected surface with a quadrilateral.** If the opposite sides of a
closed quadrilateral have distances at least `r₁` and `r₂`, then the area is at least `r₁ r₂`. -/
theorem mul_le_of_quadrilateral [SimplyConnectedSpace X] (hν : HasLipschitzVolumeBound 2 ν)
    (α : Path a b) (β : Path b c) (γ : Path c d) (δ : Path d a) {r₁ r₂ : ℝ≥0∞}
    (h₁ : ∀ s t, r₁ ≤ edist (δ s) (β t)) (h₂ : ∀ s t, r₂ ≤ edist (α s) (γ t)) :
    r₁ * r₂ ≤ ν univ := by
  obtain ⟨hr₁, hr₂, f, hf, hα, hβ, hγ, hδ⟩ := exists_functions α β γ δ h₁ h₂
  rw [← volume_rectangle hr₁ hr₂]
  refine hν.volume_le_of_subset_image hf .univ measurableSet_rectangle fun y hy ↦ ?_
  have hy0 := hy 0 (mem_univ _)
  have hy1 := hy 1 (mem_univ _)
  obtain ⟨x, h0, h1⟩ := exists_eq_of_quadrilateral α β γ δ (hf 0).continuous (hf 1).continuous
    hα hβ hγ hδ hy0.1 hy0.2 hy1.1 hy1.2
  exact ⟨x, mem_univ x, funext fun i ↦ by fin_cases i <;> assumption⟩

/-- **The area of a sphere with a quadrilateral.** Let `X` be a simply connected space such that the
complement of every point is simply connected. If the opposite sides of a closed quadrilateral have
distances at least `r₁` and `r₂`, then the area is at least `2 r₁ r₂`. -/
theorem two_mul_le_of_quadrilateral [SimplyConnectedSpace X]
    (hX : ∀ x : X, SimplyConnectedSpace ({x}ᶜ : Set X)) (hν : HasLipschitzVolumeBound 2 ν)
    (α : Path a b) (β : Path b c) (γ : Path c d) (δ : Path d a) {r₁ r₂ : ℝ≥0∞}
    (h₁ : ∀ s t, r₁ ≤ edist (δ s) (β t)) (h₂ : ∀ s t, r₂ ≤ edist (α s) (γ t)) :
    2 * (r₁ * r₂) ≤ ν univ := by
  obtain ⟨hr₁, hr₂, f, hf, hα, hβ, hγ, hδ⟩ := exists_functions α β γ δ h₁ h₂
  rw [← volume_rectangle hr₁ hr₂]
  refine hν.mul_volume_le hf .univ (k := 2) measurableSet_rectangle fun y hy ↦ ?_
  have hy0 := hy 0 (mem_univ _)
  have hy1 := hy 1 (mem_univ _)
  obtain ⟨x, x', hne, ⟨h0, h1⟩, h0', h1'⟩ := exists_ne_of_quadrilateral hX α β γ δ
    (hf 0).continuous (hf 1).continuous hα hβ hγ hδ hy0.1 hy0.2 hy1.1 hy1.2
  rw [univ_inter, Nat.cast_ofNat, ← encard_pair hne]
  refine encard_le_encard (pair_subset ?_ ?_)
  · exact funext fun i ↦ by fin_cases i <;> assumption
  · exact funext fun i ↦ by fin_cases i <;> assumption

end Areas

/-! ### Spheres -/

/-- The standard sphere of dimension two. -/
abbrev TwoSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem simplyConnectedSpace_of_homeomorph_sphere {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ TwoSphere) : SimplyConnectedSpace X :=
  have : SimplyConnectedSpace TwoSphere := simplyConnectedSpace_sphere_euclideanSpace le_rfl
  e.toHomotopyEquiv.simplyConnectedSpace

/-- The complement of a point of a sphere of dimension two is simply connected. -/
theorem simplyConnectedSpace_compl_singleton_of_homeomorph_sphere {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ TwoSphere) (x : X) : SimplyConnectedSpace ({x}ᶜ : Set X) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 (e x)
  have h1 : ({x}ᶜ : Set X) = e ⁻¹' s.source := by
    rw [stereographic'_source]
    ext y
    simp
  let e1 : ({x}ᶜ : Set X) ≃ₜ s.source :=
    (Homeomorph.setCongr h1).trans (e.sets rfl)
  let e2 : s.source ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    s.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (e x))).trans (Homeomorph.Set.univ _))
  have : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) := inferInstance
  exact (e1.trans e2).toHomotopyEquiv.simplyConnectedSpace

/-- A part of a geodesic segment, as a path. -/
theorem exists_path_of_isGeodesicSegment {X : Type*} [PseudoMetricSpace X] {g : ℝ → X} {x y : X}
    (hg : IsGeodesicSegment g x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∃ γ : Path (g s) (g t), ∀ u, ∃ v ∈ Icc s t, γ u = g v := by
  have hmem (u : I) : s + u * (t - s) ∈ Icc s t := by
    have h1 := mul_nonneg u.2.1 (sub_nonneg.2 hst)
    have h2 := mul_le_mul_of_nonneg_right u.2.2 (sub_nonneg.2 hst)
    exact ⟨by linarith, by linarith⟩
  exact ⟨{  toFun := fun u ↦ g (s + u * (t - s))
            continuous_toFun := hg.continuousOn.comp_continuous (by fun_prop) fun u ↦
              ⟨hs.trans (hmem u).1, (hmem u).2.trans ht⟩
            source' := by simp
            target' := by simp }, fun u ↦ ⟨_, hmem u, rfl⟩⟩

/-- **Four points on a sphere.** Let `X` be a compact length space homeomorphic to the sphere of
dimension two, with an area `ν` that has a Lipschitz volume bound, and let `a, b, c, d` be points of
`X`. Then the area is at least `s t / 2` with `s = |ac| + |bd| - |ab| - |cd|` and
`t = |ac| + |bd| - |bc| - |da|`, if both numbers are nonnegative. (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 5.6.11, is the case `s = t = 1`.) -/
theorem ofReal_mul_le_of_homeomorph_sphere {X : Type*} [MetricSpace X] [IsLengthSpace X]
    [MeasurableSpace X] {ν : Measure X} (hν : HasLipschitzVolumeBound 2 ν)
    (e : X ≃ₜ TwoSphere) (a b c d : X)
    (hs : 0 ≤ dist a c + dist b d - dist a b - dist c d) :
    ENNReal.ofReal ((dist a c + dist b d - dist a b - dist c d) *
      (dist a c + dist b d - dist b c - dist d a) / 2) ≤ ν univ := by
  have := e.symm.compactSpace
  have := simplyConnectedSpace_of_homeomorph_sphere e
  have : IsGeodesicSpace X := LengthSpaces.isGeodesicSpace_of_completeSpace
  -- shortest paths
  have key (x y : X) : ∃ γ : Path x y, ∀ u, dist x (γ u) + dist (γ u) y = dist x y := by
    obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    obtain ⟨γ, hγ⟩ := exists_path_of_isGeodesicSegment hg le_rfl zero_le_one le_rfl
    refine ⟨γ.cast hg.source.symm hg.target.symm, fun u ↦ ?_⟩
    obtain ⟨v, hv, hu⟩ := hγ u
    rw [Path.cast_coe, hu, hg.dist_source_apply hv, hg.dist_apply_target hv]
    ring
  obtain ⟨α, hα⟩ := key a b
  obtain ⟨β, hβ⟩ := key b c
  obtain ⟨γ, hγ⟩ := key c d
  obtain ⟨δ, hδ⟩ := key d a
  have h := two_mul_le_of_quadrilateral
    (simplyConnectedSpace_compl_singleton_of_homeomorph_sphere e) hν α β γ δ
    (r₁ := ENNReal.ofReal ((dist a c + dist b d - dist b c - dist d a) / 2))
    (r₂ := ENNReal.ofReal ((dist a c + dist b d - dist a b - dist c d) / 2))
    (fun s t ↦ by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := dist_triangle4 a (δ s) (β t) c
      have h2 := dist_triangle4 b (β t) (δ s) d
      rw [dist_comm a (δ s)] at h1
      rw [dist_comm (β t) (δ s), dist_comm (δ s) d] at h2
      linarith [hβ t, hδ s])
    (fun s t ↦ by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := dist_triangle4 a (α s) (γ t) c
      have h2 := dist_triangle4 b (α s) (γ t) d
      rw [dist_comm (γ t) c] at h1
      rw [dist_comm b (α s)] at h2
      linarith [hα s, hγ t])
  refine le_trans ?_ h
  rw [mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by linarith),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end TopComb.SystolicGeometry

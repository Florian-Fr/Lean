module

public import GHSpheres.ProjectiveCover
public import TopComb.Rips.Critical.ModulusBounds
public import GHSpheres.Main

@[expose] public section

/-! # Uniform limits for odd functions on increasingly high-dimensional spheres -/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open Filter Topology Real Metric
open scoped ENNReal

/-- The angular diameter bounds the distortion of every map between spheres. -/
theorem mapEDistortion_le_pi {n k : ℕ} (f : GeoSphere k → GeoSphere n) :
    mapEDistortion f ≤ ENNReal.ofReal π := by
  apply mapEDistortion_le_iff.mpr
  intro x y
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  exact abs_sub_le_iff.mpr ⟨by linarith [GeoSphere.dist_le_pi x y, dist_nonneg (x := f x) (y := f y)],
    by linarith [GeoSphere.dist_le_pi (f x) (f y),dist_nonneg (x := x) (y := y)]⟩

/-- Every map into an angular sphere has local oscillation at most π. -/
theorem modDisc_le_pi {n : ℕ} {X : Type*} [TopologicalSpace X] (f : X → GeoSphere n) :
    modDisc f ≤ ENNReal.ofReal π :=
  (modDisc_le_ediam_range f).trans (ediam_le_of_forall_dist_le fun x _ y _ => GeoSphere.dist_le_pi x y)

/-- Corollary 5.4, uniformly over all odd functions at every sufficiently large k. -/
theorem eventually_odd_distortion_ge {n : ℕ} (_hn : 1≤n) {ε : ℝ} (hε : 0<ε) :
    ∃ K, ∀ k ≥ K, ∀ f : GeoSphere k → GeoSphere n, (∀ x, f (-x) = -f x) →
      ENNReal.ofReal (π-ε) ≤ mapEDistortion f := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_cnk n).eventually_const_lt
    (show π-ε < π by linarith))
  exact ⟨K,fun k hk f hf =>
    (ENNReal.ofReal_le_ofReal (hK k hk).le).trans
      (cnk_le_mapEDistortion f hf)⟩

/-- Corollary 7.2, uniformly over all odd functions at every sufficiently large k. -/
theorem eventually_odd_modDisc_ge {n : ℕ} (_hn : 1≤n) {ε : ℝ} (hε : 0<ε) :
    ∃ K, ∀ k ≥ K, ∀ f : GeoSphere k → GeoSphere n, (∀ x, f (-x) = -f x) →
      ENNReal.ofReal (π-ε) ≤ modDisc f := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_cnk n).eventually_const_lt
    (show π-ε < π by linarith))
  exact ⟨K,fun k hk f hf =>
    (ENNReal.ofReal_le_ofReal (hK k hk).le).trans
      (cnk_le_modDisc f hf)⟩

/-- For any family of odd functions the distortions converge to π. -/
theorem tendsto_odd_distortion {n : ℕ} (f : ∀ k, GeoSphere k → GeoSphere n)
    (hf : ∀ k x, f k (-x) = -f k x) :
    Tendsto (fun k => mapEDistortion (f k)) atTop (𝓝 (ENNReal.ofReal π)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_cnk n)) tendsto_const_nhds (fun k => cnk_le_mapEDistortion _ (hf k))
    (fun k => mapEDistortion_le_pi (f k))

/-- For any family of odd functions the moduli of discontinuity converge to π. -/
theorem tendsto_odd_modDisc {n : ℕ} (f : ∀ k, GeoSphere k → GeoSphere n)
    (hf : ∀ k x, f k (-x) = -f k x) :
    Tendsto (fun k => modDisc (f k)) atTop (𝓝 (ENNReal.ofReal π)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_cnk n)) tendsto_const_nhds (fun k => cnk_le_modDisc _ (hf k))
    (fun k => modDisc_le_pi (f k))

end GHSpheres

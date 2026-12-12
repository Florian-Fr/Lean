module

public import TopComb.MetricThickening.RealizationBasic
public import TopComb.MetricThickening.Metric
public import TopComb.Index.Sphere

@[expose] public section

/-!
# Comparing weak realizations and metric thickenings

Barycentric pushforward is continuous from a weak flag-complex realization to the Wasserstein
metric thickening. For the sphere it is an equivariant continuous bijection. This transfers
coindex lower bounds to the thickening and mapping-index upper bounds to the weak realization,
as used in Theorem 2 of arXiv:2106.14677.
-/

noncomputable section

open Set Topology Filter AbstractSimplicialComplex
open scoped BigOperators
attribute [local instance] Classical.decEq

namespace TopComb.FlagComplex

variable {V X : Type*} [MetricSpace X] {G : Data V} (hG : Refl G) {δ : ℝ}
  (v : V → X) (hv : ∀ i j, G.R i j → dist (v i) (v j) ≤ δ)

/-- Barycentric pushforward is continuous on each closed simplex, hence on the weak realization. -/
theorem continuous_thickeningPoint : Continuous (thickeningPoint hG v hv) := by
  apply continuous_iff_faceInclusion.mpr
  intro σ
  let f := thickeningPoint hG v hv ∘ faceInclusion (complex G hG) σ
  let s := σ.val.image v
  have hw (p : StandardSimplex σ.val) : (f p).weights = p.val.mapDomain v := by
    simp only [f, Function.comp_apply, weights_thickeningPoint, faceInclusion_val]
  have hs (p : StandardSimplex σ.val) : (f p).weights.support ⊆ s := by
    intro x hx
    rw [hw] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
    exact Finset.mem_image_of_mem _ (StandardSimplex.support_subset p hi)
  have hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hv i j (σ.property.2 i hi j hj)
  have hc (x : X) : Continuous (fun p : StandardSimplex σ.val => (f p).weights x) := by
    have hcoe : Continuous (fun p : StandardSimplex s => (p.val : X → ℝ)) :=
      continuous_induced_dom
    simpa only [hw, Function.comp_def, StandardSimplex.map_val] using
      ((continuous_apply x).comp hcoe).comp (StandardSimplex.continuous_map v)
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound : Continuous (fun q => δ * ∑ x ∈ s, |(f q).weights x - (f p).weights x|) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => ((hc x).sub continuous_const).abs)
  have hzero : Tendsto (fun q => δ * ∑ x ∈ s, |(f q).weights x - (f p).weights x|)
      (𝓝 p) (𝓝 0) := by
    simpa using hbound.tendsto p
  exact tendsto_const_nhds.squeeze hzero (fun _ => dist_nonneg)
    (fun q => MetricThickening.dist_le_mul_sum_abs hd (hs q) (hs p))

/-- The continuous comparison map from a weak flag-complex realization to a metric thickening. -/
def toThickening : C(Realization (complex G hG), MetricThickening X δ) :=
  ⟨thickeningPoint hG v hv, continuous_thickeningPoint hG v hv⟩

@[simp] theorem toThickening_apply (p : Realization (complex G hG)) :
    toThickening hG v hv p = thickeningPoint hG v hv p := rfl

/-- The comparison is equivariant whenever the vertex map is equivariant. -/
theorem toThickening_action (τ : X → X)
    (hτ : ∀ x y, dist (τ x) (τ y) ≤ dist x y) (hvs : ∀ i, v (G.s i) = τ (v i))
    (p : Realization (complex G hG)) :
    toThickening hG v hv (action hG p) =
      MetricThickening.map τ hτ (toThickening hG v hv p) :=
  thickeningPoint_action hG v hv τ hτ hvs p

end TopComb.FlagComplex

namespace TopComb.Rips

variable (d : ℕ) {r : ℝ} (hr : r < Real.pi) (h0 : 0 ≤ r)

/-- The continuous sphere comparison, with the geodesic metric on vertices. -/
def toThickening :
    C(Realization (vr (whole d) hr h0), MetricThickening (GeoSphere d) r) :=
  FlagComplex.toThickening (refl (whole d) hr h0) GeoSphere.ofSphere (fun _ _ h => h)

@[simp] theorem toThickening_apply (p : Realization (vr (whole d) hr h0)) :
    toThickening d hr h0 p = thickeningPoint d hr h0 p := rfl

/-- The sphere comparison is a bijection; its inverse need not be continuous. -/
theorem toThickening_bijective : Function.Bijective (toThickening d hr h0) :=
  thickeningPoint_bijective d hr h0

/-- The sphere comparison commutes with the antipodal maps. -/
theorem toThickening_action (p : Realization (vr (whole d) hr h0)) :
    toThickening d hr h0 (action (whole d) hr h0 p) =
      MetricThickening.map (fun x : GeoSphere d => -x)
        (fun x y => (GeoSphere.dist_neg_neg x y).le) (toThickening d hr h0 p) :=
  thickeningPoint_action d hr h0 p

/-- Coindex lower bounds pass from the weak realization to the metric thickening. -/
theorem coindexGE_thickening {n : ℕ} (h : CoindexGE (action (whole d) hr h0) n) :
    CoindexGE (MetricThickening.map (fun x : GeoSphere d => -x)
      (fun x y => (GeoSphere.dist_neg_neg x y).le) (δ := r)) n := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(toThickening d hr h0).comp f, fun x => ?_⟩
  exact (congrArg (toThickening d hr h0) (hf x)).trans (toThickening_action d hr h0 (f x))

/-- Mapping-index upper bounds pass from the metric thickening to the weak realization. -/
theorem indexLE_of_thickening {n : ℕ}
    (h : IndexLE (MetricThickening.map (fun x : GeoSphere d => -x)
      (fun x y => (GeoSphere.dist_neg_neg x y).le) (δ := r)) n) :
    IndexLE (action (whole d) hr h0) n :=
  h.pullback (toThickening d hr h0) (toThickening_action d hr h0)

end TopComb.Rips

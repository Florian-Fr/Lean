module

public import TopComb.MetricThickening.Basic
public import TopComb.Rips.Basic
public import TopComb.Rips.Critical.GeoSphere

@[expose] public section

/-!
# Barycentric points in metric thickenings

Pushing forward the barycentric coordinates of a flag-complex point gives a finite probability
law of bounded support diameter. The map commutes with involutions, and for the whole sphere it
is a bijection. These constructions compare the two realizations used in arXiv:2106.14677.
-/

noncomputable section

open Set AbstractSimplicialComplex
attribute [local instance] Classical.decEq

namespace TopComb.FlagComplex

variable {V X : Type*} [MetricSpace X] {G : Data V} (hG : Refl G) {δ : ℝ}
  (v : V → X) (hv : ∀ i j, G.R i j → dist (v i) (v j) ≤ δ)

/-- A barycentric point pushed forward to a law on a metric vertex space. -/
def thickeningPoint (p : Realization (complex G hG)) : MetricThickening X δ where
  toFiniteProbability := FiniteProbability.map v
    ⟨⟨p.val, Realization.nonneg _ p, Realization.sum_eq_one _ p⟩⟩
  dist_le := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact hv i j ((support_mem (complex G hG) p).2 i hi j hj)

@[simp] theorem weights_thickeningPoint (p : Realization (complex G hG)) :
    (thickeningPoint hG v hv p).weights = p.val.mapDomain v := rfl

/-- Barycentric pushforward commutes with the involutions on vertices and laws. -/
theorem thickeningPoint_action (τ : X → X)
    (hτ : ∀ x y, dist (τ x) (τ y) ≤ dist x y) (hvs : ∀ i, v (G.s i) = τ (v i))
    (p : Realization (complex G hG)) :
    thickeningPoint hG v hv (action hG p) =
      MetricThickening.map τ hτ (thickeningPoint hG v hv p) := by
  apply MetricThickening.ext
  simp only [weights_thickeningPoint, action,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    MetricThickening.weights_map]
  change (p.val.mapDomain G.s).mapDomain v = (p.val.mapDomain v).mapDomain τ
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  exact funext hvs

end TopComb.FlagComplex

namespace TopComb.Rips

variable (d : ℕ) {r : ℝ} (hr : r < Real.pi) (h0 : 0 ≤ r)

/-- The barycentric comparison from the sphere's Rips realization to its metric thickening. -/
def thickeningPoint : Realization (vr (whole d) hr h0) → MetricThickening (GeoSphere d) r :=
  FlagComplex.thickeningPoint (refl (whole d) hr h0) GeoSphere.ofSphere
    (fun _ _ h => h)

@[simp] theorem weights_thickeningPoint (p : Realization (vr (whole d) hr h0)) :
    (thickeningPoint d hr h0 p).weights = p.val.mapDomain GeoSphere.ofSphere := rfl

/-- The comparison commutes with the antipodal maps. -/
theorem thickeningPoint_action (p : Realization (vr (whole d) hr h0)) :
    thickeningPoint d hr h0 (action (whole d) hr h0 p) =
      MetricThickening.map (fun x : GeoSphere d => -x)
        (fun x y => (GeoSphere.dist_neg_neg x y).le) (thickeningPoint d hr h0 p) :=
  FlagComplex.thickeningPoint_action (refl (whole d) hr h0) GeoSphere.ofSphere
    (fun _ _ h => h) _ _ (fun _ => rfl) p

/-- The weak realization and the sphere metric thickening have the same barycentric points. -/
theorem thickeningPoint_bijective : Function.Bijective (thickeningPoint d hr h0) := by
  constructor
  · intro p q hpq
    apply Subtype.ext
    exact Finsupp.mapDomain_injective
      (fun _ _ h => congrArg GeoSphere.toSphere h) (congrArg MetricThickening.weights hpq)
  · intro μ
    let p := FiniteProbability.map GeoSphere.toSphere μ.toFiniteProbability
    have hp : p.weights ∈ (standardGeometricComplex (vr (whole d) hr h0)).space := by
      apply mem_realization_iff.mpr
      refine ⟨p.weights.support, ⟨p.support_nonempty, ?_⟩, ?_⟩
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
        exact μ.dist_le a ha b hb
      · simpa only [Finset.coe_image] using
          (mem_standardSimplex_iff.mpr ⟨p.nonneg, p.total, Finset.Subset.refl _⟩)
    refine ⟨⟨p.weights, hp⟩, ?_⟩
    apply MetricThickening.ext
    change (μ.weights.mapDomain GeoSphere.toSphere).mapDomain GeoSphere.ofSphere = μ.weights
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id

end TopComb.Rips

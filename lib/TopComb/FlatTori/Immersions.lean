module

public import TopComb.NonpositiveCurvatureGroups.GeodesicPaths
public import TopComb.MetricGluing.Homogeneous

/-!
# Locally isometric embeddings

A map `f` between metric spaces is a **locally isometric embedding** (`IsLocalIsometricEmbedding`)
if every point has a ball on which `f` preserves distances. The images of balls need not be open;
local isometries (`MetricCoverings.IsLocalIsometry`) have this further property.

* `IsLocalIsometricEmbedding.comp_isConstSpeedGeodesicOn`: such maps take geodesics to geodesics.
* `IsLocalIsometricEmbedding.injective_fundamentalGroup_map`: a locally isometric embedding between
  complete length spaces of nonpositive curvature is **injective on fundamental groups**.

Let a group `G` act by isometries on a metric space `E`, let every nontrivial element move all
points by at least `ρ > 0`, and let `p : E → Y` be the projection to the space of the orbits.

* `dist_eq_of_mem_ball`: `p` preserves the distances in balls of radius `ρ / 4`.
* `isGeodConvex_image`: the image of a convex set in a ball of radius `ρ / 8` is convex in `Y`.

## References

* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Proposition II.4.14.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.MetricCoverings
open TopComb.NonpositiveCurvatureGroups TopComb.MetricGluing
open scoped Topology unitInterval

namespace TopComb.FlatTori

/-! ### Locally isometric embeddings -/

/-- A map is a **locally isometric embedding** if every point has a ball on which the map preserves
distances. -/
def IsLocalIsometricEmbedding {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ x, ∃ r > 0, ∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (f a) (f b) = dist a b

namespace IsLocalIsometricEmbedding

/-- Local isometries are locally isometric embeddings. -/
theorem of_isLocalIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : IsLocalIsometry f) : IsLocalIsometricEmbedding f := fun x => by
  obtain ⟨U, hU, -, h⟩ := hf x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨r, hr, fun a ha b hb => by rw [dist_edist, dist_edist, h a (hrU ha) b (hrU hb)]⟩

theorem comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : Y → Z} (hg : IsLocalIsometricEmbedding g) (hf : IsLocalIsometricEmbedding f) :
    IsLocalIsometricEmbedding (g ∘ f) := fun x => by
  obtain ⟨r, hr, h⟩ := hf x
  obtain ⟨s, hs, h'⟩ := hg (f x)
  have key {a : X} (ha : a ∈ ball x (min r s)) : f a ∈ ball (f x) s := by
    rw [mem_ball, h a (ball_subset_ball (min_le_left _ _) ha) x (mem_ball_self hr)]
    exact ha.trans_le (min_le_right _ _)
  exact ⟨min r s, lt_min hr hs, fun a ha b hb => (h' _ (key ha) _ (key hb)).trans
    (h a (ball_subset_ball (min_le_left _ _) ha) b (ball_subset_ball (min_le_left _ _) hb))⟩

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}

/-- **Locally isometric embeddings take geodesics to geodesics.** -/
theorem comp_isConstSpeedGeodesicOn (hf : IsLocalIsometricEmbedding f) {γ : ℝ → X} {s : Set ℝ}
    {c : ℝ} (hc : ContinuousOn γ s) (hγ : IsConstSpeedGeodesicOn c γ s) :
    IsConstSpeedGeodesicOn c (f ∘ γ) s := fun t ht => by
  obtain ⟨r, hr, h⟩ := hf (γ t)
  obtain ⟨ε, hε, h1⟩ :=
    Metric.mem_nhdsWithin_iff.1 ((hc t ht).preimage_mem_nhdsWithin (ball_mem_nhds _ hr))
  rw [Real.ball_eq_Ioo] at h1
  obtain ⟨δ, hδ, h2⟩ := hγ t ht
  have hs {η : ℝ} (hη : min ε δ ≤ η) :
      s ∩ Ioo (t - min ε δ) (t + min ε δ) ⊆ s ∩ Ioo (t - η) (t + η) :=
    inter_subset_inter_right _ (Ioo_subset_Ioo (by linarith) (by linarith))
  refine ⟨min ε δ, lt_min hε hδ, fun u hu v hv => ?_⟩
  exact (h _ (h1 (hs (min_le_left _ _) hu).symm) _ (h1 (hs (min_le_left _ _) hv).symm)).trans
    (h2 u (hs (min_le_right _ _) hu) v (hs (min_le_right _ _) hv))

/-- **Locally isometric embeddings are injective on fundamental groups** (M. Bridson, A. Haefliger,
*Metric Spaces of Non-Positive Curvature*, 1999, Proposition II.4.14), if both spaces are complete
length spaces of nonpositive curvature with finite distances. -/
theorem injective_fundamentalGroup_map [IsLengthSpace X] [CompleteSpace X] [IsLengthSpace Y]
    [CompleteSpace Y] {κ κ' : ℝ} (hκ : κ ≤ 0) [CurvatureLE κ X] (hκ' : κ' ≤ 0) [CurvatureLE κ' Y]
    {f : C(X, Y)} (hf : IsLocalIsometricEmbedding f) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨γ, ⟨hγ, c, hc⟩, -⟩ := existsUnique_isConstSpeedGeodesicOn hκ g.toPath
  -- the image of the geodesic loop is the geodesic loop of the trivial class
  have h1 : γ.map f.continuous = Path.refl (f x) := by
    refine (existsUnique_isConstSpeedGeodesicOn hκ' (.refl (f x))).unique ⟨?_, c, ?_⟩
      ⟨rfl, 0, fun t _ => ⟨1, one_pos, fun u _ v _ => by simp⟩⟩
    · have h2 := congrArg FundamentalGroup.toPath hg
      change g.toPath.map f = _ at h2
      rw [← hγ] at h2
      exact h2
    · have h2 := hf.comp_isConstSpeedGeodesicOn γ.continuous_extend.continuousOn hc
      convert h2
      ext t
      simp [Path.extend, Set.IccExtend]
  -- so the loop is locally constant
  have h2 : IsLocallyConstant γ := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    obtain ⟨r, hr, h⟩ := hf (γ t)
    filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)] with u hu
    have h3 (t : I) : f (γ t) = f x := congrArg (fun δ : Path (f x) (f x) => δ t) h1
    have h4 := h _ hu _ (mem_ball_self hr)
    rw [h3, h3, dist_self] at h4
    exact dist_eq_zero.1 h4.symm
  have h3 : γ = Path.refl x := by
    ext t
    exact (h2.apply_eq_of_preconnectedSpace t 0).trans γ.source
  change g = FundamentalGroup.fromPath (.mk (.refl x))
  rw [← h3, hγ]

end IsLocalIsometricEmbedding

/-! ### Projections to orbit spaces -/

section Orbits

variable {G E Y : Type*} [Group G] [MetricSpace E] [PseudoMetricSpace Y] [MulAction G E]
  {p : E → Y} (hp : IsMetricOrbitMap G p) {ρ : ℝ}
  (hρ : ∀ (x : E) (g : G), g ≠ 1 → ρ ≤ dist x (g • x))

include hp

/-- The projection to the space of the orbits maps balls onto balls. -/
theorem image_ball_eq (x : E) (r : ℝ) : p '' ball x r = ball (p x) r := by
  rw [← eball_ofReal, ← eball_ofReal, hp.image_eball]

include hρ

/-- **Projections are isometric on small balls**: if every nontrivial element of the group moves all
points by at least `ρ`, then the projection to the space of the orbits preserves the distances of
points with distance at most `ρ / 2`. -/
theorem dist_eq_of_dist_le {a b : E} (hab : dist a b ≤ ρ / 2) : dist (p a) (p b) = dist a b := by
  refine le_antisymm (by simpa using hp.lipschitzWith.dist_le_mul a b) ?_
  rw [dist_edist, dist_edist]
  refine ENNReal.toReal_mono (edist_ne_top _ _) ?_
  rw [hp.edist_eq]
  refine le_iInf fun g => ?_
  rcases eq_or_ne g 1 with rfl | hg
  · rw [one_smul]
  · rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [hρ b g hg, dist_triangle_left b (g • b) a]

theorem dist_eq_of_mem_ball {x a b : E} (ha : a ∈ ball x (ρ / 4)) (hb : b ∈ ball x (ρ / 4)) :
    dist (p a) (p b) = dist a b := by
  refine dist_eq_of_dist_le hp hρ ?_
  have h := dist_triangle_right a b x
  rw [mem_ball] at ha hb
  linarith

/-- **The image of a small convex set is convex.** Let every nontrivial element of the group move
all points by at least `ρ`. If `C` is a convex set in a ball of radius `ρ / 8`, then its image in
the space of the orbits is convex: it contains all points between two of its points. -/
theorem isGeodConvex_image {C : Set E} (hC : IsGeodConvex C) {x : E} (hx : C ⊆ ball x (ρ / 8)) :
    IsGeodConvex (p '' C) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ m hm
  have hab : dist a b < ρ / 4 := by
    have h := dist_triangle_right a b x
    linarith [mem_ball.1 (hx ha), mem_ball.1 (hx hb)]
  have h0 : 0 ≤ dist a b := dist_nonneg
  rw [dist_eq_of_dist_le hp hρ (by linarith)] at hm
  have hma : m ∈ ball (p a) (ρ / 4) := by
    rw [mem_ball']
    linarith [dist_nonneg (x := m) (y := p b)]
  rw [← image_ball_eq hp] at hma
  obtain ⟨m, hma, rfl⟩ := hma
  rw [mem_ball'] at hma
  have h1 := dist_triangle_left m b a
  rw [dist_eq_of_dist_le hp hρ (by linarith), dist_eq_of_dist_le hp hρ (by linarith)] at hm
  exact ⟨m, hC ha hb hm, rfl⟩

end Orbits

/-- The projection of a normed space to its quotient by a subgroup is the projection to the space of
the orbits, for the action of the subgroup by translations. -/
theorem isMetricOrbitMap_quotientAddGroup_mk {V : Type*} [NormedAddCommGroup V]
    (S : AddSubgroup V) : IsMetricOrbitMap (Multiplicative S) (QuotientAddGroup.mk : V → V ⧸ S) :=
  ⟨QuotientAddGroup.mk_surjective, fun g x => (QuotientAddGroup.eq.2 (by
    change -((g.toAdd : V) + x) + x ∈ S
    rw [neg_add_rev, add_assoc, add_comm (-_ : V) x, neg_add_cancel_left]
    exact S.neg_mem g.toAdd.2)), fun x y => by
    rw [edist_quotientAddGroup_mk, gluingEDist_vaddRel]
    rfl⟩

end TopComb.FlatTori

module

public import MetricReconstruction.LatschevGeometry

import MetricReconstruction.KarcherRadialProjection

@[expose] public section

/-!
# Nested face centers below the hemisphere radius

Radial shortening localizes a circumcenter of a compact set in any open ball
containing the set at the convexity and hemisphere scales. A uniform bound on
the circumradii of corresponding faces then controls distances between centers
in the barycentric subdivision of an approximating Rips complex.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open TauCeti.SetLike
open scoped ContDiff ENNReal Manifold

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- An open ball at most as large as the convexity and hemisphere radii contains every
circumcenter of a nonempty compact subset of the ball. -/
theorem mem_ball_of_isCircumcenter_of_le_hemisphereRadius [CompleteSpace M]
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 2)
    {A : Set M} (hA : IsCompact A) (hne : A.Nonempty)
    {c y : M} (hs : A ⊆ ball c r) (hy : IsCircumcenter A y) : y ∈ ball c r := by
  obtain ⟨x, hx⟩ := hne
  have hr := dist_nonneg.trans_lt (mem_ball.mp (hs hx))
  have hRc := radiusAt_lt hA hr fun a ha => mem_ball.mp (hs ha)
  obtain ⟨s, hRs, hsr⟩ := exists_between hRc
  have hs0 := (radiusAt_nonneg A c).trans_lt hRs
  have hA' : A ⊆ closedBall c s := fun a ha => mem_closedBall.mpr
    ((dist_le_radiusAt hA.isBounded ha c).trans hRs.le)
  have hys := (hy.radiusAt_le c).trans_lt hRs
  by_contra hout
  have hcy : s < dist c y := hsr.trans_le (by
    rw [dist_comm]
    exact not_lt.mp (fun h => hout (mem_ball.mpr h)))
  have hcy' : dist c y ≤ 2 * s := by
    linarith [dist_triangle c x y, dist_comm c x, mem_closedBall.mp (hA' hx),
      dist_le_radiusAt hA.isBounded hx y]
  obtain ⟨z, -, hz⟩ := exists_inward_point_dist_lt_of_lt_convexityRadius hκ hs0 hK
    (((ENNReal.ofReal_lt_ofReal_iff hr).mpr hsr).trans_le hρ)
    ((mul_lt_mul_of_pos_left hsr (sqrt_pos.mpr hκ)).trans_le hrκ) hcy hcy'
  have hza (a : M) (ha : a ∈ A) : dist a z < radiusAt A y := by
    rw [dist_comm a z]
    exact (hz a (hA' ha)).trans_le ((dist_comm y a).trans_le (dist_le_radiusAt hA.isBounded ha y))
  exact (hy.radiusAt_le z).not_gt
    (radiusAt_lt hA (dist_nonneg.trans_lt (hza x hx)) hza)

variable [CompactSpace M] {Y : Type*} [MetricSpace Y]

/-- A bound on the circumradii of the manifold images of Rips faces controls
the resulting center maps on a barycentric subdivision. -/
theorem exists_nested_rips_face_centers_of_circumradius_bound
    {κ r ε s : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hε : 0 < ε)
    (hσρ : ENNReal.ofReal s ≤ convexityRadius M) (hsκ : √κ * s ≤ π / 2)
    (hbound : ∀ {A : Set M}, A.Finite → A.Nonempty → diam A ≤ r + ε → circumradius A < s)
    {S : Set (M × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε)
    (f : Y → M) (hf : ∀ y, (f y, y) ∈ S) :
    let F := Face (vietorisRipsLe Y r)
    ∃ c : F → M, ∃ g : F → Y,
      (∀ σ, (c σ, g σ) ∈ S) ∧
      (∀ σ, IsCircumcenter (f '' (σ.val : Set Y)) (c σ)) ∧
      (∀ σ τ, σ.val ⊆ τ.val → dist (c σ) (c τ) < s) ∧
      (∀ σ y, y ∈ σ.val → dist y (g σ) < s + ε) ∧
      (∀ σ τ, σ.val ⊆ τ.val → dist (g σ) (g τ) < s + ε) := by
  classical
  dsimp only
  have hb {x x' : M} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans_lt hdS
  let A (σ : Face (vietorisRipsLe Y r)) : Set M := f '' (σ.val : Set Y)
  have hA (σ : Face (vietorisRipsLe Y r)) : (A σ).Finite := σ.val.finite_toSet.image f
  have hne (σ : Face (vietorisRipsLe Y r)) : (A σ).Nonempty :=
    (Finset.coe_nonempty.mpr σ.property.1).image f
  have hdiam (σ : Face (vietorisRipsLe Y r)) : diam (A σ) ≤ r + ε := by
    apply diam_le_of_forall_dist_le_of_nonempty (hne σ)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
    linarith [(abs_lt.mp (hb (hf a) (hf b))).2, σ.property.2 a ha b hb']
  have hcent (σ : Face (vietorisRipsLe Y r)) :
      ∃ c, IsCircumcenter (A σ) c ∧ A σ ⊆ ball c s := by
    let : Nonempty M := (hne σ).to_type
    obtain ⟨c, hc⟩ := exists_isCircumcenter (hA σ).isBounded
    refine ⟨c, hc, fun a ha => mem_ball.mpr ?_⟩
    exact (dist_le_radiusAt (hA σ).isBounded ha c).trans_lt
      (hc.symm ▸ hbound (hA σ) (hne σ) (hdiam σ))
  choose c hc using hcent
  choose g hg using fun σ => hS.exists_right (c σ)
  have hnested (σ τ : Face (vietorisRipsLe Y r)) (hle : σ.val ⊆ τ.val) :
      dist (c σ) (c τ) < s :=
    mem_ball.mp (mem_ball_of_isCircumcenter_of_le_hemisphereRadius hκ hK hσρ hsκ
      (hA σ).isCompact (hne σ) ((image_mono hle).trans (hc τ).2) (hc σ).1)
  refine ⟨c, g, hg, fun σ => (hc σ).1, hnested, ?_, ?_⟩
  · intro σ y hy
    have hv := mem_ball.mp ((hc σ).2 (mem_image_of_mem f hy))
    linarith [(abs_lt.mp (hb (hf y) (hg σ))).1]
  · intro σ τ hle
    linarith [hnested σ τ hle, (abs_lt.mp (hb (hg σ) (hg τ))).1]

end MetricReconstruction

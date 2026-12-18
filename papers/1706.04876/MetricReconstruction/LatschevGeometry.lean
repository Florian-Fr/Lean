module

public import MetricReconstruction.LatschevSpecialCase
public import MetricReconstruction.KarcherRadial
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

@[expose] public section

/-!
# Nested Rips face centers near a Riemannian manifold

Small balls contain circumcenters of their finite subsets. This allows the centers of
nested faces in the approximating Rips complex to inherit the circumradius bound of the
larger face. Picking nearby approximating vertices gives the pairwise distance estimates
for the face-center map of a barycentric subdivision.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open TauCeti.SetLike
open scoped ContDiff ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The circumcenter of a nonempty finite subset of a small open ball belongs to that ball. -/
theorem mem_ball_of_isCircumcenter [CompleteSpace M] {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {A : Set M} (hA : A.Finite) (hne : A.Nonempty)
    {c y : M} (hs : A ⊆ ball c r) (hy : IsCircumcenter A y) : y ∈ ball c r := by
  by_contra hout
  obtain ⟨p, hp⟩ := hne
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp (hs hp))
  have hR : radiusAt A y < r :=
    (hy.radiusAt_le c).trans_lt (radiusAt_lt hA.isCompact hr fun x hx => mem_ball.mp (hs hx))
  have hcy : r ≤ dist y c := le_of_not_gt (fun h => hout (mem_ball.mpr h))
  have h2 : dist y c < 2 * r := by
    calc
      dist y c ≤ dist y p + dist p c := dist_triangle _ _ _
      _ < r + r := add_lt_add
        ((dist_comm y p).trans_le (dist_le_radiusAt hA.isBounded hp y) |>.trans_lt hR)
        (mem_ball.mp (hs hp))
      _ = 2 * r := (two_mul _).symm
  obtain ⟨z, hz⟩ := exists_forall_dist_lt_of_subset_ball hκ hK hρ hrκ hA hs hcy h2
  have hd (x : M) (hx : x ∈ A) : dist x z < radiusAt A y := by
    rw [dist_comm x z]
    exact (hz x hx).trans_le
      ((dist_comm y x).trans_le (dist_le_radiusAt hA.isBounded hx y))
  exact (not_lt_of_ge (hy.radiusAt_le z))
    (radiusAt_lt hA.isCompact (dist_nonneg.trans_lt (hd p hp)) hd)

variable [CompactSpace M] {Y : Type*} [MetricSpace Y]

/-- Choose a center in the manifold and a corresponding vertex in the approximating space
for each closed Rips face. An original vertex and its face center are close, and centers of
nested faces are close. The estimates allow the center map to land in a strictly smaller
Rips complex. -/
theorem exists_nested_rips_face_centers
    {κ r ε s : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hε : 0 < ε)
    (hρ : ENNReal.ofReal (r + ε) < convexityRadius M)
    (hrκ : √κ * (r + ε) ≤ 1 / 2)
    (hσρ : ENNReal.ofReal (3 * s) < convexityRadius M)
    (hsκ : √κ * (2 * s) ≤ π / 2)
    (hs : 3 / 4 * (r + ε) < s)
    {S : Set (M × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε)
    (f : Y → M) (hf : ∀ y, (f y, y) ∈ S) :
    let F := Face (vietorisRipsLe Y r)
    ∃ c : F → M, ∃ g : F → Y,
      (∀ σ, (c σ, g σ) ∈ S) ∧
      (∀ σ, IsCircumcenter (f '' (σ.val : Set Y)) (c σ)) ∧
      (∀ σ y, y ∈ σ.val → dist (f y) (c σ) < s) ∧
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
    obtain ⟨c, hc, hmem⟩ := exists_small_circumcenter hκ hK (hA σ) (hne σ)
      ((ENNReal.ofReal_le_ofReal (hdiam σ)).trans_lt hρ)
      ((mul_le_mul_of_nonneg_left (hdiam σ) (sqrt_nonneg κ)).trans hrκ)
    refine ⟨c, hc, fun x hx => mem_ball.mpr ?_⟩
    exact ((mem_closedBall.mp (hmem hx)).trans
      (mul_le_mul_of_nonneg_left (hdiam σ) (by norm_num))).trans_lt hs
  choose c hc using hcent
  choose g hg using fun σ => hS.exists_right (c σ)
  have hv (σ : Face (vietorisRipsLe Y r)) (y : Y) (hy : y ∈ σ.val) :
      dist (f y) (c σ) < s :=
    mem_ball.mp ((hc σ).2 (mem_image_of_mem f hy))
  have hnested (σ τ : Face (vietorisRipsLe Y r)) (hle : σ.val ⊆ τ.val) :
      dist (c σ) (c τ) < s :=
    mem_ball.mp (mem_ball_of_isCircumcenter hκ hK hσρ hsκ (hA σ) (hne σ)
      ((image_mono hle).trans (hc τ).2) (hc σ).1)
  refine ⟨c, g, hg, fun σ => (hc σ).1, hv, hnested, ?_, ?_⟩
  · intro σ y hy
    linarith [hv σ y hy, (abs_lt.mp (hb (hf y) (hg σ))).1]
  · intro σ τ hle
    linarith [hnested σ τ hle, (abs_lt.mp (hb (hg σ) (hg τ))).1]

end MetricReconstruction

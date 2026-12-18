module

public import TopComb.Riemannian.Jung.DeksterPos
public import MetricReconstruction.Basic

@[expose] public section

/-!
# A small-scale circumradius bound for reconstruction

A face of a small-scale Vietoris–Rips complex on a compact Riemannian manifold
lies in a ball of radius at most three quarters of its diameter. This bound
gives slack for moving a face center along a small-distortion correspondence
in the finite approximation problem of Corollary 6.8 of arXiv:1706.04876.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact Riemannian manifold with sectional curvature bounded by `κ > 0`,
a nonempty compact set with diameter below the convexity radius and
`√κ * diam A ≤ 1 / 2` has circumradius at most three quarters of its diameter. -/
theorem circumradius_le_three_quarters_diam_of_small_curvature {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) {A : Set M} (hA : IsCompact A) (hne : A.Nonempty)
    (hdiam : ENNReal.ofReal (diam A) < convexityRadius M)
    (hsmall : √κ * diam A ≤ 1 / 2) :
    circumradius A ≤ 3 / 4 * diam A := by
  have hsκ := sqrt_pos.2 hκ
  have hR := circumradius_le_diam hA.isBounded hne
  have hdiam₀ := diam_nonneg (s := A)
  let t := √κ * circumradius A
  let b := √κ * diam A
  have ht₀ : 0 ≤ t := mul_nonneg hsκ.le (circumradius_nonneg A)
  have hb₀ : 0 ≤ b := mul_nonneg hsκ.le hdiam₀
  have ht : t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hR hsκ.le).trans hsmall
  have hRπ : circumradius A ≤ π / (2 * √κ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * √κ)).mpr
    calc
      circumradius A * (2 * √κ) = 2 * t := by dsimp [t]; ring
      _ ≤ 1 := by linarith
      _ ≤ π := by linarith [Real.two_le_pi]
  have hJ := dekster_jung_pos hκ hK hA hdiam hRπ
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hb_sq : b ^ 2 = κ * diam A ^ 2 := by
    rw [show b = √κ * diam A from rfl, mul_pow, sq_sqrt hκ.le]
  have hJ' : (n + 1) * (2 * sin t ^ 2) ≤ n * b ^ 2 := by
    calc
      (n + 1) * (2 * sin t ^ 2) = 2 * (n + 1) * sin t ^ 2 := by ring
      _ ≤ n * κ * diam A ^ 2 := hJ
      _ = n * b ^ 2 := by rw [hb_sq]; ring
  have hJ'' : 2 * sin t ^ 2 ≤ b ^ 2 :=
    (mul_le_mul_iff_right₀ (by linarith : 0 < n + 1)).mp
      (hJ'.trans (mul_le_mul_of_nonneg_right (by linarith : n ≤ n + 1) (sq_nonneg b)))
  have hsin : (23 / 24) * t ≤ sin t := by
    have ht₂ : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq₀ ht₀ (by norm_num)).mpr ht
    have ht₃ := mul_le_mul_of_nonneg_right ht₂ ht₀
    nlinarith [sin_ge_sub_cube ht₀]
  have hsin_sq : ((23 / 24) * t) ^ 2 ≤ sin t ^ 2 :=
    (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ (23 / 24 : ℝ) * t).trans hsin)).mpr hsin
  have htb : t ≤ 3 / 4 * b := by
    apply (sq_le_sq₀ ht₀ (mul_nonneg (by norm_num) hb₀)).mp
    nlinarith [sq_nonneg b]
  apply (mul_le_mul_iff_right₀ hsκ).mp
  calc
    √κ * circumradius A = t := rfl
    _ ≤ 3 / 4 * b := htb
    _ = √κ * (3 / 4 * diam A) := by dsimp [b]; ring

/-- A small finite set lies in a closed ball centered at a circumcenter with radius
at most three quarters of its diameter. -/
theorem exists_small_circumcenter {κ : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    {A : Set M} (hA : A.Finite) (hne : A.Nonempty)
    (hdiam : ENNReal.ofReal (diam A) < convexityRadius M)
    (hsmall : √κ * diam A ≤ 1 / 2) :
    ∃ c, IsCircumcenter A c ∧ A ⊆ closedBall c (3 / 4 * diam A) := by
  let : Nonempty M := hne.to_type
  obtain ⟨c,hc⟩ := exists_isCircumcenter hA.isBounded
  refine ⟨c, hc, fun x hx => mem_closedBall.mpr ?_⟩
  have h := dist_le_radiusAt hA.isBounded hx c
  rw [hc] at h
  exact h.trans (circumradius_le_three_quarters_diam_of_small_curvature hκ hK
    hA.isCompact hne hdiam hsmall)

/-- A closed Rips face in an approximating space has a nearby vertex within the
original scale of every point of the face. The correspondence is allowed to be
arbitrary, and the diameter and curvature constraints are on the manifold side. -/
theorem exists_common_rips_neighbor_of_small_distortion
    {Y : Type*} [MetricSpace Y] {κ r ε : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hε : 0 < ε)
    (hρ : ENNReal.ofReal (r + ε) < convexityRadius M)
    (hrκ : √κ * (r + ε) ≤ 1 / 2) (hmargin : 7 * ε < r)
    {S : Set (M × Y)} (hS : IsCorrespondence S)
    (hdS : edistortion S < ENNReal.ofReal ε)
    {σ : Finset Y} (hσ : σ ∈ vietorisRipsLe Y r) :
    ∃ y : Y, ∀ a ∈ σ, dist a y < r := by
  classical
  have hb {x x' : M} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans_lt hdS
  choose f hf using hS.exists_left
  let A : Set M := f '' (↑σ : Set Y)
  have hA : A.Finite := σ.finite_toSet.image f
  have hne : A.Nonempty := (Finset.coe_nonempty.mpr hσ.1).image f
  have hdA : diam A ≤ r + ε := by
    apply diam_le_of_forall_dist_le (by linarith)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
    linarith [(abs_lt.mp (hb (hf a) (hf b))).2, hσ.2 a ha b hb']
  obtain ⟨c, _, hc⟩ := exists_small_circumcenter hκ hK hA hne
    ((ENNReal.ofReal_le_ofReal hdA).trans_lt hρ)
    ((mul_le_mul_of_nonneg_left hdA (sqrt_nonneg κ)).trans hrκ)
  obtain ⟨y, hy⟩ := hS.exists_right c
  refine ⟨y, fun a ha => ?_⟩
  have ha' := mem_closedBall.mp (hc (mem_image_of_mem f ha))
  linarith [(abs_lt.mp (hb (hf a) hy)).1]

end MetricReconstruction

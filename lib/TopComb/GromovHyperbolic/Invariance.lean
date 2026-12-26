module

public import TopComb.GromovHyperbolic.RealTrees
public import TopComb.QuasiIsometries.Maps
public import TopComb.QuasiIsometries.RoughGeodesics
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Hyperbolicity under scaling, perturbation and quasi-isometries

For the condition on four points `Metric.IsGromovHyperbolicWith δ X` and the class
`Metric.IsGromovHyperbolic X`.

## Main results

* `IsGromovHyperbolicWith.scaledSpace`: if `X` is `δ`-hyperbolic, then `c X` is `|c| δ`-hyperbolic.
* `isGromovHyperbolic_iff_of_correspondenceEGHDist_ne_top`: hyperbolicity is the same for spaces at
  finite Gromov–Hausdorff distance.
* `isGromovHyperbolic_iff_of_isLengthSpace`: **for length spaces hyperbolicity is invariant under
  quasi-isometries**. This is a case of `Metric.IsQuasiIsometric.isGromovHyperbolic_iff`, the
  theorem for roughly geodesic spaces.
* `AbsGraph.not_isGromovHyperbolic`, `AbsGraph.isQuasiIsometric_real`: a condition on the spaces is
  necessary. The graph of the absolute value in the Euclidean plane is bi-Lipschitz equivalent to
  the line, and is not hyperbolic.
* `isGromovHyperbolic_normedSpace_iff`: **a normed space is hyperbolic if and only if its dimension
  is at most one.**
-/

@[expose] public section

open Set Metric TauCeti Filter Topology
open TopComb.MetricConvergence TopComb.QuasiIsometries

namespace TopComb.GromovHyperbolic

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ : ℝ}

/-! ### Scaling -/

theorem gromovProduct_eq_mul_of_dist_eq {f : X → Y} {c : ℝ}
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (p x y : X) :
    gromovProduct (f p) (f x) (f y) = c * gromovProduct p x y := by
  simp only [gromovProduct_eq, hf]
  ring

/-- **Scaling**: if `X` is `δ`-hyperbolic, then `c X` is `|c| δ`-hyperbolic. -/
theorem _root_.Metric.IsGromovHyperbolicWith.scaledSpace (h : IsGromovHyperbolicWith δ X) (c : ℝ) :
    IsGromovHyperbolicWith (|c| * δ) (ScaledSpace c X) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.nonneg, fun w x y z ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (toScaled c).surjective w
  obtain ⟨x, rfl⟩ := (toScaled c).surjective x
  obtain ⟨y, rfl⟩ := (toScaled c).surjective y
  obtain ⟨z, rfl⟩ := (toScaled c).surjective z
  simp only [gromovProduct_eq_mul_of_dist_eq (dist_toScaled c)]
  rw [← mul_min_of_nonneg _ _ (abs_nonneg c), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.le_gromovProduct w x y z) (abs_nonneg c)

instance [IsGromovHyperbolic X] (c : ℝ) : IsGromovHyperbolic (ScaledSpace c X) :=
  let ⟨_, h⟩ := (isGromovHyperbolic_iff X).1 ‹_›
  (h.scaledSpace c).isGromovHyperbolic

/-- A hyperbolic space that has maps into itself which multiply all distances by arbitrarily large
numbers is `0`-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_of_dilations [IsGromovHyperbolic X]
    (h : ∀ R : ℝ, ∃ c ≥ R, ∃ f : X → X, ∀ x y, dist (f x) (f y) = c * dist x y) :
    IsGromovHyperbolicWith 0 X := by
  obtain ⟨δ, hδ⟩ := (isGromovHyperbolic_iff X).1 ‹_›
  refine ⟨le_rfl, fun w x y z ↦ ?_⟩
  rw [sub_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c, hc, f, hf⟩ := h (max 1 (δ / ε))
  have hc0 : 0 < c := one_pos.trans_le ((le_max_left _ _).trans hc)
  have h1 := hδ.le_gromovProduct (f w) (f x) (f y) (f z)
  simp only [gromovProduct_eq_mul_of_dist_eq hf] at h1
  rw [← mul_min_of_nonneg _ _ hc0.le] at h1
  have h2 : δ ≤ c * ε := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hc)
  have h3 : c * min (gromovProduct w x y) (gromovProduct w y z) ≤
      c * (gromovProduct w x z + ε) := by linarith
  exact le_of_mul_le_mul_left h3 hc0

/-! ### Perturbation -/

/-- Hyperbolicity is preserved by approximate isometries. -/
theorem _root_.Metric.IsGromovHyperbolicWith.of_isApproxIsometry (h : IsGromovHyperbolicWith δ Y)
    {ε : ℝ} (hε : 0 ≤ ε) {f : X → Y} (hf : IsApproxIsometry ε f) :
    IsGromovHyperbolicWith (δ + 2 * ε) X :=
  have h1 : IsRoughIsometricEmbedding ε f := isRoughIsometricEmbedding_iff.2
    ((isApproxIsometry_iff_isQuasiIsometry hε).1 hf).isQuasiIsometricEmbedding
  h1.isGromovHyperbolicWith h

/-- **Hyperbolicity is the same for spaces at finite Gromov–Hausdorff distance**, for arbitrary
pseudometric spaces. -/
theorem isGromovHyperbolic_iff_of_correspondenceEGHDist_ne_top
    (h : correspondenceEGHDist X Y ≠ ⊤) : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y := by
  obtain ⟨C, f, hf⟩ := exists_isQuasiIsometry_one_iff.2 h
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact ⟨fun hX ↦ (isRoughIsometricEmbedding_iff.2 hg.isQuasiIsometricEmbedding).isGromovHyperbolic,
    fun hY ↦ (isRoughIsometricEmbedding_iff.2 hf.isQuasiIsometricEmbedding).isGromovHyperbolic⟩

/-! ### Quasi-isometries of length spaces -/

/-- **For length spaces hyperbolicity is invariant under quasi-isometries.** This is Theorem 8.4.16,
with Corollary 8.4.17, of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001). The
theorem for roughly geodesic spaces is `Metric.IsQuasiIsometric.isGromovHyperbolic_iff`. -/
theorem isGromovHyperbolic_iff_of_isLengthSpace [IsLengthSpace X] [IsLengthSpace Y]
    (h : IsQuasiIsometric X Y) : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  h.isGromovHyperbolic_iff

/-- A length space with a quasi-isometric embedding into a hyperbolic length space is hyperbolic. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isLengthSpace
    [IsLengthSpace X] [IsLengthSpace Y] [IsGromovHyperbolic Y] {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) : IsGromovHyperbolic X :=
  hf.isGromovHyperbolic_of_isRoughlyGeodesic

/-! ### The graph of the absolute value -/

/-- The graph of the absolute value in the Euclidean plane, with the distance of the plane. -/
def AbsGraph : Type := {v : EuclideanSpace ℝ (Fin 2) // v 1 = |v 0|}

noncomputable instance : MetricSpace AbsGraph := inferInstanceAs (MetricSpace (Subtype _))

namespace AbsGraph

/-- The point of the graph with first coordinate `x`. -/
noncomputable def mk (x : ℝ) : AbsGraph := ⟨!₂[x, |x|], by simp⟩

theorem surjective_mk : Function.Surjective mk := fun ⟨v, hv⟩ ↦
  ⟨v 0, Subtype.ext <| by
    ext i
    fin_cases i
    · simp [mk]
    · simpa [mk] using hv.symm⟩

theorem dist_mk (x y : ℝ) : dist (mk x) (mk y) = √((x - y) ^ 2 + (|x| - |y|) ^ 2) := by
  change dist (!₂[x, |x|] : EuclideanSpace ℝ (Fin 2)) !₂[y, |y|] = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem dist_le_dist_mk (x y : ℝ) : dist x y ≤ dist (mk x) (mk y) := by
  rw [dist_mk, Real.dist_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  linarith [sq_nonneg (|x| - |y|)]

theorem dist_mk_le (x y : ℝ) : dist (mk x) (mk y) ≤ 2 * dist x y := by
  rw [dist_mk, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := sq_le_sq' (by linarith [neg_abs_le (|x| - |y|), abs_abs_sub_abs_le_abs_sub x y])
    ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x y))
  rw [mul_pow, sq_abs] at *
  linarith [sq_nonneg (x - y)]

/-- The graph of the absolute value is bi-Lipschitz equivalent to the line, and so quasi-isometric
to it. -/
theorem isQuasiIsometric_real : IsQuasiIsometric ℝ AbsGraph :=
  have h := IsQuasiIsometricEmbedding.of_le (f := mk) (a := 2) (b := 0)
    (fun x y ↦ by linarith [dist_mk_le x y])
    fun x y ↦ by linarith [dist_le_dist_mk x y, dist_nonneg (x := mk x) (y := mk y)]
  ⟨_, _, mk, h.isQuasiIsometry
    fun y ↦ let ⟨x, hx⟩ := surjective_mk y; ⟨x, by rw [hx, dist_self]⟩⟩

/-- **The graph of the absolute value is not hyperbolic.** So hyperbolicity is not invariant under
quasi-isometries, or bi-Lipschitz maps, of arbitrary metric spaces. -/
theorem not_isGromovHyperbolic : ¬ IsGromovHyperbolic AbsGraph := by
  intro _
  have h0 : IsGromovHyperbolicWith 0 AbsGraph := by
    refine isGromovHyperbolicWith_zero_of_dilations fun R ↦
      ⟨max R 1, le_max_left _ _, fun p ↦ mk (max R 1 * p.1 0), fun p q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_mk p
    obtain ⟨y, rfl⟩ := surjective_mk q
    have hc : 0 ≤ max R 1 := zero_le_one.trans (le_max_right _ _)
    change dist (mk (max R 1 * x)) (mk (max R 1 * y)) = _
    rw [dist_mk, dist_mk, abs_mul, abs_mul, abs_of_nonneg hc, ← mul_sub, ← mul_sub,
      mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have h1 := h0.dist_add_dist_le (mk (-1)) (mk 2) (mk 1) (mk (-2))
  have h10 : (3 : ℝ) < √10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have h16 : √16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [dist_mk] at h1
  norm_num at h1
  rcases h1 with h1 | h1 <;> linarith

end AbsGraph

/-! ### Normed spaces -/

/-- **A normed space is hyperbolic if and only if its dimension is at most one.** For the Euclidean
plane this is `Metric.not_isGromovHyperbolic_euclideanSpace_fin_two`. -/
theorem isGromovHyperbolic_normedSpace_iff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsGromovHyperbolic E ↔ Module.rank ℝ E ≤ 1 := by
  constructor
  · intro _
    have h0 : IsGromovHyperbolicWith 0 E := by
      refine isGromovHyperbolicWith_zero_of_dilations fun R ↦
        ⟨max R 0, le_max_left _ _, fun x ↦ max R 0 • x, fun x y ↦ ?_⟩
      rw [dist_smul₀, Real.norm_of_nonneg (le_max_right _ _)]
    by_contra! hrank
    -- The origin would separate `x` from `-x`, but its complement is connected.
    have : Nontrivial E := by
      rw [← rank_pos_iff_nontrivial (R := ℝ)]
      exact zero_lt_one.trans hrank
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine mem_of_isPreconnected h0
      (isConnected_compl_singleton_of_one_lt_rank hrank (0 : E)).isPreconnected
      (x := x) (y := -x) (p := 0) hx (neg_ne_zero.2 hx) ?_ rfl
    rw [dist_zero_right, dist_zero_left, norm_neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x,
      norm_smul, Real.norm_two]
    ring
  · intro hrank
    obtain ⟨v, hv⟩ := rank_le_one_iff.1 hrank
    -- The coordinate with respect to a unit vector is an isometry into the line.
    choose r hr using hv
    have : Isometry fun x : E ↦ r x * ‖v‖ := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_norm, dist_eq_norm]
      conv_rhs => rw [← hr x, ← hr y, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact this.isGromovHyperbolic

end TopComb.GromovHyperbolic

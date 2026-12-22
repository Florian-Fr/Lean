module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity

/-!
# Approximating real functions by functions with small covers of their zero sets

For the small frontier problem in Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, Lemma 1.3, we give the approximation step at one fixed
scale. On a compact metric space of dimension at most `n + 1`, interpolate nonzero
real heights by a partition of unity of multiplicity at most `n + 2`. Near a zero
both signs must occur, so the positive terms alone give a cover of multiplicity at
most `n + 1`.
-/

@[expose] public section

open Set Metric

namespace TopComb

variable {Z : Type*} [MetricSpace Z]

/-- The zeros of `g` admit a finite cover by ambient open sets of multiplicity at
most `n + 1`, each having all pairwise distances strictly less than `ε`. -/
def HasSmallZeroCover (g : C(Z, ℝ)) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (U : Fin k → Set Z), (∀ i, IsOpen (U i)) ∧
    (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
    (∀ x, g x = 0 → ∃ i, x ∈ U i) ∧ ∀ x, {i | x ∈ U i}.encard ≤ n + 1

/-- The interpolated value remains within the given error if each active height does. -/
private theorem dist_weighted_sum_le {k : ℕ} (ρ : PartitionOfUnity (Fin k) Z)
    (c : Fin k → ℝ) (x : Z) (a r : ℝ) (hc : ∀ i, ρ i x ≠ 0 → dist (c i) a ≤ r) :
    dist (∑ i, ρ i x * c i) a ≤ r := by
  have hsum : ∑ i, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  rw [Real.dist_eq]
  calc
    _ = |∑ i, ρ i x * (c i - a)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, |ρ i x * (c i - a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ρ i x * r := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (ρ.nonneg i x), ← Real.dist_eq]
      by_cases hi : ρ i x = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (hc i hi) (ρ.nonneg i x)
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Keep the positive terms on the open set where a negative term occurs. The
negative term accounts for a member of the original cover missing from the new one. -/
private theorem small_zero_cover_of_signed_sum {k n : ℕ} {ε : ℝ} (V : Fin k → Set Z)
    (hdiam : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y < ε)
    (hord : ∀ x, {i | x ∈ V i}.ncard ≤ n + 1 + 1)
    (w : Fin k → Z → ℝ) (hw : ∀ i, Continuous (w i))
    (hne : ∀ x, ∃ i, w i x ≠ 0) (hs : ∀ i x, w i x ≠ 0 → x ∈ V i) :
    HasSmallZeroCover
      ⟨fun x => ∑ i, w i x, continuous_finsetSum _ fun i _ => hw i⟩ n ε := by
  let U (i : Fin k) := {x | 0 < w i x} ∩ ⋃ j, {x | w j x < 0}
  have hUV (i : Fin k) : U i ⊆ V i := fun x hx => hs i x (ne_of_gt hx.1)
  refine ⟨k, U, fun i => (isOpen_lt continuous_const (hw i)).inter
    (isOpen_iUnion fun j => isOpen_lt (hw j) continuous_const),
    fun i x hx y hy => hdiam i x (hUV i hx) y (hUV i hy), ?_, ?_⟩
  · intro x hx
    change ∑ i, w i x = 0 at hx
    obtain ⟨j, hj⟩ := hne x
    have hp : ∃ i, 0 < w i x := by
      by_contra! h
      exact hj ((Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hx j (Finset.mem_univ _))
    have hm : ∃ i, w i x < 0 := by
      by_contra! h
      exact hj ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hx j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, hi, mem_iUnion.mpr hm⟩
  · intro x
    rcases ({i | x ∈ U i} : Set (Fin k)).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simp [he]
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ U i from hi).2
    change w j x < 0 at hj
    have hlt : {i | x ∈ U i} ⊂ {i | x ∈ V i} := by
      refine (ssubset_iff_of_subset (fun i hi => hUV i hi)).mpr ⟨j, hs j x hj.ne, ?_⟩
      exact fun h => hj.not_gt (show x ∈ U j from h).1
    rw [← (Set.toFinite {i | x ∈ U i}).cast_ncard_eq]
    exact_mod_cast Nat.le_of_lt_succ ((ncard_lt_ncard hlt).trans_le (hord x))


/-- **Approximation at one scale.** On a compact metric space of dimension at most
`n + 1`, every continuous real function can be uniformly approximated by one whose
zeros have a finite open cover of multiplicity at most `n + 1` at any prescribed scale. -/
theorem exists_approx_small_zero_cover [CompactSpace Z] {n : ℕ}
    (hd : HasCoveringDimLE Z (n + 1)) (f : C(Z, ℝ)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ g : C(Z, ℝ), dist g f < δ ∧ HasSmallZeroCover g n ε := by
  -- Choose a nearby nonzero height at each point and control the error on a neighbourhood.
  have hheight (z : Z) : ∃ c : ℝ, c ≠ 0 ∧ dist (f z) c < δ / 2 := by
    by_cases hz : f z = 0
    · refine ⟨δ / 2 / 2, (half_pos (half_pos hδ)).ne', ?_⟩
      rw [hz, dist_zero_left, Real.norm_of_nonneg (half_pos (half_pos hδ)).le]
      exact half_lt_self (half_pos hδ)
    exact ⟨f z, hz, by rw [dist_self]; exact half_pos hδ⟩
  choose c hc hcδ using hheight
  let W (z : Z) := ball z (ε / 2) ∩ f ⁻¹' ball (c z) (δ / 2)
  have ho (z : Z) : IsOpen (W z) := isOpen_ball.inter (isOpen_ball.preimage f.continuous)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W ho fun z _ =>
    mem_iUnion.mpr ⟨z, mem_ball_self (half_pos hε), mem_ball.mpr (hcδ z)⟩
  let p : Fin t.card → Z := fun i => t.equivFin.symm i
  have hcov : ⋃ i, W (p i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨t.equivFin ⟨z, hz⟩, by simpa only [p, Equiv.symm_apply_apply] using hx⟩
  -- Lower the multiplicity before taking the partition of unity.
  obtain ⟨V, hVo, hVW, hVc, hord⟩ := hd _ (fun i => W (p i)) (fun i => ho _) hcov
  have hdiam (i) (x) (hx : x ∈ V i) (y) (hy : y ∈ V i) : dist x y < ε := by
    refine (dist_triangle_right x y (p i)).trans_lt ?_
    exact (add_lt_add (mem_ball.mp (hVW i hx).1) (mem_ball.mp (hVW i hy).1)).trans_eq
      (add_halves ε)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo (by rw [hVc])
  have hs (i) (x) (hx : ρ i x ≠ 0) : x ∈ V i := hρ i (subset_tsupport _ hx)
  let w (i) (x) := ρ i x * c (p i)
  have hw (i) : Continuous (w i) := (ρ i).continuous.mul continuous_const
  have hne (x) : ∃ i, w i x ≠ 0 := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
    exact ⟨i, mul_ne_zero hi.ne' (hc _)⟩
  refine ⟨_, ?_, small_zero_cover_of_signed_sum V hdiam hord w hw hne
    (fun i x hx => hs i x (left_ne_zero_of_mul hx))⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hδ).le).mpr fun x => ?_)
    (half_lt_self hδ)
  refine dist_weighted_sum_le ρ (fun i => c (p i)) x (f x) _ fun i hi => ?_
  rw [dist_comm]
  exact (mem_ball.mp (hVW i (hs i x hi)).2).le

end TopComb

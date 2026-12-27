module

public import TopComb.ConvexVolume.LargePolytopes
public import PaperLib.Geometry.Convex.Zonotope
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Measure.Real

/-!
# Chapter 13: Polytopes of large volume

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.3, pp. 322–324.

A set of points of the unit sphere is the set of the vertices of its convex hull.
-/

public section

open MeasureTheory Metric Set Real TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n N k q : ℕ}

/-- **A polytope from a `1`-net** (pp. 322–323). Let `k ≥ 1`. If every point of the unit sphere of
`ℝ^k` is at distance at most `1` from the finite subset `V` of the sphere, then the convex hull of
`V` contains the ball of radius `1/2`. There is such a set with at most `4^k` points. -/
theorem page_323_net (hk : 1 ≤ k) :
    (∀ V : Set (EuclideanSpace ℝ (Fin k)), V.Finite → V ⊆ sphere 0 1 →
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1, ∃ y ∈ V, dist x y ≤ 1) →
        closedBall 0 (1 / 2) ⊆ convexHull ℝ V) ∧
    ∃ V : Set (EuclideanSpace ℝ (Fin k)), V.Finite ∧ V ⊆ sphere 0 1 ∧ V.ncard ≤ 4 ^ k ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1, ∃ y ∈ V, dist x y ≤ 1 := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · intro V hVf hV h
    have h1 := closedBall_subset_convexHull_of_dense hVf hV h
    norm_num at h1
    exact h1
  · obtain ⟨D, hD, hcov, hcard⟩ := TauCeti.exists_finset_isCover_sphere
      (E := EuclideanSpace ℝ (Fin k)) (η := 1) one_ne_zero
    refine ⟨D, D.finite_toSet, hD, ?_, fun x hx ↦ ?_⟩
    · rw [ncard_coe_finset]
      rw [finrank_euclideanSpace_fin] at hcard
      norm_num at hcard
      have h : D.card ≤ 3 ^ k := by exact_mod_cast hcard
      exact h.trans (Nat.pow_le_pow_left (by norm_num) k)
    · obtain ⟨y, hy, h⟩ := hcov hx
      have h' : edist x y ≤ (1 : NNReal) := h
      rw [edist_nndist] at h'
      exact ⟨y, hy, by exact_mod_cast h'⟩

/-- **The crosspolytope** (p. 323). For `q ≥ 1` the convex hull of the vectors `e_i` and `-e_i` of
the standard basis of `ℝ^q` contains the ball of radius `1 / √q`. -/
theorem page_323_crosspolytope (hq : 1 ≤ q) :
    closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 / √q) ⊆
      convexHull ℝ (range (fun i : Fin q ↦ EuclideanSpace.single i (1 : ℝ)) ∪
        range fun i : Fin q ↦ -EuclideanSpace.single i (1 : ℝ)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have h := closedBall_subset_convexHull_orthonormalBasis (EuclideanSpace.basisFun (Fin q) ℝ)
  rw [Fintype.card_fin] at h
  convert h using 3 <;> ext <;> simp

/-- The point of the product of `q` copies of `ℝ^k` with the component `x` in the copy `i` and the
other components `0`. -/
private noncomputable def inBlock (i : Fin q) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin q × Fin k) :=
  WithLp.toLp 2 fun p ↦ if p.1 = i then x p.2 else 0

private theorem inner_inBlock (i : Fin q) (v : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin q × Fin k)) :
    ⟪inBlock i v, x⟫ = ⟪v, WithLp.toLp 2 fun l ↦ x (i, l)⟫ := by
  simp only [PiLp.inner_apply, inBlock, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

private theorem norm_inBlock (i : Fin q) (v : EuclideanSpace ℝ (Fin k)) :
    ‖inBlock i v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_inBlock]
  simp [inBlock]

/-- **The combined construction** (pp. 323–324). Let `q, k ≥ 1`, and let `V_0` be a finite subset of
the unit sphere of `ℝ^k` whose convex hull contains the ball of radius `1/2`. In the product of `q`
copies of `ℝ^k` take a copy of `V_0` in each of the factors, with the other components `0`. This
gives `q |V_0|` points of the unit sphere, and their convex hull contains the ball of radius
`1 / (2 √q)`. For `|V_0| ≤ 4^k` these are at most `q 4^k` points in dimension `n = q k`. -/
theorem page_324_combined (hq : 1 ≤ q) (hk : 1 ≤ k) {V₀ : Set (EuclideanSpace ℝ (Fin k))}
    (hf : V₀.Finite) (hV₀ : V₀ ⊆ sphere 0 1) (h : closedBall 0 (1 / 2) ⊆ convexHull ℝ V₀)
    {V : Set (EuclideanSpace ℝ (Fin q × Fin k))}
    (hV : V = {x | ∃ i, ∃ v ∈ V₀, x = WithLp.toLp 2 fun p ↦ if p.1 = i then v p.2 else 0}) :
    V.Finite ∧ V ⊆ sphere 0 1 ∧ V.ncard = q * V₀.ncard ∧
      closedBall 0 (1 / (2 * √q)) ⊆ convexHull ℝ V := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hVU : V = ⋃ i : Fin q, inBlock i '' V₀ := by
    rw [hV]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, inBlock]
    exact exists_congr fun i ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ eq_comm
  have hfin : V.Finite := hVU ▸ finite_iUnion fun i ↦ hf.image _
  refine ⟨hfin, ?_, ?_, ?_⟩
  · rw [hVU]
    refine iUnion_subset fun i ↦ image_subset_iff.2 fun v hv ↦ ?_
    rw [mem_preimage, mem_sphere_zero_iff_norm, norm_inBlock]
    exact mem_sphere_zero_iff_norm.1 (hV₀ hv)
  · have h1 : V = (fun p : Fin q × EuclideanSpace ℝ (Fin k) ↦ inBlock p.1 p.2) ''
        (univ ×ˢ V₀) := by
      rw [hVU]
      ext x
      simp
    rw [h1, InjOn.ncard_image, ncard_prod, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    rintro ⟨i, v⟩ hv ⟨j, w⟩ hw hvw
    have hv1 : ⟪inBlock i v, inBlock i v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_inBlock,
        mem_sphere_zero_iff_norm.1 (hV₀ (mem_prod.1 hv).2), one_pow]
    have hij : i = j := by
      by_contra hne
      have h2 : ⟪inBlock i v, inBlock i v⟫ = 0 := by
        nth_rewrite 2 [show inBlock i v = inBlock j w from hvw]
        rw [inner_inBlock]
        simp [inBlock, hne, PiLp.inner_apply]
      linarith
    subst hij
    refine Prod.ext rfl ?_
    ext l
    have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin q × Fin k) ↦ x (i, l)) hvw
    simpa [inBlock] using h3
  · have h1 := closedBall_subset_convexHull_iUnion (E := EuclideanSpace ℝ (Fin q × Fin k))
      (V := fun i : Fin q ↦ inBlock i '' V₀)
      (p := fun i x ↦ ‖(WithLp.toLp 2 fun l ↦ x (i, l) : EuclideanSpace ℝ (Fin k))‖)
      (fun i ↦ hf.image _) (fun _ _ ↦ norm_nonneg _) (r := 1 / 2) (fun x ↦ ?_) (by norm_num)
      fun i x _ ↦ ?_
    · rw [← hVU, div_div, Fintype.card_fin] at h1
      exact h1
    · simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      exact le_rfl
    · obtain ⟨v, hv, h2⟩ := (closedBall_subset_convexHull_iff hf (by norm_num)).1 h
        (WithLp.toLp 2 fun l ↦ x (i, l))
      exact ⟨_, mem_image_of_mem _ hv, by rwa [inner_inBlock]⟩

/-- A set of points of the unit sphere is the set of the vertices of its convex hull. -/
private theorem extremePoints_convexHull_sphere {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : V ⊆ sphere 0 1) : (convexHull ℝ V).extremePoints ℝ = V := by
  refine extremePoints_convexHull_subset.antisymm fun v hv ↦ ?_
  exact inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_min (hV.trans sphere_subset_closedBall) (convex_closedBall 0 1))
    ⟨subset_convexHull ℝ V hv, StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ (hV hv)⟩

/-- **Polytopes of large volume** (Section 13.3, pp. 322–324). For `n ≥ 2` and `2 n ≤ N ≤ 4^n` there
is a polytope `P` with `N` vertices, contained in the unit ball of `ℝ^n`, that contains the ball of
radius `c √(ln(N/n) / n)`, where `c = 1/5`. -/
theorem section_13_3 (hn : 2 ≤ n) (hN : 2 * n ≤ N) (hN' : N ≤ 4 ^ n) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), Convex.IsPolytope P ∧ (P.extremePoints ℝ).ncard = N ∧
      closedBall 0 (√(log (N / n) / n) / 5) ⊆ P ∧ P ⊆ closedBall 0 1 := by
  obtain ⟨V, hV, hcard, h⟩ := exists_finset_closedBall_subset_convexHull
    (E := EuclideanSpace ℝ (Fin n)) (by simpa) (by simpa) (by simpa)
  refine ⟨convexHull ℝ V, ⟨V, rfl⟩, ?_, by simpa using h,
    convexHull_min (hV.trans sphere_subset_closedBall) (convex_closedBall 0 1)⟩
  rw [extremePoints_convexHull_sphere hV, ncard_coe_finset, hcard]

/-- **The bound of Theorem 13.2.1 is tight** (pp. 322–323). For `n ≥ 2` and `2 n ≤ N ≤ 4^n` there is
a polytope `P` with `N` vertices, contained in the unit ball `B` of `ℝ^n`, with
`vol(P) / vol(B) ≥ (c ln(N/n + 1) / n)^(n/2)`, where `c = 1/50`. -/
theorem section_13_3_tight (hn : 2 ≤ n) (hN : 2 * n ≤ N) (hN' : N ≤ 4 ^ n) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), Convex.IsPolytope P ∧ (P.extremePoints ℝ).ncard = N ∧
      P ⊆ closedBall 0 1 ∧ (log (N / n + 1) / (50 * n)) ^ ((n : ℝ) / 2) ≤
        volume.real P / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨V, hV, hcard, h⟩ := exists_finset_rpow_log_div_le_volume_convexHull
    (E := EuclideanSpace ℝ (Fin n)) (by simpa) (by simpa) (by simpa)
  refine ⟨convexHull ℝ V, ⟨V, rfl⟩, ?_,
    convexHull_min (hV.trans sphere_subset_closedBall) (convex_closedBall 0 1), ?_⟩
  · rw [extremePoints_convexHull_sphere hV, ncard_coe_finset, hcard]
  · rw [finrank_euclideanSpace_fin] at h
    have h0 : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
    rwa [le_div_iff₀ h0]

end LecturesOnDiscreteGeometry

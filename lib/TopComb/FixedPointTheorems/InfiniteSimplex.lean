module

public import TopComb.Dimension.SpernerInvariance
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The fixed point property of the infinite-dimensional simplex

D. Rizzolo and F. E. Su, *A fixed point theorem for the infinite-dimensional simplex*, J. Math.
Anal. Appl. 332 (2007), 1063–1070, arXiv:math/0610707. The infinite-dimensional simplex is the
closure of the convex hull of the standard basis vectors in the product space `ℝ^ℕ`
(`TopComb.infiniteSimplex`).

* `TopComb.mem_infiniteSimplex_iff`: it is the set of all `x` with `xᵢ ≥ 0` and `∑ xᵢ ≤ 1`.
* `TopComb.convex_infiniteSimplex`, `TopComb.isCompact_infiniteSimplex`.
* `TopComb.exists_fixedPoint_infiniteSimplex`: every continuous map from the infinite-dimensional
  simplex to itself has a fixed point.

The proof uses Brouwer's fixed point theorem for finite-dimensional simplices, in the form that
`TopComb.SpernerInvariance.exists_fixedPoint_simplex` derives from Sperner's lemma. As in the
article, the first `N` coordinates of the map `f` and one further coordinate give a map of a face of
dimension `N` to itself. Its fixed point gives a point `y` with `f(y)ᵢ = yᵢ` for `i < N`. The sets
of these points are compact and decreasing in `N`, so they have a common point.
-/

@[expose] public section

noncomputable section

open Finset Set Filter Topology

namespace TopComb

/-- **The infinite-dimensional simplex**: the closure of the convex hull of the standard basis
vectors in `ℝ^ℕ` with the product topology (arXiv:math/0610707, Section 2). -/
def infiniteSimplex : Set (ℕ → ℝ) :=
  closure (convexHull ℝ (range fun i : ℕ => (Pi.single i 1 : ℕ → ℝ)))

theorem convex_infiniteSimplex : Convex ℝ infiniteSimplex := (convex_convexHull ℝ _).closure

theorem isClosed_infiniteSimplex : IsClosed infiniteSimplex := isClosed_closure

/-- The vector with the first `n` coordinates of `x` and the coordinate `1 - ∑ xᵢ` at the place `n`,
where the sum is over `i < n`. -/
def closeUp (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if i < n then x i else if i = n then 1 - ∑ j ∈ range n, x j else 0

/-- If `x` has nonnegative coordinates and `∑ xᵢ ≤ 1` for the sum over `i < n`, then `closeUp n x`
is a convex combination of the first `n + 1` standard basis vectors. -/
theorem closeUp_mem_convexHull {x : ℕ → ℝ} (n : ℕ) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∑ j ∈ range n, x j ≤ 1) :
    closeUp n x ∈ convexHull ℝ (Set.range fun i : ℕ => (Pi.single i 1 : ℕ → ℝ)) := by
  have h : closeUp n x = ∑ i ∈ range (n + 1), closeUp n x i • (Pi.single i 1 : ℕ → ℝ) := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · unfold closeUp
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ =>
    subset_convexHull ℝ _ (mem_range_self i)
  · unfold closeUp
    split_ifs
    · exact h0 i
    · linarith
    · exact le_rfl
  · have h2 : ∑ i ∈ range n, closeUp n x i = ∑ i ∈ range n, x i :=
      sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)
    rw [sum_range_succ, h2]
    simp [closeUp]

/-- The infinite-dimensional simplex in terms of partial sums. -/
theorem mem_infiniteSimplex_iff_forall {x : ℕ → ℝ} :
    x ∈ infiniteSimplex ↔ (∀ i, 0 ≤ x i) ∧ ∀ n, ∑ i ∈ range n, x i ≤ 1 := by
  constructor
  · have hclosed : IsClosed {x : ℕ → ℝ | (∀ i, 0 ≤ x i) ∧ ∀ n, ∑ i ∈ range n, x i ≤ 1} := by
      rw [ofPred_and, ofPred_forall, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_iInter fun n => isClosed_le
          (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hconv : Convex ℝ {x : ℕ → ℝ | (∀ i, 0 ≤ x i) ∧ ∀ n, ∑ i ∈ range n, x i ≤ 1} := by
      rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
      refine ⟨fun i => ?_, fun n => ?_⟩
      · exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        nlinarith [hx1 n, hy1 n]
    refine fun h => closure_minimal (convexHull_min ?_ hconv) hclosed h
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i => ?_, fun n => ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp only [Pi.single_apply, Finset.sum_ite_eq']
      split_ifs <;> norm_num
  · rintro ⟨h0, h1⟩
    refine mem_closure_of_tendsto (f := fun n => closeUp n x) (b := atTop)
      (tendsto_pi_nhds.2 fun i => ?_) (Eventually.of_forall fun n =>
        closeUp_mem_convexHull n h0 (h1 n))
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n hn => ?_)
    exact (ite_eq_left hn).symm

/-- **The coordinates of the infinite-dimensional simplex** (arXiv:math/0610707, Section 2): a point
`x` of `ℝ^ℕ` lies in the closure of the convex hull of the standard basis vectors if and only if
`xᵢ ≥ 0` for all `i` and `∑ xᵢ ≤ 1`. -/
theorem mem_infiniteSimplex_iff {x : ℕ → ℝ} :
    x ∈ infiniteSimplex ↔ (∀ i, 0 ≤ x i) ∧ Summable x ∧ ∑' i, x i ≤ 1 := by
  rw [mem_infiniteSimplex_iff_forall]
  refine and_congr_right fun h0 => ⟨fun h1 => ?_, fun h n => ?_⟩
  · have hs := summable_of_sum_range_le h0 h1
    exact ⟨hs, hs.tsum_le_of_sum_range_le h1⟩
  · exact (h.1.sum_le_tsum _ fun i _ => h0 i).trans h.2

theorem zero_mem_infiniteSimplex : (0 : ℕ → ℝ) ∈ infiniteSimplex :=
  mem_infiniteSimplex_iff_forall.2 ⟨fun _ => le_rfl, fun n => by simp⟩

theorem isCompact_infiniteSimplex : IsCompact infiniteSimplex := by
  refine (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_infiniteSimplex fun x hx i _ => ?_
  obtain ⟨h0, h1⟩ := mem_infiniteSimplex_iff_forall.1 hx
  exact ⟨h0 i, (single_le_sum (fun j _ => h0 j) (self_mem_range_succ i)).trans (h1 (i + 1))⟩

/-- A continuous map of the infinite-dimensional simplex to itself has a point whose first `N`
coordinates it does not change. This is Brouwer's theorem for a simplex of dimension `N`. -/
theorem exists_forall_lt_apply_eq {f : (ℕ → ℝ) → ℕ → ℝ} (hf : ContinuousOn f infiniteSimplex)
    (hmaps : MapsTo f infiniteSimplex infiniteSimplex) (N : ℕ) :
    ∃ y ∈ infiniteSimplex, ∀ i < N, f y i = y i := by
  -- the point of the infinite simplex with the first `N` coordinates of `t`
  let e (t : Fin (N + 1) → ℝ) : ℕ → ℝ := fun i => if h : i < N then t ⟨i, by omega⟩ else 0
  have he : Continuous e := by
    refine continuous_pi fun i => ?_
    by_cases h : i < N
    · simp only [e, dite_eq_left h]
      exact continuous_apply _
    · simp only [e, dite_eq_right h]
      exact continuous_const
  have hsum (t : Fin (N + 1) → ℝ) : ∑ i ∈ range N, e t i = ∑ i : Fin N, t i.castSucc := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun i _ => dite_eq_left i.2
  have hemem {t : Fin (N + 1) → ℝ} (ht : t ∈ simplex (Fin (N + 1))) : e t ∈ infiniteSimplex := by
    have h0 (i : ℕ) : 0 ≤ e t i := by
      simp only [e]
      split_ifs
      · exact ht.1 _
      · exact le_rfl
    refine mem_infiniteSimplex_iff_forall.2 ⟨h0, fun n => ?_⟩
    have h1 : ∑ i ∈ range n, e t i ≤ ∑ i ∈ range N, e t i := by
      rw [← sum_filter_add_sum_filter_not (range n) (· < N),
        sum_eq_zero (s := (range n).filter (¬ · < N)) fun i hi =>
          dite_eq_right (Finset.mem_filter.1 hi).2, add_zero]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun i _ _ => h0 i
    have h2 := ht.2
    rw [Fin.sum_univ_castSucc] at h2
    linarith [ht.1 (Fin.last N), hsum t]
  let g (t : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
    Fin.snoc (α := fun _ => ℝ) (fun i : Fin N => f (e t) i) (1 - ∑ i ∈ range N, f (e t) i)
  have hfe : ContinuousOn (fun t => f (e t)) (simplex (Fin (N + 1))) :=
    hf.comp he.continuousOn fun t ht => hemem ht
  have hcoord (i : ℕ) : ContinuousOn (fun t => f (e t) i) (simplex (Fin (N + 1))) :=
    (continuous_apply i).comp_continuousOn hfe
  obtain ⟨t, ht, hgt⟩ := SpernerInvariance.exists_fixedPoint_simplex (f := g)
    (continuousOn_pi.2 fun i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [g, Fin.snoc_last]
        exact continuousOn_const.sub (continuousOn_finsetSum _ fun i _ => hcoord i)
      | cast i =>
        simp only [g, Fin.snoc_castSucc]
        exact hcoord i)
    (fun t ht => by
      obtain ⟨h0, h1⟩ := mem_infiniteSimplex_iff_forall.1 (hmaps (hemem ht))
      refine ⟨fun i => ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa [g] using h1 N
        | cast i => simpa [g] using h0 i
      · rw [Fin.sum_univ_castSucc]
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
        rw [Finset.sum_range]
        ring)
  refine ⟨e t, hemem ht, fun i hi => ?_⟩
  have h := congrFun hgt (Fin.castSucc ⟨i, hi⟩)
  simp only [g, Fin.snoc_castSucc] at h
  rw [h]
  have h2 : e t i = t ⟨i, by omega⟩ := dite_eq_left hi
  exact h2.symm

/-- The fixed point theorem for the infinite-dimensional simplex, for maps that are defined on
`ℝ^ℕ`. -/
theorem exists_mem_infiniteSimplex_eq {f : (ℕ → ℝ) → ℕ → ℝ} (hf : ContinuousOn f infiniteSimplex)
    (hmaps : MapsTo f infiniteSimplex infiniteSimplex) : ∃ x ∈ infiniteSimplex, f x = x := by
  let C (N : ℕ) : Set (ℕ → ℝ) := infiniteSimplex ∩ (fun x => f x - x) ⁻¹' {z | ∀ i < N, z i = 0}
  have hC (N : ℕ) : IsClosed (C N) := by
    refine (hf.sub continuousOn_id).preimage_isClosed_of_isClosed isClosed_infiniteSimplex ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun N x hx => ⟨hx.1, fun i hi => hx.2 i (by omega)⟩)
    (fun N => by
      obtain ⟨y, hy, h⟩ := exists_forall_lt_apply_eq hf hmaps N
      exact ⟨y, hy, fun i hi => sub_eq_zero.2 (h i hi)⟩)
    (isCompact_infiniteSimplex.of_isClosed_subset (hC 0) inter_subset_left) hC
  rw [mem_iInter] at hx
  exact ⟨x, (hx 0).1, funext fun i => sub_eq_zero.1 ((hx (i + 1)).2 i i.lt_succ_self)⟩

/-- **The fixed point theorem for the infinite-dimensional simplex** (Theorem 1 of D. Rizzolo and
F. E. Su, arXiv:math/0610707): every continuous map from the closure of the convex hull of the
standard basis vectors in `ℝ^ℕ` to itself has a fixed point. -/
theorem exists_fixedPoint_infiniteSimplex {f : infiniteSimplex → infiniteSimplex}
    (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let g (x : ℕ → ℝ) : ℕ → ℝ := if hx : x ∈ infiniteSimplex then f ⟨x, hx⟩ else 0
  have hg (x : infiniteSimplex) : g x = f x := dite_eq_left x.2
  obtain ⟨x, hx, h⟩ := exists_mem_infiniteSimplex_eq (f := g)
    (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hf).congr fun x => (hg x).symm))
    (fun x hx => by rw [hg ⟨x, hx⟩]; exact (f _).2)
  exact ⟨⟨x, hx⟩, Subtype.ext ((hg ⟨x, hx⟩).symm.trans h)⟩

end TopComb

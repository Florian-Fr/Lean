module

public import SplittingLoops.Geometry
public import TopComb.Necklace.Alternating

/-!
# Parallelograms and rectangles on simple loops

Corollary 2.3 and Theorems 2.4 and 2.6 of arXiv:1806.02484. Continuous auxiliary functions give
distinct inscribed quadrilaterals; ramp functions place their vertices in any open parameter
interval. The module also contains the prescribed-vertex result from Section 2.
-/

@[expose] public section

noncomputable section
open Set TopComb.Necklace TopComb.Loops

namespace SplittingLoops

/--
The splitting statement for an even number `m` of functions before Corollary 2.3 of
arXiv:1806.02484, in interval form: `m` cuts `t 0 ≤ ⋯ ≤ t (m − 1)` such that the alternating
classes of the `m + 1` intervals have equal increments. For even `m` the first and the last
interval lie in the same class, so on the circle obtained by gluing the endpoints the classes
alternate along the `m` arcs. Indices start at `0`, so the paper's odd-numbered cuts are the
even-numbered ones here.
-/
theorem alternating_splitting_of_even (m : ℕ) (hm : Even m) (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ t : Fin m → ℝ, Monotone t ∧ (∀ i, t i ∈ Icc 0 1) ∧
      ∀ k, 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Even (i : ℕ)), f k (t i) + f k 1 =
        2 * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (i : ℕ)), f k (t i) + f k 0 := by
  classical
  obtain ⟨s, hs, heq⟩ := exists_alternating_increment_partition m f hf
  refine ⟨fun i ↦ s i.succ.castSucc, fun i j hij ↦ hs.1 (by simpa using hij),
    fun i ↦ hs.mem_Icc _, fun k ↦ ?_⟩
  have h := heq k
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at h
  simp only [Fin.succ_last, Fin.val_last, hm.neg_one_pow, one_mul, Fin.castSucc_zero,
    Fin.val_zero, pow_zero, Fin.val_castSucc, Fin.val_succ, pow_succ, Fin.succ_castSucc,
    hs.2.1, hs.2.2] at h
  have hsplit (F : Fin m → ℝ) : ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * F i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Even (i : ℕ)), F i -
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (i : ℕ)), F i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ Even (i : ℕ))]
    simp only [Nat.not_even_iff_odd]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2.neg_one_pow, one_mul])
    · exact Finset.sum_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2.neg_one_pow, neg_one_mul])
  have hF := hsplit (fun i ↦ f k (s i.succ.castSucc))
  have hcomb : ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * f k (s i.succ.castSucc) -
      ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (-1) * f k (s i.succ.castSucc) =
      2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * f k (s i.succ.castSucc) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  linarith

/--
Corollary 2.3 of arXiv:1806.02484: four simultaneous alternating evaluations.
-/
theorem corollary_2_3 (f : Fin 4 → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ t : Fin 4 → ℝ, Monotone t ∧ (∀ i, t i ∈ Icc 0 1) ∧
      ∀ k, 2 * f k (t 0) + 2 * f k (t 2) + f k 1 =
        2 * f k (t 1) + 2 * f k (t 3) + f k 0 := by
  obtain ⟨s, hs, heq⟩ := exists_alternating_increment_partition 4 f hf
  let t : Fin 4 → ℝ := fun i ↦ s i.castSucc.succ
  have hzero : s 0 = 0 := hs.2.1
  have hlast : s 5 = 1 := hs.2.2
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j hij
    exact hs.1 (by simpa using hij)
  · intro i
    constructor
    · rw [← hzero]
      exact hs.1 (Fin.zero_le _)
    · rw [← hlast]
      exact hs.1 (Fin.le_last _)
  · intro k
    have h := heq k
    norm_num [Fin.sum_univ_succ] at h
    rw [hzero, hlast] at h
    dsimp [t]
    linarith

/--
The auxiliary-function form of Theorem 2.4 of arXiv:1806.02484. The balance of a continuous
function with distinct endpoint values gives an inscribed parallelogram with distinct vertices.
-/
theorem exists_inscribed_parallelogram_of_auxiliary
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : IsSimpleLoop γ)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (hend : g 1 - g 0 ≠ 0) :
    ∃ t : Fin 4 → ℝ, Inscribes γ IsParallelogram t ∧
      g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2 := by
  let f : Fin 4 → ℝ → ℝ := ![fun x ↦ γ x 0, fun x ↦ γ x 1, fun x ↦ γ x 2, g]
  have hf : ∀ k, ContinuousOn (f k) (Icc 0 1) := by
    intro k
    fin_cases k
    · exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn hγ.continuousOn
    · exact (PiLp.continuous_apply 2 _ 1).comp_continuousOn hγ.continuousOn
    · exact (PiLp.continuous_apply 2 _ 2).comp_continuousOn hγ.continuousOn
    · exact hg
  obtain ⟨t, hm, ht, heq⟩ := corollary_2_3 f hf
  have hcoord (i : Fin 3) :
      2 * γ (t 0) i + 2 * γ (t 2) i + γ 1 i =
        2 * γ (t 1) i + 2 * γ (t 3) i + γ 0 i := by
    have h := heq i.castSucc
    fin_cases i <;> simpa [f] using h
  have hpar : γ (t 0) + γ (t 2) = γ (t 1) + γ (t 3) := by
    ext i
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) hγ.closed
    change γ (t 0) i + γ (t 2) i = γ (t 1) i + γ (t 3) i
    linarith [hcoord i]
  have hb : g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2 := by
    have h := heq 3
    change 2 * g (t 0) + 2 * g (t 2) + g 1 = 2 * g (t 1) + 2 * g (t 3) + g 0 at h
    linarith
  exact ⟨t, inscribes_parallelogram_of_balanced hγ hm ht hpar g hend hb, hb⟩

/--
The auxiliary-function construction for Theorems 2.6 and 3.2 of arXiv:1806.02484. A ramp gives
density; cumulative arc length gives equality of opposite arc-length sums.
-/
theorem exists_inscribed_rectangle_of_auxiliary
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : IsSimpleLoop γ)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (hend : g 1 - g 0 ≠ 0) :
    ∃ t : Fin 4 → ℝ, Inscribes γ IsRectangle t ∧
      g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2 := by
  let f : Fin 4 → ℝ → ℝ := ![fun x ↦ γ x 0, fun x ↦ γ x 1, fun x ↦ ‖γ x‖ ^ 2, g]
  have hf : ∀ k, ContinuousOn (f k) (Icc 0 1) := by
    intro k
    fin_cases k
    · exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn hγ.continuousOn
    · exact (PiLp.continuous_apply 2 _ 1).comp_continuousOn hγ.continuousOn
    · exact hγ.continuousOn.norm.pow 2
    · exact hg
  obtain ⟨t, hm, ht, heq⟩ := corollary_2_3 f hf
  have hcoord (i : Fin 2) :
      2 * γ (t 0) i + 2 * γ (t 2) i + γ 1 i =
        2 * γ (t 1) i + 2 * γ (t 3) i + γ 0 i := by
    have h := heq i.castSucc.castSucc
    fin_cases i <;> simpa [f] using h
  have hpar : γ (t 0) + γ (t 2) = γ (t 1) + γ (t 3) := by
    ext i
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hγ.closed
    change γ (t 0) i + γ (t 2) i = γ (t 1) i + γ (t 3) i
    linarith [hcoord i]
  have hsq : ‖γ (t 0)‖ ^ 2 + ‖γ (t 2)‖ ^ 2 = ‖γ (t 1)‖ ^ 2 + ‖γ (t 3)‖ ^ 2 := by
    have h := heq 2
    change 2 * ‖γ (t 0)‖ ^ 2 + 2 * ‖γ (t 2)‖ ^ 2 + ‖γ 1‖ ^ 2 =
      2 * ‖γ (t 1)‖ ^ 2 + 2 * ‖γ (t 3)‖ ^ 2 + ‖γ 0‖ ^ 2 at h
    rw [hγ.closed] at h
    linarith
  have hb : g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2 := by
    have h := heq 3
    change 2 * g (t 0) + 2 * g (t 2) + g 1 = 2 * g (t 1) + 2 * g (t 3) + g 0 at h
    linarith
  exact ⟨t, inscribes_rectangle_of_balanced hγ hm ht hpar hsq g hend hb, hb⟩

/--
The open-interval form of Theorem 2.4 of arXiv:1806.02484: an inscribed parallelogram has a
vertex in any specified open parameter interval.
-/
theorem theorem_2_4_mem_Ioo (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : IsSimpleLoop γ)
    {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t, Inscribes γ IsParallelogram t ∧ ∃ i, t i ∈ Ioo x y := by
  have h0 := ramp_zero hx hxy
  have h1 := ramp_one hxy hy
  obtain ⟨t, ht, hb⟩ := exists_inscribed_parallelogram_of_auxiliary γ hγ (ramp x y)
    (continuous_ramp x y).continuousOn (by rw [h0, h1]; norm_num)
  refine ⟨t, ht, exists_mem_Ioo_of_ramp_balance hxy t ?_⟩
  simpa only [h0, h1, sub_zero] using hb

/--
Theorem 2.4 of arXiv:1806.02484: the vertices of inscribed parallelograms are dense along the
loop.
-/
theorem theorem_2_4 (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : IsSimpleLoop γ) :
    γ '' Icc 0 1 ⊆ closure {p | ∃ t, Inscribes γ IsParallelogram t ∧ ∃ i, γ (t i) = p} := by
  apply image_subset_closure_of_intervals hγ.continuousOn
  intro x y hx hxy hy
  obtain ⟨t, ht, i, hi⟩ := theorem_2_4_mem_Ioo γ hγ hx hxy hy
  exact ⟨t i, hi, t, ht, i, rfl⟩

/--
The open-interval form of Theorem 2.6 of arXiv:1806.02484: an inscribed rectangle has a vertex
in any specified open parameter interval.
-/
theorem theorem_2_6_mem_Ioo (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : IsSimpleLoop γ)
    {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t, Inscribes γ IsRectangle t ∧ ∃ i, t i ∈ Ioo x y := by
  have h0 := ramp_zero hx hxy
  have h1 := ramp_one hxy hy
  obtain ⟨t, ht, hb⟩ := exists_inscribed_rectangle_of_auxiliary γ hγ (ramp x y)
    (continuous_ramp x y).continuousOn (by rw [h0, h1]; norm_num)
  refine ⟨t, ht, exists_mem_Ioo_of_ramp_balance hxy t ?_⟩
  simpa only [h0, h1, sub_zero] using hb

/--
Theorem 2.6 of arXiv:1806.02484: the vertices of inscribed rectangles are dense along the loop.
-/
theorem theorem_2_6 (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : IsSimpleLoop γ) :
    γ '' Icc 0 1 ⊆ closure {p | ∃ t, Inscribes γ IsRectangle t ∧ ∃ i, γ (t i) = p} := by
  apply image_subset_closure_of_intervals hγ.continuousOn
  intro x y hx hxy hy
  obtain ⟨t, ht, i, hi⟩ := theorem_2_6_mem_Ioo γ hγ hx hxy hy
  exact ⟨t i, hi, t, ht, i, rfl⟩

/--
The prescribed-vertex result of Section 2 of arXiv:1806.02484 for a continuous simple planar
loop, with the initial point as a vertex.
-/
theorem parallelogram_prescribed_vertex (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : IsSimpleLoop γ) :
    ∃ t, Inscribes γ IsParallelogram t ∧ t 0 = 0 := by
  let f : Fin 3 → ℝ → ℝ := ![fun x ↦ γ x 0, fun x ↦ γ x 1, id]
  have hf : ∀ k, ContinuousOn (f k) (Icc 0 1) := by
    intro k
    fin_cases k
    · exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn hγ.continuousOn
    · exact (PiLp.continuous_apply 2 _ 1).comp_continuousOn hγ.continuousOn
    · exact continuousOn_id
  obtain ⟨s, hs, heq⟩ := exists_alternating_increment_partition 3 f hf
  let t : Fin 4 → ℝ := fun i ↦ s i.castSucc
  have hzero : s 0 = 0 := hs.2.1
  have hlast : s 4 = 1 := hs.2.2
  have hm : Monotone t := fun _ _ hij ↦ hs.1 (by simpa using hij)
  have ht : ∀ i, t i ∈ Icc 0 1 := by
    intro i
    constructor
    · rw [← hzero]
      exact hs.1 (Fin.zero_le _)
    · rw [← hlast]
      exact hs.1 (Fin.le_last _)
  have hcoord (i : Fin 2) :
      2 * γ (t 1) i - 2 * γ (t 2) i + 2 * γ (t 3) i - γ 0 i - γ 1 i = 0 := by
    have h := heq i.castSucc
    norm_num [Fin.sum_univ_succ] at h
    rw [hzero, hlast] at h
    fin_cases i <;> simp [f] at h ⊢ <;> dsimp [t] <;> linarith
  have hpar : γ (t 0) + γ (t 2) = γ (t 1) + γ (t 3) := by
    ext i
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hγ.closed
    change γ (s 0) i + γ (t 2) i = γ (t 1) i + γ (t 3) i
    rw [hzero]
    linarith [hcoord i]
  have hb : (t 1) + (t 3) - (t 0) - (t 2) = (1 - 0 : ℝ) / 2 := by
    have h := heq 2
    norm_num [Fin.sum_univ_succ, f] at h
    rw [hzero, hlast] at h
    dsimp [t]
    rw [hzero]
    linarith
  exact ⟨t, inscribes_parallelogram_of_balanced hγ hm ht hpar id (by norm_num) hb, hzero⟩

end SplittingLoops

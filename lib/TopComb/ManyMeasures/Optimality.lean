module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TopComb.ManyMeasures.ConvexPartition

/-!
# Measures that no convex partition cuts into parts meeting many of them

For `d ≥ 1`, `c ≥ d` and `m = n (c - d) + d - 1` there are `m` finite absolutely continuous
measures on `ℝ^d` such that every convex partition into `n` parts that equiparts the first `d - 1`
measures has a part with positive measure for at most `c - 1` of the measures. So the number
`n (c - d) + d` of measures is optimal for partitions with `d - 1` equiparted measures and `c`
measures in every part. This is Theorem 1.8 of P. V. M. Blagojević, N. Palić, P. Soberón,
G. M. Ziegler, *Cutting a part from many measures*, arXiv:1710.05118.

The measures are explicit: `skewBallMeasure d m j` is the Lebesgue measure restricted to a small
ball about the point `skewPoint d j`. The first `d - 1` points are the unit vectors
`e_0, …, e_{d-2}`, and the other points are the multiples `0, 1, 2, …` of the last unit vector
`e_{d-1}`.

* `sum_card_skewBallMeasure_pos_le`: if `C_1, …, C_n` are convex sets with pairwise disjoint
  interiors, and the first `d - 1` of `m ≥ d` measures are positive on each of them, then the
  numbers of measures that are positive on `C_i` have sum at most `n d + (m - d)`.
* `exists_card_skewBallMeasure_pos_lt`: consequently, for `m ≤ n (c - d) + d - 1` one of the sets
  has positive measure for fewer than `c` measures. The sets need not be closed and need not
  cover `ℝ^d`.
* `exists_measures_forall_isConvexPartition_card_pos_le`: the theorem for convex partitions.

## Proof

Let `f = u` be a hyperplane that separates the interiors of two of the sets. As both sets meet the
balls about `e_0, …, e_{d-2}`, the affine function `f - u` is almost zero at these points. Suppose
that both sets meet the ball about the point `b e_{d-1}` and that each of them also meets a ball
about a point `a e_{d-1}` with a smaller `a`. Then `f - u` is almost constant on the line through
`e_{d-1}`, and almost zero there. So all coefficients of `f` are small compared with their sum, a
contradiction. Hence the sets `R_i` of points on the line that belong to `C_i` and are not the
first point with this property are pairwise disjoint, and they do not contain the first point of
the line. This gives the bound for the sum.
-/

@[expose] public section

open MeasureTheory Set Finset Metric

namespace TopComb.ManyMeasures

/-- The unit vector `e_j` of `ℝ^d` for `j < d - 1`, and the multiple `(j - (d - 1)) e_{d-1}` of the
last unit vector for `j ≥ d - 1`. -/
noncomputable def skewPoint (d j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if j < d - 1 then (if i.val = j then 1 else 0)
    else if i.val = d - 1 then ((j - (d - 1) : ℕ) : ℝ) else 0

/-- The radius `1 / (d (2 m + 2))` of the balls that carry the measures `skewBallMeasure d m j`. -/
noncomputable def skewRadius (d m : ℕ) : ℝ := 1 / (d * (2 * m + 2))

/-- The Lebesgue measure restricted to the ball of radius `skewRadius d m` about
`skewPoint d j`. -/
noncomputable def skewBallMeasure (d m j : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (ball (skewPoint d j) (skewRadius d m))

variable {d m j : ℕ}

theorem skewRadius_pos (hd : 1 ≤ d) (m : ℕ) : 0 < skewRadius d m := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold skewRadius
  positivity

instance : IsFiniteMeasure (skewBallMeasure d m j) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem skewBallMeasure_absolutelyContinuous : skewBallMeasure d m j ≪ volume :=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self

theorem skewBallMeasure_univ_pos (hd : 1 ≤ d) : 0 < skewBallMeasure d m j univ := by
  rw [skewBallMeasure, Measure.restrict_apply_univ]
  exact measure_ball_pos _ _ (skewRadius_pos hd m)

/-- A convex set with positive measure has an interior point in the ball of the measure. -/
private theorem exists_mem_interior_dist_lt {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (h : 0 < skewBallMeasure d m j C) :
    ∃ x ∈ interior C, dist x (skewPoint d j) < skewRadius d m := by
  have h1 : skewBallMeasure d m j (interior C) = skewBallMeasure d m j C :=
    measure_congr (interior_ae_eq_of_null_frontier
      (skewBallMeasure_absolutelyContinuous (hC.addHaar_frontier volume)))
  rw [← h1, skewBallMeasure, Measure.restrict_apply isOpen_interior.measurableSet] at h
  obtain ⟨x, hx, hx'⟩ := nonempty_of_measure_ne_zero h.ne'
  exact ⟨x, hx, hx'⟩

private theorem apply_eq_sum (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : f x = ∑ i, x i * f (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
  simp [map_sum]

private theorem abs_apply_sub_le (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {r : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (h : dist x y < r) :
    |f x - f y| ≤ r * ∑ i, |f (EuclideanSpace.single i 1)| := by
  rw [← map_sub, apply_eq_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [dist_eq_norm] at h
  exact ((PiLp.norm_apply_le (x - y) i).trans h.le)

private theorem apply_skewPoint_of_lt (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : Fin d)
    (hk : k.val < d - 1) : f (skewPoint d k) = f (EuclideanSpace.single k 1) := by
  rw [apply_eq_sum, sum_eq_single k]
  · simp [skewPoint, hk]
  · intro i _ hi
    simp [skewPoint, hk, Fin.val_ne_of_ne hi]
  · simp

private theorem apply_skewPoint_of_le (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (hd : d - 1 < d)
    (hj : d - 1 ≤ j) : f (skewPoint d j) =
      ((j - (d - 1) : ℕ) : ℝ) * f (EuclideanSpace.single ⟨d - 1, hd⟩ 1) := by
  rw [apply_eq_sum, sum_eq_single ⟨d - 1, hd⟩]
  · simp [skewPoint, hj.not_gt]
  · intro i _ hi
    have : i.val ≠ d - 1 := fun h => hi (Fin.ext h)
    simp [skewPoint, hj.not_gt, this]
  · simp

/-- The estimate for the coefficients `w` of a separating affine function. -/
private theorem coefficient_contradiction (hd : d - 1 < d) (w : Fin d → ℝ) (u : ℝ) {η : ℝ}
    (hη : η = skewRadius d m * ∑ i, |w i|) (hw : ∀ k : Fin d, k.val < d - 1 → |w k - u| < η)
    {a a' b : ℕ} (hab : a < b) (hab' : a' < b) (hbm : b ≤ m)
    (hb : |b * w ⟨d - 1, hd⟩ - u| < η) (ha : a * w ⟨d - 1, hd⟩ - u < η)
    (ha' : -η < a' * w ⟨d - 1, hd⟩ - u) : False := by
  set B := w ⟨d - 1, hd⟩ with hB
  have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have h2 : (a' : ℝ) + 1 ≤ b := by exact_mod_cast hab'
  have h3 : (b : ℝ) ≤ m := by exact_mod_cast hbm
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  have hBη : |B| < 2 * η := by
    rcases le_total 0 B with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_nonpos h]
      nlinarith
  have hη0 : 0 < η := by linarith [abs_nonneg B]
  have hu : |u| ≤ (2 * m + 1) * η := by
    have : |b * B| ≤ m * (2 * η) := by
      rw [abs_mul, abs_of_nonneg hb0]
      exact mul_le_mul h3 hBη.le (abs_nonneg _) (hb0.trans h3)
    have h4 : |u| ≤ |b * B| + |b * B - u| := by
      rw [abs_sub_comm]
      calc |u| = |b * B + (u - b * B)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have hall : ∀ k, |w k| ≤ (2 * m + 2) * η := by
    intro k
    by_cases hk : k.val < d - 1
    · have h4 : |w k| ≤ |w k - u| + |u| := by
        calc |w k| = |(w k - u) + u| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith [hw k hk]
    · have : k = ⟨d - 1, hd⟩ := Fin.ext (by have := k.isLt; simp only; omega)
      rw [this]
      nlinarith [hb0.trans h3]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  have hm0 : (0 : ℝ) < m := by linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]
  have hlt : ∑ i, |w i| < ∑ _i : Fin d, (2 * m + 2) * η := by
    refine sum_lt_sum (fun k _ => hall k) ⟨⟨d - 1, hd⟩, mem_univ _, ?_⟩
    refine hBη.trans ?_
    nlinarith
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hη, skewRadius] at hlt
  refine hlt.ne ?_
  field_simp

/-- Two convex sets with disjoint interiors on which the first `d - 1` measures are positive cannot
both have positive measure for the same measure `b ≥ d` and for one measure between `d - 1` and
`b - 1` each. -/
private theorem not_pos_of_disjoint_interior (hd : 1 ≤ d)
    {C C' : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) (hC' : Convex ℝ C')
    (hdisj : Disjoint (interior C) (interior C'))
    (h : ∀ k < d - 1, 0 < skewBallMeasure d m k C) (h' : ∀ k < d - 1, 0 < skewBallMeasure d m k C')
    {a a' b : ℕ} (hda : d - 1 ≤ a) (hda' : d - 1 ≤ a') (hab : a < b) (hab' : a' < b) (hbm : b ≤ m)
    (ha : 0 < skewBallMeasure d m a C) (hb : 0 < skewBallMeasure d m b C)
    (ha' : 0 < skewBallMeasure d m a' C') (hb' : 0 < skewBallMeasure d m b C') : False := by
  obtain ⟨f, u, hf, hf'⟩ := geometric_hahn_banach_open_open hC.interior isOpen_interior
    hC'.interior isOpen_interior hdisj
  have hd1 : d - 1 < d := by omega
  set η := skewRadius d m * ∑ i, |f (EuclideanSpace.single i 1)| with hη
  have key : ∀ j, 0 < skewBallMeasure d m j C → f (skewPoint d j) - u < η := by
    intro j hj
    obtain ⟨x, hx, hxj⟩ := exists_mem_interior_dist_lt hC hj
    linarith [hf x hx, neg_le_of_abs_le (abs_apply_sub_le f hxj)]
  have key' : ∀ j, 0 < skewBallMeasure d m j C' → -η < f (skewPoint d j) - u := by
    intro j hj
    obtain ⟨x, hx, hxj⟩ := exists_mem_interior_dist_lt hC' hj
    linarith [hf' x hx, le_of_abs_le (abs_apply_sub_le f hxj)]
  refine coefficient_contradiction (m := m) (a := a - (d - 1)) (a' := a' - (d - 1))
    (b := b - (d - 1)) hd1 (fun i => f (EuclideanSpace.single i 1)) u hη
    (fun k hk => ?_) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · rw [← apply_skewPoint_of_lt f k hk]
    exact abs_lt.mpr ⟨key' _ (h' _ hk), key _ (h _ hk)⟩
  · rw [← apply_skewPoint_of_le f hd1 (hda.trans hab.le)]
    exact abs_lt.mpr ⟨key' _ hb', key _ hb⟩
  · rw [← apply_skewPoint_of_le f hd1 hda]
    exact key _ ha
  · rw [← apply_skewPoint_of_le f hd1 hda']
    exact key' _ ha'

open Classical in
/-- **Quantitative form of the optimality.** Let `C_i`, `i ∈ ι`, be convex sets in `ℝ^d` with
pairwise disjoint interiors, and suppose that the measures `skewBallMeasure d m j` with `j < d - 1`
are positive on every `C_i`. Then the numbers of measures among the `m` measures
`skewBallMeasure d m j`, `j < m`, that are positive on `C_i` have sum at most `|ι| d + (m - d)`,
where `m - d` stands for `0` if `m < d`. (The counting in the proof of Theorem 1.8 of
arXiv:1710.05118.) -/
theorem sum_card_skewBallMeasure_pos_le {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hC : ∀ i, Convex ℝ (C i))
    (hdisj : Pairwise fun i i' => Disjoint (interior (C i)) (interior (C i')))
    (hpos : ∀ i, ∀ j < d - 1, 0 < skewBallMeasure d m j (C i)) :
    ∑ i, #{j : Fin m | 0 < skewBallMeasure d m j (C i)} ≤ Fintype.card ι * d + (m - d) := by
  let R : ι → Finset ℕ := fun i => {j ∈ Finset.Ico d m | 0 < skewBallMeasure d m j (C i) ∧
    ∃ a, d - 1 ≤ a ∧ a < j ∧ 0 < skewBallMeasure d m a (C i)}
  have hR : ∑ i, #(R i) ≤ m - d := by
    rw [← card_biUnion, ← Nat.card_Ico]
    · exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)
    · intro i _ i' _ hne
      refine Finset.disjoint_left.mpr fun b hb hb' => ?_
      simp only [R, mem_filter, Finset.mem_Ico] at hb hb'
      obtain ⟨hbm, hb, a, hda, hab, ha⟩ := hb
      obtain ⟨-, hb', a', hda', hab', ha'⟩ := hb'
      exact not_pos_of_disjoint_interior hd (hC i) (hC i') (hdisj hne) (hpos i) (hpos i') hda hda'
        hab hab' hbm.2.le ha hb ha' hb'
  have hT : ∀ i, #{j : Fin m | 0 < skewBallMeasure d m j (C i)} ≤ d + #(R i) := by
    intro i
    obtain ⟨t, ht⟩ : ∃ t, ∀ j, d - 1 ≤ j → 0 < skewBallMeasure d m j (C i) → j ≠ t →
        ∃ a, d - 1 ≤ a ∧ a < j ∧ 0 < skewBallMeasure d m a (C i) := by
      by_cases h : ∃ j, d - 1 ≤ j ∧ 0 < skewBallMeasure d m j (C i)
      · refine ⟨Nat.find h, fun j hj hj' hne => ⟨Nat.find h, (Nat.find_spec h).1, ?_,
          (Nat.find_spec h).2⟩⟩
        exact lt_of_le_of_ne (Nat.find_min' h ⟨hj, hj'⟩) hne.symm
      · exact ⟨0, fun j hj hj' _ => (h ⟨j, hj, hj'⟩).elim⟩
    have hsub : ({j : Fin m | 0 < skewBallMeasure d m j (C i)} : Finset (Fin m)).map
        Fin.valEmbedding ⊆ insert t (range (d - 1)) ∪ R i := by
      intro j hj
      simp only [Finset.mem_map, mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at hj
      obtain ⟨j, hj, rfl⟩ := hj
      simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_range, mem_filter,
        Finset.mem_Ico]
      by_cases h1 : j.val = t
      · exact Or.inl (Or.inl h1)
      by_cases h2 : j.val < d - 1
      · exact Or.inl (Or.inr h2)
      obtain ⟨a, hda, haj, ha⟩ := ht j (not_lt.mp h2) hj h1
      exact Or.inr ⟨⟨by omega, j.isLt⟩, hj, a, hda, haj, ha⟩
    have h1 := Finset.card_le_card hsub
    rw [card_map] at h1
    have h2 := card_union_le (insert t (range (d - 1))) (R i)
    have h3 := card_insert_le t (range (d - 1))
    rw [card_range] at h3
    omega
  calc _ ≤ ∑ i, (d + #(R i)) := sum_le_sum fun i _ => hT i
    _ = Fintype.card ι * d + ∑ i, #(R i) := by simp [sum_add_distrib]
    _ ≤ _ := by gcongr

open Classical in
/-- Let `c ≥ d ≥ 1` and `m ≤ n (c - d) + d - 1`, and let `C_1, …, C_n`, `n ≥ 1`, be convex sets in
`ℝ^d` with pairwise disjoint interiors on which the measures `skewBallMeasure d m j` with
`j < d - 1` are positive. Then one of the sets has positive measure for fewer than `c` of the `m`
measures `skewBallMeasure d m j`. (A strong form of Theorem 1.8 of arXiv:1710.05118: the sets need
not be closed and need not cover `ℝ^d`, and the first measures need not be equiparted.) -/
theorem exists_card_skewBallMeasure_pos_lt {n c : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hc : d ≤ c)
    (hm : m ≤ n * (c - d) + d - 1) {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC : ∀ i, Convex ℝ (C i))
    (hdisj : Pairwise fun i i' => Disjoint (interior (C i)) (interior (C i')))
    (hpos : ∀ i, ∀ j < d - 1, 0 < skewBallMeasure d m j (C i)) :
    ∃ i, #{j : Fin m | 0 < skewBallMeasure d m j (C i)} < c := by
  rcases lt_or_ge m d with hmd | hmd
  · refine ⟨⟨0, hn⟩, (card_le_univ _).trans_lt ?_⟩
    rw [Fintype.card_fin]
    omega
  by_contra! h
  have h1 := sum_card_skewBallMeasure_pos_le hd hC hdisj hpos
  have h2 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_sub_cancel_left] at hm
  rw [mul_add] at h2
  omega

open Classical in
/-- **Theorem 1.8 of arXiv:1710.05118** (Blagojević, Palić, Soberón, Ziegler). Let `d ≥ 1`, `n ≥ 2`
and `c ≥ d`, and let `m = n (c - d) + d - 1`. There are `m` finite absolutely continuous measures on
`ℝ^d`, each with positive total mass, such that every convex partition of `ℝ^d` into `n` parts that
equiparts the first `d - 1` measures has a part with positive measure for at most `c - 1` of the
`m` measures. -/
theorem exists_measures_forall_isConvexPartition_card_pos_le {d n c m : ℕ} (hd : 1 ≤ d)
    (hn : 2 ≤ n) (hc : d ≤ c) (hm : m = n * (c - d) + d - 1) :
    ∃ μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, μ j ≪ volume) ∧ (∀ j, 0 < μ j univ) ∧
      ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C →
        (∀ j : Fin m, j.val < d - 1 → ∀ i, μ j (C i) = μ j univ / n) →
        ∃ i, #{j : Fin m | 0 < μ j (C i)} ≤ c - 1 := by
  refine ⟨fun j => skewBallMeasure d m j, fun _ => inferInstance,
    fun _ => skewBallMeasure_absolutelyContinuous, fun _ => skewBallMeasure_univ_pos hd,
    fun C hC hequi => ?_⟩
  obtain ⟨i, hi⟩ := exists_card_skewBallMeasure_pos_lt hd (by omega) hc hm.le hC.convex
    hC.disjoint_interior fun i j hj => by
      rw [hequi ⟨j, by omega⟩ hj i]
      exact ENNReal.div_pos (skewBallMeasure_univ_pos hd).ne' (ENNReal.natCast_ne_top n)
  exact ⟨i, Nat.le_sub_one_of_lt hi⟩

end TopComb.ManyMeasures

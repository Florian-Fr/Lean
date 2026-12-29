module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import TopComb.Convex.Kirchberger
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TopComb.Convex.WeightedVariance

@[expose] public section

/-!
# Vertices of two simplices that meet

If the convex hulls of two sets of diameter at most `L` in `ℝⁿ` meet, then some points `a` and `b`
of the two sets satisfy `d(a, b) ≤ L √(1 - 2/(n + 2))` for even `n` and
`d(a, b) ≤ L √(1 - 2(n + 2)/((n + 1)(n + 3)))` for odd `n`. In particular this holds for the
vertices of two simplices that meet and have edges of length at most `L`. The source is Section 4 of
J. Dibble, *Distortion from spheres into Euclidean spaces*, arXiv:2504.02276.

## Main definitions

* `meetingRatio n`: the constant, written `√(1 - (1/(⌊n/2⌋ + 1) + 1/(⌈n/2⌉ + 1))/2)`;
  `meetingRatio_of_even` and `meetingRatio_of_odd` give the two forms above, and
  `meetingRatio_strictMono` shows that it increases with `n`.

## Main results

* `exists_dist_le_of_mem_closedBall`: if the hulls meet and the sets lie in balls of radii `R` and
  `S`, then `d(a, b) ≤ √(R² + S²)` for some `a`, `b`.
* `exists_dist_le_of_card`: the bound `L √(1 - (1/k + 1/m)/2)` for families of `k` and `m` points,
  in every real inner product space.
* `exists_dist_le_of_convexHull_inter`: the bound `L * meetingRatio n` for two sets in a space of
  dimension at most `n`; `exists_dist_vertices_le` for two simplices.
* `exists_orthogonal_equilateral_simplices`: two regular simplices of dimensions `k` and `m` with
  edges of length `L` in orthogonal subspaces with the same barycentre, for which all distances
  between vertices are equal to `L √(1 - (1/(k + 1) + 1/(m + 1))/2)`;
  `exists_simplices_dist_eq_meetingRatio`: the bound `L * meetingRatio n` is attained in `ℝⁿ`.

The double sum of `αᵢ βⱼ |vᵢ - wⱼ|²`, for the weights `α`, `β` of a common point of the two hulls,
is the sum of the variances of the two families. Each variance is at most `L²/2 (1 - 1/k)` for `k`
points of diameter `L`. The multipartite Kirchberger theorem for two sets reduces the total number
of points to `n + 2`.
-/

noncomputable section

open Module Finset
open scoped RealInnerProductSpace

namespace TopComb.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The variances of two families with the same weighted barycentre -/

section Families

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → ℝ} {β : κ → ℝ} {v : ι → E} {w : κ → E}
  {p : E}

/-- If `p` is the weighted barycentre of the first of two families, then the weighted sum of the
squared distances between the families is the sum of their weighted mean squares around `p`. -/
theorem sum_mul_dist_sq_eq (hα : ∑ i, α i = 1) (hβ : ∑ j, β j = 1) (hv : ∑ i, α i • v i = p) :
    ∑ j, β j * ∑ i, α i * dist (v i) (w j) ^ 2 =
      ∑ i, α i * ‖v i - p‖ ^ 2 + ∑ j, β j * ‖w j - p‖ ^ 2 := by
  have h (j) : ∑ i, α i * dist (v i) (w j) ^ 2 =
      ‖w j - p‖ ^ 2 + ∑ i, α i * ‖v i - p‖ ^ 2 := by
    simp_rw [dist_eq_norm]
    rw [weighted_parallel_axis α v hα hv, norm_sub_rev]
  simp only [h, mul_add, sum_add_distrib]
  rw [← sum_mul, hβ, one_mul, add_comm]

/-- If `p` is the weighted barycentre of the first of two families, then the square of some distance
between them is at most the sum of their weighted mean squares around `p`. -/
theorem exists_dist_sq_le (hα0 : ∀ i, 0 ≤ α i) (hβ0 : ∀ j, 0 ≤ β j) (hα : ∑ i, α i = 1)
    (hβ : ∑ j, β j = 1) (hv : ∑ i, α i • v i = p) :
    ∃ i j, dist (v i) (w j) ^ 2 ≤ ∑ i, α i * ‖v i - p‖ ^ 2 + ∑ j, β j * ‖w j - p‖ ^ 2 := by
  by_contra! h
  set V := ∑ i, α i * ‖v i - p‖ ^ 2 + ∑ j, β j * ‖w j - p‖ ^ 2 with hV
  have h1 (j) : V < ∑ i, α i * dist (v i) (w j) ^ 2 := by
    obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero (hα.trans_ne one_ne_zero)
    calc V = ∑ i, α i * V := by rw [← sum_mul, hα, one_mul]
      _ < _ := sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i j).le (hα0 i))
        ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left (h i₀ j) ((hα0 i₀).lt_of_ne' hi₀)⟩
  obtain ⟨j₀, -, hj₀⟩ := exists_ne_zero_of_sum_ne_zero (hβ.trans_ne one_ne_zero)
  have h2 : ∑ j, β j * V < ∑ j, β j * ∑ i, α i * dist (v i) (w j) ^ 2 :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h1 j).le (hβ0 j))
      ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left (h1 j₀) ((hβ0 j₀).lt_of_ne' hj₀)⟩
  rw [← sum_mul, hβ, one_mul, sum_mul_dist_sq_eq hα hβ hv] at h2
  exact h2.false

end Families

/-- Weights for a point of the convex hull of a finite set. -/
theorem exists_weights_finset {s : Finset E} {p : E} (hp : p ∈ convexHull ℝ (s : Set E)) :
    ∃ α : s → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∑ i, α i • (i : E) = p := by
  obtain ⟨α, h0, h1, h2⟩ := Kirchberger.exists_weights (id : E → E) s (by rwa [Set.image_id])
  exact ⟨fun i => α i, fun i => h0 i, by rwa [sum_coe_sort s α],
    by rwa [sum_coe_sort s fun i => α i • i]⟩

/-- Two finite sets whose convex hulls meet, of which the first has `k` points and the second `m`
points, and both diameters are at most `L`, contain points `a` and `b` with
`d(a, b) ≤ L √(1 - (1/k + 1/m)/2)` (Lemma 4.4 of arXiv:2504.02276, there for simplices of dimensions
`k - 1` and `m - 1`). -/
theorem exists_dist_le_of_card {s t : Finset E} {L : ℝ} (hs : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ L)
    (ht : ∀ a ∈ t, ∀ b ∈ t, dist a b ≤ L)
    (h : (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty) :
    ∃ a ∈ s, ∃ b ∈ t, dist a b ≤ L * √(1 - (1 / (#s : ℝ) + 1 / (#t : ℝ)) / 2) := by
  obtain ⟨p, hps, hpt⟩ := h
  obtain ⟨α, hα0, hα, hαp⟩ := exists_weights_finset hps
  obtain ⟨β, hβ0, hβ, hβp⟩ := exists_weights_finset hpt
  obtain ⟨a, b, hab⟩ := exists_dist_sq_le hα0 hβ0 hα hβ hαp
  have hL : 0 ≤ L := dist_nonneg.trans (hs a a.2 a a.2)
  have h1 := weighted_variance_le_diameter α _ hα0 hα hαp hL fun i j => hs i i.2 j j.2
  have h2 := weighted_variance_le_diameter β _ hβ0 hβ hβp hL fun i j => ht i i.2 j j.2
  have h3 := inv_le_sum_sq_of_card_le α hα (card_pos.2 ⟨_, a.2⟩ : 0 < #s) (Fintype.card_coe s).le
  have h4 := inv_le_sum_sq_of_card_le β hβ (card_pos.2 ⟨_, b.2⟩ : 0 < #t) (Fintype.card_coe t).le
  refine ⟨a, a.2, b, b.2, ?_⟩
  rw [← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L)]
  refine Real.le_sqrt_of_sq_le (hab.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg L), mul_le_mul_of_nonneg_left h4 (sq_nonneg L)]

/-- **Vertex distances and enclosing balls.** If the convex hulls of two sets that lie in closed
balls of radii `R` and `S` meet, then `d(a, b) ≤ √(R² + S²)` for some points `a`, `b` of the two
sets. This is Lemma 4.2 of arXiv:2504.02276, there for simplices and their Chebyshev radii. -/
theorem exists_dist_le_of_mem_closedBall {A B : Set E} {p q : E} {R S : ℝ}
    (hA : A ⊆ Metric.closedBall p R) (hB : B ⊆ Metric.closedBall q S)
    (h : (convexHull ℝ A ∩ convexHull ℝ B).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b ≤ √(R ^ 2 + S ^ 2) := by
  have key {C : Set E} {c x : E} {T : ℝ} (hC : C ⊆ Metric.closedBall c T) {s : Finset E}
      (hs : (s : Set E) ⊆ C) {α : s → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1)
      (hx : ∑ i, α i • (i : E) = x) : ∑ i, α i * ‖(i : E) - x‖ ^ 2 ≤ T ^ 2 := by
    have h2 := weighted_parallel_axis α _ h1 hx c
    have h3 : ∑ i, α i * ‖(i : E) - c‖ ^ 2 ≤ ∑ i, α i * T ^ 2 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (mem_closedBall_iff_norm.1 (hC (hs i.2))) 2) (h0 i)
    rw [← sum_mul, h1, one_mul] at h3
    linarith [sq_nonneg ‖x - c‖]
  obtain ⟨x, hxA, hxB⟩ := h
  rw [convexHull_eq_union_convexHull_finite_subsets] at hxA hxB
  simp only [Set.mem_iUnion, exists_prop] at hxA hxB
  obtain ⟨⟨s, hs, hxs⟩, t, ht, hxt⟩ := And.intro hxA hxB
  obtain ⟨α, hα0, hα, hαx⟩ := exists_weights_finset hxs
  obtain ⟨β, hβ0, hβ, hβx⟩ := exists_weights_finset hxt
  obtain ⟨a, b, hab⟩ := exists_dist_sq_le hα0 hβ0 hα hβ hαx
  exact ⟨a, hs a.2, b, ht b.2, Real.le_sqrt_of_sq_le
    (hab.trans (add_le_add (key hA hs hα0 hα hαx) (key hB ht hβ0 hβ hβx)))⟩

/-! ### Reduction of the number of points -/

/-- If the convex hulls of two sets in a space of dimension `n` meet, then so do the convex hulls
of two finite subsets with at most `n + 2` points in total (Lemma 4.5 of arXiv:2504.02276). -/
theorem exists_finset_card_add_le [FiniteDimensional ℝ E] {A B : Set E}
    (h : (convexHull ℝ A ∩ convexHull ℝ B).Nonempty) :
    ∃ s t : Finset E, (s : Set E) ⊆ A ∧ (t : Set E) ⊆ B ∧ #s + #t ≤ finrank ℝ E + 2 ∧
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty := by
  classical
  obtain ⟨x, hxA, hxB⟩ := h
  rw [convexHull_eq_union_convexHull_finite_subsets] at hxA hxB
  simp only [Set.mem_iUnion, exists_prop] at hxA hxB
  obtain ⟨⟨s, hs, hxs⟩, t, ht, hxt⟩ := And.intro hxA hxB
  -- The two sets as classes of a family on the disjoint union.
  have him (T : Fin 2 → Finset (E × Bool)) (i : Fin 2) :
      Prod.fst '' (T i : Set (E × Bool)) = ((T i).image Prod.fst : Finset E) := by simp
  obtain ⟨T, hT, hTv, hcard⟩ := exists_isTverbergTuple_card_le (Prod.fst : E × Bool → E)
    (S := ![s ×ˢ {false}, t ×ˢ {true}]) (by
      refine ⟨fun i j hij => ?_, x, Set.mem_iInter.2 fun i => ?_⟩
      · rw [disjoint_left]
        rintro ⟨a, b⟩
        fin_cases i <;> fin_cases j <;> simp_all
      · rw [him]
        fin_cases i
        · simpa [Set.image_image] using hxs
        · simpa [Set.image_image] using hxt)
  obtain ⟨y, hy⟩ := hTv.2
  rw [Set.mem_iInter] at hy
  have hsub0 : (((T 0).image Prod.fst : Finset E) : Set E) ⊆ s := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    exact (mem_product.1 (show z ∈ s ×ˢ {false} from hT 0 hz)).1
  have hsub1 : (((T 1).image Prod.fst : Finset E) : Set E) ⊆ t := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    exact (mem_product.1 (show z ∈ t ×ˢ {true} from hT 1 hz)).1
  refine ⟨(T 0).image Prod.fst, (T 1).image Prod.fst, hsub0.trans hs, hsub1.trans ht, ?_,
    y, him T 0 ▸ hy 0, him T 1 ▸ hy 1⟩
  rw [Fin.sum_univ_two, show (2 - 1) * (finrank ℝ E + 1) + 1 = finrank ℝ E + 2 by ring] at hcard
  have h0 := card_image_le (s := T 0) (f := Prod.fst)
  have h1 := card_image_le (s := T 1) (f := Prod.fst)
  omega

/-! ### The constant -/

/-- The constant `√(1 - (1/(⌊n/2⌋ + 1) + 1/(⌈n/2⌉ + 1))/2)`, the largest distance between the
vertex sets of two simplices in `ℝⁿ` that meet and have edges of length at most one. -/
def meetingRatio (n : ℕ) : ℝ :=
  √(1 - (1 / (((n / 2 : ℕ) : ℝ) + 1) + 1 / ((((n + 1) / 2 : ℕ) : ℝ) + 1)) / 2)

theorem meetingRatio_of_even {n : ℕ} (hn : Even n) :
    meetingRatio n = √(1 - 2 / ((n : ℝ) + 2)) := by
  obtain ⟨k, rfl⟩ := hn
  rw [meetingRatio, show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega]
  congr 1
  push_cast
  field_simp
  ring

theorem meetingRatio_of_odd {n : ℕ} (hn : Odd n) :
    meetingRatio n = √(1 - 2 * ((n : ℝ) + 2) / (((n : ℝ) + 1) * (n + 3))) := by
  obtain ⟨k, rfl⟩ := hn
  rw [meetingRatio, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  congr 1
  push_cast
  field_simp
  ring

theorem meetingRatio_nonneg (n : ℕ) : 0 ≤ meetingRatio n := Real.sqrt_nonneg _

theorem meetingRatio_lt_one (n : ℕ) : meetingRatio n < 1 := by
  rw [meetingRatio, Real.sqrt_lt' one_pos, one_pow, sub_lt_self_iff]
  positivity

/-- The constant increases with the dimension. -/
theorem meetingRatio_strictMono : StrictMono meetingRatio := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  refine Real.sqrt_lt_sqrt (by linarith [h (n / 2), h ((n + 1) / 2)]) ?_
  rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
  have h1 : 1 / (((n / 2 + 1 : ℕ) : ℝ) + 1) < 1 / (((n / 2 : ℕ) : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  linarith

/-- The sum `1/k + 1/m` for `k, m ≥ 1` with `k + m ≤ n + 2` is least for the balanced pair. -/
theorem balanced_le_one_div_add {n k m : ℕ} (hk : 0 < k) (hm : 0 < m) (h : k + m ≤ n + 2) :
    1 / (((n / 2 : ℕ) : ℝ) + 1) + 1 / ((((n + 1) / 2 : ℕ) : ℝ) + 1) ≤ 1 / (k : ℝ) + 1 / m := by
  wlog hkm : k ≤ m generalizing k m
  · rw [add_comm (1 / (k : ℝ))]
    exact this hm hk (by omega) (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = n / 2 + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (n + 1) / 2 + 1 := ⟨_, rfl⟩
  have h1 : k ≤ p := by omega
  have h2 : p ≤ q := by omega
  have h3 : k + m ≤ p + q := by omega
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1' : (k : ℝ) ≤ p := Nat.cast_le.2 h1
  have h2' : (p : ℝ) ≤ q := Nat.cast_le.2 h2
  have h3' : (k + m : ℝ) ≤ p + q := by exact_mod_cast h3
  have e1 : ((n / 2 : ℕ) : ℝ) + 1 = p := by rw [hp]; push_cast; ring
  have e2 : (((n + 1) / 2 : ℕ) : ℝ) + 1 = q := by rw [hq]; push_cast; ring
  have hp0 : (0 : ℝ) < p := hk'.trans_le h1'
  have hq0 : (0 : ℝ) < q := hp0.trans_le h2'
  rw [e1, e2]
  have h4 : 1 / ((p : ℝ) + q - k) ≤ 1 / m := one_div_le_one_div_of_le hm' (by linarith)
  have h5 : (0 : ℝ) < p + q - k := by linarith
  refine le_trans ?_ (add_le_add le_rfl h4)
  rw [div_add_div _ _ hp0.ne' hq0.ne', div_add_div _ _ hk'.ne' h5.ne',
    div_le_div_iff₀ (mul_pos hp0 hq0) (mul_pos hk' h5)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 (h1'.trans h2')))
    (add_pos hp0 hq0).le]

/-! ### The bounds -/

/-- **Two sets whose convex hulls meet.** If the convex hulls of two sets of diameter at most `L` in
a space of dimension at most `n` meet, then `d(a, b) ≤ L * meetingRatio n` for some points `a`, `b`
of the two sets. -/
theorem exists_dist_le_of_convexHull_inter [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E ≤ n)
    {A B : Set E} {L : ℝ} (hA : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ L)
    (hB : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ L) (h : (convexHull ℝ A ∩ convexHull ℝ B).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b ≤ L * meetingRatio n := by
  obtain ⟨s, t, hs, ht, hcard, hst⟩ := exists_finset_card_add_le h
  obtain ⟨a, ha, b, hb, hab⟩ := exists_dist_le_of_card (fun a ha b hb => hA a (hs ha) b (hs hb))
    (fun a ha b hb => hB a (ht ha) b (ht hb)) hst
  refine ⟨a, hs ha, b, ht hb, hab.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (dist_nonneg.trans (hA a (hs ha) a (hs ha))))⟩
  linarith [balanced_le_one_div_add (card_pos.2 ⟨a, ha⟩) (card_pos.2 ⟨b, hb⟩)
    (hcard.trans (Nat.add_le_add_right hn 2))]

/-- **The distance between the vertices of two simplices that meet** (Theorem 1.3 of
arXiv:2504.02276). Two simplices in `ℝⁿ` that meet and have edges of length at most `L` have
vertices `v` and `w` with `d(v, w) ≤ L √(1 - 2/(n + 2))` if `n` is even and
`d(v, w) ≤ L √(1 - 2(n + 2)/((n + 1)(n + 3)))` if `n` is odd. -/
theorem exists_dist_vertices_le {n k m : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) k)
    (t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) m) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ i j, i ≠ j → dist (s.points i) (s.points j) ≤ L)
    (ht : ∀ i j, i ≠ j → dist (t.points i) (t.points j) ≤ L)
    (h : (s.closedInterior ∩ t.closedInterior).Nonempty) :
    ∃ i j, (Even n → dist (s.points i) (t.points j) ≤ L * √(1 - 2 / ((n : ℝ) + 2))) ∧
      (Odd n → dist (s.points i) (t.points j) ≤
        L * √(1 - 2 * ((n : ℝ) + 2) / (((n : ℝ) + 1) * (n + 3)))) := by
  have key {l : ℕ} (u : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) l)
      (hu : ∀ i j, i ≠ j → dist (u.points i) (u.points j) ≤ L) :
      ∀ a ∈ Set.range u.points, ∀ b ∈ Set.range u.points, dist a b ≤ L := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · rwa [hij, dist_self]
    · exact hu i j hij
  rw [← s.convexHull_eq_closedInterior, ← t.convexHull_eq_closedInterior] at h
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := exists_dist_le_of_convexHull_inter
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).le (key s hs) (key t ht) h
  exact ⟨i, j, fun hn => meetingRatio_of_even hn ▸ hij, fun hn => meetingRatio_of_odd hn ▸ hij⟩

/-! ### Sharpness -/

/-- The vertices of a regular `k`-simplex in `ℝᵏ` with barycentre `0` and edges of length `√2`. -/
theorem exists_inner_eq_sub (k : ℕ) : ∃ p : Fin (k + 1) → EuclideanSpace ℝ (Fin k),
    ∀ i j, ⟪p i, p j⟫ = (if i = j then 1 else 0) - 1 / ((k : ℝ) + 1) := by
  let u : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun _ => 1
  have hu : u ≠ 0 := fun h => one_ne_zero (congrArg (fun x => x.ofLp 0) h : (1 : ℝ) = 0)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
  have huu : ⟪u, u⟫ = (k : ℝ) + 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [u]
  let e (i : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single i 1
  have he (i) : ⟪u, e i⟫ = 1 := by simp [e, u]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hmem (i) : e i - (1 / ((k : ℝ) + 1)) • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, he,
      huu]
    field_simp
    simp
  refine ⟨fun i => (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k hu).repr ⟨_, hmem i⟩,
    fun i j => ?_⟩
  rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner, inner_sub_right, inner_smul_right,
    inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, he, huu, real_inner_comm u,
    he]
  have : ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := by
    simp [e, eq_comm]
  rw [this, conj_trivial]
  field_simp
  ring

/-- **Two orthogonal regular simplices with the same barycentre** (Section 4 of arXiv:2504.02276).
In a space of dimension at least `k + m` there are regular simplices of dimensions `k` and `m` with
edges of length `L > 0` that have the same barycentre and lie in orthogonal subspaces. The distance
between every vertex of the first and every vertex of the second is
`L √(1 - (1/(k + 1) + 1/(m + 1))/2)`. -/
theorem exists_orthogonal_equilateral_simplices [FiniteDimensional ℝ E] {k m : ℕ}
    (hE : k + m ≤ finrank ℝ E) {L : ℝ} (hL : 0 < L) :
    ∃ (s : Affine.Simplex ℝ E k) (t : Affine.Simplex ℝ E m),
      (∀ i j, i ≠ j → dist (s.points i) (s.points j) = L) ∧
      (∀ i j, i ≠ j → dist (t.points i) (t.points j) = L) ∧
      univ.centroid ℝ s.points = 0 ∧ univ.centroid ℝ t.points = 0 ∧
      (∀ i j, ⟪s.points i, t.points j⟫ = 0) ∧
      ∀ i j, dist (s.points i) (t.points j) =
        L * √(1 - (1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) + 1)) / 2) := by
  obtain ⟨φ⟩ : Nonempty (WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →ₗᵢ[ℝ]
      E) := by
    let W := WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
    have hW : finrank ℝ W = k + m := by
      rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod]
      simp
    obtain ⟨ψ⟩ : Nonempty (EuclideanSpace ℝ (Fin (finrank ℝ W)) →ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
      EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by simpa [hW] using hE)
    exact ⟨((stdOrthonormalBasis ℝ E).repr.symm.toLinearIsometry.comp ψ).comp
      (stdOrthonormalBasis ℝ W).repr.toLinearIsometry⟩
  have hc : 0 < L / √2 := by positivity
  have hc2 : (L / √2) ^ 2 = L ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  -- A family in `E` with the inner products of `exists_inner_eq_sub`, up to a factor, is a simplex.
  have key (l : ℕ) (q : Fin (l + 1) → E)
      (hq : ∀ i j, ⟪q i, q j⟫ = L ^ 2 / 2 * ((if i = j then 1 else 0) - 1 / ((l : ℝ) + 1))) :
      AffineIndependent ℝ q ∧ (∀ i j, i ≠ j → dist (q i) (q j) = L) ∧
        univ.centroid ℝ q = 0 := by
    have hl : (l : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨affineIndependent_iff.2 fun s w hw hs i hi => ?_, fun i j hij => ?_, ?_⟩
    · have h1 : ⟪∑ j ∈ s, w j • q j, q i⟫ = L ^ 2 / 2 * w i := by
        have h3 (j) : w j * ⟪q j, q i⟫ = (if j = i then w j * (L ^ 2 / 2) else 0) -
            w j * (L ^ 2 / 2 * (1 / ((l : ℝ) + 1))) := by
          rw [hq]
          split_ifs <;> ring
        simp only [sum_inner, real_inner_smul_left, h3, sum_sub_distrib, ← sum_mul, hw,
          sum_ite_eq', hi, ite_true, zero_mul, sub_zero]
        ring
      rw [hs, inner_zero_left, eq_comm] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)
    · rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hL.le, norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hq, hq, hq]
      simp only [hij, ite_true, ite_false]
      ring
    · have h1 : ∑ i, q i = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), sum_inner]
        refine sum_eq_zero fun i _ => ?_
        rw [inner_sum]
        simp only [hq, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        simp
      rw [centroid_eq_centerMass _ (by simp), centerMass]
      simp [centroidWeights, ← smul_sum, h1]
  obtain ⟨p, hp⟩ := exists_inner_eq_sub k
  obtain ⟨q, hq⟩ := exists_inner_eq_sub m
  let s (i : Fin (k + 1)) : E := (L / √2) • φ (WithLp.toLp 2 (p i, 0))
  let t (j : Fin (m + 1)) : E := (L / √2) • φ (WithLp.toLp 2 (0, q j))
  have hs (i j) : ⟪s i, s j⟫ = L ^ 2 / 2 * ((if i = j then 1 else 0) - 1 / ((k : ℝ) + 1)) := by
    simp only [s, real_inner_smul_left, real_inner_smul_right, φ.inner_map_map,
      WithLp.prod_inner_apply, inner_zero_right, add_zero, hp, ← hc2]
    ring
  have ht (i j) : ⟪t i, t j⟫ = L ^ 2 / 2 * ((if i = j then 1 else 0) - 1 / ((m : ℝ) + 1)) := by
    simp only [t, real_inner_smul_left, real_inner_smul_right, φ.inner_map_map,
      WithLp.prod_inner_apply, inner_zero_right, zero_add, hq, ← hc2]
    ring
  have hst (i j) : ⟪s i, t j⟫ = 0 := by
    simp [s, t, real_inner_smul_left, real_inner_smul_right, WithLp.prod_inner_apply]
  obtain ⟨hs1, hs2, hs3⟩ := key k s hs
  obtain ⟨ht1, ht2, ht3⟩ := key m t ht
  refine ⟨⟨s, hs1⟩, ⟨t, ht1⟩, hs2, ht2, hs3, ht3, hst, fun i j => ?_⟩
  have h1 : 0 ≤ 1 - (1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) + 1)) / 2 := by
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    have h3 : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    linarith
  change dist (s i) (t j) = _
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt h1, dist_eq_norm,
    norm_sub_sq_real, hst, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hs, ht]
  simp only [ite_true]
  ring

/-- **Sharpness of the bound for vertex distances** (Section 1 of arXiv:2504.02276): in `ℝⁿ` there
are regular simplices of dimensions `⌊n/2⌋` and `⌈n/2⌉` with edges of length `L > 0` and the same
barycentre for which every distance between a vertex of the first and a vertex of the second is
`L √(1 - 2/(n + 2))` for even `n` and `L √(1 - 2(n + 2)/((n + 1)(n + 3)))` for odd `n`. -/
theorem exists_simplices_dist_eq_meetingRatio (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) (n / 2))
      (t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) ((n + 1) / 2)),
      (∀ i j, i ≠ j → dist (s.points i) (s.points j) = L) ∧
      (∀ i j, i ≠ j → dist (t.points i) (t.points j) = L) ∧
      univ.centroid ℝ s.points = univ.centroid ℝ t.points ∧
      vectorSpan ℝ (Set.range s.points) ⟂ vectorSpan ℝ (Set.range t.points) ∧
      (s.closedInterior ∩ t.closedInterior).Nonempty ∧
      ∀ i j, dist (s.points i) (t.points j) = L * meetingRatio n ∧
        (Even n → dist (s.points i) (t.points j) = L * √(1 - 2 / ((n : ℝ) + 2))) ∧
        (Odd n → dist (s.points i) (t.points j) =
          L * √(1 - 2 * ((n : ℝ) + 2) / (((n : ℝ) + 1) * (n + 3)))) := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := exists_orthogonal_equilateral_simplices
    (E := EuclideanSpace ℝ (Fin n)) (k := n / 2) (m := (n + 1) / 2) (by simp; omega) hL
  have hc {l : ℕ} (u : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) l) :
      univ.centroid ℝ u.points ∈ u.closedInterior := by
    rw [← u.convexHull_eq_closedInterior]
    rw [centroid_eq_centerMass _ univ_nonempty]
    refine centerMass_mem_convexHull _ (fun i _ => by simp [centroidWeights]; positivity) ?_
      fun i _ => Set.mem_range_self i
    rw [sum_centroidWeights_eq_one_of_nonempty ℝ _ univ_nonempty]
    exact one_pos
  refine ⟨s, t, h1, h2, h3.trans h4.symm, ?_, ⟨0, h3 ▸ hc s, h4 ▸ hc t⟩, fun i j => ⟨h6 i j,
    fun hn => ?_, fun hn => ?_⟩⟩
  · rw [vectorSpan_def, vectorSpan_def, Submodule.isOrtho_span]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
    simp only [vsub_eq_sub, inner_sub_left, inner_sub_right, h5, sub_zero]
  · rw [← meetingRatio_of_even hn]
    exact h6 i j
  · rw [← meetingRatio_of_odd hn]
    exact h6 i j

end TopComb.Convex

module

public import TopComb.Incidences.Curves

@[expose] public section

/-!
# Unit distances and distinct distances

* `TopComb.Incidences.card_distPairs_le`: **the theorem of J. Spencer, E. Szemerédi and W. T.
  Trotter on unit distances**: among `n` points in the plane at most `2^(5/3) n^(4/3) + 6 n` pairs
  have a given distance `r > 0`.
* `TopComb.Incidences.card_sub_one_le_card_distances_mul`: hence `n` points in the plane determine
  at least `(n - 1) / (2^(8/3) n^(1/3) + 12)` different distances, that is, at least a constant
  times `n^(2/3)`.

The proof uses incidences of points and curves (`TopComb.Incidences.card_incidences_curves_le`) for
the open upper half circles of radius `r` around the points. Two such half circles have at most one
common point, since the two points of intersection of two circles of the same radius are symmetric
to the midpoint of the centres. This replaces the two points of intersection and the parallel edges
in the argument of L. A. Székely. Pairs of points on horizontal lines, which the open half circles
miss, are counted separately; there are at most `n` of them.

## References

* J. Spencer, E. Szemerédi, W. T. Trotter, *Unit distances in the Euclidean plane*, Graph theory and
  combinatorics (Cambridge, 1983), Academic Press, 1984, 293–303.
* L. Moser, *On the different distances determined by n points*, Amer. Math. Monthly 59 (1952),
  85–91.
* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem dist_eq_iff_sq {x y : ℝ²} {r : ℝ} (hr : 0 ≤ r) :
    dist x y = r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity) hr,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-! ### Half circles -/

/-- The open upper half of the circle of radius `r` with the centre `c`, as a curve. -/
def halfCircle (r : ℝ) (c : ℝ²) (t : ℝ) : ℝ² :=
  !₂[c 0 + r * (t / √(1 + t ^ 2)), c 1 + r * (1 / √(1 + t ^ 2))]

variable {r : ℝ}

theorem continuous_halfCircle (r : ℝ) (c : ℝ²) : Continuous (halfCircle r c) := by
  have h : ∀ t : ℝ, √(1 + t ^ 2) ≠ 0 := fun t => by positivity
  unfold halfCircle
  fun_prop (disch := exact h _)

theorem injective_halfCircle (hr : 0 < r) (c : ℝ²) : Function.Injective (halfCircle r c) := by
  intro t t' h
  have h0 : c 0 + r * (t / √(1 + t ^ 2)) = c 0 + r * (t' / √(1 + t' ^ 2)) :=
    congrArg (fun x : ℝ² => x 0) h
  have h1 : c 1 + r * (1 / √(1 + t ^ 2)) = c 1 + r * (1 / √(1 + t' ^ 2)) :=
    congrArg (fun x : ℝ² => x 1) h
  have h0 := mul_left_cancel₀ hr.ne' (add_left_cancel h0)
  have h1 := mul_left_cancel₀ hr.ne' (add_left_cancel h1)
  rw [div_eq_mul_one_div t, div_eq_mul_one_div t', ← h1] at h0
  exact mul_right_cancel₀ (by positivity) h0

/-- The half circle consists of the points at distance `r` from `c` that lie above `c`. -/
theorem mem_range_halfCircle (hr : 0 < r) {c x : ℝ²} :
    x ∈ Set.range (halfCircle r c) ↔ dist x c = r ∧ c 1 < x 1 := by
  rw [dist_eq_iff_sq hr.le]
  constructor
  · rintro ⟨t, rfl⟩
    have h : 0 < √(1 + t ^ 2) := by positivity
    have h2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    constructor
    · simp only [halfCircle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_sub_cancel_left]
      field_simp
      rw [h2]
      ring
    · simp only [halfCircle, PiLp.toLp_apply, Matrix.cons_val_one]
      have : 0 < r * (1 / √(1 + t ^ 2)) := by positivity
      simpa using this
  · rintro ⟨h, hx⟩
    have hy : 0 < x 1 - c 1 := sub_pos.2 hx
    have h1 : √(1 + ((x 0 - c 0) / (x 1 - c 1)) ^ 2) = r / (x 1 - c 1) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      linarith
    refine ⟨(x 0 - c 0) / (x 1 - c 1), ?_⟩
    ext i
    fin_cases i
    · simp only [halfCircle, h1, PiLp.toLp_apply]
      simp
      field_simp
      ring
    · simp only [halfCircle, h1, PiLp.toLp_apply]
      simp
      field_simp
      ring

/-- Two half circles of the same radius have at most one common point. -/
theorem meetAtMostOnce_halfCircle (hr : 0 < r) (P : Finset ℝ²) :
    MeetAtMostOnce fun c : P => halfCircle r c := by
  intro ⟨c, _⟩ ⟨c', _⟩ hne x hxc y hyc
  obtain ⟨hx, hx1⟩ := (mem_range_halfCircle hr).1 hxc.1
  obtain ⟨hx', hx1'⟩ := (mem_range_halfCircle hr).1 hxc.2
  obtain ⟨hy, hy1⟩ := (mem_range_halfCircle hr).1 hyc.1
  obtain ⟨hy', hy1'⟩ := (mem_range_halfCircle hr).1 hyc.2
  rw [dist_eq_iff_sq hr.le] at hx hx' hy hy'
  by_contra hxy
  have hne : c ≠ c' := fun h => hne (Subtype.ext h)
  have hxy : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    by_contra! h
    exact hxy (dist_eq_zero.1 ((dist_eq_iff_sq le_rfl).2 (by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)])))
  have hd : 0 < (c' 0 - c 0) ^ 2 + (c' 1 - c 1) ^ 2 := by
    by_contra! h
    exact hne (dist_eq_zero.1 ((dist_eq_iff_sq le_rfl).2 (by
      nlinarith [sq_nonneg (c' 0 - c 0), sq_nonneg (c' 1 - c 1)]))).symm
  -- `a = x - y`, `d = c' - c` and `f = x + y - c - c'` are orthogonal to each other
  set a0 := x 0 - y 0 with ha0
  set a1 := x 1 - y 1 with ha1
  set d0 := c' 0 - c 0 with hd0
  set d1 := c' 1 - c 1 with hd1
  set f0 := x 0 + y 0 - c 0 - c' 0 with hf0
  set f1 := x 1 + y 1 - c 1 - c' 1 with hf1
  have h1 : a0 * d0 + a1 * d1 = 0 := by
    simp only [ha0, ha1, hd0, hd1]
    linarith
  have h2 : a0 * f0 + a1 * f1 = 0 := by
    simp only [ha0, ha1, hf0, hf1]
    linarith
  have h3 : d0 * f0 + d1 * f1 = 0 := by
    simp only [hd0, hd1, hf0, hf1]
    linarith
  have h4 : (a0 ^ 2 + a1 ^ 2) * (d0 * f1 - d1 * f0) = 0 := by
    linear_combination (a0 * f1 - a1 * f0) * h1 + (a1 * d0 - a0 * d1) * h2
  have h5 : d0 * f1 - d1 * f0 = 0 := (mul_eq_zero.1 h4).resolve_left hxy.ne'
  have h6 : (d0 ^ 2 + d1 ^ 2) * f1 = 0 := by linear_combination d1 * h3 + d0 * h5
  have h7 : f1 = 0 := (mul_eq_zero.1 h6).resolve_left hd.ne'
  simp only [hf1] at h7
  linarith

/-! ### Pairs of points at a given distance -/

open scoped Classical in
/-- The unordered pairs of points of `P` with the distance `r`. -/
def distPairs (P : Finset ℝ²) (r : ℝ) : Finset (Sym2 ℝ²) :=
  {z ∈ P.sym2 | Sym2.lift ⟨dist, dist_comm⟩ z = r}

theorem mk_mem_distPairs {P : Finset ℝ²} {x y : ℝ²} :
    s(x, y) ∈ distPairs P r ↔ x ∈ P ∧ y ∈ P ∧ dist x y = r := by
  classical
  rw [distPairs, mem_filter, mk_mem_sym2_iff, and_assoc]
  rfl

/-- **The theorem of Spencer, Szemerédi and Trotter on unit distances** (*Unit distances in the
Euclidean plane*, 1984), with an explicit constant: among `n` points in the plane at most
`2^(5/3) n^(4/3) + 6 n` unordered pairs have a given distance `r > 0`. -/
theorem card_distPairs_le (P : Finset ℝ²) (hr : 0 < r) :
    (#(distPairs P r) : ℝ) ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * (#P : ℝ) ^ (4 / 3 : ℝ) + 6 * #P := by
  classical
  have h := card_incidences_curves_le euclideanPlaneHomeomorph
    (fun c : P => continuous_halfCircle r c) (fun c => injective_halfCircle hr c)
    (meetAtMostOnce_halfCircle hr P) P
  rw [Fintype.card_coe, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    show ((2 : ℕ) : ℝ) * (2 / 3) = 4 / 3 by norm_num] at h
  set A : Finset (ℝ² × ℝ²) := {q ∈ P ×ˢ P | dist q.1 q.2 = r ∧ q.2 1 < q.1 1} with hA
  set B : Finset (ℝ² × ℝ²) :=
    {q ∈ P ×ˢ P | dist q.1 q.2 = r ∧ q.2 1 = q.1 1 ∧ q.2 0 < q.1 0} with hB
  have h1 : #A = ∑ c : P, #{x ∈ P | x ∈ Set.range (halfCircle r c)} := by
    rw [sum_coe_sort P fun c => #{x ∈ P | x ∈ Set.range (halfCircle r c)}, hA]
    simp_rw [card_filter, mem_range_halfCircle hr]
    rw [sum_product_right]
  have h2 : #B ≤ #P := by
    refine card_le_card_of_injOn Prod.snd (fun q hq => (mem_product.1 (mem_filter.1 hq).1).2) ?_
    rintro ⟨x, c⟩ hq ⟨x', c'⟩ hq' (rfl : c = c')
    obtain ⟨-, hx, hx1, hx0⟩ := mem_filter.1 hq
    obtain ⟨-, hx', hx1', hx0'⟩ := mem_filter.1 hq'
    simp only at hx hx1 hx0 hx' hx1' hx0'
    rw [dist_eq_iff_sq hr.le] at hx hx'
    have h3 : x 1 = x' 1 := hx1.symm.trans hx1'
    have h4 : x 0 - c 0 = x' 0 - c 0 := by
      have : (x 0 - c 0) ^ 2 = (x' 0 - c 0) ^ 2 := by
        rw [h3] at hx
        linarith
      exact (sq_eq_sq₀ (sub_nonneg.2 hx0.le) (sub_nonneg.2 hx0'.le)).1 this
    refine Prod.ext (PiLp.ext fun i => ?_) rfl
    fin_cases i
    · exact sub_left_injective h4
    · exact h3
  have h3 : distPairs P r ⊆ (A ∪ B).image fun q => s(q.1, q.2) := by
    intro z hz
    induction z using Sym2.ind with | _ x y => ?_
    obtain ⟨hx, hy, hxy⟩ := mk_mem_distPairs.1 hz
    have key {x y : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (hxy : dist x y = r)
        (h : y 1 < x 1 ∨ y 1 = x 1 ∧ y 0 < x 0) :
        s(x, y) ∈ (A ∪ B).image fun q => s(q.1, q.2) :=
      mem_image.2 ⟨(x, y), h.elim
        (fun h => mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy, h⟩))
        fun h => mem_union_right _ (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy, h⟩), rfl⟩
    rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
    · exact key hx hy hxy (Or.inl h1)
    · rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0
      · exact key hx hy hxy (Or.inr ⟨h1, h0⟩)
      · rw [dist_eq_iff_sq hr.le, h0, h1, sub_self, sub_self] at hxy
        nlinarith [pow_pos hr 2]
      · rw [Sym2.eq_swap]
        exact key hy hx (dist_comm x y ▸ hxy) (Or.inr ⟨h1.symm, h0⟩)
    · rw [Sym2.eq_swap]
      exact key hy hx (dist_comm x y ▸ hxy) (Or.inl h1)
  have h4 : #(distPairs P r) ≤ #A + #B :=
    (card_le_card h3).trans (card_image_le.trans (card_union_le A B))
  have h5 : (#(distPairs P r) : ℝ) ≤ #A + #P := by
    exact_mod_cast h4.trans (Nat.add_le_add_left h2 _)
  rw [← h1] at h
  linarith

/-- The distances between different points of `P`. -/
def distances (P : Finset ℝ²) : Finset ℝ :=
  P.offDiag.image fun q => dist q.1 q.2

/-- **Distinct distances**: a set of `n` points in the plane has at least
`(n - 1) / (2^(8/3) n^(1/3) + 12)` different distances, hence at least a constant times `n^(2/3)`.
The exponent is that of L. Moser, *On the different distances determined by n points* (1952). -/
theorem card_sub_one_le_card_distances_mul (P : Finset ℝ²) :
    (#P : ℝ) - 1 ≤
      #(distances P) * ((2 : ℝ) ^ (8 / 3 : ℝ) * (#P : ℝ) ^ (1 / 3 : ℝ) + 12) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · refine le_trans ?_ (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    simp
  have hP0 : (0 : ℝ) < #P := by exact_mod_cast hP.card_pos
  set b : ℝ := (2 : ℝ) ^ (5 / 3 : ℝ) * (#P : ℝ) ^ (4 / 3 : ℝ) + 6 * #P with hb
  have h1 (d : ℝ) (hd : d ∈ distances P) : (#{q ∈ P.offDiag | dist q.1 q.2 = d} : ℝ) ≤ 2 * b := by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hd
    have hpos : 0 < dist q.1 q.2 := dist_pos.2 (mem_offDiag.1 hq).2.2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (card_distPairs_le P hpos) zero_le_two)
    have : #{q' ∈ P.offDiag | dist q'.1 q'.2 = dist q.1 q.2} ≤
        2 * #(distPairs P (dist q.1 q.2)) := by
      refine card_le_mul_card_image_of_maps_to (f := fun q' => s(q'.1, q'.2)) (fun q' hq' => ?_) 2
        fun z _ => ?_
      · obtain ⟨hq', h⟩ := mem_filter.1 hq'
        obtain ⟨h1, h2, -⟩ := mem_offDiag.1 hq'
        exact mk_mem_distPairs.2 ⟨h1, h2, h⟩
      · induction z using Sym2.ind with | _ x y => ?_
        refine (card_le_card (t := {(x, y), (y, x)}) fun q' hq' => ?_).trans card_le_two
        have := (mem_filter.1 hq').2
        rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
        · exact mem_insert_of_mem (mem_singleton.2 (Prod.ext h1 h2))
    exact_mod_cast this
  have h2 : (#P.offDiag : ℝ) ≤ #(distances P) * (2 * b) := by
    rw [card_eq_sum_card_image (fun q : ℝ² × ℝ² => dist q.1 q.2) P.offDiag, Nat.cast_sum,
      ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ h1
  have h3 : (#P.offDiag : ℝ) = #P * (#P - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  have h4 : 2 * b = #P * ((2 : ℝ) ^ (8 / 3 : ℝ) * (#P : ℝ) ^ (1 / 3 : ℝ) + 12) := by
    have e1 : (2 : ℝ) ^ (8 / 3 : ℝ) = 2 * 2 ^ (5 / 3 : ℝ) := by
      rw [show (8 / 3 : ℝ) = 1 + 5 / 3 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    have e2 : (#P : ℝ) ^ (4 / 3 : ℝ) = #P * (#P : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hP0, Real.rpow_one]
    rw [hb, e1, e2]
    ring
  rw [h3, h4] at h2
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) hP0
  ring

end TopComb.Incidences

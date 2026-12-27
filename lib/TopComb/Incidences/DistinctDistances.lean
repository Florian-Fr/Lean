module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.PerpBisector
public import TopComb.Incidences.CircleArcs
public import TopComb.Incidences.MaximumUnitDistances
public import TopComb.Incidences.RichLineIncidences

@[expose] public section

/-!
# Distinct distances in the plane

Among any `n ≥ 2` points in the plane there are at least `n^(4/5) / 256` different distances. This
is a theorem of L. A. Székely.

* `TopComb.Incidences.card_pow_four_le_card_distances`: `n⁴ ≤ 2⁴⁰ t⁵` for the number `t` of
  different distances of `n ≥ 2` points.
* `TopComb.Incidences.rpow_le_card_distances`, `TopComb.Incidences.rpow_le_minDistances`: hence
  `n^(4/5) / 256 ≤ t`, and the same bound for the least number `g(n)` of distances.

For the proof, let `P` be the set of points and draw around every point of `P` the `t` circles whose
radii are the distances. The arcs between consecutive points of `P` on these circles are the edges
of a multigraph with `n` vertices and at least `n (n - 1) - 2 n t` edges
(`TopComb.Incidences.card_mul_le_card_circleEdge_add`), and at most `2 C(n t, 2)` pairs of edges
cross. If two points are joined by `k` edges, then their perpendicular bisector contains the `k`
centers. Lines with at least `k` points of `P` have at most `256 n² / k² + 8 n` incidences with `P`,
and for a center `p` and a line through `p` at most `2 t` arcs around `p` have this line as the
bisector of their ends. So there are few edges of multiplicity at least `k`
(`TopComb.Incidences.card_richCircleEdge_le`). For `k` of order `√t` they are deleted, and the
crossing lemma for multigraphs applies to the remaining edges.

The leftmost point of a circle is removed, and only arcs of the remaining open curve are used as
edges. So two points are joined by at most one arc of each circle, and circles with one or two
points need no separate treatment.

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Proposition 4.4.1.
-/

noncomputable section

open Finset Module

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem distances_pos {P : Finset ℝ²} {d : ℝ} (hd : d ∈ distances P) : 0 < d := by
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hd
  exact dist_pos.2 (mem_offDiag.1 hq).2.2

/-- The circle around the point `k.1` of `P` whose radius is the distance `k.2` of two points of
`P`, with its parametrization. -/
def distanceCircle (P : Finset ℝ²) (k : ↥(P ×ˢ distances P)) : ℝ → ℝ² :=
  circleCurve k.1.1 k.1.2

variable {P : Finset ℝ²}

theorem radius_pos (k : ↥(P ×ˢ distances P)) : 0 < k.1.2 :=
  distances_pos (mem_product.1 k.2).2

theorem injective_distanceCircle (k : ↥(P ×ˢ distances P)) :
    Function.Injective (distanceCircle P k) :=
  injective_circleCurve _ (radius_pos k).ne'

theorem continuous_distanceCircle (k : ↥(P ×ˢ distances P)) : Continuous (distanceCircle P k) :=
  continuous_circleCurve _ _

theorem dist_distanceCircle (k : ↥(P ×ˢ distances P)) (t : ℝ) :
    dist (distanceCircle P k t) k.1.1 = k.1.2 :=
  dist_circleCurve (radius_pos k).le t

variable (P) in
/-- **The arcs of the circles around the points of `P`** between consecutive points of `P`: the
edges of a multigraph with the vertex set `P`. The radii of the circles are the distances of points
of `P`, and every circle is cut open at its leftmost point, which is removed. -/
abbrev CircleEdge : Type :=
  CurveEdge (injective_distanceCircle (P := P)) P

namespace CircleEdge

/-- The center of the circle of an edge. -/
def center (e : CircleEdge P) : ℝ² := e.1.1.1

/-- The perpendicular bisector of the ends of an edge. -/
def bisector (e : CircleEdge P) : AffineSubspace ℝ ℝ² :=
  AffineSubspace.perpBisector (distanceCircle P e.1 e.fst) (distanceCircle P e.1 e.snd)

theorem center_mem (e : CircleEdge P) : e.center ∈ P :=
  (mem_product.1 e.1.2).1

theorem fst_ne_snd (e : CircleEdge P) :
    distanceCircle P e.1 e.fst ≠ distanceCircle P e.1 e.snd :=
  (injective_distanceCircle e.1).ne e.fst_lt_snd.ne

theorem center_mem_bisector (e : CircleEdge P) : e.center ∈ e.bisector := by
  rw [bisector, AffineSubspace.mem_perpBisector_iff_dist_eq', center, dist_distanceCircle,
    dist_distanceCircle]

theorem finrank_direction_bisector (e : CircleEdge P) : finrank ℝ e.bisector.direction = 1 := by
  have : Fact (finrank ℝ ℝ² = 1 + 1) := ⟨by simp⟩
  rw [bisector, AffineSubspace.direction_perpBisector]
  exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.2 e.fst_ne_snd.symm)

/-- Edges with the same ends have the same bisector. -/
theorem bisector_eq_of_ends_eq {e e' : CircleEdge P} (h : e.ends = e'.ends) :
    e.bisector = e'.bisector := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact congrArg₂ AffineSubspace.perpBisector (congrArg Subtype.val h1) (congrArg Subtype.val h2)
  · exact (congrArg₂ AffineSubspace.perpBisector (congrArg Subtype.val h1)
      (congrArg Subtype.val h2)).trans (AffineSubspace.perpBisector_comm _ _)

/-- An arc meets the perpendicular bisector of its ends. -/
theorem exists_mem_bisector (e : CircleEdge P) :
    ∃ t ∈ Set.Ioo e.fst e.snd, distanceCircle P e.1 t ∈ e.bisector := by
  set x := distanceCircle P e.1 e.fst with hx
  set y := distanceCircle P e.1 e.snd with hy
  have hxy : 0 < dist x y := dist_pos.2 e.fst_ne_snd
  let f : ℝ → ℝ := fun t => dist (distanceCircle P e.1 t) x - dist (distanceCircle P e.1 t) y
  have hf : Continuous f := by
    have := continuous_distanceCircle e.1
    fun_prop
  have h0 : f e.fst < 0 := by
    change dist x x - dist x y < 0
    rw [dist_self]
    linarith
  have h1 : 0 < f e.snd := by
    change 0 < dist y x - dist y y
    rw [dist_self, dist_comm]
    linarith
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo e.fst_lt_snd.le hf.continuousOn ⟨h0, h1⟩
  exact ⟨t, ht, AffineSubspace.mem_perpBisector_iff_dist_eq.2 (sub_eq_zero.1 h)⟩

/-- On one circle at most two arcs have a given line as the bisector of their ends. -/
theorem card_filter_le_two [Fintype (CircleEdge P)]
    (k : ↥(P ×ˢ distances P)) (ℓ : AffineSubspace ℝ ℝ²)
    [DecidablePred fun e : CircleEdge P => e.1 = k ∧ e.bisector = ℓ] :
    #{e : CircleEdge P | e.1 = k ∧ e.bisector = ℓ} ≤ 2 := by
  rcases (univ.filter fun e : CircleEdge P => e.1 = k ∧ e.bisector = ℓ).eq_empty_or_nonempty
    with h0 | ⟨e₀, he₀⟩
  · simp [h0]
  have hℓ : finrank ℝ ℓ.direction = 1 := (mem_filter.1 he₀).2.2 ▸ e₀.finrank_direction_bisector
  choose t ht htb using exists_mem_bisector (P := P)
  have h1 := encard_line_inter_sphere_le_two hℓ k.1.1 k.1.2
  have h2 : ((univ.filter fun e : CircleEdge P => e.1 = k ∧ e.bisector = ℓ : Finset _) :
      Set (CircleEdge P)).encard ≤ ((ℓ : Set ℝ²) ∩ Metric.sphere k.1.1 k.1.2).encard := by
    refine Set.encard_le_encard_of_injOn (f := fun e => distanceCircle P e.1 (t e)) ?_ ?_
    · intro e he
      obtain ⟨-, rfl, rfl⟩ := mem_filter.1 (mem_coe.1 he)
      exact ⟨htb e, dist_distanceCircle _ _⟩
    · intro e he e' he' h
      obtain ⟨-, h1, -⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨-, h1', -⟩ := mem_filter.1 (mem_coe.1 he')
      have h2 : e.1 = e'.1 := h1.trans h1'.symm
      have h3 : distanceCircle P e.1 (t e) = distanceCircle P e'.1 (t e') := h
      rw [← h2] at h3
      exact CurveEdge.eq_of_mem h2 (ht e) (injective_distanceCircle _ h3 ▸ ht e')
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2.trans h1

end CircleEdge

/-- **The number of arcs**: for `n` points with `t` different distances there are at least
`n (n - 1) - 2 n t` arcs. -/
theorem card_mul_le_card_circleEdge_add (P : Finset ℝ²) :
    #P * (#P - 1) ≤ Nat.card (CircleEdge P) + 2 * (#P * #(distances P)) := by
  classical
  have h1 := sum_card_sub_one_le (hγ := injective_distanceCircle (P := P)) (P := P)
  have h2 : #P * (#P - 1) = ∑ k ∈ P ×ˢ distances P, #{q ∈ P.offDiag | (q.1, dist q.1 q.2) = k} := by
    rw [← card_eq_sum_card_fiberwise, offDiag_card, Nat.mul_sub_one]
    exact fun q hq => mem_product.2 ⟨(mem_offDiag.1 hq).1, mem_image_of_mem _ hq⟩
  have h3 (k : ↥(P ×ˢ distances P)) : #{q ∈ P.offDiag | (q.1, dist q.1 q.2) = k.1} ≤
      (#{x ∈ P | x ∈ Set.range (distanceCircle P k)} - 1) + 2 := by
    have h4 : #{q ∈ P.offDiag | (q.1, dist q.1 q.2) = k.1} ≤
        #(insert !₂[k.1.1 0 - k.1.2, k.1.1 1]
          {x ∈ P | x ∈ Set.range (distanceCircle P k)}) := by
      refine card_le_card_of_injOn Prod.snd (fun q hq => ?_) fun q hq q' hq' h => ?_
      · obtain ⟨hq, h⟩ := mem_filter.1 (mem_coe.1 hq)
        by_cases hne : q.2 = !₂[k.1.1 0 - k.1.2, k.1.1 1]
        · exact mem_coe.2 (mem_insert.2 (Or.inl hne))
        · refine mem_coe.2 (mem_insert_of_mem (mem_filter.2 ⟨(mem_offDiag.1 hq).2.1,
            mem_range_circleCurve ?_ hne⟩))
          rw [← h, dist_comm]
      · have h5 := congrArg Prod.fst (mem_filter.1 (mem_coe.1 hq)).2
        have h6 := congrArg Prod.fst (mem_filter.1 (mem_coe.1 hq')).2
        exact Prod.ext (h5.trans h6.symm) h
    refine h4.trans ((card_insert_le _ _).trans ?_)
    omega
  rw [h2, ← sum_coe_sort]
  refine (sum_le_sum fun k _ => h3 k).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, card_product, smul_eq_mul,
    mul_comm _ 2]
  exact Nat.add_le_add_right h1 _

/-- **The number of crossings**: at most `2 C(n t, 2)` pairs of the arcs cross. -/
theorem ncard_crossingPairs_circleEdge_le (P : Finset ℝ²) :
    (curveDrawing (hγ := injective_distanceCircle (P := P)) (P := P)
      continuous_distanceCircle).crossingPairs.ncard ≤
        2 * (#P * #(distances P)).choose 2 := by
  refine (ncard_crossingPairs_curveDrawing_le_mul (s := 2) continuous_distanceCircle
    fun k k' h => encard_range_circleCurve_inter_le_two (radius_pos k).le (radius_pos k').le
      fun h' => h (Subtype.ext h')).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_product]

open scoped Classical in
/-- **Arcs with the same ends**: their number is at most the number of the points of `P` on the
bisector of the ends. -/
theorem ncard_preimage_ends_le (e₀ : CircleEdge P) :
    (CurveEdge.ends ⁻¹' {e₀.ends} : Set (CircleEdge P)).ncard ≤ #{x ∈ P | x ∈ e₀.bisector} := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn CircleEdge.center (fun e he => ?_) (fun e he e' he' h => ?_)
    (Finset.finite_toSet _)
  · exact mem_coe.2 (mem_filter.2 ⟨e.center_mem,
      CircleEdge.bisector_eq_of_ends_eq (Set.mem_singleton_iff.1 he) ▸ e.center_mem_bisector⟩)
  · have h1 : e.ends = e'.ends := Eq.trans he (Eq.symm he')
    refine CurveEdge.eq_of_ends_eq (Subtype.ext (Prod.ext h ?_)) h1
    -- the common end determines the radius
    have h2 : (⟨_, e.fst_mem⟩ : P) ∈ e'.ends := h1 ▸ Sym2.mem_mk_left _ _
    obtain ⟨t, ht⟩ := CurveEdge.mem_range_of_mem_ends h2
    have h3 := dist_distanceCircle e'.1 t
    have h4 := dist_distanceCircle e.1 e.fst
    have ht : distanceCircle P e'.1 t = distanceCircle P e.1 e.fst := ht
    have h : e.1.1.1 = e'.1.1.1 := h
    rw [ht, ← h] at h3
    exact h4.symm.trans h3

open scoped Classical in
/-- **Arcs whose ends have a bisector with many points**: if `r` is the number of the arcs for which
the bisector of the ends contains at least `k ≥ 2` points of `P`, then `r ≤ 16 n t` or
`k² r ≤ 512 n² t`. -/
theorem card_richCircleEdge_le (P : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    Nat.card {e : CircleEdge P // k ≤ #{x ∈ P | x ∈ e.bisector}} ≤ 16 * #P * #(distances P) ∨
      k ^ 2 * Nat.card {e : CircleEdge P // k ≤ #{x ∈ P | x ∈ e.bisector}} ≤
        512 * #P ^ 2 * #(distances P) := by
  have := Fintype.ofFinite (CircleEdge P)
  set R : Finset (CircleEdge P) := {e | k ≤ #{x ∈ P | x ∈ e.bisector}} with hR
  have hRc : Nat.card {e : CircleEdge P // k ≤ #{x ∈ P | x ∈ e.bisector}} = #R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set L := R.image CircleEdge.bisector with hL
  set A := {q ∈ P ×ˢ L | q.1 ∈ q.2} with hA
  have h1 : #R ≤ 2 * #(A ×ˢ distances P) := by
    refine card_le_mul_card_image_of_maps_to
      (f := fun e : CircleEdge P => ((e.center, e.bisector), e.1.1.2)) (fun e he => ?_) 2
      fun b _ => ?_
    · exact mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨e.center_mem, mem_image_of_mem _ he⟩,
        e.center_mem_bisector⟩, (mem_product.1 e.1.2).2⟩
    · by_cases hb : (b.1.1, b.2) ∈ P ×ˢ distances P
      · refine (card_le_card fun e he => ?_).trans
          (CircleEdge.card_filter_le_two ⟨_, hb⟩ b.1.2)
        obtain ⟨-, rfl⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨mem_univ _, rfl, rfl⟩
      · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ h => hb ?_)).trans_le zero_le_two
        rw [← h]
        exact e.1.2
  have h2 := card_incidences_le_of_forall_le P L (fun ℓ hℓ => by
    obtain ⟨e, -, rfl⟩ := mem_image.1 hℓ
    exact e.finrank_direction_bisector) hk fun ℓ hℓ => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 hℓ
      exact (mem_filter.1 he).2
  rw [card_product] at h1
  rw [hRc]
  refine h2.imp (fun h => ?_) fun h => ?_
  · calc #R ≤ 2 * (#A * #(distances P)) := h1
      _ ≤ 2 * (8 * #P * #(distances P)) := by gcongr
      _ = _ := by ring
  · calc k ^ 2 * #R ≤ k ^ 2 * (2 * (#A * #(distances P))) := Nat.mul_le_mul_left _ h1
      _ = 2 * (k ^ 2 * #A) * #(distances P) := by ring
      _ ≤ 2 * (256 * #P ^ 2) * #(distances P) := by gcongr
      _ = _ := by ring

open scoped Classical in
/-- **The remaining arcs**: if `s` is the number of the arcs for which the bisector of the ends
contains less than `k` of the `n` points, then `s ≤ 4 k n` or `s³ ≤ 64 k n⁴ t²`. -/
theorem card_poorCircleEdge_le (P : Finset ℝ²) (k : ℕ) :
    Nat.card {e : CircleEdge P // ¬ k ≤ #{x ∈ P | x ∈ e.bisector}} ≤ 4 * k * #P ∨
      Nat.card {e : CircleEdge P // ¬ k ≤ #{x ∈ P | x ∈ e.bisector}} ^ 3 ≤
        64 * k * #P ^ 4 * #(distances P) ^ 2 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  set F := {e : CircleEdge P // ¬ k ≤ #{x ∈ P | x ∈ e.bisector}} with hF
  let D := curveDrawing (hγ := injective_distanceCircle (P := P)) (P := P) continuous_distanceCircle
  let D' : CrossingDrawing (fun e : F => e.1.ends) ℝ² :=
    D.restrict id Subtype.val Function.injective_id fun e => by rw [Sym2.map_id]; rfl
  have h1 := D'.card_pow_three_le_independentPairs_of_multiplicity euclideanPlaneHomeomorph
    (fun e => e.1.not_isDiag_ends) (m := k) (fun z => ?_) (by simpa using (not_le.1 h).le)
  · rw [Nat.card_eq_fintype_card (α := P), Fintype.card_coe] at h1
    have h2 : D'.independentPairs.ncard ≤ D.crossingPairs.ncard := by
      refine (Set.ncard_le_ncard CrossingDrawing.independentPairs_subset (Set.toFinite _)).trans ?_
      rw [CrossingDrawing.crossingPairs_restrict _ Subtype.val_injective]
      exact Set.ncard_le_ncard_of_injOn _ (fun z hz => hz)
        (Sym2.map.injective Subtype.val_injective).injOn (Set.toFinite _)
    have h3 : 2 * (#P * #(distances P)).choose 2 ≤ (#P * #(distances P)) ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc _ ≤ 64 * k * #P ^ 2 * D'.independentPairs.ncard := h1
      _ ≤ 64 * k * #P ^ 2 * (#P * #(distances P)) ^ 2 :=
        Nat.mul_le_mul_left _ (h2.trans ((ncard_crossingPairs_circleEdge_le P).trans h3))
      _ = _ := by ring
  · -- the multiplicity is less than `k`
    rcases ((fun e : F => e.1.ends) ⁻¹' {z}).eq_empty_or_nonempty with h0 | ⟨e₀, rfl⟩
    · simp [h0]
    · refine le_trans ?_ ((ncard_preimage_ends_le e₀.1).trans (not_le.1 e₀.2).le)
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun e he => he) Subtype.val_injective.injOn
        (Set.toFinite _)

/-- **Distinct distances in the plane** (L. A. Székely, *Crossing numbers and hard Erdős problems in
discrete geometry*, 1997), for natural numbers: if `n ≥ 2` points in the plane have `t` different
distances, then `n⁴ ≤ 2⁴⁰ t⁵`. -/
theorem card_pow_four_le_card_distances (hP : 2 ≤ #P) :
    #P ^ 4 ≤ 2 ^ 40 * #(distances P) ^ 5 := by
  classical
  have ht : 0 < #(distances P) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hP
    exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_offDiag.2 ⟨hx, hy, hxy⟩ : (x, y) ∈ P.offDiag)⟩
  have h1 := card_mul_le_card_circleEdge_add P
  obtain ⟨s, hs1, hs2⟩ : ∃ s, #(distances P) ≤ s ^ 2 ∧ s ^ 2 ≤ 4 * #(distances P) := by
    have h2 := Nat.sqrt_le' #(distances P)
    have h3 := Nat.lt_succ_sqrt' #(distances P)
    have h4 := Nat.sqrt_pos.2 ht
    refine ⟨(#(distances P)).sqrt + 1, h3.le, ?_⟩
    nlinarith
  have hs0 : 0 < s := by
    rcases s.eq_zero_or_pos with rfl | h
    · exact absurd (ht.trans_le hs1) (by simp)
    · exact h
  have h2 := card_richCircleEdge_le P (k := 64 * s) (by omega)
  have h3 := card_poorCircleEdge_le P (64 * s)
  have h4 := Nat.card_congr
    (Equiv.sumCompl fun e : CircleEdge P => 64 * s ≤ #{x ∈ P | x ∈ e.bisector})
  rw [Nat.card_sum] at h4
  generalize Nat.card {e : CircleEdge P // 64 * s ≤ #{x ∈ P | x ∈ e.bisector}} = a at *
  generalize Nat.card {e : CircleEdge P // ¬ 64 * s ≤ #{x ∈ P | x ∈ e.bisector}} = b at *
  generalize Nat.card (CircleEdge P) = m at *
  generalize #(distances P) = t at *
  generalize #P = n at *
  have h0 : n ≤ n ^ 2 := by nlinarith
  rw [Nat.mul_sub_one, ← sq] at h1
  rcases le_or_gt n (256 * t) with h5 | h5
  · calc n ^ 4 ≤ (256 * t) ^ 4 := Nat.pow_le_pow_left h5 4
      _ = 2 ^ 32 * t ^ 4 := by ring
      _ ≤ 2 ^ 40 * t ^ 5 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right ht (by norm_num))
  have h6 : 256 * (n * t) ≤ n ^ 2 := by nlinarith
  have h7 : 256 * n ≤ n ^ 2 := by nlinarith
  -- the edges of large multiplicity
  have ha : 8 * a ≤ 128 * (n * t) + n ^ 2 := by
    rcases h2 with h | h
    · nlinarith
    · have h8 : s ^ 2 * (8 * a) ≤ s ^ 2 * n ^ 2 := by nlinarith [Nat.mul_le_mul_left (n ^ 2) hs1]
      exact (Nat.le_of_mul_le_mul_left h8 (by positivity)).trans (Nat.le_add_left _ _)
  have hb : n ^ 2 ≤ 2 * b := by omega
  rcases h3 with h | h
  · have h8 : n ≤ 512 * s := by
      have h9 : n * n ≤ n * (512 * s) := by linarith
      exact Nat.le_of_mul_le_mul_left h9 (by omega)
    have h9 : n ^ 2 ≤ 2 ^ 20 * t := by
      calc n ^ 2 ≤ (512 * s) ^ 2 := Nat.pow_le_pow_left h8 2
        _ = 2 ^ 18 * s ^ 2 := by ring
        _ ≤ 2 ^ 18 * (4 * t) := Nat.mul_le_mul_left _ hs2
        _ = _ := by ring
    calc n ^ 4 = (n ^ 2) ^ 2 := by ring
      _ ≤ (2 ^ 20 * t) ^ 2 := Nat.pow_le_pow_left h9 2
      _ = 2 ^ 40 * t ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by norm_num))
  · have h8 : n ^ 2 ≤ 2 ^ 15 * s * t ^ 2 := by
      have h9 : n ^ 4 * n ^ 2 ≤ n ^ 4 * (2 ^ 15 * s * t ^ 2) := by
        calc n ^ 4 * n ^ 2 = (n ^ 2) ^ 3 := by ring
          _ ≤ (2 * b) ^ 3 := Nat.pow_le_pow_left hb 3
          _ = 8 * b ^ 3 := by ring
          _ ≤ 8 * (64 * (64 * s) * n ^ 4 * t ^ 2) := Nat.mul_le_mul_left _ h
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left h9 (by positivity)
    calc n ^ 4 = (n ^ 2) ^ 2 := by ring
      _ ≤ (2 ^ 15 * s * t ^ 2) ^ 2 := Nat.pow_le_pow_left h8 2
      _ = 2 ^ 30 * s ^ 2 * t ^ 4 := by ring
      _ ≤ 2 ^ 30 * (4 * t) * t ^ 4 := by gcongr
      _ = 2 ^ 32 * t ^ 5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

/-- **Distinct distances in the plane** (L. A. Székely, *Crossing numbers and hard Erdős problems in
discrete geometry*, 1997; J. Matoušek, *Lectures on Discrete Geometry*, Proposition 4.4.1): any
`n ≥ 2` points in the plane have at least `n^(4/5) / 256` different distances. -/
theorem rpow_le_card_distances (hP : 2 ≤ #P) :
    (#P : ℝ) ^ (4 / 5 : ℝ) / 256 ≤ #(distances P) := by
  have h : (#P : ℝ) ^ 4 ≤ 2 ^ 40 * (#(distances P) : ℝ) ^ 5 := by
    exact_mod_cast card_pow_four_le_card_distances hP
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_pow]
  norm_num
  norm_num at h
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) #(distances P)) 5]

/-- **The least number of distances** of `n ≥ 2` points in the plane is at least
`n^(4/5) / 256`. -/
theorem rpow_le_minDistances {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (4 / 5 : ℝ) / 256 ≤ minDistances n := by
  obtain ⟨P, rfl, h⟩ := exists_card_distances_eq_minDistances n
  exact h ▸ rpow_le_card_distances hn

end TopComb.Incidences

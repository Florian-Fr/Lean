module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.Order.Field
import TopComb.KSets.SegmentCrossings

/-!
# Crossings in the star of a point

A star consists of triangles `o, u, v` with a common vertex `o` in space. Points are described by
coordinates `(a, b, c)` with the origin `o`; the number `a` is the height. Two triangles of the star
cross if the cones over their sides opposite to `o` have a common point in the relative interiors.

The plane `a = -1` below `o` meets the cone over a side `u v` in a segment if `u` and `v` are below
`o`, and in a ray if one of them is below and the other one is above `o`. In the coordinates `(b,
c)` the segments and rays have slopes. Let `σ` be a number that divides the slopes of the rays to
the right into halves. The segments and rays are divided into flat and steep ones by `σ`. If the
star has the property of balance, for example by the interleaving lemma for halving triangles, then
at each vertex `w` the numbers of the flat segments to the left and to the right differ by at most
one, and so do the numbers of the steep ones: this follows from the balance for the two planes
through `o` and `w` that are vertical or have the slope `σ`. So the bound of
`TopComb.KSets.SegmentCrossings` can be applied. Every flat ray to the right and every steep ray to
the right contribute one crossing, up to a small term.

## Main definitions

* `TopComb.KSets.minor`, `TopComb.KSets.planeSlope`: determinants, and the slope of the plane of a
  triangle.
* `TopComb.KSets.ConesCross`, `TopComb.KSets.starCrossings`: the crossings in a star.
* `TopComb.KSets.IsGenericStar`: a generic star with the property of balance.

## Main results

* `TopComb.KSets.exists_median`: a number that divides a finite set into halves.
* `TopComb.KSets.IsGenericStar.sq_le`: **a lower bound for the number of crossings in a star**.

## References

* M. Sharir, S. Smorodinsky, G. Tardos, *An improved bound for k-sets in three dimensions*, Discrete
  Comput. Geom. 26 (2001), 195–204.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

@[expose] public section

open Finset

namespace TopComb.KSets

variable {ι : Type*} {a b c : ι → ℝ} {o : ι} {G : ι → ι → Prop}

/-- The determinant of the values of two functions at two indices. -/
def minor (f g : ι → ℝ) (u v : ι) : ℝ := f u * g v - f v * g u

/-- The slope of the plane that is spanned by the vectors with the indices `u`, `v`: this is the
number `s` in the equation `c = s b - k a` of the plane. -/
noncomputable def planeSlope (a b c : ι → ℝ) (u v : ι) : ℝ := minor c a u v / minor b a u v

/-- **Crossing cones**: the cones over the segments from `e.1` to `e.2` and from `e'.1` to `e'.2`
have a common point in their relative interiors. -/
def ConesCross (a b c : ι → ℝ) (e e' : ι × ι) : Prop :=
  ∃ x > 0, ∃ y > 0, ∃ x' > 0, ∃ y' > 0, x * a e.1 + y * a e.2 = x' * a e'.1 + y' * a e'.2 ∧
    x * b e.1 + y * b e.2 = x' * b e'.1 + y' * b e'.2 ∧
    x * c e.1 + y * c e.2 = x' * c e'.1 + y' * c e'.2

/-- **The crossings in a star**: the pairs of triangles `o, u, v` and `o, u', v'` whose cones cross.
The pairs are ordered by the slopes, and the vertices of each triangle by the sign of the
determinant. -/
def starCrossings (a b c : ι → ℝ) (G : ι → ι → Prop) : Set ((ι × ι) × (ι × ι)) :=
  {e | (G e.1.1 e.1.2 ∧ 0 < minor b a e.1.1 e.1.2) ∧ (G e.2.1 e.2.2 ∧ 0 < minor b a e.2.1 e.2.2) ∧
    planeSlope a b c e.1.1 e.1.2 < planeSlope a b c e.2.1 e.2.2 ∧ ConesCross a b c e.1 e.2}

/-- **A generic star with the interleaving property.** The vectors `(a u, b u, c u)` are the points
of a finite family relative to the point with the index `o`, in generic coordinates. The relation
`G u v` means that the triangle `o, u, v` belongs to a given set of triangles. For every plane
through `o` and `w` that contains no other point, the numbers of these triangles `o, w, v` on the
two sides of the plane differ by one. -/
structure IsGenericStar [Fintype ι] (a b c : ι → ℝ) (o : ι) (G : ι → ι → Prop) : Prop where
  a_zero : a o = 0
  b_zero : b o = 0
  c_zero : c o = 0
  a_ne : ∀ u ≠ o, a u ≠ 0
  minor_ne : ∀ u ≠ o, ∀ v ≠ o, u ≠ v → minor b a u v ≠ 0
  notMem_plane : ∀ u ≠ o, ∀ v ≠ o, ∀ w ≠ o, u ≠ v → w ≠ u → w ≠ v →
    c w * minor b a u v ≠ b w * minor c a u v - a w * minor c b u v
  slope_inj : ∀ u ≠ o, ∀ v ≠ o, ∀ u' ≠ o, ∀ v' ≠ o, u ≠ v → u' ≠ v' →
    planeSlope a b c u v = planeSlope a b c u' v' → u = u' ∧ v = v' ∨ u = v' ∧ v = u'
  symm : ∀ u v, G u v → G v u
  ne : ∀ u v, G u v → u ≠ o ∧ v ≠ o ∧ u ≠ v
  balance : ∀ w ≠ o, ∀ x y z : ℝ, x * a w + y * b w + z * c w = 0 →
    (∀ v ≠ o, v ≠ w → x * a v + y * b v + z * c v ≠ 0) →
    {v | G w v ∧ 0 < x * a v + y * b v + z * c v}.ncard ≤
      {v | G w v ∧ x * a v + y * b v + z * c v < 0}.ncard + 1

theorem minor_swap (f g : ι → ℝ) (u v : ι) : minor f g v u = -minor f g u v := by
  unfold minor
  ring

theorem planeSlope_comm (a b c : ι → ℝ) (u v : ι) :
    planeSlope a b c v u = planeSlope a b c u v := by
  rw [planeSlope, minor_swap, minor_swap b, neg_div_neg_eq, planeSlope]

/-! ### A number that divides a finite set into halves -/

/-- For a finite set `S` and a finite set `A` of real numbers there is a number `σ`, not in `A`,
such that `⌊#S / 2⌋` elements of `S` are smaller and all other elements are larger. -/
theorem exists_median (S A : Finset ℝ) : ∃ σ : ℝ, σ ∉ A ∧
    #S ^ 2 ≤ 4 * (#{r ∈ S | r < σ} * #{r ∈ S | σ < r}) + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain ⟨σ, hσ⟩ := A.bddAbove
    exact ⟨σ + 1, fun h => by linarith [hσ (mem_coe.2 h)], by simp⟩
  have hj : #S / 2 < #S := Nat.div_lt_self (card_pos.2 hS) one_lt_two
  set r₀ := S.orderEmbOfFin rfl ⟨#S / 2, hj⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m < r₀, ∀ r ∈ S ∪ A, r < r₀ → r ≤ m := by
    rcases ({r ∈ S ∪ A | r < r₀}).eq_empty_or_nonempty with h | h
    · exact ⟨r₀ - 1, by linarith, fun r hr hr' => absurd hr' (filter_eq_empty_iff.1 h hr)⟩
    · exact ⟨_, (mem_filter.1 (max'_mem _ h)).2, fun r hr hr' =>
        le_max' _ _ (mem_filter.2 ⟨hr, hr'⟩)⟩
  have h1 : ∀ r ∈ S ∪ A, r < (m + r₀) / 2 ↔ r < r₀ := fun r hr =>
    ⟨fun h => by linarith, fun h => by linarith [hm' r hr h]⟩
  have h2 : #{r ∈ S | r < (m + r₀) / 2} = #S / 2 := by
    rw [filter_congr fun r hr => h1 r (mem_union_left _ hr)]
    have h3 : {r ∈ S | r < r₀} = (Iio (⟨#S / 2, hj⟩ : Fin #S)).map
        (S.orderEmbOfFin rfl).toEmbedding := by
      ext r
      simp only [mem_filter, mem_map, mem_Iio]
      constructor
      · rintro ⟨h4, h5⟩
        have h6 : r ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
        obtain ⟨i, rfl⟩ := h6
        exact ⟨i, (S.orderEmbOfFin rfl).lt_iff_lt.1 h5, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin rfl).lt_iff_lt.2 hi⟩
    rw [h3, card_map, Fin.card_Iio]
  have h3 : #{r ∈ S | r < (m + r₀) / 2} + #{r ∈ S | (m + r₀) / 2 < r} = #S := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun r _ h1 h2 => h1.asymm h2), ← filter_or,
      filter_true_of_mem fun r hr => ?_]
    by_cases h : r < r₀
    · exact .inl ((h1 r (mem_union_left _ hr)).2 h)
    · exact .inr (by linarith)
  refine ⟨(m + r₀) / 2, fun h => ?_, ?_⟩
  · have := h1 _ (mem_union_right S h)
    have : (m + r₀) / 2 < r₀ := by linarith
    linarith [(h1 _ (mem_union_right S h)).2 this]
  · rw [h2] at h3 ⊢
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' #S
    · have h4 : #{r ∈ S | (m + r₀) / 2 < r} = k := by omega
      rw [h4, show #S / 2 = k by omega, hk]
      nlinarith
    · have h4 : #{r ∈ S | (m + r₀) / 2 < r} = k + 1 := by omega
      rw [h4, show #S / 2 = k by omega, hk]
      nlinarith

/-! ### The chart below the point -/

/-- The abscissa of the intersection of the line through `o` and `u` with the plane `a = -1`. -/
private noncomputable def abscissa (a b : ι → ℝ) (u : ι) : ℝ := -b u / a u

/-- The absolute term of the equation of a plane. -/
private noncomputable def planeHeight (a b c : ι → ℝ) (u v : ι) : ℝ := minor c b u v / minor b a u v

/-- The point `(-1, x, s x + k)` of the plane that is spanned by the vectors `u`, `v` belongs to
the interior of the cone if `x` is between the ends of the segment or ray. -/
private theorem exists_cone {u v : ι} (hD : 0 < minor b a u v) (hu : a u ≠ 0) (hv : a v ≠ 0)
    (h : a u < 0 ∨ a v < 0) {x : ℝ} (hxu : a u < 0 → abscissa a b u < x)
    (hxv : a v < 0 → x < abscissa a b v) :
    ∃ α > 0, ∃ β > 0, α * a u + β * a v = -1 ∧ α * b u + β * b v = x ∧
      α * c u + β * c v = planeSlope a b c u v * x + planeHeight a b c u v := by
  have h1 : 0 < x * a v + b v ∧ 0 < -b u - a u * x := by
    unfold abscissa at hxu hxv
    unfold minor at hD
    have h2 : a u < 0 → 0 < -b u - a u * x := fun h => by
      have := (div_lt_iff_of_neg h).1 (hxu h)
      linarith
    have h3 : a v < 0 → 0 < x * a v + b v := fun h => by
      have := (lt_div_iff_of_neg h).1 (hxv h)
      linarith
    rcases hu.lt_or_gt with h4 | h4 <;> rcases hv.lt_or_gt with h5 | h5
    · exact ⟨h3 h5, h2 h4⟩
    · refine ⟨?_, h2 h4⟩
      by_contra! h6
      nlinarith [mul_pos (h2 h4) h5, mul_nonneg_of_nonpos_of_nonpos h6 h4.le]
    · refine ⟨h3 h5, ?_⟩
      by_contra! h6
      nlinarith [mul_pos (h3 h5) h4, mul_nonneg_of_nonpos_of_nonpos h6 h5.le]
    · rcases h with h | h <;> linarith
  refine ⟨_, div_pos h1.1 hD, _, div_pos h1.2 hD, ?_, ?_, ?_⟩
  · field_simp
    unfold minor
    ring
  · field_simp
    unfold minor
    ring
  · unfold planeSlope planeHeight
    field_simp
    unfold minor
    ring

/-- The end `u` of a triangle lies in the plane of the triangle. -/
private theorem planeSlope_mul_add {u v : ι} (hD : minor b a u v ≠ 0) (hu : a u ≠ 0) :
    planeSlope a b c u v * abscissa a b u + planeHeight a b c u v = abscissa a c u := by
  unfold planeSlope planeHeight abscissa
  field_simp
  unfold minor
  ring

private theorem planeHeight_comm (a b c : ι → ℝ) (u v : ι) :
    planeHeight a b c v u = planeHeight a b c u v := by
  rw [planeHeight, minor_swap, minor_swap b, neg_div_neg_eq, planeHeight]

private theorem minor_eq {u v : ι} (hu : a u ≠ 0) (hv : a v ≠ 0) :
    minor b a u v = a u * a v * (abscissa a b v - abscissa a b u) := by
  unfold abscissa minor
  field_simp
  ring

section Star

variable [Fintype ι]

/-- **The interleaving at a vertex.** At a vertex `w` below `o` the triangles are divided by the
vertical plane and by the plane with the slope `σ`. The numbers in opposite wedges differ by at most
one. -/
private theorem IsGenericStar.wedges (h : IsGenericStar a b c o G) {w : ι} (hw : w ≠ o)
    (haw : a w < 0) {σ : ℝ} (hσ : ∀ v ≠ o, v ≠ w → planeSlope a b c w v ≠ σ)
    (n : Bool → Bool → ℕ)
    (hn1 : n true true = {v | G w v ∧ 0 < minor b a w v ∧ σ < planeSlope a b c w v}.ncard)
    (hn2 : n true false = {v | G w v ∧ 0 < minor b a w v ∧ planeSlope a b c w v < σ}.ncard)
    (hn3 : n false true = {v | G w v ∧ minor b a w v < 0 ∧ σ < planeSlope a b c w v}.ncard)
    (hn4 : n false false = {v | G w v ∧ minor b a w v < 0 ∧ planeSlope a b c w v < σ}.ncard) :
    n true true ≤ n false true + 1 ∧ n true false ≤ n false false + 1 := by
  classical
  have hne : ∀ v, G w v → minor b a w v ≠ 0 ∧ planeSlope a b c w v ≠ σ := fun v hv => by
    obtain ⟨-, h2, h3⟩ := h.ne w v hv
    exact ⟨h.minor_ne w hw v h2 h3, hσ v h2 h3.symm⟩
  let g : ι → ℝ := fun v => (σ * b w - c w) / a w * a v + -σ * b v + 1 * c v
  have hg : ∀ v, minor b a w v ≠ 0 →
      g v = (planeSlope a b c w v - σ) * minor b a w v / -a w := fun v hv => by
    have := haw.ne
    simp only [g]
    unfold planeSlope
    field_simp
    unfold minor
    ring
  have hg0 : ∀ v, G w v → (0 < g v ↔ (0 < minor b a w v ∧ σ < planeSlope a b c w v) ∨
      (minor b a w v < 0 ∧ planeSlope a b c w v < σ)) := fun v hv => by
    rw [hg v (hne v hv).1, div_pos_iff_of_pos_right (neg_pos.2 haw), mul_pos_iff, sub_pos, sub_neg]
    tauto
  have hg1 : ∀ v, G w v → (g v < 0 ↔ (0 < minor b a w v ∧ planeSlope a b c w v < σ) ∨
      (minor b a w v < 0 ∧ σ < planeSlope a b c w v)) := fun v hv => by
    rw [hg v (hne v hv).1, div_neg_iff, mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
    have := neg_pos.2 haw
    have h1 := this.not_gt
    tauto
  have hcard : ∀ P Q R : ι → Prop, (∀ v, G w v → (P v ↔ Q v ∨ R v)) → (∀ v, Q v → ¬ R v) →
      {v | G w v ∧ P v}.ncard = {v | G w v ∧ Q v}.ncard + {v | G w v ∧ R v}.ncard :=
    fun P Q R h1 h2 => by
      have h3 : Disjoint {v | G w v ∧ Q v} {v | G w v ∧ R v} :=
        Set.disjoint_left.2 fun v hv hv' => h2 v hv.2 hv'.2
      rw [← Set.ncard_union_eq h3]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨h3, h4⟩
        exact ((h1 v h3).1 h4).imp (⟨h3, ·⟩) (⟨h3, ·⟩)
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        exacts [⟨h3, (h1 v h3).2 (.inl h4)⟩, ⟨h3, (h1 v h3).2 (.inr h4)⟩]
  -- the vertical plane
  have h1 : {v | G w v ∧ 0 < minor b a w v}.ncard = n true true + n true false := by
    rw [hn1, hn2]
    refine hcard _ _ _ (fun v hv => ?_) fun v h1 h2 => h1.2.asymm h2.2
    rw [← and_or_left, or_comm, ← ne_iff_lt_or_gt]
    exact (and_iff_left (hne v hv).2).symm
  have h2 : {v | G w v ∧ minor b a w v < 0}.ncard = n false true + n false false := by
    rw [hn3, hn4]
    refine hcard _ _ _ (fun v hv => ?_) fun v h1 h2 => h1.2.asymm h2.2
    rw [← and_or_left, or_comm, ← ne_iff_lt_or_gt]
    exact (and_iff_left (hne v hv).2).symm
  -- the plane with the slope `σ`
  have h3 : {v | G w v ∧ 0 < g v}.ncard = n true true + n false false := by
    rw [hn1, hn4]
    exact hcard _ _ _ hg0 fun v h1 h2 => h1.1.asymm h2.1
  have h4 : {v | G w v ∧ g v < 0}.ncard = n true false + n false true := by
    rw [hn2, hn3]
    exact hcard _ _ _ hg1 fun v h1 h2 => h1.1.asymm h2.1
  have hv1 : ∀ v, b w * a v + -a w * b v + 0 * c v = minor b a w v := fun v => by
    unfold minor
    ring
  have h5 := h.balance w hw (b w) (-a w) 0 (by ring) fun v h1 h2 => by
    rw [hv1]
    exact h.minor_ne w hw v h1 h2.symm
  have hgw : g w = 0 := by
    have := haw.ne
    simp only [g]
    field_simp
    ring
  have hgv : ∀ v ≠ o, v ≠ w → g v ≠ 0 := fun v h1 h2 => by
    have h3 := h.minor_ne w hw v h1 h2.symm
    rw [hg v h3]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 (hσ v h1 h2)) h3) (neg_ne_zero.2 haw.ne)
  have h6 := h.balance w hw _ _ _ hgw hgv
  have hneg : ∀ v, -((σ * b w - c w) / a w) * a v + σ * b v + -1 * c v = -g v := fun v => by
    simp only [g]
    ring
  have h7 := h.balance w hw (-((σ * b w - c w) / a w)) σ (-1) (by rw [hneg, hgw, neg_zero])
    fun v h1 h2 => by
      rw [hneg]
      exact neg_ne_zero.2 (hgv v h1 h2)
  simp only [hv1] at h5
  simp only [hneg, Left.neg_pos_iff, Left.neg_neg_iff] at h7
  change {v | G w v ∧ 0 < g v}.ncard ≤ {v | G w v ∧ g v < 0}.ncard + 1 at h6
  omega

private theorem ncard_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = #{x | P x} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- **Crossings in a star.** Let the star have `m` triangles, and let `r` be the number of those
that have one vertex below `o` to the left and one vertex above `o`. Then the number of crossings is
at least `r ^ 2 / 4 - 2 n m - 1 / 4`. -/
theorem IsGenericStar.sq_le (h : IsGenericStar a b c o G) :
    {e : ι × ι | (G e.1 e.2 ∧ 0 < minor b a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard ^ 2 ≤
      4 * (starCrossings a b c G).ncard +
        8 * (Fintype.card ι * {e : ι × ι | G e.1 e.2 ∧ 0 < minor b a e.1 e.2}.ncard) + 1 := by
  classical
  let s : ι × ι → ℝ := fun e => planeSlope a b c e.1 e.2
  let k : ι × ι → ℝ := fun e => planeHeight a b c e.1 e.2
  let E : Finset (ι × ι) := {e | G e.1 e.2 ∧ 0 < minor b a e.1 e.2}
  let R : Finset (ι × ι) := {e | (G e.1 e.2 ∧ 0 < minor b a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2}
  have hE : ∀ {e}, e ∈ E ↔ G e.1 e.2 ∧ 0 < minor b a e.1 e.2 := by simp [E]
  have hR : ∀ {e}, e ∈ R ↔ (G e.1 e.2 ∧ 0 < minor b a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2 := by
    simp [R]
  have hEne : ∀ {e}, e ∈ E → a e.1 ≠ 0 ∧ a e.2 ≠ 0 ∧ e.1 ≠ o ∧ e.2 ≠ o ∧ e.1 ≠ e.2 :=
    fun {e} he => by
      obtain ⟨h1, h2, h3⟩ := h.ne _ _ (hE.1 he).1
      exact ⟨h.a_ne _ h1, h.a_ne _ h2, h1, h2, h3⟩
  have hcE : {e : ι × ι | G e.1 e.2 ∧ 0 < minor b a e.1 e.2}.ncard = #E := ncard_eq_card_filter _
  have hcR : {e : ι × ι | (G e.1 e.2 ∧ 0 < minor b a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard =
    #R := ncard_eq_card_filter _
  rw [hcE, hcR]
  -- a slope that divides the rays into halves
  have hsR : Set.InjOn s R := fun e he e' he' hee => by
    have h1 := hEne (hE.2 (hR.1 he).1)
    have h2 := hEne (hE.2 (hR.1 he').1)
    rcases h.slope_inj _ h1.2.2.1 _ h1.2.2.2.1 _ h2.2.2.1 _ h2.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2
      hee with h3 | h3
    · exact Prod.ext h3.1 h3.2
    · have h4 := (hR.1 he).2.1
      rw [h3.1] at h4
      exact absurd h4 (hR.1 he').2.2.asymm
  obtain ⟨σ, hσ, hσR⟩ := exists_median (R.image s) (univ.image s)
  have hσ : ∀ u v, planeSlope a b c u v ≠ σ := fun u v h' =>
    hσ (mem_image.2 ⟨(u, v), mem_univ _, h'⟩)
  have himg : ∀ P : ℝ → Prop, [DecidablePred P] → #{r ∈ R.image s | P r} = #{e ∈ R | P (s e)} :=
    fun P _ => by
      rw [filter_image, card_image_of_injOn (hsR.mono (coe_subset.2 (filter_subset _ _)))]
  rw [card_image_of_injOn hsR, himg, himg] at hσR
  -- the segments below `o` and the rays, cut off far away
  let E₁ : Finset (ι × ι) := {e ∈ E | (a e.1 < 0 ∨ a e.2 < 0) ∧ s e < σ}
  let E₂ : Finset (ι × ι) := {e ∈ E | (a e.1 < 0 ∨ a e.2 < 0) ∧ σ < s e}
  let X := abscissa a b
  let Y := abscissa a c
  obtain ⟨M, hM, hMs⟩ : ∃ M : ℝ, (∀ w, -M < X w ∧ X w < M) ∧ ∀ e e', s e < s e' →
      s e' * -M + k e' < s e * -M + k e ∧ s e * M + k e < s e' * M + k e' := by
    have h1 : ∀ᶠ M : ℝ in Filter.atTop, ∀ w, -M < X w ∧ X w < M :=
      Filter.eventually_all.2 fun w => by
        filter_upwards [Filter.eventually_gt_atTop (X w), Filter.eventually_gt_atTop (-X w)]
          with M h1 h2
        exact ⟨by linarith, h1⟩
    have h2 : ∀ᶠ M : ℝ in Filter.atTop, ∀ e e', s e < s e' →
        s e' * -M + k e' < s e * -M + k e ∧ s e * M + k e < s e' * M + k e' :=
      Filter.eventually_all.2 fun e => Filter.eventually_all.2 fun e' => by
        by_cases h3 : s e < s e'
        · filter_upwards [Filter.eventually_gt_atTop ((k e - k e') / (s e' - s e)),
            Filter.eventually_gt_atTop ((k e' - k e) / (s e' - s e))] with M h1 h2 _
          rw [div_lt_iff₀ (sub_pos.2 h3)] at h1 h2
          exact ⟨by linarith, by linarith⟩
        · exact Filter.Eventually.of_forall fun M h4 => absurd h4 h3
    exact (h1.and h2).exists
  let l : ι × ι → ℝ := fun e => if a e.1 < 0 then X e.1 else -M
  let r : ι × ι → ℝ := fun e => if a e.2 < 0 then X e.2 else M
  let W : Finset ι := {w | w ≠ o ∧ a w < 0}
  have hXinj : ∀ u v, u ≠ o → v ≠ o → X u = X v → u = v := fun u v h1 h2 h3 => by
    by_contra h4
    refine h.minor_ne u h1 v h2 h4 ?_
    rw [minor_eq (h.a_ne u h1) (h.a_ne v h2)]
    simp only [X] at h3
    rw [h3, sub_self, mul_zero]
  have hle : ∀ e ∈ E, ∀ w ≠ o, (l e = X w ↔ a w < 0 ∧ e.1 = w) := fun e he w hw => by
    simp only [l]
    split_ifs with h1
    · refine ⟨fun h2 => ?_, fun h2 => by rw [h2.2]⟩
      have h3 := hXinj _ _ (hEne he).2.2.1 hw h2
      exact ⟨h3 ▸ h1, h3⟩
    · refine iff_of_false (hM w).1.ne fun h2 => h1 ?_
      rw [h2.2]
      exact h2.1
  have hre : ∀ e ∈ E, ∀ w ≠ o, (r e = X w ↔ a w < 0 ∧ e.2 = w) := fun e he w hw => by
    simp only [r]
    split_ifs with h1
    · refine ⟨fun h2 => ?_, fun h2 => by rw [h2.2]⟩
      have h3 := hXinj _ _ (hEne he).2.2.2.1 hw h2
      exact ⟨h3 ▸ h1, h3⟩
    · refine iff_of_false (hM w).2.ne' fun h2 => h1 ?_
      rw [h2.2]
      exact h2.1
  have hends : ∀ e ∈ E, a e.1 < 0 ∨ a e.2 < 0 → l e < r e ∧
      (l e = -M ∨ ∃ w ∈ W, l e = X w ∧ s e * X w + k e = Y w) ∧
      (r e = M ∨ ∃ w ∈ W, r e = X w ∧ s e * X w + k e = Y w) := fun e he hlow => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hEne he
    have hD := (hE.1 he).2
    refine ⟨?_, ?_, ?_⟩
    · simp only [l, r]
      split_ifs with h6 h7 h7
      · rw [minor_eq h1 h2] at hD
        exact sub_pos.1 ((mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg h6 h7)).1 hD)
      · exact (hM _).2
      · exact (hM _).1
      · tauto
    · simp only [l]
      split_ifs with h6
      · exact .inr ⟨e.1, by simp [W, h3, h6], rfl, planeSlope_mul_add hD.ne' h1⟩
      · exact .inl rfl
    · simp only [r]
      split_ifs with h6
      · refine .inr ⟨e.2, by simp [W, h4, h6], rfl, ?_⟩
        simp only [s, k]
        rw [← planeSlope_comm, ← planeHeight_comm]
        refine planeSlope_mul_add ?_ h2
        rw [minor_swap]
        exact neg_ne_zero.2 hD.ne'
      · exact .inl rfl
  have hpass : ∀ e ∈ E, a e.1 < 0 ∨ a e.2 < 0 → ∀ w ∈ W, l e < X w → X w < r e →
      s e * X w + k e ≠ Y w := fun e he hlow w hw h1 h2 h3 => by
    obtain ⟨h4, h5, h6, h7, h8⟩ := hEne he
    obtain ⟨hwo, haw⟩ : w ≠ o ∧ a w < 0 := by simpa [W] using hw
    have hD := (hE.1 he).2.ne'
    refine h.notMem_plane e.1 h6 e.2 h7 w hwo h8 (fun h9 => ?_) (fun h9 => ?_) ?_
    · exact h1.ne ((hle e he w hwo).2 ⟨haw, h9.symm⟩)
    · exact h2.ne' ((hre e he w hwo).2 ⟨haw, h9.symm⟩)
    · have h10 := haw.ne
      simp only [s, k, X, Y, planeSlope, planeHeight, abscissa] at h3
      field_simp at h3
      linarith
  -- the numbers of the segments that begin or end at a vertex
  have hcount : ∀ w ∈ W, ∀ P : ℝ → Prop, [DecidablePred P] →
      #{e ∈ ({e ∈ E | (a e.1 < 0 ∨ a e.2 < 0) ∧ P (s e)} : Finset _) | l e = X w} =
        {v | G w v ∧ 0 < minor b a w v ∧ P (planeSlope a b c w v)}.ncard ∧
      #{e ∈ ({e ∈ E | (a e.1 < 0 ∨ a e.2 < 0) ∧ P (s e)} : Finset _) | r e = X w} =
        {v | G w v ∧ minor b a w v < 0 ∧ P (planeSlope a b c w v)}.ncard := fun w hw P _ => by
    obtain ⟨hwo, haw⟩ : w ≠ o ∧ a w < 0 := by simpa [W] using hw
    rw [ncard_eq_card_filter, ncard_eq_card_filter,
      ← card_map (Function.Embedding.sectR w ι), ← card_map (Function.Embedding.sectL ι w)]
    constructor
    · congr 1
      ext e
      simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.sectR_apply]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        obtain ⟨h5, rfl⟩ := (hle e h1 w hwo).1 h4
        exact ⟨e.2, ⟨(hE.1 h1).1, (hE.1 h1).2, h3⟩, rfl⟩
      · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
        have h4 : (w, v) ∈ E := hE.2 ⟨h1, h2⟩
        exact ⟨⟨h4, .inl haw, h3⟩, (hle _ h4 w hwo).2 ⟨haw, rfl⟩⟩
    · congr 1
      ext e
      simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.sectL_apply]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        obtain ⟨h5, rfl⟩ := (hre e h1 w hwo).1 h4
        refine ⟨e.1, ⟨h.symm _ _ (hE.1 h1).1, ?_, ?_⟩, rfl⟩
        · rw [minor_swap]
          exact neg_neg_of_pos (hE.1 h1).2
        · rwa [planeSlope_comm]
      · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
        rw [minor_swap, neg_neg_iff_pos] at h2
        have h4 : (v, w) ∈ E := hE.2 ⟨h.symm _ _ h1, h2⟩
        rw [planeSlope_comm] at h3
        exact ⟨⟨h4, .inr haw, h3⟩, (hre _ h4 w hwo).2 ⟨haw, rfl⟩⟩
  have hwedge : ∀ w ∈ W, #{e ∈ E₂ | l e = X w} ≤ #{e ∈ E₂ | r e = X w} + 1 ∧
      #{e ∈ E₁ | l e = X w} ≤ #{e ∈ E₁ | r e = X w} + 1 := fun w hw => by
    obtain ⟨hwo, haw⟩ : w ≠ o ∧ a w < 0 := by simpa [W] using hw
    have h1 := hcount w hw (σ < ·)
    have h2 := hcount w hw (· < σ)
    exact h.wedges hwo haw (fun v _ _ => hσ w v)
      (fun x y => if x then (if y then #{e ∈ E₂ | l e = X w} else #{e ∈ E₁ | l e = X w}) else
        if y then #{e ∈ E₂ | r e = X w} else #{e ∈ E₁ | r e = X w}) h1.1 h2.1 h1.2 h2.2
  have hWN : #W ≤ Fintype.card ι := card_le_univ W
  have hN : ∀ w ∈ W, #{e ∈ E₂ | l e = X w} ≤ Fintype.card ι := fun w hw => by
    rw [(hcount w hw (σ < ·)).1]
    exact (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  let C : Finset ((ι × ι) × (ι × ι)) := {e | e ∈ starCrossings a b c G}
  have hC : (starCrossings a b c G).ncard = #C := by
    rw [← ncard_eq_card_filter]
    rfl
  have hE1 : ∀ e ∈ E₁, e ∈ E ∧ (a e.1 < 0 ∨ a e.2 < 0) ∧ s e < σ := fun e he => mem_filter.1 he
  have hE2 : ∀ e ∈ E₂, e ∈ E ∧ (a e.1 < 0 ∨ a e.2 < 0) ∧ σ < s e := fun e he => mem_filter.1 he
  have key := card_mul_card_le_card_crossings (E₁ := E₁) (E₂ := E₂) (W := W) (X := X) (Y := Y)
    (s := s) (c := k) (l := l) (r := r) (M := M) (N := Fintype.card ι) (C := C)
    (fun u hu v hv huv => hXinj u v (mem_filter.1 hu).2.1 (mem_filter.1 hv).2.1 huv)
    (fun w _ => hM w) (fun e he => hends e (hE1 e he).1 (hE1 e he).2.1)
    (fun e he => hends e (hE2 e he).1 (hE2 e he).2.1)
    (fun e he e' he' => by
      have h1 := (hE1 e he).2.2.trans (hE2 e' he').2.2
      exact ⟨h1, hMs e e' h1⟩)
    (fun e he => hpass e (hE1 e he).1 (hE1 e he).2.1)
    (fun e he => hpass e (hE2 e he).1 (hE2 e he).2.1)
    (fun w hw => (hwedge w hw).2) (fun w hw => (hwedge w hw).1) hN hWN
    fun e he e' he' ⟨x, h1, h2, h3⟩ => by
      obtain ⟨h4, h5, h6⟩ := hE1 e he
      obtain ⟨h7, h8, h9⟩ := hE2 e' he'
      obtain ⟨h10, h11⟩ := max_lt_iff.1 h1
      obtain ⟨h12, h13⟩ := lt_min_iff.1 h2
      have hcone : ∀ e ∈ E, a e.1 < 0 ∨ a e.2 < 0 → l e < x → x < r e → ∃ α > 0, ∃ β > 0,
          α * a e.1 + β * a e.2 = -1 ∧ α * b e.1 + β * b e.2 = x ∧
            α * c e.1 + β * c e.2 = s e * x + k e := fun e he hlow h1 h2 =>
        exists_cone (hE.1 he).2 (hEne he).1 (hEne he).2.1 hlow
          (fun h3 => by simpa only [l, ite_eq_left h3] using h1)
          (fun h3 => by simpa only [r, ite_eq_left h3] using h2)
      obtain ⟨α, hα, β, hβ, h14, h15, h16⟩ := hcone e h4 h5 h10 h12
      obtain ⟨α', hα', β', hβ', h17, h18, h19⟩ := hcone e' h7 h8 h11 h13
      exact mem_filter.2 ⟨mem_univ _, hE.1 h4, hE.1 h7, h6.trans h9, α, hα, β, hβ, α', hα', β', hβ',
        h14.trans h17.symm, h15.trans h18.symm, h16.trans (h3.trans h19.symm)⟩
  -- the rays
  have hray1 : #{e ∈ R | s e < σ} ≤ #{e ∈ E₁ | r e = M} := card_le_card fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨h3, h4, h5⟩ := hR.1 h1
    exact mem_filter.2 ⟨mem_filter.2 ⟨hE.2 h3, .inl h4, h2⟩, ite_eq_right h5.not_gt⟩
  have hray2 : #{e ∈ R | σ < s e} ≤ #{e ∈ E₂ | r e = M} := card_le_card fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨h3, h4, h5⟩ := hR.1 h1
    exact mem_filter.2 ⟨mem_filter.2 ⟨hE.2 h3, .inl h4, h2⟩, ite_eq_right h5.not_gt⟩
  have hE12 : 2 * #E₁ + #E₂ ≤ 2 * #E := by
    have h1 : #E₁ + #E₂ ≤ #E := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ h1 h2 => h1.2.asymm h2.2)]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h2 : #E₁ ≤ #E := card_filter_le _ _
    omega
  have h1 := Nat.mul_le_mul hray1 hray2
  have h2 := Nat.mul_le_mul_left (Fintype.card ι) hE12
  rw [hC]
  have h3 : Fintype.card ι * (2 * #E) = 2 * (Fintype.card ι * #E) := by ring
  omega

end Star

end TopComb.KSets

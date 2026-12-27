module

public import TopComb.KSets.Mutations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TopComb.ConvexPosition.SignedAreas
import TopComb.KSets.Planar

/-!
# Mutations and crossings of halving edges

Let an even number of points in general position in the plane be given, and let the segments between
the ends of the halving edges be drawn. Suppose that in a mutation the point `z` passes over the
segment between `x` and `y`, and that `{x, y}` is a halving edge before it. Then the edge `{x, y}`
is replaced by `{x, z}` and `{y, z}`. An edge that does not contain `z` crosses `{x, y}` before the
mutation if and only if it crosses one of the two edges after it. The halving edges at `z` that
cross `{x, y}` are those that lead to the larger side of the parallel through `z` to the line
through `x` and `y`, and by the interleaving lemma there are `r + 1` of them if `z` has the degree
`2 r + 1`. So the number of crossings decreases by `r + 1`.

## Main definitions

* `TopComb.KSets.halvingDrawing`: the drawing of the halving edges as segments.

## Main results

* `TopComb.KSets.PassesSegment.two_mul_ncard_crossingPairs`: **the change of the number of
  crossings**.
* `TopComb.KSets.PassesSegment.halvingGraph_eq_and_ncard_crossingPairs_eq`: a mutation without
  halving edges between the three points changes neither the halving edges nor their crossings.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
* A. Andrzejak, B. Aronov, S. Har-Peled, R. Seidel, E. Welzl, *Results on k-sets and j-facets via
  continuous motion*, Proc. 14th Annual ACM Symposium on Computational Geometry (1998).
-/

public section

open Finset EuclideanSpace TopComb.Incidences TopComb.OrderTypes SignType

namespace TopComb.KSets

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [DecidableEq ι] {p q : ι → ℝ²} {x y z i j k l : ι}

/-- **The drawing of the halving edges**: the graph of halving edges of a family of points in
general position in the plane, drawn with segments. -/
noncomputable abbrev halvingDrawing (hp : InGeneralPosition p) :
    CrossingDrawing (Subtype.val : (halvingGraph p).edgeSet → Sym2 ι) ℝ² :=
  segmentDrawing (halvingGraph p) p (hp.injective two_pos)
    (avoidsVertices_of_inGeneralPosition hp _)

/-! ### Crossings of pairs of indices -/

/-- Two different pairs of indices cross if the open segments between the points have a common
point. -/
private def Cross (p : ι → ℝ²) (e f : Sym2 ι) : Prop :=
  e ≠ f ∧ (openSegment ℝ (p e.out.1) (p e.out.2) ∩ openSegment ℝ (p f.out.1) (p f.out.2)).Nonempty

omit [DecidableEq ι] in
private theorem Cross.symm {e f : Sym2 ι} (h : Cross p e f) : Cross p f e :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

omit [DecidableEq ι] in
private theorem cross_comm {e f : Sym2 ι} : Cross p e f ↔ Cross p f e := ⟨.symm, .symm⟩

omit [DecidableEq ι] in
private theorem cross_mk (hp : InGeneralPosition p) (hij : i ≠ j) (hkl : k ≠ l) :
    Cross p s(i, j) s(k, l) ↔
      signedArea (p i) (p j) (p k) * signedArea (p i) (p j) (p l) < 0 ∧
        signedArea (p k) (p l) (p i) * signedArea (p k) (p l) (p j) < 0 := by
  rw [Cross, openSegment_out (p := p) (rfl : s(i, j) = s(i, j)),
    openSegment_out (p := p) (rfl : s(k, l) = s(k, l))]
  by_cases h : s(i, j) = s(k, l)
  · refine iff_of_false (fun h1 => h1.1 h) fun h1 => ?_
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
  have key : ∀ {a b c e : ι}, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
      signedArea (p a) (p b) (p c) ≠ 0 ∨ signedArea (p a) (p b) (p e) ≠ 0 := by
    intro a b c e hab hce h1
    by_cases ha : a = c
    · subst ha
      exact .inr (signedArea_ne_zero hp hab hce fun h2 => h1 (by rw [h2]))
    by_cases hb : b = c
    · subst hb
      exact .inr (signedArea_ne_zero hp hab (fun h2 => h1 (by rw [h2]; exact Sym2.eq_swap)) hce)
    · exact .inl (signedArea_ne_zero hp hab ha hb)
  rw [and_iff_right h,
    KSets.openSegment_inter_nonempty_iff (key hij hkl h) (key hkl hij (Ne.symm h))]

/-! ### Counting the crossings -/

section Count

variable [Fintype ι]

open Classical in
/-- The halving edges as a finite set. -/
private noncomputable def edges (p : ι → ℝ²) : Finset (Sym2 ι) := (halvingGraph p).edgeFinset

private theorem mem_edges {e : Sym2 ι} : e ∈ edges p ↔ e ∈ (halvingGraph p).edgeSet := by
  classical
  rw [edges, SimpleGraph.mem_edgeFinset]

open Classical in
/-- Every crossing is counted twice. -/
private theorem two_mul_ncard_crossingPairs_eq (hp : InGeneralPosition p) :
    2 * (halvingDrawing hp).crossingPairs.ncard =
      ∑ e ∈ edges p, ∑ f ∈ edges p, if Cross p e f then 1 else 0 := by
  have : Fintype (halvingGraph p).edgeSet := Fintype.ofFinite _
  let D := halvingDrawing hp
  let G : SimpleGraph (halvingGraph p).edgeSet :=
    { Adj := D.Crosses, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.1 rfl⟩ }
  have h1 : D.crossingPairs = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ e f => ?_
    rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      CrossingDrawing.mk_mem_crossingPairs]
  have h2 : ∀ e f : (halvingGraph p).edgeSet, G.Adj e f ↔ Cross p e f := fun e f => by
    change e ≠ f ∧ (D.interior e ∩ D.interior f).Nonempty ↔ _
    rw [interior_segmentDrawing (e := e) (a := e.1.out.1) (b := e.1.out.2) (Quot.out_eq e.1).symm,
      interior_segmentDrawing (e := f) (a := f.1.out.1) (b := f.1.out.2) (Quot.out_eq f.1).symm,
      Cross, Ne, Ne, Subtype.ext_iff]
  have h3 : ∀ g : Sym2 ι → ℕ, ∑ e : (halvingGraph p).edgeSet, g e = ∑ e ∈ edges p, g e := fun g =>
    (sum_subtype (edges p) (fun _ => mem_edges) g).symm
  change 2 * D.crossingPairs.ncard = _
  rw [h1, Set.ncard_coe_finset, ← SimpleGraph.sum_degrees_eq_twice_card_edges, ← h3]
  refine sum_congr rfl fun e _ => ?_
  rw [← h3 fun f => if Cross p e f then 1 else 0, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, card_filter]
  exact sum_congr rfl fun f _ => by simp only [h2]

private theorem sum_insert_symm {α : Type*} [DecidableEq α] {S : Finset α} {a : α} (ha : a ∉ S)
    {X : α → α → ℕ} (hs : ∀ e f, X e f = X f e) (h0 : X a a = 0) :
    ∑ e ∈ insert a S, ∑ f ∈ insert a S, X e f =
      ∑ e ∈ S, ∑ f ∈ S, X e f + 2 * ∑ f ∈ S, X a f := by
  simp only [sum_insert ha, h0, sum_add_distrib, fun e => hs e a]
  ring

end Count

/-! ### Crossings before and after a mutation -/

namespace PassesSegment

omit [DecidableEq ι] in
/-- Segments that are not contained in the triangle cross before the mutation if and only if they
cross after it. -/
private theorem cross_iff (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hij : i ≠ j) (hkl : k ≠ l) (hi : i ≠ x ∧ i ≠ y ∧ i ≠ z)
    (hk : k ≠ x ∧ k ≠ y ∧ k ≠ z) : Cross p s(i, j) s(k, l) ↔ Cross q s(i, j) s(k, l) := by
  rw [cross_mk hp hij hkl, cross_mk hq hij hkl]
  exact and_congr
    (mul_neg_congr_of_sign (h.agree_left hi.1 hi.2.1 hi.2.2 _ _)
      (h.agree_left hi.1 hi.2.1 hi.2.2 _ _))
    (mul_neg_congr_of_sign (h.agree_left hk.1 hk.2.1 hk.2.2 _ _)
      (h.agree_left hk.1 hk.2.1 hk.2.2 _ _))

omit [DecidableEq ι] in
/-- **The other crossings do not change**: two different segments that are not edges of the triangle
of a mutation have a common point before the mutation if and only if they have one after it. -/
theorem openSegment_inter_nonempty_iff (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hij : i ≠ j) (hkl : k ≠ l) (hne : s(i, j) ≠ s(k, l))
    (hi : i ≠ x ∧ i ≠ y ∧ i ≠ z) (hk : k ≠ x ∧ k ≠ y ∧ k ≠ z) :
    (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty ↔
      (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty := by
  have h1 := h.cross_iff hp hq hij hkl hi hk
  simp only [Cross, openSegment_out (rfl : s(i, j) = s(i, j)),
    openSegment_out (rfl : s(k, l) = s(k, l))] at h1
  rwa [and_iff_right hne, and_iff_right hne] at h1

/-- For a line that separates none, one or two of the points `x`, `y` from `z`. -/
private theorem ite_eq_add {a b c α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : 0 < β * γ) (h2 : α * β < 0) (h : a * β + b * γ + c * α = 0) :
    (if a * b < 0 then 1 else 0 : ℕ) =
      (if a * c < 0 then 1 else 0) + if b * c < 0 then 1 else 0 := by
  -- the value `c` is a combination of `a` and `b` with positive coefficients
  have key : ∀ {a b c α β γ : ℝ}, 0 < a → 0 < b → 0 < β * γ → α * β < 0 →
      a * β + b * γ + c * α = 0 → 0 < c := by
    intro a b c α β γ ha hb h1 h2 h
    rcases mul_pos_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 : α < 0 := by by_contra! h5; nlinarith [mul_nonneg h5 h3.le]
      by_contra! h6
      nlinarith [mul_pos ha h3, mul_pos hb h4, mul_nonneg_of_nonpos_of_nonpos h6 h5.le]
    · have h5 : 0 < α := by
        by_contra! h5
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h5 h3.le]
      by_contra! h6
      nlinarith [mul_neg_of_pos_of_neg ha h3, mul_neg_of_pos_of_neg hb h4,
        mul_nonpos_of_nonpos_of_nonneg h6 h5.le]
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · have h3 : 0 < -c := key (neg_pos.2 ha) (neg_pos.2 hb) h1 h2 (by linear_combination -h)
    have h4 := mul_pos_of_neg_of_neg ha hb
    have h5 := mul_pos_of_neg_of_neg ha (neg_pos.1 h3)
    have h6 := mul_pos_of_neg_of_neg hb (neg_pos.1 h3)
    simp [h4.not_gt, h5.not_gt, h6.not_gt]
  · rcases hc.lt_or_gt with hc | hc
    · simp [mul_neg_of_neg_of_pos ha hb, (mul_pos_of_neg_of_neg ha hc).not_gt,
        mul_neg_of_pos_of_neg hb hc]
    · simp [mul_neg_of_neg_of_pos ha hb, mul_neg_of_neg_of_pos ha hc, (mul_pos hb hc).not_gt]
  · rcases hc.lt_or_gt with hc | hc
    · simp [mul_neg_of_pos_of_neg ha hb, (mul_pos_of_neg_of_neg hb hc).not_gt,
        mul_neg_of_pos_of_neg ha hc]
    · simp [mul_neg_of_pos_of_neg ha hb, mul_neg_of_neg_of_pos hb hc, (mul_pos ha hc).not_gt]
  · have h3 : 0 < c := key ha hb h1 h2 h
    simp [(mul_pos ha hb).not_gt, (mul_pos ha h3).not_gt, (mul_pos hb h3).not_gt]

private theorem mul_neg_iff_of_opposite {a b a' b' : ℝ} (h : a * a' < 0) (h' : b * b' < 0) :
    a * b < 0 ↔ a' * b' < 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases mul_neg_iff.1 h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact iff_of_false (mul_pos h1 h3).not_gt (mul_pos_of_neg_of_neg h2 h4).not_gt
  · exact iff_of_true (mul_neg_of_pos_of_neg h1 h3) (mul_neg_of_neg_of_pos h2 h4)
  · exact iff_of_true (mul_neg_of_neg_of_pos h1 h3) (mul_neg_of_pos_of_neg h2 h4)
  · exact iff_of_false (mul_pos_of_neg_of_neg h1 h3).not_gt (mul_pos h2 h4).not_gt

omit [DecidableEq ι] in
open Classical in
/-- A segment that does not contain `z` crosses `{x, y}` before the mutation if and only if it
crosses one of the segments `{x, z}` and `{y, z}` after it, and then only one of them. -/
private theorem ite_cross_eq_add (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hkl : k ≠ l) (hk : k ≠ x ∧ k ≠ y ∧ k ≠ z) (hl : l ≠ z) :
    (if Cross p s(x, y) s(k, l) then 1 else 0 : ℕ) =
      (if Cross q s(x, z) s(k, l) then 1 else 0) + if Cross q s(y, z) s(k, l) then 1 else 0 := by
  simp only [cross_mk hp h.xy hkl, cross_mk hq h.xz hkl, cross_mk hq h.yz hkl]
  have e1 := fun i j => h.agree_left hk.1 hk.2.1 hk.2.2 i j
  have hs : ∀ i j, signedArea (p k) (p i) (p j) = signedArea (p i) (p j) (p k) := fun i j =>
    (ConvexPosition.signedArea_rotate _ _ _).symm
  have hr : ∀ i j, signedArea (p i) (p j) (p k) = -signedArea (p j) (p i) (p k) := fun i j =>
    signedArea_swap _ _ _
  have k1 := h.pos k hk.1 hk.2.1 hk.2.2
  have k2 := h.neg k hk.1 hk.2.1 hk.2.2
  have k3 := h.neg' hk.1 hk.2.1 hk.2.2
  by_cases hlx : l = x
  · subst hlx
    have h1 : ¬ signedArea (q k) (q l) (q y) * signedArea (q k) (q l) (q z) < 0 := by
      rw [← mul_neg_congr_of_sign (e1 _ _) (e1 _ _), hs, hs, hr l z]
      nlinarith
    simp [h1]
  by_cases hly : l = y
  · subst hly
    have h1 : ¬ signedArea (q k) (q l) (q x) * signedArea (q k) (q l) (q z) < 0 := by
      rw [← mul_neg_congr_of_sign (e1 _ _) (e1 _ _), hs, hs, hr l x]
      nlinarith
    simp [h1]
  have l2 := h.neg l hlx hly hl
  have l3 := h.neg' hlx hly hl
  have i1 : signedArea (q x) (q z) (q k) * signedArea (q x) (q z) (q l) < 0 ↔
      signedArea (p x) (p y) (p k) * signedArea (p x) (p y) (p l) < 0 := by
    rw [← mul_neg_congr_of_sign (h.agree x z k hk.1 hk.2.1 hk.2.2) (h.agree x z l hlx hly hl),
      signedArea_swap (p z) (p x), signedArea_swap (p z) (p x), neg_mul_neg,
      ← mul_neg_iff_of_opposite k3 l3]
  have i2 : signedArea (q y) (q z) (q k) * signedArea (q y) (q z) (q l) < 0 ↔
      signedArea (p x) (p y) (p k) * signedArea (p x) (p y) (p l) < 0 := by
    rw [← mul_neg_congr_of_sign (h.agree y z k hk.1 hk.2.1 hk.2.2) (h.agree y z l hlx hly hl),
      ← mul_neg_iff_of_opposite k2 l2]
  simp only [i1, i2, ← mul_neg_congr_of_sign (e1 l x) (e1 l z),
    ← mul_neg_congr_of_sign (e1 l y) (e1 l z)]
  by_cases h1 : signedArea (p x) (p y) (p k) * signedArea (p x) (p y) (p l) < 0
  · simp only [h1, true_and]
    refine ite_eq_add (signedArea_ne_zero hp hkl hk.1 hlx) (signedArea_ne_zero hp hkl hk.2.1 hly)
      (signedArea_ne_zero hp hkl hk.2.2 hl) k1 k2 ?_
    simp only [signedArea]
    ring
  · simp [h1]

omit [DecidableEq ι] in
/-- A segment at `z` crosses `{x, y}` before the mutation if and only if its other end lies on the
other side. -/
private theorem cross_xy_iff (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hk : k ≠ x ∧ k ≠ y ∧ k ≠ z) : Cross p s(x, y) s(z, k) ↔
      signedArea (p x) (p y) (p z) * signedArea (p x) (p y) (p k) < 0 := by
  rw [cross_mk hp h.xy hk.2.2.symm, and_iff_left]
  have k1 := h.pos k hk.1 hk.2.1 hk.2.2
  have e1 : signedArea (p z) (p k) (p x) = -signedArea (p z) (p x) (p k) :=
    ConvexPosition.signedArea_swap_right _ _ _
  have e2 : signedArea (p z) (p k) (p y) = signedArea (p y) (p z) (p k) :=
    ConvexPosition.signedArea_rotate _ _ _
  rw [e1, e2]
  linarith

omit [DecidableEq ι] in
/-- A segment at `z` does not cross `{x, z}` and `{y, z}`. -/
private theorem not_cross_self (hq : InGeneralPosition q) (hiz : i ≠ z) (hk : k ≠ z) :
    ¬ Cross q s(i, z) s(z, k) := by
  rw [cross_mk hq hiz hk.symm]
  simp

variable [Fintype ι]

/-- **The halving edges at `z` that cross `{x, y}`**: if `z` has the degree `2 r + 1`, then there
are `r + 1` of them. -/
private theorem two_mul_ncard_cross (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hn : Even (Fintype.card ι)) (hxy : (halvingGraph p).Adj x y) :
    2 * {w | (halvingGraph p).Adj z w ∧ Cross p s(x, y) s(z, w)}.ncard =
      ((halvingGraph p).neighborSet z).ncard + 1 := by
  have h1 : ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z := by
    have := h.halvingGraph_adj hp hq
    tauto
  set c := signedArea (p x) (p y) (p z) with hc
  have hc0 : 0 < c * c := mul_self_pos.2 (signedArea_ne_zero hp h.xy h.xz h.yz)
  -- an equation of the parallel through `z` to the line through `x` and `y`
  let g : ℝ² →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ² (c * c) - c • orientationForm ![p x, p y]
  have hg : ∀ v, g v = c * c - c * signedArea (p x) (p y) v := fun v => by
    rw [← orientationForm_plane]
    rfl
  have hgx : 0 < g (p x) := by simpa [hg] using hc0
  have hgy : 0 < g (p y) := by simpa [hg] using hc0
  have hgz : g (p z) = 0 := by rw [hg, ← hc, sub_self]
  have hgw : ∀ w, w ≠ x → w ≠ y → w ≠ z → g (p w) * (c * signedArea (p x) (p y) (p w)) < 0 := by
    intro w hx hy hz
    have h2 := h.neg w hx hy hz
    have h3 := h.neg' hx hy hz
    have h4 : c = signedArea (p x) (p y) (p w) + signedArea (p y) (p z) (p w) +
        signedArea (p z) (p x) (p w) := by
      rw [hc]
      simp only [signedArea]
      ring
    have h5 : g (p w) * (c * signedArea (p x) (p y) (p w)) =
        c * c * (signedArea (p x) (p y) (p w) * signedArea (p y) (p z) (p w) +
          signedArea (p x) (p y) (p w) * signedArea (p z) (p x) (p w)) := by
      rw [hg]
      linear_combination c * c * signedArea (p x) (p y) (p w) * h4
    rw [h5]
    exact mul_neg_of_pos_of_neg hc0 (add_neg h2 h3)
  have hg0 : ∀ w ≠ z, g (p w) ≠ 0 := fun w hz h2 => by
    by_cases hx : w = x
    · subst hx
      exact hgx.ne' h2
    by_cases hy : w = y
    · subst hy
      exact hgy.ne' h2
    · have := hgw w hx hy hz
      rw [h2, zero_mul] at this
      exact this.false
  have hopp : ∀ w, w ≠ x → w ≠ y → w ≠ z →
      (0 < g (p w) ↔ c * signedArea (p x) (p y) (p w) < 0) ∧
        (g (p w) < 0 ↔ 0 < c * signedArea (p x) (p y) (p w)) := fun w hx hy hz => by
    rcases mul_neg_iff.1 (hgw w hx hy hz) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨iff_of_true h2 h3, iff_of_false h2.not_gt h3.not_gt⟩
    · exact ⟨iff_of_false h2.not_gt h3.not_gt, iff_of_true h2 h3⟩
  -- both sides of the halving edge contain the same number of points
  have hbal : {w | c * signedArea (p x) (p y) (p w) < 0}.ncard =
      {w | 0 < c * signedArea (p x) (p y) (p w)}.ncard := by
    have h2 := ((halvingGraph_adj_iff_signedArea hp).1 hxy).2
    rcases (mul_self_pos.1 hc0).lt_or_gt with h3 | h3
    · have h4 : ∀ t : ℝ, c * t < 0 ↔ 0 < t := fun t =>
        ⟨fun h5 => by by_contra! h6; nlinarith [mul_nonneg_of_nonpos_of_nonpos h3.le h6],
          mul_neg_of_neg_of_pos h3⟩
      have h5 : ∀ t : ℝ, 0 < c * t ↔ t < 0 := fun t =>
        ⟨fun h5 => by by_contra! h6; nlinarith [mul_nonpos_of_nonpos_of_nonneg h3.le h6],
          mul_pos_of_neg_of_neg h3⟩
      simpa only [h4, h5] using h2
    · have h4 : ∀ t : ℝ, c * t < 0 ↔ t < 0 := fun t =>
        ⟨fun h5 => by by_contra! h6; nlinarith [mul_nonneg h3.le h6], mul_neg_of_pos_of_neg h3⟩
      simpa only [h4, mul_pos_iff_of_pos_left h3] using h2.symm
  have hlt : {w | g (p w) < 0}.ncard < {w | 0 < g (p w)}.ncard := by
    refine lt_of_lt_of_le (Set.ncard_lt_ncard (t := {w | 0 < c * signedArea (p x) (p y) (p w)})
      ⟨fun w hw => ?_, fun h2 => ?_⟩ (Set.toFinite _)) (hbal ▸ Set.ncard_le_ncard (fun w hw => ?_)
        (Set.toFinite _))
    · have hx : w ≠ x := by rintro rfl; exact hgx.not_gt hw
      have hy : w ≠ y := by rintro rfl; exact hgy.not_gt hw
      have hz : w ≠ z := by rintro rfl; exact hgz.not_lt hw
      exact (hopp w hx hy hz).2.1 hw
    · exact hgz.not_lt (h2 (show z ∈ {w | 0 < c * signedArea (p x) (p y) (p w)} from hc0))
    · have hw' : c * signedArea (p x) (p y) (p w) < 0 := hw
      have hx : w ≠ x := by rintro rfl; simp at hw'
      have hy : w ≠ y := by rintro rfl; simp at hw'
      have hz : w ≠ z := by rintro rfl; exact hc0.not_gt hw'
      exact (hopp w hx hy hz).1.2 hw
  have h2 := ncard_adj_pos_eq_add_one hp (by rwa [Nat.card_eq_fintype_card]) hgz hg0 hlt
  have h3 : {w | (halvingGraph p).Adj z w ∧ Cross p s(x, y) s(z, w)} =
      {w | (halvingGraph p).Adj z w ∧ 0 < g (p w)} := by
    ext w
    refine and_congr_right fun hw => ?_
    have hx : w ≠ x := by rintro rfl; exact h1.1 hw.symm
    have hy : w ≠ y := by rintro rfl; exact h1.2 hw.symm
    rw [h.cross_xy_iff hp ⟨hx, hy, hw.ne'⟩, (hopp w hx hy hw.ne').1]
  have h4 : (halvingGraph p).neighborSet z = {w | (halvingGraph p).Adj z w ∧ 0 < g (p w)} ∪
      {w | (halvingGraph p).Adj z w ∧ g (p w) < 0} := by
    ext w
    constructor
    · intro hw
      have hw : (halvingGraph p).Adj z w := hw
      exact (hg0 w hw.ne').lt_or_gt.symm.imp (⟨hw, ·⟩) (⟨hw, ·⟩)
    · rintro (hw | hw) <;> exact hw.1
  have h5 : Disjoint {w | (halvingGraph p).Adj z w ∧ 0 < g (p w)}
      {w | (halvingGraph p).Adj z w ∧ g (p w) < 0} :=
    Set.disjoint_left.2 fun w h6 h7 => h6.2.not_gt h7.2
  rw [h3, h4, Set.ncard_union_eq h5, h2]
  ring

omit [DecidableEq ι] [Fintype ι] in
/-- A pair of indices contains a point outside of the triangle or is one of its edges. -/
private theorem exists_or_eq (x y z : ι) {e : Sym2 ι} (he : ¬ e.IsDiag) :
    (∃ k l, e = s(k, l) ∧ k ≠ l ∧ k ≠ x ∧ k ≠ y ∧ k ≠ z) ∨
      e = s(x, y) ∨ e = s(x, z) ∨ e = s(y, z) := by
  induction e using Sym2.ind with | _ k l => ?_
  have hne : k ≠ l := he
  by_cases hk : k ≠ x ∧ k ≠ y ∧ k ≠ z
  · exact .inl ⟨k, l, rfl, hne, hk⟩
  by_cases hl : l ≠ x ∧ l ≠ y ∧ l ≠ z
  · exact .inl ⟨l, k, Sym2.eq_swap, hne.symm, hl⟩
  right
  have hk' : k = x ∨ k = y ∨ k = z := by tauto
  have hl' : l = x ∨ l = y ∨ l = z := by tauto
  rcases hk' with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;> simp at hne ⊢

/-- **A mutation without halving edges between the three points** changes neither the graph of
halving edges nor the number of crossings. -/
theorem halvingGraph_eq_and_ncard_crossingPairs_eq (h : PassesSegment p q x y z)
    (hp : InGeneralPosition p) (hq : InGeneralPosition q) (h1 : ¬ (halvingGraph p).Adj x y)
    (h2 : ¬ (halvingGraph p).Adj x z) : halvingGraph p = halvingGraph q ∧
      (halvingDrawing hp).crossingPairs.ncard = (halvingDrawing hq).crossingPairs.ncard := by
  classical
  obtain ⟨⟨-, -, h3⟩, h4, h5, h6⟩ :
      (¬ (halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      ¬ (halvingGraph q).Adj x y ∧ ¬ (halvingGraph q).Adj x z ∧ ¬ (halvingGraph q).Adj y z := by
    have := h.halvingGraph_adj hp hq
    tauto
  have hform : ∀ {r : ι → ℝ²}, ¬ (halvingGraph r).Adj x y → ¬ (halvingGraph r).Adj x z →
      ¬ (halvingGraph r).Adj y z → ∀ e ∈ (halvingGraph r).edgeSet,
      ∃ k l, e = s(k, l) ∧ k ≠ l ∧ k ≠ x ∧ k ≠ y ∧ k ≠ z := by
    intro r a1 a2 a3 e he
    rcases exists_or_eq x y z (SimpleGraph.not_isDiag_of_mem_edgeSet _ he) with a | rfl | rfl | rfl
    · exact a
    · exact absurd he a1
    · exact absurd he a2
    · exact absurd he a3
  have hG : halvingGraph p = halvingGraph q := by
    refine SimpleGraph.edgeSet_injective (Set.ext fun e => ⟨fun he => ?_, fun he => ?_⟩)
    · obtain ⟨k, l, rfl, -, hk⟩ := hform h1 h2 h3 e he
      exact (h.halvingGraph_adj_iff hp hq hk.1 hk.2.1 hk.2.2 l).1 he
    · obtain ⟨k, l, rfl, -, hk⟩ := hform h4 h5 h6 e he
      exact (h.halvingGraph_adj_iff hp hq hk.1 hk.2.1 hk.2.2 l).2 he
  refine ⟨hG, Nat.eq_of_mul_eq_mul_left two_pos ?_⟩
  have hE : edges p = edges q := by
    ext e
    rw [mem_edges, mem_edges, hG]
  rw [two_mul_ncard_crossingPairs_eq hp, two_mul_ncard_crossingPairs_eq hq, ← hE]
  refine sum_congr rfl fun e he => sum_congr rfl fun f hf => ?_
  obtain ⟨i, j, rfl, hij, hi⟩ := hform h1 h2 h3 e (mem_edges.1 he)
  obtain ⟨k, l, rfl, hkl, hk⟩ := hform h1 h2 h3 f (mem_edges.1 hf)
  simp only [h.cross_iff hp hq hij hkl hi hk]

/-- The halving edges before and after the mutation, with the set `S` of the common ones. -/
private theorem exists_common_edges (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hxy : (halvingGraph p).Adj x y) : ∃ S : Finset (Sym2 ι),
      (edges p = insert s(x, y) S ∧ s(x, y) ∉ S) ∧
      (edges q = insert s(x, z) (insert s(y, z) S) ∧ s(x, z) ∉ insert s(y, z) S ∧ s(y, z) ∉ S) ∧
      ∀ e ∈ S, ∃ k l, e = s(k, l) ∧ k ≠ l ∧ k ≠ x ∧ k ≠ y ∧ k ≠ z := by
  obtain ⟨⟨-, h2, h3⟩, h4, h5, h6⟩ :
      (((halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      ¬ (halvingGraph q).Adj x y ∧ (halvingGraph q).Adj x z ∧ (halvingGraph q).Adj y z) := by
    have := h.halvingGraph_adj hp hq
    tauto
  have hS : ∀ e ∈ (edges p).erase s(x, y),
      ∃ k l, e = s(k, l) ∧ k ≠ l ∧ k ≠ x ∧ k ≠ y ∧ k ≠ z := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_erase.1 he
    rw [mem_edges] at he2
    rcases exists_or_eq x y z (SimpleGraph.not_isDiag_of_mem_edgeSet _ he2) with
      h7 | rfl | rfl | rfl
    · exact h7
    · exact absurd rfl he1
    · exact absurd he2 h2
    · exact absurd he2 h3
  refine ⟨(edges p).erase s(x, y), ⟨(insert_erase (mem_edges.2 hxy)).symm, notMem_erase _ _⟩,
    ⟨?_, ?_, fun he => h3 (mem_edges.1 (mem_of_mem_erase he))⟩, hS⟩
  · ext e
    constructor
    · intro he
      rw [mem_edges] at he
      rcases exists_or_eq x y z (SimpleGraph.not_isDiag_of_mem_edgeSet _ he) with
        ⟨k, l, rfl, -, hk⟩ | rfl | rfl | rfl
      · refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨fun h7 => ?_, ?_⟩))
        · rcases Sym2.eq_iff.1 h7 with ⟨h8, -⟩ | ⟨h8, -⟩
          · exact hk.1 h8
          · exact hk.2.1 h8
        · exact mem_edges.2 ((h.halvingGraph_adj_iff hp hq hk.1 hk.2.1 hk.2.2 l).2 he)
      · exact absurd he h4
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
    · intro he
      rcases mem_insert.1 he with rfl | he
      · exact mem_edges.2 h5
      rcases mem_insert.1 he with rfl | he
      · exact mem_edges.2 h6
      obtain ⟨k, l, rfl, -, hk⟩ := hS e he
      exact mem_edges.2 ((h.halvingGraph_adj_iff hp hq hk.1 hk.2.1 hk.2.2 l).1
        (mem_edges.1 (mem_of_mem_erase he)))
  · rw [mem_insert, not_or]
    refine ⟨fun he => ?_, fun he => h2 (mem_edges.1 (mem_of_mem_erase he))⟩
    rcases Sym2.eq_iff.1 he with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact h.xy h7
    · exact h.xz h7

open Classical in
/-- The edges that cross `{x, y}` before the mutation, and those that cross the two edges after
it. -/
private theorem sum_cross_eq (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) {S : Finset (Sym2 ι)} (hE : edges p = insert s(x, y) S)
    (hS : ∀ e ∈ S, ∃ k l, e = s(k, l) ∧ k ≠ l ∧ k ≠ x ∧ k ≠ y ∧ k ≠ z) :
    ∑ f ∈ S, (if Cross p s(x, y) f then 1 else 0) =
      ∑ f ∈ S, (if Cross q s(x, z) f then 1 else 0) +
        ∑ f ∈ S, (if Cross q s(y, z) f then 1 else 0) +
        {w | (halvingGraph p).Adj z w ∧ Cross p s(x, y) s(z, w)}.ncard := by
  have h1 : {w | (halvingGraph p).Adj z w ∧ Cross p s(x, y) s(z, w)}.ncard =
      ∑ f ∈ S, if z ∈ f ∧ Cross p s(x, y) f then 1 else 0 := by
    rw [← card_filter, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun w _ => s(z, w)) (fun w hw => ?_)
      (fun v w _ _ h2 => Sym2.congr_right.1 h2) fun f hf => ?_
    · refine mem_coe.2 (mem_filter.2 ⟨?_, Sym2.mem_mk_left _ _, hw.2⟩)
      have h2 : s(z, w) ∈ insert s(x, y) S := hE ▸ mem_edges.2 hw.1
      exact (mem_insert.1 h2).resolve_left fun h3 => hw.2.1 h3.symm
    · obtain ⟨h2, h3, h4⟩ := mem_filter.1 (mem_coe.1 hf)
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 h3
      exact ⟨w, ⟨mem_edges.1 (hE ▸ mem_insert_of_mem h2), h4⟩, rfl⟩
  rw [h1, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨k, l, rfl, hkl, hk⟩ := hS f hf
  by_cases hl : l = z
  · subst hl
    have h2 := not_cross_self hq h.xz hk.2.2
    have h3 := not_cross_self hq h.yz hk.2.2
    rw [Sym2.eq_swap (a := l)] at h2 h3
    simp [h2, h3]
  · have h2 : z ∉ s(k, l) := by
      rw [Sym2.mem_iff, not_or]
      exact ⟨hk.2.2.symm, Ne.symm hl⟩
    simp only [h2, false_and, ite_false, add_zero]
    exact h.ite_cross_eq_add hp hq hkl hk hl

/-- **The change of the number of crossings.** Let the number of points be even, and let the point
`z` pass over the halving edge `{x, y}`. If `z` has the degree `2 r + 1` before the mutation, then
the number of crossings decreases by `r + 1`. -/
theorem two_mul_ncard_crossingPairs (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hn : Even (Fintype.card ι)) (hxy : (halvingGraph p).Adj x y) :
    2 * (halvingDrawing hp).crossingPairs.ncard = 2 * (halvingDrawing hq).crossingPairs.ncard +
      (((halvingGraph p).neighborSet z).ncard + 1) := by
  classical
  obtain ⟨S, ⟨hEp, hxyS⟩, ⟨hEq, hxzS, hyzS⟩, hS⟩ := h.exists_common_edges hp hq hxy
  have hs : ∀ (r : ι → ℝ²) (e f : Sym2 ι),
      (if Cross r e f then 1 else 0 : ℕ) = if Cross r f e then 1 else 0 := fun r e f => by
    simp only [cross_comm]
  have h0 : ∀ (r : ι → ℝ²) (e : Sym2 ι), (if Cross r e e then 1 else 0 : ℕ) = 0 := fun r e =>
    ite_eq_right fun h1 => h1.1 rfl
  have h1 : (if Cross q s(x, z) s(y, z) then 1 else 0 : ℕ) = 0 := by
    rw [Sym2.eq_swap (a := y)]
    exact ite_eq_right (not_cross_self hq h.xz h.yz)
  have h2 : ∑ e ∈ S, ∑ f ∈ S, (if Cross p e f then 1 else 0 : ℕ) =
      ∑ e ∈ S, ∑ f ∈ S, if Cross q e f then 1 else 0 :=
    sum_congr rfl fun e he => sum_congr rfl fun f hf => by
      obtain ⟨i, j, rfl, hij, hi⟩ := hS e he
      obtain ⟨k, l, rfl, hkl, hk⟩ := hS f hf
      simp only [h.cross_iff hp hq hij hkl hi hk]
  rw [two_mul_ncard_crossingPairs_eq hp, two_mul_ncard_crossingPairs_eq hq, hEp, hEq,
    sum_insert_symm hxyS (hs p) (h0 p _), sum_insert_symm hxzS (hs q) (h0 q _),
    sum_insert_symm hyzS (hs q) (h0 q _), sum_insert hyzS, h1, h2, h.sum_cross_eq hp hq hEp hS,
    ← h.two_mul_ncard_cross hp hq hn hxy]
  ring

end PassesSegment

end TopComb.KSets

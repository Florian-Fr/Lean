module

public import TopComb.Arrangement.PlaneSegments.Interlacing

@[expose] public section

/-!
# The number of sides on the boundary of a cell

Let `C` be a cell of `n` segments in the plane. The corners divide the segments into pieces, and a
piece can have the cell on one of its sides, or on both. A finite set `W` of pairs `(x, b)` is a
*system of sides* of `C` if it has exactly one pair for each piece and each side `b` on which the
piece faces `C`; the point `x` is a point of the piece (`TopComb.GraphSegment.IsSideSystem`).

There is such a system, and every system has at most `λ₃(4 n) + 12 n` members, where `λ₃` is the
maximal length of a Davenport–Schinzel sequence of order `3`. Overlapping segments and points are
allowed.

**Proof.** The pairs have a cyclic order (`TopComb.GraphSegment.CellOrder`). Each point `x` is
labelled by a segment that contains it, chosen such that the points with one label on one segment
are not separated by points with another label. With the side `b` there are `2 n` labels. The
properties of interlacing pairs are the hypotheses of
`TopComb.DavenportSchinzel.card_le_of_interlaced`; the exceptions are the pairs for which no segment
leaves the next corner on the side of the pair, and such a corner is an end of a segment.

## Main results

* `TopComb.GraphSegment.exists_isSideSystem`
* `TopComb.GraphSegment.IsSideSystem.card_le`
-/

noncomputable section

open Set Topology Complex

namespace TopComb.GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z v w : ℂ} {C : Set ℂ} {b : Bool}

/-- **A system of sides of `C`**: one pair `(x, b)` for each piece of the segments between corners
and each side `b` on which the piece faces `C`. -/
structure IsSideSystem (S : ι → GraphSegment) (C : Set ℂ) (W : Finset (ℂ × Bool)) : Prop where
  isRegular : ∀ p ∈ W, IsRegular S p.1
  faces : ∀ p ∈ W, Faces C p.2 p.1
  exists_linked : ∀ x b, IsRegular S x → Faces C b x → ∃ p ∈ W, p.2 = b ∧ Linked S p.1 x
  eq_of_linked : ∀ p ∈ W, ∀ q ∈ W, p.2 = q.2 → Linked S p.1 q.1 → p = q

/-- **Labels.** Every regular point can be labelled by a segment that contains it, such that a point
on the left of a point `y` that is on the segment of `y` has the same label as `y`. -/
theorem exists_label [Finite ι] (S : ι → GraphSegment) :
    ∃ lab : {x // IsRegular S x} → ι, (∀ x, x.1 ∈ (S (lab x)).toSet) ∧
      ∀ x y, x.1.re ≤ y.1.re → x.1 ∈ (S (lab y)).toSet → lab x = lab y := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let key : ι → ℝ ×ₗ Fin m := fun i => toLex ((S i).right, e i)
  have hkey : Function.Injective key := fun i j h =>
    e.injective (congrArg (fun p => (ofLex p).2) h)
  have hmax (x : {x // IsRegular S x}) : ∃ i, x.1 ∈ (S i).toSet ∧
      ∀ j, x.1 ∈ (S j).toSet → key j ≤ key i := by
    obtain ⟨i, hi, h⟩ := (toFinite {i | x.1 ∈ (S i).toSet}).exists_maximalFor key _
      (mem_carrier.1 x.2.1)
    exact ⟨i, hi, fun j hj => (le_total (key j) (key i)).elim id fun h' => h hj h'⟩
  choose lab h1 h2 using hmax
  refine ⟨lab, h1, fun x y hxy hx => hkey ((h2 y _ ?_).antisymm (h2 x _ hx))⟩
  have h3 : (S (lab y)).right ≤ (S (lab x)).right := by
    have h4 := h2 x _ hx
    rw [Prod.Lex.toLex_le_toLex] at h4
    rcases h4 with h4 | h4
    exacts [h4.le, h4.1.le]
  exact ⟨(h1 x).1.trans hxy, (h1 y).2.1.trans h3, (h1 y).2.2.trans (x.2.eval_eq hx (h1 x) _)⟩

/-- Regular points of one segment with the same next corner are linked. -/
theorem linked_of_isNextCorner (hx : IsRegular S x) (hy : IsRegular S y) (hxi : x ∈ (S i).toSet)
    (hyi : y ∈ (S i).toSet) (h1 : IsNextCorner S i x v) (h2 : IsNextCorner S i y v) :
    Linked S x y := by
  rcases le_total x.re y.re with h | h
  · exact (h1.linked hx hxi hyi h h2.2.2.1).2.symm
  · exact (h2.linked hy hyi hxi h h1.2.2.1).2

/-- **A cell has a finite system of sides.** -/
theorem exists_isSideSystem [Finite ι] (S : ι → GraphSegment) (C : Set ℂ) :
    ∃ W, IsSideSystem S C W := by
  classical
  let Q := {p : ℂ × Bool // IsRegular S p.1 ∧ Faces C p.2 p.1}
  let r : Setoid Q :=
    { r := fun p q => p.1.2 = q.1.2 ∧ Linked S p.1.1 q.1.1
      iseqv := ⟨fun p => ⟨rfl, Linked.refl p.2.1⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
        fun {_ q _} h h' => ⟨h.1.trans h'.1, h.2.trans q.2.1 h'.2⟩⟩ }
  have hnext (p : Q) : ∃ iv : ι × corners S, p.1.1 ∈ (S iv.1).toSet ∧
      IsNextCorner S iv.1 p.1.1 iv.2 := by
    obtain ⟨i, hi⟩ := mem_carrier.1 p.2.1.1
    obtain ⟨v, hv⟩ := exists_isNextCorner p.2.1 hi
    exact ⟨(i, ⟨v, hv.1⟩), hi, hv⟩
  choose nx hnx1 hnx2 using hnext
  have _ : Finite (corners S) := finite_corners
  have hfin : Finite (Quotient r) := by
    refine Finite.of_injective (fun c : Quotient r => (nx c.out, c.out.1.2)) fun c d h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1 : nx c.out = nx d.out := h1
    rw [← Quotient.out_equiv_out]
    refine ⟨h2, linked_of_isNextCorner c.out.2.1 d.out.2.1 (hnx1 _) (h1 ▸ hnx1 d.out)
      (hnx2 _) (h1 ▸ hnx2 d.out)⟩
  have _ := Fintype.ofFinite (Quotient r)
  refine ⟨Finset.univ.image fun c : Quotient r => c.out.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
    exact c.out.2.1
  · intro p hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
    exact c.out.2.2
  · intro x b hx hf
    have h : r.r (Quotient.out (Quotient.mk r ⟨(x, b), hx, hf⟩)) ⟨(x, b), hx, hf⟩ :=
      Quotient.mk_out _
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), h.1, h.2⟩
  · intro p hp q hq h1 h2
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hq
    have h3 : c = d := Quotient.out_equiv_out.1 ⟨h1, h2⟩
    rw [h3]

namespace IsSideSystem

variable {W : Finset (ℂ × Bool)}

/-- A flat corner determines the pair on its left. -/
private theorem eq_of_isFlat (h : IsSideSystem S C W) {p q : ℂ × Bool} (hp : p ∈ W) (hq : q ∈ W)
    (hpi : p.1 ∈ (S i).toSet) (hqj : q.1 ∈ (S j).toSet) (hb : p.2 = q.2)
    (hpv : IsNextCorner S i p.1 v) (hqv : IsNextCorner S j q.1 v) (hpf : IsFlat S p.2 i v)
    (hqf : IsFlat S q.2 j v) : p = q := by
  have hslope : (S i).slope = (S j).slope := by
    refine mul_left_cancel₀ (side_ne_zero p.2) (le_antisymm ?_ ?_)
    · exact (hpf j hqv.2.1).1 (hqj.1.trans_lt hqv.2.2.1)
    · exact hb ▸ (hqf i hpv.2.1).1 (hpi.1.trans_lt hpv.2.2.1)
  have hev := eval_eq_of_slope_eq hpv.2.1 hqv.2.1 hslope
  refine h.eq_of_linked p hp q hq hb ?_
  rcases le_total p.1.re q.1.re with hle | hle
  · refine (hpv.linked (h.isRegular p hp) hpi (y := q.1) ?_ hle hqv.2.2.1).2.symm
    exact ⟨hpi.1.trans hle, hqv.2.2.1.le.trans hpv.2.1.2.1, hqj.2.2.trans (hev _).symm⟩
  · refine (hqv.linked (h.isRegular q hq) hqj (y := p.1) ?_ hle hpv.2.2.1).2
    exact ⟨hqj.1.trans hle, hpv.2.2.1.le.trans hqv.2.1.2.1, hpi.2.2.trans (hev _)⟩

/-- Between two pairs of a system on one side of a segment there is a corner. -/
private theorem re_lt_of_isNextCorner (h : IsSideSystem S C W) {p q : ℂ × Bool} (hp : p ∈ W)
    (hq : q ∈ W) (hpi : p.1 ∈ (S i).toSet) (hqi : q.1 ∈ (S i).toSet) (hb : p.2 = q.2)
    (hlt : p.1.re < q.1.re) (hv : IsNextCorner S i p.1 v) : v.re < q.1.re := by
  by_contra! hle
  have hne : q.1.re ≠ v.re := fun h' =>
    (h.isRegular q hq).2 (eq_of_re_eq hqi hv.2.1 h' ▸ hv.1)
  have := h.eq_of_linked p hp q hq hb
    (hv.linked (h.isRegular p hp) hpi hqi hlt.le (lt_of_le_of_ne hle hne)).2.symm
  exact hlt.ne (by rw [this])

/-- A pair for the segment that leaves a corner which is not flat. -/
private theorem exists_attached [Finite ι] (h : IsSideSystem S C W) (hC : IsCell S C)
    {p : ℂ × Bool} (hp : p ∈ W) (hpi : p.1 ∈ (S i).toSet) (hv : IsNextCorner S i p.1 v)
    (hflat : ¬ IsFlat S p.2 i v) : ∃ w ∈ W, 0 < side p.2 * (w.1.im - (S i).eval w.1.re) ∧
      ∀ z ∈ segment ℝ v w.1, z ∈ carrier S ∧
        (z = v ∨ 0 < side p.2 * (z.im - (S i).eval z.re)) := by
  obtain ⟨j, c, w, hvj, hwj, hw, hf, hpos, hno⟩ := exists_faces_of_not_isFlat hC
    (h.isRegular p hp) hpi (h.faces p hp) hv hflat
  obtain ⟨q, hq, -, hqw⟩ := h.exists_linked w c hw hf
  have hqj := hqw.mem_toSet hw hwj
  have hvm := hqw.notMem_uIcc hw hwj hv.1 hvj
  -- the points of the line of `S j` on the same side of `v` as `w`
  have hsgn {z : ℂ} (hz : z ∈ (S j).toSet) (hzw : 0 < (z.re - v.re) * (w.re - v.re)) :
      0 < side p.2 * (z.im - (S i).eval z.re) := by
    rw [hz.2.2, eval_sub_eval hvj hv.2.1]
    rw [hwj.2.2, eval_sub_eval hvj hv.2.1] at hpos
    have h1 : 0 < (side p.2 * (((S j).slope - (S i).slope) * (w.re - v.re))) *
        ((z.re - v.re) * (w.re - v.re)) := mul_pos hpos hzw
    have h2 : (side p.2 * (((S j).slope - (S i).slope) * (z.re - v.re))) * (w.re - v.re) ^ 2 =
        (side p.2 * (((S j).slope - (S i).slope) * (w.re - v.re))) *
          ((z.re - v.re) * (w.re - v.re)) := by ring
    exact pos_of_mul_pos_left (h2 ▸ h1) (sq_nonneg _)
  have hqv : 0 < (q.1.re - v.re) * (w.re - v.re) := by
    rw [mem_uIcc, not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at hvm
    rcases hvm with ⟨h1 | h1, h2 | h2⟩
    · exact mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h2) (sub_neg.2 h1)
  refine ⟨q, hq, hsgn hqj hqv, fun z hz => ⟨mem_carrier.2 ⟨j,
    (convex_toSet _).segment_subset hvj hqj hz⟩, ?_⟩⟩
  by_cases hzv : z = v
  · exact Or.inl hzv
  · refine Or.inr (hsgn ((convex_toSet _).segment_subset hvj hqj hz) ?_)
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht fun h0 => hzv ?_
      rw [← h0] at hst ⊢
      simp [show s = 1 by linarith]
    have h3 : (s • v + t • q.1).re - v.re = t * (q.1.re - v.re) := by
      simp only [add_re, real_smul, re_ofReal_mul]
      linear_combination v.re * hst
    rw [h3, mul_assoc]
    exact mul_pos ht0 hqv

/-- **The number of sides on the boundary of a cell** of `n` segments is at most
`λ₃(4 n) + 12 n`. -/
theorem card_le [Fintype ι] (h : IsSideSystem S C W) (hC : IsCell S C) :
    W.card ≤ DavenportSchinzel.maxLength 3 (4 * Fintype.card ι) + 12 * Fintype.card ι := by
  classical
  obtain ⟨O⟩ := exists_cellOrder hC W fun p hp => ⟨h.isRegular p hp, h.faces p hp⟩
  obtain ⟨lab, hlab1, hlab2⟩ := exists_label S
  have hreg (p : W) : IsRegular S p.1.1 := h.isRegular p.1 p.2
  let lb : W → ι := fun p => lab ⟨p.1.1, hreg p⟩
  have hmem (p : W) : p.1.1 ∈ (S (lb p)).toSet := hlab1 ⟨p.1.1, hreg p⟩
  let R : Finset W := Finset.univ.filter fun p =>
    ∃ v, IsNextCorner S (lb p) p.1.1 v ∧ IsFlat S p.1.2 (lb p) v
  have hR : R.card ≤ 4 * Fintype.card ι := by
    have hex : ∀ p ∈ R, ∃ v, IsNextCorner S (lb p) p.1.1 v ∧ IsFlat S p.1.2 (lb p) v :=
      fun p hp => (Finset.mem_filter.1 hp).2
    choose! f hf1 hf2 using hex
    have h1 : (finite_ends (S := S)).toFinset.card ≤ 2 * Fintype.card ι := by
      have h2 : (finite_ends (S := S)).toFinset = Finset.univ.image fun p : ι × Bool =>
          (S p.1).point (cond p.2 (S p.1).left (S p.1).right) := by
        ext z; simp [ends]
      rw [h2]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    calc R.card ≤ ((finite_ends (S := S)).toFinset ×ˢ (Finset.univ : Finset Bool)).card := by
          refine Finset.card_le_card_of_injOn (fun p => (f p, p.1.2)) (fun p hp => ?_) ?_
          · have := (hf2 p hp).mem_ends (hf1 p hp).1
            simp [this]
          · intro p hp q hq hpq
            obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hpq
            have h2 : f p = f q := h2
            exact Subtype.ext (h.eq_of_isFlat p.2 q.2 (hmem p) (hmem q) h3 (hf1 p hp)
              (h2 ▸ hf1 q hq) (hf2 p hp) (h2 ▸ hf2 q hq))
      _ ≤ 4 * Fintype.card ι := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
          omega
  have hmem' {p q : W} (hpq : (lb p, p.1.2) = (lb q, q.1.2)) :
      q.1.1 ∈ (S (lb p)).toSet ∧ q.1.2 = p.1.2 := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    have h1 : lb p = lb q := h1
    exact ⟨h1 ▸ hmem q, h2.symm⟩
  have key := DavenportSchinzel.card_le_of_interlaced (θ := O.θ) O.injective
    (fun p : W => (lb p, p.1.2)) (fun p => p.1.1.re) R ?_ ?_ ?_ ?_
  · rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] at key
    have : 2 * (Fintype.card ι * 2) = 4 * Fintype.card ι := by ring
    rw [this] at key
    omega
  · -- the position determines the point
    intro p q hpq hre
    obtain ⟨h1, h2⟩ := hmem' hpq
    exact Subtype.ext (Prod.ext (eq_of_re_eq (hmem p) h1 hre) h2.symm)
  · -- the points of one label
    intro p q r s hq hr hs h1 h2 h3
    obtain ⟨hq1, hq2⟩ := hmem' hq
    obtain ⟨hr1, hr2⟩ := hmem' hr
    obtain ⟨hs1, hs2⟩ := hmem' hs
    refine O.interlaced_of_mem_segment hC hreg (hmem p) hr1 hs1 hq1 rfl hr2 hs2
      (mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)) (fun h' => h1.ne' (by rw [h']))
      (fun h' => h2.ne (by rw [h'])) ?_ ?_ (Or.inl ⟨rfl, hq2⟩)
    · rw [uIcc_of_le (h1.trans h2).le]
      exact fun h' => h3.not_ge h'.2
    · intro z hz
      rw [segment_same, mem_singleton_iff] at hz
      exact ⟨hz ▸ (hreg q).1, Or.inl hz⟩
  · -- two labels
    intro p₁ p₂ p₃ q₁ q₂ h12 h32 hq hne hbet hI1 hI2
    obtain ⟨hp1, hb1⟩ := hmem' h12.symm
    obtain ⟨hp3, hb3⟩ := hmem' h32.symm
    obtain ⟨hq2, hb2⟩ := hmem' hq
    by_cases hl : lb p₂ = lb q₁
    · have hbne : q₁.1.2 = !p₂.1.2 := by
        by_contra h'
        exact hne (Prod.ext hl (by simpa using (Ne.symm h')))
      exact O.not_interlaced_of_sides hC hreg hp1 (hmem p₂) (hl ▸ hmem q₁) (hl ▸ hq2) hb1 rfl hbne
        (hb2.trans hbne) hI1
    · obtain ⟨z, hz1, hz2⟩ := O.exists_mem_segment_of_interlaced hC hreg hI1 hp1 (hmem p₂)
        (hmem q₁) hq2
      obtain ⟨z', hz1', hz2'⟩ := O.exists_mem_segment_of_interlaced hC hreg hI2 (hmem p₂) hp3
        (hmem q₁) hq2
      have hzi := (convex_toSet _).segment_subset hp1 (hmem p₂) hz1
      have hzi' := (convex_toSet _).segment_subset (hmem p₂) hp3 hz1'
      have hzj := (convex_toSet _).segment_subset (hmem q₁) hq2 hz2
      have hzj' := (convex_toSet _).segment_subset (hmem q₁) hq2 hz2'
      have hr1 := CellOrder.re_mem_uIcc_of_mem_segment hz1
      have hr1' := CellOrder.re_mem_uIcc_of_mem_segment hz1'
      have hr2 := CellOrder.re_mem_uIcc_of_mem_segment hz2
      have hr2' := CellOrder.re_mem_uIcc_of_mem_segment hz2'
      have hbz : p₂.1.1.re ∈ uIcc z.re z'.re := by
        rw [mem_uIcc] at hbet hr1 hr1' ⊢
        rcases hbet with hbet | hbet
        · left
          constructor
          · rcases hr1 with h' | h' <;> linarith
          · rcases hr1' with h' | h' <;> linarith
        · right
          constructor
          · rcases hr1' with h' | h' <;> linarith
          · rcases hr1 with h' | h' <;> linarith
      by_cases hs : (S (lb p₂)).slope = (S (lb q₁)).slope
      · -- the segments are on one line
        have hbq : p₂.1.1.re ∈ uIcc q₁.1.1.re q₂.1.1.re := uIcc_subset_uIcc hr2 hr2' hbz
        have hp2 : p₂.1.1 ∈ (S (lb q₁)).toSet := by
          refine ⟨?_, ?_, (hmem p₂).2.2.trans (eval_eq_of_slope_eq hzi hzj hs _)⟩
          · rcases mem_uIcc.1 hbq with h' | h'
            exacts [(hmem q₁).1.trans h'.1, hq2.1.trans h'.1]
          · rcases mem_uIcc.1 hbq with h' | h'
            exacts [h'.2.trans hq2.2.1, h'.2.trans (hmem q₁).2.1]
        rcases mem_uIcc.1 hbq with h' | h'
        · have h1 : lb q₁ = lb q₂ := congrArg Prod.fst hq
          exact hl ((hlab2 ⟨_, hreg p₂⟩ ⟨_, hreg q₂⟩ h'.2 (by
            change _ ∈ (S (lb q₂)).toSet
            rwa [← h1])).trans h1.symm)
        · exact hl (hlab2 ⟨_, hreg p₂⟩ ⟨_, hreg q₁⟩ h'.2 hp2)
      · have hzz := eq_of_mem_of_slope_ne hzi hzj hzi' hzj' hs
        rw [← hzz, uIcc_self, mem_singleton_iff] at hbz
        have hzp := eq_of_re_eq (hmem p₂) hzi hbz
        exact hs ((hreg p₂).slope_eq (hmem p₂) (hzp ▸ hzj))
  · -- neighbours
    intro p q t hq ht hlt htn hpR
    obtain ⟨hq1, hq2⟩ := hmem' hq
    obtain ⟨ht1, ht2⟩ := hmem' ht
    obtain ⟨v, hv⟩ := exists_isNextCorner (hreg p) (hmem p)
    have hflat : ¬ IsFlat S p.1.2 (lb p) v := fun hf =>
      hpR (Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, hf⟩)
    have hvq := h.re_lt_of_isNextCorner p.2 q.2 (hmem p) hq1 hq2.symm hlt hv
    obtain ⟨w, hw, hw1, hw2⟩ := h.exists_attached hC p.2 (hmem p) hv hflat
    refine ⟨⟨w, hw⟩, O.interlaced_of_mem_segment hC hreg (hmem p) hq1 ht1 hv.2.1 rfl hq2 ht2
      (mem_uIcc.2 (Or.inl ⟨hv.2.2.1.le, hvq.le⟩)) (fun h' => hv.2.2.1.ne' (by rw [h']))
      (fun h' => hvq.ne (by rw [h'])) ?_ hw2 (Or.inr hw1)⟩
    rwa [uIcc_of_le hlt.le]

end IsSideSystem

end TopComb.GraphSegment

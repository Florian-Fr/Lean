module

public import TopComb.Arrangement.PlaneSegments.CellOrders
public import TopComb.DavenportSchinzel.CyclicWords

@[expose] public section

/-!
# Interlacing pairs on the boundary of a cell

For the order of points on the boundary of a cell of an arrangement of
segments (`TopComb.GraphSegment.CellOrder`) three properties of interlacing pairs
(`TopComb.Interlaced`) are proved.

* `CellOrder.exists_mem_segment_of_interlaced`: if two points of one segment and two points of
  another segment interlace, then the parts of the segments between the points meet.
* `CellOrder.not_interlaced_of_sides`: two points that are seen from one side of a segment do not
  interlace with two points that are seen from the other side.
* `CellOrder.interlaced_of_mem_segment`: let `p`, `q`, `t` be points that are seen from the same
  side of a segment, with `t` outside the part between `p` and `q`. If a point `w` is attached to
  this part on this side, then `p`, `q` and `w`, `t` interlace.

In each case curves along the segments, or near them, would otherwise contradict the property of the
order.
-/

noncomputable section

open Set Metric Topology Complex Filter

namespace TopComb

namespace GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z v : ℂ} {C : Set ℂ} {b : Bool}
  {W : Finset (ℂ × Bool)}

namespace CellOrder

variable (O : CellOrder S C W) {p q r s t w : W}

theorem ε_pos : 0 < O.ε := O.δ_pos.trans_le O.δ_le

/-- Disjoint curves that avoid the sets `K` of the other pair do not belong to interlacing pairs. -/
theorem not_interlaced {Z Z' : Set ℂ} (hZ : JoinedIn Z (O.P p) (O.P q))
    (hZ' : JoinedIn Z' (O.P r) (O.P s)) (hr : Disjoint Z (O.K r)) (hs : Disjoint Z (O.K s))
    (hp : Disjoint Z' (O.K p)) (hq : Disjoint Z' (O.K q)) (hd : Disjoint Z Z') :
    ¬ Interlaced O.θ p q r s := by
  have key {p q : W} (hZ : JoinedIn Z (O.P p) (O.P q)) (hp : Disjoint Z' (O.K p))
      (hq : Disjoint Z' (O.K q)) (hpq : O.θ p < O.θ q) : ¬ Interlaced O.θ p q r s := by
    intro h
    rw [← not_nonempty_iff_eq_empty.trans disjoint_iff_inter_eq_empty.symm] at hd
    have hd' : ¬ (Z' ∩ Z).Nonempty := by rwa [inter_comm]
    rcases h.lt_or_lt hpq with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
    · exact hd' (O.meet s p r q h3 h1 h2 Z' Z hZ'.symm hZ hp hq hs hr)
    · exact hd (O.meet p r q s h1 h2 h3 Z Z' hZ hZ' hr hs hp hq)
    · exact hd' (O.meet r p s q h3 h1 h2 Z' Z hZ' hZ hp hq hr hs)
    · exact hd (O.meet p s q r h1 h2 h3 Z Z' hZ hZ'.symm hs hr hp hq)
  intro h
  rcases (O.injective.ne h.ne).lt_or_gt with hpq | hpq
  · exact key hZ hp hq hpq h
  · exact key hZ.symm hq hp hpq h.swap_left

theorem re_mem_uIcc_of_mem_segment (h : z ∈ segment ℝ x y) : z.re ∈ uIcc x.re y.re := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  simpa using convex_uIcc x.re y.re left_mem_uIcc right_mem_uIcc ha hb hab

/-! ### Hairs and segments -/

variable (hC : IsCell S C) (hW : ∀ p : W, IsRegular S p.1.1)

include hC in
theorem disjoint_carrier_K {A : Set ℂ} (hA : A ⊆ carrier S) (p : W) : Disjoint A (O.K p) :=
  disjoint_left.2 fun _ hz hz' => hC.subset_compl (O.K_subset p hz') (hA hz)

include hC hW in
theorem disjoint_hair_K (h : p ≠ q) : Disjoint (hair O.ε p.1) (O.K q) := by
  rw [disjoint_left]
  intro z hz hz'
  rcases eq_or_mem_openHair hz with rfl | hz
  · exact hC.subset_compl (O.K_subset q hz') (hW p).1
  · exact disjoint_left.1 (O.disjoint_K p q h) hz hz'

include hC in
/-- A hair meets the segments only in its first point. -/
theorem eq_of_mem_hair (hz : z ∈ hair O.ε p.1) (hzS : z ∈ carrier S) : z = p.1.1 :=
  (eq_or_mem_openHair hz).resolve_right fun h => hC.subset_compl (O.openHair_subset p h) hzS

include hC hW in
/-- Two hairs meet at most in a common first point. -/
theorem eq_of_mem_hair_of_mem_hair (h : p ≠ q) (hz : z ∈ hair O.ε p.1) (hz' : z ∈ hair O.ε q.1) :
    p.1.1 = q.1.1 := by
  rcases eq_or_mem_openHair hz with rfl | h1
  · exact O.eq_of_mem_hair hC hz' (hW p).1
  · rcases eq_or_mem_openHair hz' with rfl | h2
    · exact (O.eq_of_mem_hair hC hz (hW q).1).symm
    · exact (disjoint_left.1 (O.disjoint_openHair p q h) h1 h2).elim

theorem joinedIn_hair (p : W) : JoinedIn (hair O.ε p.1) (O.P p) p.1.1 :=
  JoinedIn.of_segment_subset ((convex_hair _ _).segment_subset
    (openHair_subset_hair (O.P_mem p)) (mem_hair_self O.ε_pos.le))

/-- The curve along two hairs and a set that joins their first points. -/
theorem joinedIn_union {A : Set ℂ} (h : JoinedIn A p.1.1 q.1.1) :
    JoinedIn (hair O.ε p.1 ∪ A ∪ hair O.ε q.1) (O.P p) (O.P q) :=
  (((O.joinedIn_hair p).mono (subset_union_left.trans subset_union_left)).trans
    (h.mono (subset_union_right.trans subset_union_left))).trans
    ((O.joinedIn_hair q).symm.mono subset_union_right)

include hC hW in
/-- **Interlacing pairs on two segments.** If `p, q` are on the segment `S i`, `r, s` are on the
segment `S j`, and the pairs interlace, then the parts between `p, q` and between `r, s` have a
common point. -/
theorem exists_mem_segment_of_interlaced (h : Interlaced O.θ p q r s) (hp : p.1.1 ∈ (S i).toSet)
    (hq : q.1.1 ∈ (S i).toSet) (hr : r.1.1 ∈ (S j).toSet) (hs : s.1.1 ∈ (S j).toSet) :
    ∃ z, z ∈ segment ℝ p.1.1 q.1.1 ∧ z ∈ segment ℝ r.1.1 s.1.1 := by
  have h1 : segment ℝ p.1.1 q.1.1 ⊆ carrier S := fun z hz =>
    mem_carrier.2 ⟨i, (convex_toSet _).segment_subset hp hq hz⟩
  have h2 : segment ℝ r.1.1 s.1.1 ⊆ carrier S := fun z hz =>
    mem_carrier.2 ⟨j, (convex_toSet _).segment_subset hr hs hz⟩
  have hpr := h.ne_and_ne
  by_contra! hne
  have hdK {a b c : W} (ha : a ≠ c) (hb : b ≠ c) {A : Set ℂ} (hA : A ⊆ carrier S) :
      Disjoint (hair O.ε a.1 ∪ A ∪ hair O.ε b.1) (O.K c) :=
    ((O.disjoint_hair_K hC hW ha).union_left (O.disjoint_carrier_K hC hA c)).union_left
      (O.disjoint_hair_K hC hW hb)
  refine O.not_interlaced (O.joinedIn_union (JoinedIn.of_segment_subset Subset.rfl))
    (O.joinedIn_union (JoinedIn.of_segment_subset Subset.rfl)) (hdK hpr.1 hpr.2.2.1 h1)
    (hdK hpr.2.1 hpr.2.2.2 h1) (hdK hpr.1.symm hpr.2.1.symm h2)
    (hdK hpr.2.2.1.symm hpr.2.2.2.symm h2) ?_ h
  -- common points of the curves
  have hpp := left_mem_segment ℝ p.1.1 q.1.1
  have hqq := right_mem_segment ℝ p.1.1 q.1.1
  have hrr := left_mem_segment ℝ r.1.1 s.1.1
  have hss := right_mem_segment ℝ r.1.1 s.1.1
  rw [disjoint_left]
  rintro z ((hz | hz) | hz) ((hz' | hz') | hz')
  · exact hne _ hpp (O.eq_of_mem_hair_of_mem_hair hC hW hpr.1 hz hz' ▸ hrr)
  · exact hne _ hpp (O.eq_of_mem_hair hC hz (h2 hz') ▸ hz')
  · exact hne _ hpp (O.eq_of_mem_hair_of_mem_hair hC hW hpr.2.1 hz hz' ▸ hss)
  · exact hne _ (O.eq_of_mem_hair hC hz' (h1 hz) ▸ hz) hrr
  · exact hne _ hz hz'
  · exact hne _ (O.eq_of_mem_hair hC hz' (h1 hz) ▸ hz) hss
  · exact hne _ hqq (O.eq_of_mem_hair_of_mem_hair hC hW hpr.2.2.1 hz hz' ▸ hrr)
  · exact hne _ hqq (O.eq_of_mem_hair hC hz (h2 hz') ▸ hz')
  · exact hne _ hqq (O.eq_of_mem_hair_of_mem_hair hC hW hpr.2.2.2 hz hz' ▸ hss)

/-! ### Curves near a segment -/

/-- The points at height at most `δ` on the side `b` of the part of a line above an interval. -/
def tube (T : GraphSegment) (b : Bool) (x y δ : ℝ) : Set ℂ :=
  {z | z.re ∈ uIcc x y ∧ 0 < side b * (z.im - T.eval z.re) ∧ side b * (z.im - T.eval z.re) ≤ δ}

theorem convex_tube (T : GraphSegment) (b : Bool) (x y δ : ℝ) : Convex ℝ (tube T b x y δ) := by
  intro z hz w hw s t hs ht hst
  have h1 := convex_uIcc x y hz.1 hw.1 hs ht hst
  have h2 := convex_Ioc 0 δ hz.2 hw.2 hs ht hst
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [smul_eq_mul] at h1 h2
  have h3 : side b * ((s • z + (1 - s) • w).im - T.eval (s • z + (1 - s) • w).re) =
      s * (side b * (z.im - T.eval z.re)) + (1 - s) * (side b * (w.im - T.eval w.re)) := by
    simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul, eval]
    ring
  exact ⟨by simpa using h1, h3 ▸ h2.1, h3 ▸ h2.2⟩

/-- The point at height `δ` over a point of the segment. -/
theorem add_mem_tube (hx : x ∈ (S i).toSet) {a c : ℝ} (h : x.re ∈ uIcc a c) {δ : ℝ} (hδ : 0 < δ) :
    x + ((side b * δ : ℝ) : ℂ) * I ∈ tube (S i) b a c δ := by
  have h1 : side b * ((x + ((side b * δ : ℝ) : ℂ) * I).im -
      (S i).eval (x + ((side b * δ : ℝ) : ℂ) * I).re) = δ := by
    have := hx.2.2
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one,
      add_zero, ← this, add_sub_cancel_left, ← mul_assoc, side_mul_side, one_mul]
  refine ⟨by simpa using h, ?_, ?_⟩ <;> rw [h1]
  exact hδ

/-- The points of the tube are near the segment. -/
theorem exists_dist_le_of_mem_tube (hx : x ∈ (S i).toSet) (hy : y ∈ (S i).toSet) {δ : ℝ}
    (hz : z ∈ tube (S i) b x.re y.re δ) : ∃ u ∈ (S i).toSet, dist z u ≤ δ := by
  refine ⟨(S i).point z.re, ?_, ?_⟩
  · rcases mem_uIcc.1 hz.1 with h | h
    exacts [point_mem (hx.1.trans h.1) (h.2.trans hy.2.1),
      point_mem (hy.1.trans h.1) (h.2.trans hx.2.1)]
  · have h1 : z - (S i).point z.re = ((z.im - (S i).eval z.re : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, h1, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      ← abs_side_mul b, abs_of_pos hz.2.1]
    exact hz.2.2

theorem disjoint_tube_K (hp : x ∈ (S i).toSet) (hq : y ∈ (S i).toSet) (r : W) :
    Disjoint (tube (S i) b x.re y.re O.δ) (O.K r) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨u, hu, hzu⟩ := exists_dist_le_of_mem_tube hp hq hz
  exact (O.lt_dist_K r z hz' u (mem_carrier.2 ⟨i, hu⟩)).not_ge hzu

/-- The height of a point of a hair whose first point is on the segment. -/
theorem side_mul_of_mem_hair {ε : ℝ} {p : ℂ × Bool} (hp : p.1 ∈ (S i).toSet) (hz : z ∈ hair ε p) :
    side p.2 * (z.im - (S i).eval z.re) = side p.2 * (z.im - p.1.im) := by
  rw [hz.1, hp.2.2]

theorem add_mem_openHair {ε δ : ℝ} (p : ℂ × Bool) (hδ : 0 < δ) (h : δ ≤ ε) :
    p.1 + ((side p.2 * δ : ℝ) : ℂ) * I ∈ openHair ε p := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [← mul_assoc, side_mul_side, hδ, h]

include hC hW in
/-- **The two sides of a segment.** Two pairs with points of the segment `S i` that face the cell on
different sides of the segment do not interlace. -/
theorem not_interlaced_of_sides (hp : p.1.1 ∈ (S i).toSet) (hq : q.1.1 ∈ (S i).toSet)
    (hr : r.1.1 ∈ (S i).toSet) (hs : s.1.1 ∈ (S i).toSet) (hpb : p.1.2 = b) (hqb : q.1.2 = b)
    (hrb : r.1.2 = !b) (hsb : s.1.2 = !b) : ¬ Interlaced O.θ p q r s := by
  have hne {a c : W} (ha : a.1.2 = b) (hc : c.1.2 = !b) : a ≠ c := by
    rintro rfl
    rw [ha] at hc
    cases b <;> simp at hc
  have hsub : segment ℝ r.1.1 s.1.1 ⊆ carrier S := fun z hz =>
    mem_carrier.2 ⟨i, (convex_toSet _).segment_subset hr hs hz⟩
  have hjoin (p : W) (hpb : p.1.2 = b) :
      JoinedIn (openHair O.ε p.1) (O.P p) (p.1.1 + ((side b * O.δ : ℝ) : ℂ) * I) :=
    JoinedIn.of_segment_subset ((convex_openHair _ _).segment_subset (O.P_mem p)
      (hpb ▸ add_mem_openHair p.1 O.δ_pos O.δ_le))
  have hZ : JoinedIn (openHair O.ε p.1 ∪ tube (S i) b p.1.1.re q.1.1.re O.δ ∪ openHair O.ε q.1)
      (O.P p) (O.P q) := by
    refine ((hjoin p hpb).mono (subset_union_left.trans subset_union_left)).trans
      (JoinedIn.trans (y := q.1.1 + ((side b * O.δ : ℝ) : ℂ) * I) ?_ ?_)
    · exact (JoinedIn.of_segment_subset ((convex_tube _ _ _ _ _).segment_subset
        (add_mem_tube hp left_mem_uIcc O.δ_pos)
        (add_mem_tube hq right_mem_uIcc O.δ_pos))).mono
          (subset_union_right.trans subset_union_left)
    · exact (hjoin q hqb).symm.mono subset_union_right
  have hZK {c : W} (hc : c.1.2 = !b) :
      Disjoint (openHair O.ε p.1 ∪ tube (S i) b p.1.1.re q.1.1.re O.δ ∪ openHair O.ε q.1)
        (O.K c) :=
    ((O.disjoint_K p c (hne hpb hc)).union_left (O.disjoint_tube_K hp hq c)).union_left
      (O.disjoint_K q c (hne hqb hc))
  have hZK' {c : W} (hc : c.1.2 = b) :
      Disjoint (hair O.ε r.1 ∪ segment ℝ r.1.1 s.1.1 ∪ hair O.ε s.1) (O.K c) :=
    ((O.disjoint_hair_K hC hW (hne hc hrb).symm).union_left
      (O.disjoint_carrier_K hC hsub c)).union_left (O.disjoint_hair_K hC hW (hne hc hsb).symm)
  refine O.not_interlaced hZ (O.joinedIn_union (JoinedIn.of_segment_subset Subset.rfl))
    (hZK hrb) (hZK hsb) (hZK' hpb) (hZK' hqb) ?_
  -- one curve is on the side `b` of the line, the other one is not
  have habove {z : ℂ} (hz : z ∈ openHair O.ε p.1 ∪ tube (S i) b p.1.1.re q.1.1.re O.δ ∪
      openHair O.ε q.1) : 0 < side b * (z.im - (S i).eval z.re) := by
    rcases hz with (hz | hz) | hz
    · rw [← hpb, side_mul_of_mem_hair hp (openHair_subset_hair hz)]
      exact hz.2.1
    · exact hz.2.1
    · rw [← hqb, side_mul_of_mem_hair hq (openHair_subset_hair hz)]
      exact hz.2.1
  have hbelow (c : W) (hc : c.1.1 ∈ (S i).toSet) (hcb : c.1.2 = !b) {z : ℂ}
      (hz : z ∈ hair O.ε c.1) : side b * (z.im - (S i).eval z.re) ≤ 0 := by
    have h1 := side_mul_of_mem_hair hc hz
    have h2 := hz.2.1
    rw [← h1, hcb, side_not] at h2
    linarith
  rw [disjoint_left]
  rintro z hz ((hz' | hz') | hz')
  · exact (habove hz).not_ge (hbelow r hr hrb hz')
  · have := habove hz
    rw [((convex_toSet _).segment_subset hr hs hz').2.2, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  · exact (habove hz).not_ge (hbelow s hs hsb hz')

/-- The curve that leaves a segment, runs on the side `b` near it, and returns. -/
private def detour (T : GraphSegment) (b : Bool) (x y δ : ℝ) : Set ℂ :=
  {z | z.re ∈ uIcc x y ∧ 0 ≤ side b * (z.im - T.eval z.re) ∧ side b * (z.im - T.eval z.re) ≤ δ ∧
    (side b * (z.im - T.eval z.re) = 0 → z.re = x ∨ z.re = y)}

private theorem joinedIn_detour {δ : ℝ} (hδ : 0 < δ) (hx : x ∈ (S i).toSet)
    (hy : y ∈ (S i).toSet) : JoinedIn (detour (S i) b x.re y.re δ) x y := by
  have hsub : tube (S i) b x.re y.re δ ⊆ detour (S i) b x.re y.re δ := fun z hz =>
    ⟨hz.1, hz.2.1.le, hz.2.2, fun h => (hz.2.1.ne' h).elim⟩
  have hvert {u : ℂ} (hu : u ∈ (S i).toSet) (h : u.re = x.re ∨ u.re = y.re) :
      JoinedIn (detour (S i) b x.re y.re δ) u (u + ((side b * δ : ℝ) : ℂ) * I) := by
    refine JoinedIn.of_segment_subset (((convex_hair δ (u, b)).segment_subset
      (mem_hair_self hδ.le) (openHair_subset_hair (add_mem_openHair (u, b) hδ le_rfl))).trans ?_)
    intro z hz
    have h1 := side_mul_of_mem_hair (S := S) (i := i) (p := (u, b)) hu hz
    refine ⟨?_, h1 ▸ hz.2.1, h1 ▸ hz.2.2, fun _ => by rwa [hz.1]⟩
    rw [hz.1]
    rcases h with h | h
    · exact h ▸ left_mem_uIcc
    · exact h ▸ right_mem_uIcc
  refine (hvert hx (Or.inl rfl)).trans (JoinedIn.trans ?_ (hvert hy (Or.inr rfl)).symm)
  exact (JoinedIn.of_segment_subset ((convex_tube _ _ _ _ _).segment_subset
    (add_mem_tube hx left_mem_uIcc hδ) (add_mem_tube hy right_mem_uIcc hδ))).mono hsub

include hC hW in
/-- One half of `interlaced_of_mem_segment`. -/
private theorem not_interlaced_attached (hp : p.1.1 ∈ (S i).toSet) (hq : q.1.1 ∈ (S i).toSet)
    (ht : t.1.1 ∈ (S i).toSet) (hv : v ∈ (S i).toSet) (hpb : p.1.2 = b) (hqb : q.1.2 = b)
    (htb : t.1.2 = b) (hvp : v.re ∈ uIcc p.1.1.re q.1.1.re) (hvq : v ≠ q.1.1)
    (htpq : t.1.1.re ∉ uIcc p.1.1.re q.1.1.re) (hpq : p ≠ q)
    (hvw : ∀ z ∈ segment ℝ v w.1.1, z ∈ carrier S ∧
      (z = v ∨ 0 < side b * (z.im - (S i).eval z.re)))
    (hw : (w.1.1 = v ∧ w.1.2 = b) ∨ 0 < side b * (w.1.1.im - (S i).eval w.1.1.re)) :
    ¬ Interlaced O.θ p w q t := by
  have hon {z : ℂ} (hz : z ∈ (S i).toSet) : side b * (z.im - (S i).eval z.re) = 0 := by
    rw [hz.2.2, sub_self, mul_zero]
  have hreq {z u : ℂ} (hu : u ∈ (S i).toSet) (hz : side b * (z.im - (S i).eval z.re) = 0)
      (h : z.re = u.re) : z = u := by
    have h1 := (mul_eq_zero.1 hz).resolve_left (side_ne_zero b)
    exact Complex.ext h (by rw [hu.2.2, ← h]; linarith)
  have hvt : v ≠ t.1.1 := fun h => htpq (h ▸ hvp)
  have hbase {a c : W} (ha : a.1.2 = b) (hc : c.1.2 = b) (h : a.1.1 = c.1.1) : a = c :=
    Subtype.ext (Prod.ext h (ha.trans hc.symm))
  have hpt : p ≠ t := fun h => htpq (h ▸ left_mem_uIcc)
  have hqt : q ≠ t := fun h => htpq (h ▸ right_mem_uIcc)
  have hwc {c : W} (hc : c.1.1 ∈ (S i).toSet) (hvc : v ≠ c.1.1) : w ≠ c := by
    rintro rfl
    rcases hw with hw | hw
    · exact hvc hw.1.symm
    · exact hw.ne' (hon hc)
  have hpv : segment ℝ p.1.1 v ⊆ (S i).toSet := (convex_toSet _).segment_subset hp hv
  have hvwS : segment ℝ v w.1.1 ⊆ carrier S := fun z hz => (hvw z hz).1
  have hZK {c : W} (hpc : p ≠ c) (hc : w ≠ c) :
      Disjoint (hair O.ε p.1 ∪ (segment ℝ p.1.1 v ∪ segment ℝ v w.1.1) ∪ hair O.ε w.1) (O.K c) :=
    ((O.disjoint_hair_K hC hW hpc).union_left (O.disjoint_carrier_K hC (union_subset
      (fun z hz => mem_carrier.2 ⟨i, hpv hz⟩) hvwS) c)).union_left (O.disjoint_hair_K hC hW hc)
  have hZK' {c : W} (hqc : q ≠ c) (htc : t ≠ c) :
      Disjoint (hair O.ε q.1 ∪ detour (S i) (!b) q.1.1.re t.1.1.re O.δ ∪ hair O.ε t.1)
        (O.K c) := by
    refine ((O.disjoint_hair_K hC hW hqc).union_left ?_).union_left (O.disjoint_hair_K hC hW htc)
    rw [disjoint_left]
    intro z hz hz'
    rcases hz.2.1.eq_or_lt with h | h
    · have h0 : side b * (z.im - (S i).eval z.re) = 0 := by
        rw [side_not] at h; linarith
      have hzS : z ∈ carrier S := by
        rcases hz.2.2.2 h.symm with h1 | h1
        · exact hreq hq h0 h1 ▸ (hW q).1
        · exact hreq ht h0 h1 ▸ (hW t).1
      exact hC.subset_compl (O.K_subset c hz') hzS
    · exact disjoint_left.1 (O.disjoint_tube_K hq ht c) ⟨hz.1, h, hz.2.2.1⟩ hz'
  refine O.not_interlaced
    (O.joinedIn_union (((JoinedIn.of_segment_subset Subset.rfl).mono subset_union_left).trans
      ((JoinedIn.of_segment_subset Subset.rfl).mono subset_union_right)))
    (O.joinedIn_union (joinedIn_detour O.δ_pos hq ht)) (hZK hpq (hwc hq hvq))
    (hZK hpt (hwc ht hvt)) (hZK' hpq.symm hpt.symm) (hZK' (hwc hq hvq).symm (hwc ht hvt).symm) ?_
  -- the points of the second curve near the line
  have hsnd {z : ℂ} (hz : z ∈ detour (S i) (!b) q.1.1.re t.1.1.re O.δ)
      (h : 0 ≤ side b * (z.im - (S i).eval z.re)) : z = q.1.1 ∨ z = t.1.1 := by
    have h1 := hz.2.1
    rw [side_not] at h1
    have h0 : side b * (z.im - (S i).eval z.re) = 0 := by linarith
    refine (hz.2.2.2 (by rw [side_not]; linarith)).imp (hreq hq h0) (hreq ht h0)
  -- the points of `S i` on the first curve
  have hmem {z : ℂ} (hz : z ∈ segment ℝ p.1.1 v) : z ≠ q.1.1 ∧ z ≠ t.1.1 := by
    have h1 : z.re ∈ uIcc p.1.1.re v.re := re_mem_uIcc_of_mem_segment hz
    constructor
    · rintro rfl
      refine hvq (eq_of_re_eq hv hq ?_)
      rcases mem_uIcc.1 h1 with h2 | h2 <;> rcases mem_uIcc.1 hvp with h3 | h3
      · linarith
      · have h4 : p.1.1.re = q.1.1.re := by linarith
        linarith
      · have h4 : p.1.1.re = q.1.1.re := by linarith
        linarith
      · linarith
    · rintro rfl
      exact htpq (uIcc_subset_uIcc left_mem_uIcc hvp h1)
  have hhair (c : W) (hc : c.1.1 ∈ (S i).toSet) (hcb : c.1.2 = b) {z : ℂ}
      (hz : z ∈ hair O.ε c.1) : 0 ≤ side b * (z.im - (S i).eval z.re) := by
    have h1 := side_mul_of_mem_hair hc hz
    have h2 := hz.2.1
    rwa [← h1, hcb] at h2
  have hpne {c : W} (hcb : c.1.2 = b) (hpc : p ≠ c) : p.1.1 ≠ c.1.1 := fun h =>
    hpc (hbase hpb hcb h)
  have hqS := (hW q).1
  have htS := (hW t).1
  rw [disjoint_left]
  -- a point of the first curve is not a point of the hairs of `q` and `t`
  have h1 {c : W} (hc : c.1.1 ∈ (S i).toSet) (hcb : c.1.2 = b) (hpc : p ≠ c) (hvc : v ≠ c.1.1)
      (hc' : ∀ z ∈ segment ℝ p.1.1 v, z ≠ c.1.1) {z : ℂ}
      (hz : z ∈ hair O.ε p.1 ∪ (segment ℝ p.1.1 v ∪ segment ℝ v w.1.1) ∪ hair O.ε w.1) :
      z ∉ hair O.ε c.1 := by
    intro hz'
    rcases hz with (hz | hz | hz) | hz
    · exact hpne hcb hpc (O.eq_of_mem_hair_of_mem_hair hC hW hpc hz hz')
    · exact hc' z hz (O.eq_of_mem_hair hC hz' (mem_carrier.2 ⟨i, hpv hz⟩))
    · have h2 := O.eq_of_mem_hair hC hz' (hvwS hz)
      rcases (hvw z hz).2 with h3 | h3
      · exact hvc (h3.symm.trans h2)
      · exact h3.ne' (hon (h2 ▸ hc))
    · have h2 := O.eq_of_mem_hair_of_mem_hair hC hW (hwc hc hvc) hz hz'
      rcases hw with h3 | h3
      · exact hvc (h3.1.symm.trans h2)
      · exact h3.ne' (hon (h2 ▸ hc))
  rintro z hz ((hz' | hz') | hz')
  · exact h1 hq hqb hpq hvq (fun z hz => (hmem hz).1) hz hz'
  · -- a point of the detour
    have h2 (h : 0 ≤ side b * (z.im - (S i).eval z.re)) : False := by
      rcases hsnd hz' h with rfl | rfl
      · exact h1 hq hqb hpq hvq (fun z hz => (hmem hz).1) hz (mem_hair_self O.ε_pos.le)
      · exact h1 ht htb hpt hvt (fun z hz => (hmem hz).2) hz (mem_hair_self O.ε_pos.le)
    rcases hz with (hz3 | hz3 | hz3) | hz3
    · exact h2 (hhair p hp hpb hz3)
    · exact h2 (hon (hpv hz3)).ge
    · rcases (hvw z hz3).2 with rfl | h3
      exacts [h2 (hon hv).ge, h2 h3.le]
    · rcases hw with h3 | h3
      · exact h2 (hhair w (h3.1 ▸ hv) h3.2 hz3)
      · -- the hair of `w` has a larger distance from the segment
        have hwS : w.1.1 ∉ (S i).toSet := fun h => h3.ne' (hon h)
        rcases hz'.2.1.eq_or_lt with h4 | h4
        · exact h2 (by rw [side_not] at h4; linarith)
        · obtain ⟨u, hu, hzu⟩ := exists_dist_le_of_mem_tube hq ht (b := !b)
            ⟨hz'.1, h4, hz'.2.2.1⟩
          exact (O.lt_dist_hair w i hwS z hz3 u hu).not_ge hzu
  · exact h1 ht htb hpt hvt (fun z hz => (hmem hz).2) hz hz'

include hC hW in
/-- **Attached points.** Let `p`, `q`, `t` face the cell on the side `b` of the segment `S i`, with
`t` outside the part between `p` and `q`, and let `v` be a point between `p` and `q`. Let `w` be
joined to `v` by a segment in the union of the segments that runs on the side `b`, or let `w` be the
point `v` with the side `b`. Then `p, q` and `w, t` interlace. -/
theorem interlaced_of_mem_segment (hp : p.1.1 ∈ (S i).toSet) (hq : q.1.1 ∈ (S i).toSet)
    (ht : t.1.1 ∈ (S i).toSet) (hv : v ∈ (S i).toSet) (hpb : p.1.2 = b) (hqb : q.1.2 = b)
    (htb : t.1.2 = b) (hvp : v.re ∈ uIcc p.1.1.re q.1.1.re) (hvp' : v ≠ p.1.1) (hvq : v ≠ q.1.1)
    (htpq : t.1.1.re ∉ uIcc p.1.1.re q.1.1.re)
    (hvw : ∀ z ∈ segment ℝ v w.1.1, z ∈ carrier S ∧
      (z = v ∨ 0 < side b * (z.im - (S i).eval z.re)))
    (hw : (w.1.1 = v ∧ w.1.2 = b) ∨ 0 < side b * (w.1.1.im - (S i).eval w.1.1.re)) :
    Interlaced O.θ p q w t := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [uIcc_self, mem_singleton_iff] at hvp
    exact hvp' (eq_of_re_eq hv hp hvp)
  have hwc {c : W} (hc : c.1.1 ∈ (S i).toSet) (hvc : v ≠ c.1.1) : w ≠ c := by
    rintro rfl
    rcases hw with hw | hw
    · exact hvc hw.1.symm
    · rw [hc.2.2, sub_self, mul_zero] at hw
      exact lt_irrefl _ hw
  have h1 := O.not_interlaced_attached hC hW hp hq ht hv hpb hqb htb hvp hvq htpq hpq hvw hw
  have h2 := O.not_interlaced_attached hC hW hq hp ht hv hqb hpb htb (by rwa [uIcc_comm]) hvp'
    (by rwa [uIcc_comm]) hpq.symm hvw hw
  rcases Interlaced.trichotomy O.injective hpq (hwc hp hvp').symm
    (fun h => htpq (h ▸ left_mem_uIcc)) (hwc hq hvq).symm (fun h => htpq (h ▸ right_mem_uIcc))
    (hwc ht fun h => htpq (h ▸ hvp)) with h | h | h
  · exact h
  · exact (h1 h).elim
  · exact (h2 h.symm).elim

end CellOrder

end GraphSegment

end TopComb

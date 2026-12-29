module

public import TopComb.Arrangement.PlaneSegments.Corners
public import TopComb.Planar.CyclicOrders

@[expose] public section

/-!
# The order of points along the boundary of a cell

Let `C` be a cell of a finite family of segments, that is, a component of the complement, and let
`W` be a finite set of pairs `(x, b)` of regular points `x` and sides `b` such that `x` faces `C` on
the side `b`. Every pair has a short vertical *hair* that begins at `x` and lies in `C` otherwise.
By `TopComb.exists_cyclicOrder` the hairs, and so the pairs, have a cyclic order for which curves
outside `C` that join interlacing pairs of hairs have a common point. This holds also if the
boundary of `C` is not connected.

`TopComb.GraphSegment.CellOrder S C W` collects these data. The number `δ` is so small that points
with distance at most `δ` from the segments do not lie in the sets `K p`, and that the hairs for
points outside a segment have a larger distance from the segment.

## Main definitions

* `TopComb.GraphSegment.hair ε p`, `TopComb.GraphSegment.openHair ε p`: the vertical segment of
  length `ε` at the pair `p`, with and without the first point.
* `TopComb.GraphSegment.CellOrder`.

## Main result

* `TopComb.GraphSegment.exists_cellOrder`: such an order exists.
-/

noncomputable section

open Set Metric Topology Complex Filter

namespace TopComb.GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z w v : ℂ} {C : Set ℂ} {b : Bool}

/-! ### Hairs -/

/-- The vertical segment of length `ε` that begins at the point `p.1` on the side `p.2`. -/
def hair (ε : ℝ) (p : ℂ × Bool) : Set ℂ :=
  {z | z.re = p.1.re ∧ 0 ≤ side p.2 * (z.im - p.1.im) ∧ side p.2 * (z.im - p.1.im) ≤ ε}

/-- The hair without its first point. -/
def openHair (ε : ℝ) (p : ℂ × Bool) : Set ℂ :=
  {z | z.re = p.1.re ∧ 0 < side p.2 * (z.im - p.1.im) ∧ side p.2 * (z.im - p.1.im) ≤ ε}

variable {ε : ℝ} {p q : ℂ × Bool}

theorem mem_hair_self (hε : 0 ≤ ε) : p.1 ∈ hair ε p := by simp [hair, hε]

theorem openHair_subset_hair : openHair ε p ⊆ hair ε p := fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩

theorem eq_or_mem_openHair (h : z ∈ hair ε p) : z = p.1 ∨ z ∈ openHair ε p := by
  rcases h.2.1.eq_or_lt with h1 | h1
  · left
    have := (mul_eq_zero.1 h1.symm).resolve_left (side_ne_zero _)
    exact Complex.ext h.1 (by linarith)
  · exact Or.inr ⟨h.1, h1, h.2.2⟩

private theorem convex_strip (a x y : ℝ) (I : Set ℝ) (hI : Convex ℝ I) :
    Convex ℝ {z : ℂ | z.re = x ∧ a * (z.im - y) ∈ I} := by
  intro z hz w hw s t hs ht hst
  have ht' : t = 1 - s := by linarith
  subst ht'
  refine ⟨?_, ?_⟩
  · simp only [add_re, real_smul, re_ofReal_mul, hz.1, hw.1]
    ring
  · have := hI hz.2 hw.2 hs ht hst
    simp only [smul_eq_mul] at this
    simp only [add_im, real_smul, im_ofReal_mul]
    convert this using 1
    ring

theorem convex_hair (ε : ℝ) (p : ℂ × Bool) : Convex ℝ (hair ε p) :=
  convex_strip _ _ _ (Icc 0 ε) (convex_Icc 0 ε)

theorem convex_openHair (ε : ℝ) (p : ℂ × Bool) : Convex ℝ (openHair ε p) :=
  convex_strip _ _ _ (Ioc 0 ε) (convex_Ioc 0 ε)

theorem isCompact_hair (ε : ℝ) (p : ℂ × Bool) : IsCompact (hair ε p) := by
  have h : hair ε p = (fun t : ℝ => p.1 + ((side p.2 * t : ℝ) : ℂ) * I) '' Icc 0 ε := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨_, ⟨h2, h3⟩, ?_⟩
      apply Complex.ext
      · simp [h1]
      · simp [← mul_assoc, side_mul_side]
    · rintro ⟨t, ht, rfl⟩
      simpa [hair, ← mul_assoc, side_mul_side] using ht
  rw [h]
  exact isCompact_Icc.image (by fun_prop)

theorem norm_sub_of_mem_hair (h : z ∈ hair ε p) : ‖z - p.1‖ ≤ ε := by
  have h1 : z - p.1 = ((z.im - p.1.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [h.1]
  rw [h1, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, ← abs_side_mul p.2,
    abs_of_nonneg h.2.1]
  exact h.2.2

/-! ### The order -/

/-- **The cyclic order of a set `W` of pairs of points and sides on the boundary of a cell `C`**,
given by numbers `θ p` with the property `meet`. -/
structure CellOrder (S : ι → GraphSegment) (C : Set ℂ) (W : Finset (ℂ × Bool)) where
  /-- The length of the hairs. -/
  ε : ℝ
  /-- A bound for the distance of a curve that runs near a segment. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ ε
  /-- The position in the cyclic order. -/
  θ : W → ℝ
  injective : Function.Injective θ
  /-- The compact set in the cell that belongs to the pair. -/
  K : W → Set ℂ
  /-- The point of the hair where the curves begin. -/
  P : W → ℂ
  K_subset : ∀ p, K p ⊆ C
  P_mem : ∀ p, P p ∈ openHair ε p.1
  openHair_subset : ∀ p : W, openHair ε p.1 ⊆ C
  disjoint_openHair : ∀ p q : W, p ≠ q → Disjoint (openHair ε p.1) (openHair ε q.1)
  disjoint_K : ∀ p q : W, p ≠ q → Disjoint (openHair ε p.1) (K q)
  lt_dist_K : ∀ p, ∀ z ∈ K p, ∀ u ∈ carrier S, δ < dist z u
  lt_dist_hair : ∀ (p : W) (i : ι), p.1.1 ∉ (S i).toSet →
    ∀ z ∈ hair ε p.1, ∀ u ∈ (S i).toSet, δ < dist z u
  meet : ∀ i j k l, θ i < θ j → θ j < θ k → θ k < θ l → ∀ Z Z' : Set ℂ,
    JoinedIn Z (P i) (P k) → JoinedIn Z' (P j) (P l) →
    Disjoint Z (K j) → Disjoint Z (K l) → Disjoint Z' (K i) → Disjoint Z' (K k) →
    (Z ∩ Z').Nonempty

private theorem exists_lt_dist {A B : Set ℂ} (hA : IsCompact A) (hB : IsClosed B)
    (h : Disjoint A B) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ∀ u ∈ B, δ < dist z u := by
  obtain ⟨r, hr, hd⟩ := h.exists_thickenings hA hB
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ z hz u hu
  by_contra! hle
  exact disjoint_left.1 hd (self_subset_thickening hr A hz)
    (mem_thickening_iff.2 ⟨u, hu, hle.trans_lt hδ.2⟩)

/-- The part of a small ball on the side of the pair `p`. -/
private def halfBall (T : GraphSegment) (r : ℝ) (p : ℂ × Bool) : Set ℂ :=
  {z | 0 < side p.2 * (z.im - T.eval z.re)} ∩ ball p.1 r

private theorem openHair_subset_halfBall {T : GraphSegment} (hT : p.1 ∈ T.toSet) {r : ℝ}
    (hr : ε < r) : openHair ε p ⊆ halfBall T r p := by
  intro z hz
  refine ⟨?_, ?_⟩
  · rw [mem_ofPred_eq, hz.1, ← hT.2.2]
    exact hz.2.1
  · rw [mem_ball, dist_eq_norm]
    exact (norm_sub_of_mem_hair (openHair_subset_hair hz)).trans_lt hr

/-- A half ball without a hair is connected: it is the union of its left, its right and its upper
part. -/
private theorem isPreconnected_halfBall_diff {T : GraphSegment} (hT : p.1 ∈ T.toSet) {r : ℝ}
    (hε : 0 < ε) (hr : ε < r) :
    IsPreconnected (halfBall T r p \ openHair ε p) ∧ (halfBall T r p \ openHair ε p).Nonempty := by
  let U : Set ℂ := {z | ε < side p.2 * (z.im - p.1.im)}
  have hUc : Convex ℝ U := by
    have h := convex_above ⟨0, 0, 0, p.1.im + side p.2 * ε, le_rfl⟩ (side p.2)
    have h' : U = {z : ℂ | 0 < side p.2 * (z.im -
        GraphSegment.eval ⟨0, 0, 0, p.1.im + side p.2 * ε, le_rfl⟩ z.re)} := by
      ext z
      have : side p.2 * (z.im - (0 * z.re + (p.1.im + side p.2 * ε))) =
          side p.2 * (z.im - p.1.im) - ε := by
        linear_combination (-ε) * side_mul_side p.2
      simp only [U, mem_ofPred_eq, eval, this, sub_pos]
    rw [h']
    exact h
  have hH : Convex ℝ (halfBall T r p) := (convex_above T _).inter (convex_ball _ _)
  have hre : IsLinearMap ℝ re := by constructor <;> simp
  let L : Set ℂ := halfBall T r p ∩ {z | z.re < p.1.re}
  let R : Set ℂ := halfBall T r p ∩ {z | p.1.re < z.re}
  let V : Set ℂ := halfBall T r p ∩ U
  have hL : IsPreconnected L := (hH.inter (convex_halfSpace_lt hre _)).isPreconnected
  have hR : IsPreconnected R := (hH.inter (convex_halfSpace_gt hre _)).isPreconnected
  have hV : IsPreconnected V := (hH.inter hUc).isPreconnected
  have heq : halfBall T r p \ openHair ε p = L ∪ V ∪ R := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy z.re p.1.re with h | h | h
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · refine Or.inl (Or.inr ⟨h1, ?_⟩)
        by_contra h3
        refine h2 ⟨h, ?_, not_lt.1 h3⟩
        have := h1.1
        rwa [mem_ofPred_eq, h, ← hT.2.2] at this
      · exact Or.inr ⟨h1, h⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => ne_of_lt h2 h.1⟩
      · exact ⟨h1, fun h => not_lt_of_ge h.2.2 h2⟩
      · exact ⟨h1, fun h => ne_of_gt h2 h.1⟩
  -- points near the point above the hair
  obtain ⟨s, hs1, hs2⟩ := exists_between hr
  have hcont : Continuous fun t : ℝ => p.1 + ((t : ℂ) + ((side p.2 * s : ℝ) : ℂ) * I) := by
    fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, p.1 + ((t : ℂ) + ((side p.2 * s : ℝ) : ℂ) * I) ∈
      halfBall T r p ∩ U := by
    have hopen : IsOpen (halfBall T r p ∩ U) := ((isOpen_above T _).inter isOpen_ball).inter
      (isOpen_lt continuous_const (by fun_prop))
    refine (hcont.tendsto 0).eventually (hopen.mem_nhds ⟨⟨?_, ?_⟩, ?_⟩)
    · have h1 := hT.2.2
      simp only [mem_ofPred_eq, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, ← h1, add_sub_cancel_left]
      rw [← mul_assoc, side_mul_side]
      linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ofReal_zero, zero_add, norm_mul, norm_I,
        mul_one, norm_real, Real.norm_eq_abs, abs_side_mul, abs_of_pos (hε.trans hs1)]
      exact hs2
    · simp only [U, mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
        mul_one, zero_add, add_zero, add_sub_cancel_left]
      rw [← mul_assoc, side_mul_side]
      linarith
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have h1 := hnear (y := -(η / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hη)]; linarith)
  have h2 := hnear (y := η / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; linarith)
  rw [heq]
  refine ⟨IsPreconnected.union' ⟨_, Or.inr h2, h2.1, ?_⟩
    (IsPreconnected.union' ⟨_, ⟨h1.1, ?_⟩, h1⟩ hL hV) hR, ⟨_, Or.inl (Or.inr h1)⟩⟩
  · simpa using hη
  · simpa using hη

/-- **The cyclic order of points on the boundary of a cell.** Any finite set of pairs of regular
points and sides that face the cell `C` has such an order. -/
theorem exists_cellOrder [Finite ι] (hC : IsCell S C) (W : Finset (ℂ × Bool))
    (hW : ∀ p ∈ W, IsRegular S p.1 ∧ Faces C p.2 p.1) : Nonempty (CellOrder S C W) := by
  classical
  -- a segment through every point
  have hseg (p : W) : ∃ i, p.1.1 ∈ (S i).toSet := mem_carrier.1 (hW p.1 p.2).1.1
  choose i hi using hseg
  -- the radius of the half balls
  have hrad : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ p : W, halfBall (S (i p)) r p.1 ⊆ C) ∧
      ∀ p q : W, p.1.1 ≠ q.1.1 → r + r < dist p.1.1 q.1.1 := by
    refine Eventually.and ?_ ?_
    · rw [eventually_all]
      intro p
      obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_mem (S := S) p.1.1)
      filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
      refine hC.subset ((convex_above _ _).inter (convex_ball _ _)).isPreconnected ?_ ?_
      · rintro z ⟨h2, h3⟩ hz
        obtain ⟨k, hk⟩ := mem_carrier.1 hz
        have h4 := h1 z (ball_subset_ball hr'.2.le h3) k hk
        rw [mem_ofPred_eq, (hW p.1 p.2).1.eval_eq (hi p) h4, ← hk.2.2, sub_self, mul_zero] at h2
        exact lt_irrefl _ h2
      · obtain ⟨η, hη, h2⟩ := (hW p.1 p.2).2
        obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hη hr'.1)
        rw [lt_min_iff] at ht
        refine ⟨_, openHair_subset_halfBall (hi p) ht.2 ⟨?_, ?_, ?_⟩, h2 t ht0 ht.1⟩ <;>
          simp [← mul_assoc, side_mul_side, ht0]
    · rw [eventually_all]
      intro p
      rw [eventually_all]
      intro q
      by_cases hpq : p.1.1 = q.1.1
      · exact Eventually.of_forall fun _ h => (h hpq).elim
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hpq))] with r hr _
        linarith [hr.2]
  obtain ⟨r, ⟨hrC, hrd⟩, hr⟩ := (hrad.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  set ε : ℝ := r / 2 with hεdef
  have hε : 0 < ε := half_pos hr
  have hεr : ε < r := half_lt_self hr
  have hsub (p : W) : openHair ε p.1 ⊆ halfBall (S (i p)) r p.1 :=
    openHair_subset_halfBall (hi p) hεr
  have hbC (p : W) : p.1.1 ∉ C := fun h => hC.subset_compl h (hW p.1 p.2).1.1
  have hHX (p q : W) (hpq : p ≠ q) :
      Disjoint (halfBall (S (i p)) r p.1) (openHair ε q.1) := by
    rw [disjoint_left]
    intro z h1 h2
    have h3 := hsub q h2
    by_cases hb : p.1.1 = q.1.1
    · have hs : p.1.2 = !q.1.2 := by
        by_contra h
        exact hpq (Subtype.ext (Prod.ext hb (by simpa using h)))
      have h4 := h1.1
      have h5 := h3.1
      rw [mem_ofPred_eq] at h4 h5
      rw [(hW p.1 p.2).1.eval_eq (hi p) (hb ▸ hi q), hs, side_not] at h4
      linarith
    · have := hrd p q hb
      have h4 := h1.2
      have h5 := h3.2
      rw [mem_ball] at h4 h5
      linarith [dist_triangle_left p.1.1 q.1.1 z]
  have hclosed (p : W) : IsClosed (openHair ε p.1 ∪ Cᶜ) := by
    have h1 : openHair ε p.1 ∪ Cᶜ = hair ε p.1 ∪ Cᶜ := by
      refine Subset.antisymm (union_subset_union_left _ openHair_subset_hair) ?_
      rintro z (hz | hz)
      · rcases eq_or_mem_openHair hz with rfl | hz
        exacts [Or.inr (hbC p), Or.inl hz]
      · exact Or.inr hz
    rw [h1]
    exact (isCompact_hair _ _).isClosed.union hC.isOpen.isClosed_compl
  have hhd (p q : W) (hpq : p ≠ q) : Disjoint (openHair ε p.1) (openHair ε q.1) :=
    (hHX p q hpq).mono_left (hsub p)
  have hconn (s : Finset W) : IsPreconnected (C \ ⋃ p ∈ s, openHair ε p.1) := by
    refine isPreconnected_diff_biUnion (H := fun p : W => halfBall (S (i p)) r p.1)
      hC.isPreconnected (fun p => (isOpen_above _ _).inter isOpen_ball) hrC hsub (fun s => ?_)
      (fun p => (isPreconnected_halfBall_diff (hi p) hε hεr).1)
      (fun p => (isPreconnected_halfBall_diff (hi p) hε hεr).2) hHX s
    have h1 : C \ ⋃ p ∈ s, openHair ε p.1 = C ∩ ⋂ p ∈ s, (openHair ε p.1 ∪ Cᶜ)ᶜ := by
      ext z
      simp only [Set.mem_sdiff, mem_iUnion, not_exists, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_union, not_or, not_not]
      exact ⟨fun h => ⟨h.1, fun j hj => ⟨h.2 j hj, h.1⟩⟩, fun h => ⟨h.1, fun j hj => (h.2 j hj).1⟩⟩
    rw [h1]
    exact hC.isOpen.inter (isOpen_biInter_finset fun p _ => (hclosed p).isOpen_compl)
  have hne : (C \ ⋃ p : W, openHair ε p.1).Nonempty := by
    rcases isEmpty_or_nonempty W with h | ⟨⟨p⟩⟩
    · simpa using hC.nonempty
    · obtain ⟨z, hz, hz'⟩ := (isPreconnected_halfBall_diff (hi p) hε hεr).2
      refine ⟨z, hrC p hz, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro q hq
      by_cases hpq : p = q
      · exact hz' (hpq ▸ hq)
      · exact disjoint_left.1 (hHX p q hpq) hz hq
  obtain ⟨θ, K, P, hθ, hK, hmeet⟩ := exists_cyclicOrder (X := fun p : W => openHair ε p.1) hC.isOpen
    (fun p => (hsub p).trans (hrC p))
    (fun p => ⟨p.1.1 + ((side p.1.2 * ε : ℝ) : ℂ) * I, by
      refine ⟨?_, ?_, ?_⟩ <;> simp [← mul_assoc, side_mul_side, hε]⟩)
    hclosed hhd (fun k => hconn _) hne
  -- the number `δ`
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ε ∧ (∀ p, ∀ z ∈ K p, ∀ u ∈ carrier S, δ < dist z u) ∧
      ∀ (p : W) (i : ι), p.1.1 ∉ (S i).toSet →
        ∀ z ∈ hair ε p.1, ∀ u ∈ (S i).toSet, δ < dist z u := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ using hδ.2.le
    · rw [eventually_all]
      exact fun p => exists_lt_dist (hK p).1 isClosed_carrier
        (disjoint_left.2 fun z hz hz' => hC.subset_compl ((hK p).2.1 hz) hz')
    · rw [eventually_all]
      intro p
      rw [eventually_all]
      intro j
      by_cases hpj : p.1.1 ∈ (S j).toSet
      · exact Eventually.of_forall fun _ h => (h hpj).elim
      · refine (exists_lt_dist (isCompact_hair ε p.1) (isClosed_toSet (S j)) ?_).mono
          fun δ h _ => h
        rw [disjoint_left]
        intro z hz hzj
        rcases eq_or_mem_openHair hz with rfl | hz
        · exact hpj hzj
        · exact hC.subset_compl (hrC p (hsub p hz)) (mem_carrier.2 ⟨j, hzj⟩)
  obtain ⟨δ, ⟨hδ1, hδ2, hδ3⟩, hδ0⟩ := (hδ.and self_mem_nhdsWithin).exists
  exact ⟨{
    ε := ε
    δ := δ
    δ_pos := hδ0
    δ_le := hδ1
    θ := θ
    injective := hθ
    K := K
    P := P
    K_subset := fun p => (hK p).2.1
    P_mem := fun p => (hK p).2.2.1
    openHair_subset := fun p => (hsub p).trans (hrC p)
    disjoint_openHair := hhd
    disjoint_K := fun p q hpq => (hK q).2.2.2 p hpq
    lt_dist_K := hδ2
    lt_dist_hair := hδ3
    meet := hmeet }⟩

end TopComb.GraphSegment

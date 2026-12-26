module

public import TopComb.NormalBalls.Rigidity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Triangles that are isometric to a model triangle

A metric space `M` that is a CAT(κ) space and has curvature at least `κ` in the large is called a
model space here; the comparison is then an equality (`cevianRigid_of_isCBBSpace`). Examples are
Euclidean spaces for `κ = 0`, spheres with the angular metric for `κ = 1`, hyperbolic spaces for
`κ = -1`, and the scalings of these spaces. No model plane is chosen; a theorem about `M` holds for
each of them.

* `fullTriangle a b c`: the union of the shortest paths from `b` to the points between `a` and `c`.
* `isGeodConvex_fullTriangle`: if the distances from `b` to the opposite side are those of the model
  triangle, for instance in a model space, then the full triangle is geodesically convex, hence the
  least geodesically convex set that contains the vertices (`fullTriangle_subset`).
* `CevianRigid.exists_isometryEquiv`: two such triangles with the same sides have isometric full
  triangles.
* `IsCATSpace.rigidity_tfae_model`: **a triangle of a CAT(κ) space with one angle or one distance
  equal to that of the model triangle spans an isometric copy of the model triangle.**
* `IsNormalRegion.rigidity_tfae_model`: the same for triangles in normal regions, in particular in
  normal balls of a space of curvature at most `κ`.

The triangles `a'`, `b'`, `c'` in `M` exist if `M` is a model plane; see `ModelPlanes.lean`, which
also contains the case `κ = 0` with convex hulls in the Euclidean plane.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Proposition 9.1.19.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.NormalBalls

variable {X M : Type*} [MetricSpace X] [MetricSpace M] {κ : ℝ}

section FullTriangle

variable {a b c m w x : X}

/-- The **full triangle** with the vertices `a`, `b`, `c`: the union of the shortest paths from `b`
to the points between `a` and `c`. -/
def fullTriangle (a b c : X) : Set X :=
  {m | ∃ x, dist a x + dist x c = dist a c ∧ dist b m + dist m x = dist b x}

theorem mem_fullTriangle : m ∈ fullTriangle a b c ↔
    ∃ x, dist a x + dist x c = dist a c ∧ dist b m + dist m x = dist b x := Iff.rfl

/-- The points between `a` and `c` are points of the full triangle. -/
theorem mem_fullTriangle_of_between (h : dist a m + dist m c = dist a c) :
    m ∈ fullTriangle a b c := ⟨m, h, by simp⟩

theorem left_mem_fullTriangle (a b c : X) : a ∈ fullTriangle a b c :=
  mem_fullTriangle_of_between (by simp)

theorem right_mem_fullTriangle (a b c : X) : c ∈ fullTriangle a b c :=
  mem_fullTriangle_of_between (by simp)

theorem apex_mem_fullTriangle (a b c : X) : b ∈ fullTriangle a b c := ⟨a, by simp, by simp⟩

/-- The points between `b` and `a` are points of the full triangle. -/
theorem mem_fullTriangle_of_between_left (h : dist b m + dist m a = dist b a) :
    m ∈ fullTriangle a b c := ⟨a, by simp, h⟩

/-- The points between `b` and `c` are points of the full triangle. -/
theorem mem_fullTriangle_of_between_right (h : dist b m + dist m c = dist b c) :
    m ∈ fullTriangle a b c := ⟨c, by simp, h⟩

/-- A geodesically convex set that contains the vertices contains the full triangle. -/
theorem fullTriangle_subset {C : Set X} (hC : IsGeodConvex C) (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) : fullTriangle a b c ⊆ C := fun _ ⟨_, hx, hm⟩ => hC hb (hC ha hc hx) hm

end FullTriangle

/-! ### Convexity of the full triangle -/

section Convex

/-- The cevian that divides the angle at the apex in given parts becomes longer if the sides become
longer. -/
theorem cevianDist_le_of_angles {a b p q a' b' p' q' : ℝ} (h : IsModelTriangle κ a (p + q) b)
    (h' : IsModelTriangle κ a' (p' + q') b') (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hp' : 0 < p') (hq' : 0 < q') (haa : a ≤ a') (hbb : b ≤ b') (hr : 0 < cevianDist κ a b p q)
    (hr' : 0 < cevianDist κ a' b' p' q')
    (h1 : compAngle κ a (cevianDist κ a b p q) p = compAngle κ a' (cevianDist κ a' b' p' q') p')
    (h2 : compAngle κ b (cevianDist κ a b p q) q = compAngle κ b' (cevianDist κ a' b' p' q') q')
    (hs : 0 < sin (compAngle κ a (cevianDist κ a b p q) p +
      compAngle κ b (cevianDist κ a b p q) q)) :
    cevianDist κ a b p q ≤ cevianDist κ a' b' p' q' := by
  have e1 := h.cevian_cotangent ha hb hp hq hr
  have e2 := h'.cevian_cotangent (ha.trans_le haa) (hb.trans_le hbb) hp' hq' hr'
  rw [← h1, ← h2] at e2
  set r := cevianDist κ a b p q
  set r' := cevianDist κ a' b' p' q'
  set α := compAngle κ a r p
  set β := compAngle κ b r q
  by_contra hlt
  rw [not_le] at hlt
  have hrπ : √κ * r < π := (h.cevian_left hp.le hq.le).lt₁
  have hrπ' : √κ * r' < π := (h'.cevian_left hp'.le hq'.le).lt₁
  have s0 : 0 < curvatureSine κ (r - r') := sn_pos (sub_pos.2 hlt)
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hrπ)
  have sr : 0 < curvatureSine κ r := sn_pos hr hrπ
  have sr' : 0 < curvatureSine κ r' := sn_pos hr' hrπ'
  have sa : 0 < curvatureSine κ a := sn_pos ha h.lt₁
  have sb : 0 < curvatureSine κ b := sn_pos hb h.lt₃
  have sa' : 0 < curvatureSine κ a' := sn_pos (ha.trans_le haa) h'.lt₁
  have sb' : 0 < curvatureSine κ b' := sn_pos (hb.trans_le hbb) h'.lt₃
  have sα : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _)
    (compAngle_le_pi _ _ _ _)
  have sβ : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _)
    (compAngle_le_pi _ _ _ _)
  have da : 0 ≤ curvatureSine κ (a' - a) := sn_nonneg (sub_nonneg.2 haa)
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans h'.lt₁.le)
  have db : 0 ≤ curvatureSine κ (b' - b) := sn_nonneg (sub_nonneg.2 hbb)
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans h'.lt₃.le)
  have key : curvatureSine κ a * curvatureSine κ b * curvatureSine κ a' * curvatureSine κ b' *
      sin (α + β) * curvatureSine κ (r - r') + curvatureSine κ r * curvatureSine κ r' *
        (curvatureSine κ b * curvatureSine κ b' * sin β * curvatureSine κ (a' - a) +
          curvatureSine κ a * curvatureSine κ a' * sin α * curvatureSine κ (b' - b)) = 0 := by
    rw [sn_sub κ r r', sn_sub κ a' a, sn_sub κ b' b]
    linear_combination curvatureSine κ a * curvatureSine κ b * curvatureSine κ r * e2 -
      curvatureSine κ a' * curvatureSine κ b' * curvatureSine κ r' * e1
  have : 0 < curvatureSine κ a * curvatureSine κ b * curvatureSine κ a' * curvatureSine κ b' *
      sin (α + β) * curvatureSine κ (r - r') := by positivity
  have : 0 ≤ curvatureSine κ r * curvatureSine κ r' *
        (curvatureSine κ b * curvatureSine κ b' * sin β * curvatureSine κ (a' - a) +
          curvatureSine κ a * curvatureSine κ a' * sin α * curvatureSine κ (b' - b)) := by
    positivity
  linarith

/-- If a proper cevian forms the angle zero with a side, the triangle is degenerate. -/
theorem sin_eq_zero_of_compAngle_eq_zero {a b p q : ℝ} (h : IsModelTriangle κ a (p + q) b)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hr : 0 < cevianDist κ a b p q)
    (h0 : compAngle κ a (cevianDist κ a b p q) p = 0) :
    sin (compAngle κ b (cevianDist κ a b p q) q) = 0 := by
  by_contra hne
  have e := h.cevian_cotangent ha hb hp hq hr
  have hT := (h.cevian_left hp.le hq.le).rotate.rotate
  set r := cevianDist κ a b p q
  have sb : 0 < curvatureSine κ b := sn_pos hb h.lt₃
  have sa : 0 < curvatureSine κ a := sn_pos ha h.lt₁
  have sr : 0 < curvatureSine κ r := sn_pos hr hT.lt₂
  rw [h0, zero_add, sin_zero, mul_zero, add_zero] at e
  have e1 : curvatureSine κ (a - r) = 0 := by
    rw [sn_sub]
    refine mul_left_cancel₀ (mul_ne_zero sb.ne' hne) ?_
    linear_combination e
  -- hence `a = r`
  have e2 : a = r := by
    rcases lt_trichotomy a r with hlt | he | hlt
    · have := sn_pos (sub_pos.2 hlt) ((mul_le_mul_of_nonneg_left (show r - a ≤ r by linarith)
        (sqrt_nonneg κ)).trans_lt hT.lt₂)
      rw [← neg_sub, curvatureSine_neg, e1, neg_zero] at this
      exact absurd this (lt_irrefl 0)
    · exact he
    · have := sn_pos (sub_pos.2 hlt) ((mul_le_mul_of_nonneg_left (show a - r ≤ a by linarith)
        (sqrt_nonneg κ)).trans_lt h.lt₁)
      exact absurd e1 this.ne'
  -- hence `p = 0`
  have e3 := hT.cos_compAngle
  rw [h0, cos_zero] at e3
  have e4 := compHav_mul (κ := κ) (c := p) sa.ne' sr.ne'
  rw [show compHav κ a r p = 0 by linarith, ← e2, sub_self, hav_zero_right, zero_mul,
    sub_zero] at e4
  exact (hav_pos hp hT.lt₃.le).ne e4

variable [IsCATSpace κ X] {a b c m₁ m₂ w x₁ x₂ : X}

/-- A point of a shortest path at a given distance from its beginning. -/
theorem IsCATSpace.exists_between (κ : ℝ) [IsCATSpace κ X] {x y : X} (hd : √κ * dist x y < π)
    {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ dist x y) :
    ∃ m, dist x m + dist m y = dist x y ∧ dist x m = t := by
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x)
    (mem_univ y) hd
  obtain ⟨γ, h1, h2, h3, -⟩ := exists_isShortestOn hγ
  refine ⟨γ t, IsShortestOn.dist_add_dist_eq h1 h2 h3 ⟨h0, ht⟩, ?_⟩
  have := h1.dist_zero ⟨h0, ht⟩
  rwa [h2] at this

/-- The main case of convexity: the part of the angle at the apex that belongs to a point `w`
between `m₁` and `m₂` is realized by a point `z` between `x₁` and `x₂`, and `w` is between `b`
and `z`. -/
private theorem exists_mem_ray (hp : √κ * (dist x₁ b + dist b x₂ + dist x₂ x₁) < 2 * π)
    (h : CevianRigid κ x₁ b x₂) (hm₁ : dist b m₁ + dist m₁ x₁ = dist b x₁)
    (hm₂ : dist b m₂ + dist m₂ x₂ = dist b x₂) (hb₁ : b ≠ m₁) (hb₂ : b ≠ m₂) (hw₁ : m₁ ≠ w)
    (hw₂ : w ≠ m₂) (hw : dist m₁ w + dist w m₂ = dist m₁ m₂)
    (hθ₀ : 0 < compAngle κ (dist b m₁) (dist b m₂) (dist m₁ m₂))
    (hθπ : compAngle κ (dist b m₁) (dist b m₂) (dist m₁ m₂) < π) :
    ∃ z, dist x₁ z + dist z x₂ = dist x₁ x₂ ∧ dist b w + dist w z = dist b z := by
  have hbx {m x : X} (hm : dist b m + dist m x = dist b x) (hb : b ≠ m) : 0 < dist b x := by
    have := dist_pos.2 hb
    linarith [dist_nonneg (x := m) (y := x)]
  have hbx₁ := hbx hm₁ hb₁
  have hbx₂ := hbx hm₂ hb₂
  have hθ : compAngle κ (dist b m₁) (dist b m₂) (dist m₁ m₂) =
      compAngle κ (dist b x₁) (dist b x₂) (dist x₁ x₂) :=
    IsCATSpace.compAngle_eq_of_cevianRigid hp h (by simp) (by simp) hm₁ hm₂ hb₁ hb₂
  set Θ := compAngle κ (dist b m₁) (dist b m₂) (dist m₁ m₂) with hΘ
  have hp1 : √κ * (dist b x₁ + dist x₁ x₂ + dist x₂ b) < 2 * π := perimeter_swap hp
  have hpm : √κ * (dist b m₁ + dist m₁ m₂ + dist m₂ b) < 2 * π := perimeter_sides hp1 hm₁ hm₂
  have hpm' : √κ * (dist m₁ m₂ + dist m₂ b + dist b m₁) < 2 * π := perimeter_rotate hpm
  have hpx' : √κ * (dist x₁ x₂ + dist x₂ b + dist b x₁) < 2 * π := perimeter_rotate hp1
  have hT := isModelTriangle_dist_add hw hpm'
  have dm₁ := dist_pos.2 hb₁
  have dm₂ := dist_pos.2 hb₂
  have dw₁ := dist_pos.2 hw₁
  have dw₂ := dist_pos.2 hw₂
  -- the length of the cevian to `w` in the model triangle
  set r := cevianDist κ (dist b m₁) (dist b m₂) (dist m₁ w) (dist w m₂) with hr
  have hr0 : 0 < r := by
    refine (cevianDist_nonneg _ _ _ _ _).lt_of_ne fun h0 => ?_
    have e1 := hT.abs_sub_le_cevianDist dist_nonneg dist_nonneg
    have e2 := (hT.cevian_right dist_nonneg dist_nonneg).le₂
    have e3 := (hT.cevian_right dist_nonneg dist_nonneg).le₃
    rw [← h0] at e1 e2 e3
    have e4 := abs_nonpos_iff.1 e1
    have e5 : dist m₁ m₂ = dist b m₁ + dist b m₂ := by linarith
    have e6 : IsModelTriangle κ (dist b m₁) (dist b m₂) (dist m₁ m₂) := by
      have := isModelTriangle_dist hpm'; exact this.rotate.rotate.swap
    exact hθπ.ne ((compAngle_eq_pi_iff e6 dm₁ dm₂).2 e5)
  have hadd := hT.compAngle_add_compAngle_eq dm₁ dm₂ dw₁ dw₂ hr0
  rw [hw, ← hr, ← hΘ] at hadd
  have hsinΘ : 0 < sin Θ := sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hω₁ : 0 < compAngle κ (dist b m₁) r (dist m₁ w) := by
    refine (compAngle_nonneg _ _ _ _).lt_of_ne fun h0 => ?_
    have := sin_eq_zero_of_compAngle_eq_zero hT dm₁ dm₂ dw₁ dw₂ hr0 h0.symm
    rw [← hr] at this
    rw [← h0, zero_add] at hadd
    rw [hadd] at this
    exact hsinΘ.ne' this
  have hω₂ : 0 < compAngle κ (dist b m₂) r (dist w m₂) := by
    refine (compAngle_nonneg _ _ _ _).lt_of_ne fun h0 => ?_
    have hT' : IsModelTriangle κ (dist b m₂) (dist w m₂ + dist m₁ w) (dist b m₁) := by
      rw [add_comm]; exact hT.rotate.swap
    have e := hT.cevianDist_swap dist_nonneg dist_nonneg
    rw [← hr] at e
    have := sin_eq_zero_of_compAngle_eq_zero hT' dm₂ dm₁ dw₂ dw₁ (by rwa [← e])
      (by rw [← e]; exact h0.symm)
    rw [← e] at this
    rw [← h0, add_zero] at hadd
    rw [hadd] at this
    exact hsinΘ.ne' this
  -- the point `z` on the opposite side
  have hd : √κ * dist x₁ x₂ < π := sqrt_mul_dist_lt_of_perimeter hpx'
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x₁)
    (mem_univ x₂) hd
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_isShortestOn hγ
  have gd {t : ℝ} (ht : t ∈ Icc 0 (dist x₁ x₂)) : dist x₁ (γ t) = t := by
    have := g1.dist_zero ht; rwa [g2] at this
  have gb {t : ℝ} (ht : t ∈ Icc 0 (dist x₁ x₂)) := IsShortestOn.dist_add_dist_eq g1 g2 g3 ht
  have hTx : IsModelTriangle κ (dist b x₁) (dist b x₂) (dist x₁ x₂) :=
    (isModelTriangle_dist hpx').rotate.rotate.swap
  have hpos {t : ℝ} (ht : t ∈ Icc 0 (dist x₁ x₂)) : 0 < dist b (γ t) := by
    refine dist_pos.2 fun e => ?_
    have := gb ht
    rw [← e, dist_comm x₁ b] at this
    rw [hθ] at hθπ
    exact hθπ.ne ((compAngle_eq_pi_iff hTx hbx₁ hbx₂).2 this.symm)
  have hlt {t : ℝ} (ht : t ∈ Icc 0 (dist x₁ x₂)) : √κ * dist b (γ t) < π := by
    have := isModelTriangle_dist (perimeter_left_lt (gb ht) hpx')
    exact this.lt₃
  have hcont : ContinuousOn (fun t => compAngle κ (dist b x₁) (dist b (γ t)) t)
      (Icc 0 (dist x₁ x₂)) := fun t ht =>
    tendsto_compAngle tendsto_const_nhds
      (tendsto_const_nhds.dist (g1.isLocalGeodesicOn.continuousOn t ht)) continuousWithinAt_id
      (sn_pos hbx₁ hTx.lt₁).ne' (sn_pos (hpos ht) (hlt ht)).ne'
  have hend0 : compAngle κ (dist b x₁) (dist b (γ 0)) 0 = 0 := by
    rw [g2]
    have := compAngle_abs_sub (κ := κ) (s := dist b x₁) (t := dist b x₁)
    rwa [sub_self, abs_zero] at this
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc (dist_nonneg (x := x₁) (y := x₂)) hcont
    (show compAngle κ (dist b m₁) r (dist m₁ w) ∈ Icc _ _ by
      simp only [hend0, g3, ← hθ]
      exact ⟨hω₁.le, by linarith⟩)
  simp only at hzt
  have ht0 : 0 < t := ht.1.lt_of_ne fun h0 => by
    rw [← h0, hend0] at hzt; exact hω₁.ne hzt
  have ht1 : t < dist x₁ x₂ := ht.2.lt_of_ne fun h0 => by
    rw [h0, g3, ← hθ] at hzt; linarith
  set z := γ t with hz
  have hz1 : dist x₁ z = t := gd ht
  have hz2 := gb ht
  have hz0 := hpos ht
  have hTz := isModelTriangle_dist_add hz2 hpx'
  have hzeq := h z hz2
  have hzx₂ : 0 < dist z x₂ := by linarith
  have hadd' := hTz.compAngle_add_compAngle_eq hbx₁ hbx₂ (by rwa [hz1]) hzx₂ (by rwa [← hzeq])
  rw [← hzeq, hz2, hz1, hzt, ← hθ] at hadd'
  have hzt2 : compAngle κ (dist b x₂) (dist b z) (dist z x₂) =
      compAngle κ (dist b m₂) r (dist w m₂) := by linarith
  have hle : r ≤ dist b z := by
    rw [hzeq]
    refine cevianDist_le_of_angles hT hTz dm₁ dm₂ dw₁ dw₂ (by rwa [hz1]) hzx₂
      (by linarith [dist_nonneg (x := m₁) (y := x₁)])
      (by linarith [dist_nonneg (x := m₂) (y := x₂)])
      hr0 (by rwa [← hzeq]) ?_ ?_ ?_
    · rw [← hr, ← hzeq, hz1, hzt]
    · rw [← hr, ← hzeq, hzt2]
    · rw [← hr, hadd]; exact hsinΘ
  -- the point of the path from `b` to `z` at the distance `r` from `b` is `w`
  obtain ⟨w', hw', hw'r⟩ := IsCATSpace.exists_between κ (hlt ht) hr0.le hle
  have hbw' : b ≠ w' := fun e => by rw [← e, dist_self] at hw'r; exact hr0.ne hw'r
  have k1 := IsCATSpace.compAngle_eq_of_cevianRigid hp h (by simp) hz2 hm₁ hw' hb₁ hbw'
  have k2 := IsCATSpace.compAngle_eq_of_cevianRigid hp h (by simp) hz2 hm₂ hw' hb₂ hbw'
  rw [hw'r, hz1, hzt] at k1
  rw [hw'r, dist_comm x₂ z, hzt2] at k2
  have hbzlt := hlt ht
  -- comparison angles determine the third side
  have inj {m x : X} {s : ℝ} (hm : dist b m + dist m x = dist b x) (hb : 0 < dist b m)
      (hx : √κ * (dist b x + dist x z + dist z b) < 2 * π) (hs : IsModelTriangle κ (dist b m) r s)
      (he : compAngle κ (dist b m) r (dist m w') = compAngle κ (dist b m) r s) : dist m w' = s := by
    have h1 : IsModelTriangle κ (dist b m) r (dist m w') := by
      have := (isModelTriangle_dist (perimeter_rotate (perimeter_sides hx hm hw'))).rotate.rotate
      rw [← hw'r]; exact this.swap
    exact le_antisymm ((compAngle_le_compAngle_iff h1 hs hb hr0).1 he.le)
      ((compAngle_le_compAngle_iff hs h1 hb hr0).1 he.ge)
  have px₁ : √κ * (dist b x₁ + dist x₁ z + dist z b) < 2 * π :=
    perimeter_rotate (perimeter_rotate (perimeter_left_lt hz2 hpx'))
  have px₂ : √κ * (dist b x₂ + dist x₂ z + dist z b) < 2 * π :=
    perimeter_rotate (perimeter_rotate (perimeter_left_lt (between_swap hz2)
      (perimeter_swap hpx')))
  have l1 := inj hm₁ dm₁ px₁ (hT.cevian_left dist_nonneg dist_nonneg).rotate.rotate k1
  have l2 := inj hm₂ dm₂ px₂ (hT.cevian_right dist_nonneg dist_nonneg).rotate.rotate k2
  have hwe : w = w' := IsCATSpace.eq_of_between (sqrt_mul_dist_lt_of_perimeter hpm') hw
    (by rw [l1, dist_comm w' m₂, l2, hw]) l1.symm
  exact ⟨z, hz2, by rw [hwe]; exact hw'⟩

/-- **The full triangle is geodesically convex** if the distances from the vertex `b` to the points
of the opposite side are those of the model triangle. -/
theorem isGeodConvex_fullTriangle (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) : IsGeodConvex (fullTriangle a b c) := by
  have hd : √κ * dist a c < π :=
    sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_swap hp))
  -- points between `b` and a point of the full triangle
  have ray {m w : X} (hm : m ∈ fullTriangle a b c) (hw : dist b w + dist w m = dist b m) :
      w ∈ fullTriangle a b c := by
    obtain ⟨x, hx, hmx⟩ := hm
    exact ⟨x, hx, (between_trans hmx hw).1⟩
  intro m₁ hm₁ m₂ hm₂ w hw
  obtain ⟨x₁, hx₁, h₁⟩ := id hm₁
  obtain ⟨x₂, hx₂, h₂⟩ := id hm₂
  rcases eq_or_ne m₁ w with rfl | hw₁
  · exact hm₁
  rcases eq_or_ne w m₂ with rfl | hw₂
  · exact hm₂
  rcases eq_or_ne b m₁ with rfl | hb₁
  · exact ray hm₂ hw
  rcases eq_or_ne b m₂ with rfl | hb₂
  · exact ray hm₁ (between_swap hw)
  -- the order of `x₁` and `x₂`
  wlog hle : dist a x₁ ≤ dist a x₂ generalizing m₁ m₂ x₁ x₂
  · exact this hm₂ hm₁ (between_swap hw) x₂ hx₂ h₂ x₁ hx₁ h₁ hw₂.symm hw₁.symm hb₂ hb₁
      (le_of_not_ge hle)
  have h12 : dist a x₁ + dist x₁ x₂ = dist a x₂ := by
    rw [IsCATSpace.dist_eq_abs_sub hd hx₁ hx₂, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    ring
  have hp' := perimeter_base hp h12 hx₂
  have h' := h.sub hp h12 hx₂
  have hT : IsModelTriangle κ (dist b m₁) (dist b m₂) (dist m₁ m₂) :=
    (isModelTriangle_dist (perimeter_rotate (perimeter_sides (perimeter_swap hp') h₁
      h₂))).rotate.rotate.swap
  have dm₁ := dist_pos.2 hb₁
  have dm₂ := dist_pos.2 hb₂
  rcases (compAngle_nonneg κ (dist b m₁) (dist b m₂) (dist m₁ m₂)).eq_or_lt with h0 | h0
  · -- `m₁` and `m₂` are on one shortest path from `b`
    have e : dist m₁ m₂ = |dist b m₁ - dist b m₂| := by
      have hT' : IsModelTriangle κ (dist b m₁) (dist b m₂) |dist b m₁ - dist b m₂| := by
        refine ⟨?_, ?_, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩,
          (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hT.perimeter_lt⟩
        · linarith [le_abs_self (dist b m₁ - dist b m₂)]
        · linarith [neg_abs_le (dist b m₁ - dist b m₂)]
        · linarith [abs_sub_le_iff.2 (show _ ∧ _ from ⟨sub_le_iff_le_add.2 (hT.le₁.trans_eq
            (add_comm _ _)), sub_le_iff_le_add.2 (hT.le₂.trans_eq (add_comm _ _))⟩)]
      refine le_antisymm ((compAngle_le_compAngle_iff hT hT' dm₁ dm₂).1 ?_)
        ((compAngle_le_compAngle_iff hT' hT dm₁ dm₂).1 ?_)
      · rw [← h0]; exact compAngle_nonneg _ _ _ _
      · rw [compAngle_abs_sub]; exact compAngle_nonneg _ _ _ _
    rcases le_total (dist b m₁) (dist b m₂) with hl | hl
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hl)] at e
      have hw' := between_trans (x := m₂) (y := b) (z := m₁) (u := w)
        (by rw [dist_comm m₂ m₁, dist_comm m₁ b, dist_comm m₂ b, e]; ring) (between_swap hw)
      exact ray hm₂ (between_swap hw'.1)
    · rw [abs_of_nonneg (sub_nonneg.2 hl)] at e
      have hw' := between_trans (x := m₁) (y := b) (z := m₂) (u := w)
        (by rw [dist_comm m₁ b, dist_comm m₂ b, e]; ring) hw
      exact ray hm₁ (between_swap hw'.1)
  rcases (compAngle_le_pi κ (dist b m₁) (dist b m₂) (dist m₁ m₂)).eq_or_lt with hπ | hπ
  · -- `b` is between `m₁` and `m₂`
    have e := (compAngle_eq_pi_iff hT dm₁ dm₂).1 hπ
    have hdm : √κ * dist m₁ m₂ < π := hT.lt₃
    have hbb : dist m₁ b + dist b m₂ = dist m₁ m₂ := by rw [dist_comm m₁ b, e]
    have hs := IsCATSpace.dist_eq_abs_sub hdm hw hbb
    rcases le_total (dist m₁ w) (dist m₁ b) with hl | hl
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hl)] at hs
      refine ray hm₁ ?_
      rw [dist_comm b w, hs, dist_comm w m₁, dist_comm b m₁]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 hl)] at hs
      refine ray hm₂ ?_
      rw [dist_comm b w, hs]; linarith
  obtain ⟨z, hz, hwz⟩ := exists_mem_ray hp' h' h₁ h₂ hb₁ hb₂ hw₁ hw₂ hw h0 hπ
  have h3 := (between_trans hx₂ h12).2
  have h4 := (between_trans h3 hz).1
  exact ⟨z, between_swap (between_trans (between_swap hx₁) (between_swap h4)).1, hwz⟩

end Convex

/-! ### The isometry with the model triangle -/

section Isometry

variable [IsCATSpace κ X]

/-- In a space that has curvature at most `κ` and at least `κ` in the large, the distances from a
vertex to the points of the opposite side are those of the model triangle. -/
theorem cevianRigid_of_isCBBSpace [IsCBBSpace κ X] {a b c : X}
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) : CevianRigid κ a b c := fun _ hx =>
  have hp' := perimeter_rotate (perimeter_swap hp)
  le_antisymm ((IsCATSpace.isCATOn univ).dist_le (mem_univ a) (mem_univ c) (mem_univ b) hx hp')
    ((IsCBBSpace.isCBBOn univ).le_dist (mem_univ a) (mem_univ c) (mem_univ b) hx hp')

variable {a b c : X} {a' b' c' : M}

/-- The correspondence between two full triangles: `m` and `u` are on corresponding shortest paths
from the apex, at the same distance from the apex. -/
private def Corr (a b c : X) (a' b' c' : M) (m : M) (u : X) : Prop :=
  ∃ x' x, dist a' x' + dist x' c' = dist a' c' ∧ dist a x + dist x c = dist a c ∧
    dist a x = dist a' x' ∧ dist b' m + dist m x' = dist b' x' ∧ dist b u + dist u x = dist b x ∧
    dist b u = dist b' m

private theorem Corr.symm {m : M} {u : X} (h : Corr a b c a' b' c' m u) :
    Corr a' b' c' a b c u m := by
  obtain ⟨x', x, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨x, x', h2, h1, h3.symm, h5, h4, h6.symm⟩

/-- The triangle of the apex and two points of the full triangle has a model triangle. -/
theorem isModelTriangle_of_rays {x y u v : X}
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (hx : dist a x + dist x c = dist a c) (hy : dist a y + dist y c = dist a c)
    (hu : dist b u + dist u x = dist b x) (hv : dist b v + dist v y = dist b y) :
    IsModelTriangle κ (dist b u) (dist b v) (dist u v) := by
  have hd : √κ * dist a c < π :=
    sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_swap hp))
  have key {x y u v : X} (hy : dist a y + dist y c = dist a c)
      (hu : dist b u + dist u x = dist b x) (hv : dist b v + dist v y = dist b y)
      (h12 : dist a x + dist x y = dist a y) :
      IsModelTriangle κ (dist b u) (dist b v) (dist u v) :=
    (isModelTriangle_dist (perimeter_rotate (perimeter_sides (perimeter_swap
      (perimeter_base hp h12 hy)) hu hv))).rotate.rotate.swap
  have hs := IsCATSpace.dist_eq_abs_sub hd hx hy
  rcases le_total (dist a x) (dist a y) with hle | hle
  · exact key hy hu hv (by rw [hs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]; ring)
  · rw [dist_comm u v]
    exact (key hx hv hu (by
      rw [dist_comm y x, hs, abs_of_nonneg (sub_nonneg.2 hle)]; ring)).swap

private theorem Corr.dist_eq [IsCATSpace κ M] (hab : dist a b = dist a' b')
    (hbc : dist b c = dist b' c') (hac : dist a c = dist a' c')
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) (h' : CevianRigid κ a' b' c') {m n : M} {u v : X}
    (hu : Corr a b c a' b' c' m u) (hv : Corr a b c a' b' c' n v) : dist u v = dist m n := by
  have hp' : √κ * (dist a' b' + dist b' c' + dist c' a') < 2 * π := by
    rwa [← hab, ← hbc, dist_comm c', ← hac, dist_comm a c]
  obtain ⟨x', x, x1, x2, x3, x4, x5, x6⟩ := hu
  obtain ⟨y', y, y1, y2, y3, y4, y5, y6⟩ := hv
  have hdx : dist b x = dist b' x' := by
    rw [h x x2, h' x' x1, x3, dist_comm b, hab, dist_comm b', hbc]
    congr 1; linarith
  have hdy : dist b y = dist b' y' := by
    rw [h y y2, h' y' y1, y3, dist_comm b, hab, dist_comm b', hbc]
    congr 1; linarith
  have hd : √κ * dist a c < π :=
    sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_swap hp))
  have hxy : dist x y = dist x' y' := by
    rw [IsCATSpace.dist_eq_abs_sub hd x2 y2, IsCATSpace.dist_eq_abs_sub (hac ▸ hd) x1 y1, x3, y3]
  rcases eq_or_ne b u with rfl | hbu
  · rw [dist_self] at x6
    rw [← dist_eq_zero.1 x6.symm, y6]
  rcases eq_or_ne b v with rfl | hbv
  · rw [dist_self] at y6
    rw [← dist_eq_zero.1 y6.symm, dist_comm u, x6, dist_comm b']
  have hbm : b' ≠ m := dist_pos.1 (x6 ▸ dist_pos.2 hbu)
  have hbn : b' ≠ n := dist_pos.1 (y6 ▸ dist_pos.2 hbv)
  have e1 := IsCATSpace.compAngle_eq_of_cevianRigid hp h x2 y2 x5 y5 hbu hbv
  have e2 := IsCATSpace.compAngle_eq_of_cevianRigid hp' h' x1 y1 x4 y4 hbm hbn
  rw [hdx, hdy, hxy, ← e2, x6, y6] at e1
  have t1 := isModelTriangle_of_rays hp x2 y2 x5 y5
  have t2 := isModelTriangle_of_rays hp' x1 y1 x4 y4
  rw [x6, y6] at t1
  exact le_antisymm ((compAngle_le_compAngle_iff t1 t2 (dist_pos.2 hbm) (dist_pos.2 hbn)).1 e1.le)
    ((compAngle_le_compAngle_iff t2 t1 (dist_pos.2 hbm) (dist_pos.2 hbn)).1 e1.ge)

private theorem exists_corr (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (hac : dist a c = dist a' c') (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) (h' : CevianRigid κ a' b' c') {m : M}
    (hm : m ∈ fullTriangle a' b' c') : ∃ u ∈ fullTriangle a b c, Corr a b c a' b' c' m u := by
  obtain ⟨x', hx', hmx⟩ := hm
  have hd : √κ * dist a c < π :=
    sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_swap hp))
  obtain ⟨x, hx, hxx⟩ := IsCATSpace.exists_between κ hd (dist_nonneg (x := a') (y := x'))
    (by rw [hac]; linarith [dist_nonneg (x := x') (y := c')])
  have hdx : dist b x = dist b' x' := by
    rw [h x hx, h' x' hx', hxx, dist_comm b, hab, dist_comm b', hbc]
    congr 1; linarith
  have hdb : √κ * dist b x < π :=
    (isModelTriangle_dist (perimeter_left_lt hx (perimeter_rotate (perimeter_swap hp)))).lt₃
  obtain ⟨u, hu, huu⟩ := IsCATSpace.exists_between κ hdb (dist_nonneg (x := b') (y := m))
    (by rw [hdx]; linarith [dist_nonneg (x := m) (y := x')])
  exact ⟨u, ⟨x, hx, hu⟩, x', x, hx', hx, hxx, hmx, hu, huu⟩

/-- **Two triangles with the same sides that satisfy the equality in the comparison have isometric
full triangles.** The isometry maps vertices to vertices. -/
theorem CevianRigid.exists_isometryEquiv [IsCATSpace κ M] (hab : dist a b = dist a' b')
    (hbc : dist b c = dist b' c') (hac : dist a c = dist a' c')
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) (h' : CevianRigid κ a' b' c') :
    ∃ e : fullTriangle a' b' c' ≃ᵢ fullTriangle a b c,
      e ⟨a', left_mem_fullTriangle a' b' c'⟩ = ⟨a, left_mem_fullTriangle a b c⟩ ∧
      e ⟨b', apex_mem_fullTriangle a' b' c'⟩ = ⟨b, apex_mem_fullTriangle a b c⟩ ∧
      e ⟨c', right_mem_fullTriangle a' b' c'⟩ = ⟨c, right_mem_fullTriangle a b c⟩ := by
  have hp' : √κ * (dist a' b' + dist b' c' + dist c' a') < 2 * π := by
    rwa [← hab, ← hbc, dist_comm c', ← hac, dist_comm a c]
  choose f hf hfc using fun m : fullTriangle a' b' c' => exists_corr hab hbc hac hp h h' m.2
  have hdist {m n : M} {u v : X} (hu : Corr a b c a' b' c' m u) (hv : Corr a b c a' b' c' n v) :=
    Corr.dist_eq hab hbc hac hp h h' hu hv
  have huniq {m : M} {u v : X} (hu : Corr a b c a' b' c' m u) (hv : Corr a b c a' b' c' m v) :
      u = v := dist_eq_zero.1 (by rw [hdist hu hv, dist_self])
  let F : fullTriangle a' b' c' → fullTriangle a b c := fun m => ⟨f m, hf m⟩
  have hF : Isometry F := Isometry.of_dist_eq fun m n => hdist (hfc m) (hfc n)
  have hsurj : Function.Surjective F := fun u => by
    obtain ⟨m, hm, hc⟩ := exists_corr hab.symm hbc.symm hac.symm hp' h' h u.2
    exact ⟨⟨m, hm⟩, Subtype.ext (huniq (hfc _) hc.symm)⟩
  refine ⟨⟨Equiv.ofBijective F ⟨hF.injective, hsurj⟩, hF⟩, Subtype.ext (huniq (hfc _) ?_),
    Subtype.ext (huniq (hfc _) ?_), Subtype.ext (huniq (hfc _) ?_)⟩
  · exact ⟨a', a, by simp, by simp, by simp, by simp, by simp, by
      rw [dist_comm b, hab, dist_comm b']⟩
  · exact ⟨a', a, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · exact ⟨c', c, by simp, by simp, hac, by simp, by simp, hbc⟩

/-- **Rigidity in the triangle comparison** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 9.1.19). Let `a`, `b`, `c` be different points of a CAT(κ) space with
perimeter less than `2π / √κ`, and let `a'`, `b'`, `c'` be points with the same distances in a space
`M` that has curvature at most `κ` and at least `κ` in the large, for example in the model plane.
The following are equivalent:

* the angle at `a` is equal to the comparison angle;
* the distance from `b` to one point between `a` and `c`, different from both, is that of the model
  triangle;
* the three angles are equal to the comparison angles;
* the distances from `b` to all points between `a` and `c` are those of the model triangle;
* the triangles spanned by the shortest paths are isometric, by an isometry that maps vertices to
  vertices.

The set `fullTriangle a b c` is then geodesically convex (`isGeodConvex_fullTriangle`). -/
theorem IsCATSpace.rigidity_tfae_model [IsCATSpace κ M] [IsCBBSpace κ M] (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h₁ : dist a b = dist a' b') (h₂ : dist b c = dist b' c') (h₃ : dist a c = dist a' c') :
    List.TFAE [
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c),
    ∃ x, x ≠ a ∧ x ≠ c ∧ dist a x + dist x c = dist a c ∧
      dist b x = cevianDist κ (dist b a) (dist b c) (dist a x) (dist x c),
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c) ∧
      vertexAngle b a c = compAngle κ (dist b a) (dist b c) (dist a c) ∧
      vertexAngle c a b = compAngle κ (dist c a) (dist c b) (dist a b),
    CevianRigid κ a b c,
    ∃ e : fullTriangle a' b' c' ≃ᵢ fullTriangle a b c,
      e ⟨a', left_mem_fullTriangle a' b' c'⟩ = ⟨a, left_mem_fullTriangle a b c⟩ ∧
      e ⟨b', apex_mem_fullTriangle a' b' c'⟩ = ⟨b, apex_mem_fullTriangle a b c⟩ ∧
      e ⟨c', right_mem_fullTriangle a' b' c'⟩ = ⟨c, right_mem_fullTriangle a b c⟩] := by
  have hp' : √κ * (dist a' b' + dist b' c' + dist c' a') < 2 * π := by
    rwa [← h₁, ← h₂, dist_comm c', ← h₃, dist_comm a c]
  have h' : CevianRigid κ a' b' c' := cevianRigid_of_isCBBSpace hp'
  have H := IsCATSpace.rigidity_tfae hab hbc hac hp
  tfae_have 1 ↔ 2 := H.out 1 2
  tfae_have 1 ↔ 3 := H.out 1 3
  tfae_have 1 ↔ 4 := H.out 1 4
  tfae_have 4 → 5 := fun h => h.exists_isometryEquiv h₁ h₂ h₃ hp h'
  tfae_have 5 → 4 := fun ⟨e, ea, eb, ec⟩ x hx => by
    obtain ⟨m, hm⟩ := e.surjective ⟨x, mem_fullTriangle_of_between hx⟩
    have d1 : dist a' (m : M) = dist a x := by
      have := e.isometry.dist_eq ⟨a', left_mem_fullTriangle a' b' c'⟩ m
      rw [ea, hm] at this; exact this.symm
    have d2 : dist b' (m : M) = dist b x := by
      have := e.isometry.dist_eq ⟨b', apex_mem_fullTriangle a' b' c'⟩ m
      rw [eb, hm] at this; exact this.symm
    have d3 : dist (m : M) c' = dist x c := by
      have := e.isometry.dist_eq m ⟨c', right_mem_fullTriangle a' b' c'⟩
      rw [ec, hm] at this; exact this.symm
    rw [← d2, h' m (by rw [d1, d3, hx, h₃]), d1, d3, dist_comm b', ← h₁, ← h₂, dist_comm b a]
  tfae_finish

/-- If the angle at `a` is equal to the comparison angle, then there is an isometric map of the
triangle in the model space `M` onto a geodesically convex set that contains `a`, `b` and `c`. -/
theorem IsCATSpace.exists_isometry_fullTriangle [IsCATSpace κ M] [IsCBBSpace κ M] (hab : a ≠ b)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) (h₁ : dist a b = dist a' b')
    (h₂ : dist b c = dist b' c') (h₃ : dist a c = dist a' c')
    (h : vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c)) :
    ∃ f : fullTriangle a' b' c' → X, Isometry f ∧ IsGeodConvex (range f) ∧
      f ⟨a', left_mem_fullTriangle a' b' c'⟩ = a ∧ f ⟨b', apex_mem_fullTriangle a' b' c'⟩ = b ∧
      f ⟨c', right_mem_fullTriangle a' b' c'⟩ = c := by
  have hp' : √κ * (dist a' b' + dist b' c' + dist c' a') < 2 * π := by
    rwa [← h₁, ← h₂, dist_comm c', ← h₃, dist_comm a c]
  have h4 : CevianRigid κ a b c := fun x hx =>
    IsCATSpace.dist_eq_cevianDist_of_vertexAngle_eq hab hp h hx
  obtain ⟨e, ea, eb, ec⟩ := h4.exists_isometryEquiv h₁ h₂ h₃ hp (cevianRigid_of_isCBBSpace hp')
  refine ⟨fun m => e m, isometry_subtype_coe.comp e.isometry, ?_, congrArg _ ea, congrArg _ eb,
    congrArg _ ec⟩
  have : range (fun m => (e m : X)) = fullTriangle a b c := by
    rw [show (fun m => (e m : X)) = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq,
      image_univ, Subtype.range_coe]
  rw [this]
  exact isGeodConvex_fullTriangle hp h4

end Isometry

/-! ### Normal regions -/

section Normal

variable {U : Set X} {a b c : X}

/-- The full triangle of three points of a normal region is contained in the region. -/
theorem IsNormalRegion.fullTriangle_subset (hU : IsNormalRegion κ U) (ha : a ∈ U) (hb : b ∈ U)
    (hc : c ∈ U) : fullTriangle a b c ⊆ U :=
  NormalBalls.fullTriangle_subset hU.isGeodConvex ha hb hc

/-- The full triangle of points of a geodesically convex set is the same in the set and in the
space. -/
theorem image_coe_fullTriangle (hU : IsGeodConvex U) (a b c : U) :
    Subtype.val '' fullTriangle a b c = fullTriangle (a : X) b c := by
  ext m
  constructor
  · rintro ⟨m, ⟨x, hx, hm⟩, rfl⟩
    exact ⟨x, hx, hm⟩
  · rintro ⟨x, hx, hm⟩
    have hxU := hU a.2 c.2 hx
    exact ⟨⟨m, hU b.2 hxU hm⟩, ⟨⟨x, hxU⟩, hx, hm⟩, rfl⟩

theorem IsNormalRegion.cevianRigid_coe (hU : IsNormalRegion κ U) {a b c : U} :
    CevianRigid κ (a : X) b c ↔ CevianRigid κ a b c :=
  ⟨fun h x hx => h x hx, fun h x hx => h ⟨x, hU.isGeodConvex a.2 c.2 hx⟩ hx⟩

/-- **Rigidity in normal regions**, in particular in normal balls of spaces of curvature at most `κ`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 9.1.19). The
conditions are those of `IsCATSpace.rigidity_tfae_model`; the last condition says that the triangle
spans a geodesically convex set that is isometric to the triangle in the model space `M`. -/
theorem IsNormalRegion.rigidity_tfae_model (hU : IsNormalRegion κ U) (ha : a ∈ U) (hb : b ∈ U)
    (hc : c ∈ U) [IsCATSpace κ M] [IsCBBSpace κ M] {a' b' c' : M} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h₁ : dist a b = dist a' b') (h₂ : dist b c = dist b' c') (h₃ : dist a c = dist a' c') :
    List.TFAE [
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c),
    ∃ x, x ≠ a ∧ x ≠ c ∧ dist a x + dist x c = dist a c ∧
      dist b x = cevianDist κ (dist b a) (dist b c) (dist a x) (dist x c),
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c) ∧
      vertexAngle b a c = compAngle κ (dist b a) (dist b c) (dist a c) ∧
      vertexAngle c a b = compAngle κ (dist c a) (dist c b) (dist a b),
    CevianRigid κ a b c,
    ∃ f : fullTriangle a' b' c' → X, Isometry f ∧ range f = fullTriangle a b c ∧
      IsGeodConvex (range f) ∧
      f ⟨a', left_mem_fullTriangle a' b' c'⟩ = a ∧ f ⟨b', apex_mem_fullTriangle a' b' c'⟩ = b ∧
      f ⟨c', right_mem_fullTriangle a' b' c'⟩ = c] := by
  have := hU.isCATSpace
  lift a to U using ha
  lift b to U using hb
  lift c to U using hc
  have hab' : a ≠ b := fun h => hab (congrArg _ h)
  have hbc' : b ≠ c := fun h => hbc (congrArg _ h)
  have hac' : a ≠ c := fun h => hac (congrArg _ h)
  have H := IsCATSpace.rigidity_tfae_model (κ := κ) hab' hbc' hac' hp h₁ h₂ h₃
  rw [hU.vertexAngle_coe hab' hac', hU.vertexAngle_coe hab'.symm hbc',
    hU.vertexAngle_coe hac'.symm hbc'.symm, hU.cevianRigid_coe]
  tfae_have 1 ↔ 3 := H.out 1 3
  tfae_have 1 ↔ 4 := H.out 1 4
  tfae_have 1 → 2 := fun h => by
    obtain ⟨x, h1, h2, h3, h4⟩ := (H.out 1 2).1 h
    exact ⟨x, fun e => h1 (Subtype.ext e), fun e => h2 (Subtype.ext e), h3, h4⟩
  tfae_have 2 → 1 := fun ⟨x, h1, h2, h3, h4⟩ => by
    refine (H.out 1 2).2 ?_
    exact ⟨⟨x, hU.isGeodConvex a.2 c.2 h3⟩, fun e => h1 (congrArg Subtype.val e),
      fun e => h2 (congrArg Subtype.val e), h3, h4⟩
  tfae_have 4 → 5 := fun h => by
    obtain ⟨e, ea, eb, ec⟩ := (H.out 4 5).1 h
    have hr : range (fun m => ((e m : U) : X)) = fullTriangle (a : X) b c := by
      rw [show (fun m => ((e m : U) : X)) = Subtype.val ∘ Subtype.val ∘ e from rfl, range_comp,
        range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe,
        image_coe_fullTriangle hU.isGeodConvex]
    refine ⟨fun m => ((e m : U) : X),
      isometry_subtype_coe.comp (isometry_subtype_coe.comp e.isometry), hr, ?_,
      congrArg (fun z : fullTriangle a b c => ((z : U) : X)) ea,
      congrArg (fun z : fullTriangle a b c => ((z : U) : X)) eb,
      congrArg (fun z : fullTriangle a b c => ((z : U) : X)) ec⟩
    have hcv : IsGeodConvex (fullTriangle a b c) := isGeodConvex_fullTriangle (κ := κ) hp h
    rw [hr, ← image_coe_fullTriangle hU.isGeodConvex]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ m hm
    exact ⟨⟨m, hU.isGeodConvex x.2 y.2 hm⟩, hcv hx hy hm, rfl⟩
  tfae_have 5 → 4 := fun ⟨f, hf, hr, _, fa, fb, fc⟩ x hx => by
    have hx' : dist (a : X) x + dist (x : X) c = dist (a : X) c := hx
    obtain ⟨m, hm⟩ : (x : X) ∈ range f := hr ▸ mem_fullTriangle_of_between hx'
    have hp' : √κ * (dist a' b' + dist b' c' + dist c' a') < 2 * π := by
      rwa [← h₁, ← h₂, dist_comm c', ← h₃, dist_comm (a : X) c]
    have d1 : dist a' (m : M) = dist (a : X) x := by
      rw [← fa, ← hm, hf.dist_eq]; rfl
    have d2 : dist b' (m : M) = dist (b : X) x := by
      rw [← fb, ← hm, hf.dist_eq]; rfl
    have d3 : dist (m : M) c' = dist (x : X) c := by
      rw [← fc, ← hm, hf.dist_eq]; rfl
    change dist (b : X) x = cevianDist κ (dist (b : X) a) (dist (b : X) c) (dist (a : X) x)
      (dist (x : X) c)
    rw [← d2, cevianRigid_of_isCBBSpace (κ := κ) hp' m (by rw [d1, d3, hx', h₃]), d1, d3,
      dist_comm b', ← h₁, ← h₂, dist_comm (b : X) a]
  tfae_finish

end Normal

end TopComb.NormalBalls

module

public import UnitSphereFib.Defs
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Unit spheres meeting affine planes

* `UnitSphere.mem_carrier_and_sub_mem_iff`: the points of a unit sphere `S` in an affine plane
  `p + W` through a point `p ∈ S` form the round sphere of radius `‖p − m‖` about the point
  `m = p + π_V (c − p)` in the plane `m + V`, `V = W ∩ W_S`; so the intersection of a unit sphere
  with an affine plane is empty, a single point, or a round sphere in the intersection plane.
* `isPathConnected_roundSphere`: a round sphere in a plane of dimension at least `2` is path
  connected.
* `UnitSphere.finrank_inf_le_one`: if `S₁`, `S₂` are disjoint and `S₂` meets the plane `P₁` of
  `S₁` once inside and once outside `S₁`, then the subspaces of `S₁` and `S₂` meet in dimension
  at most `1`; `UnitSphere.eq_or_eq_of_mem`: then these two points are the only points of `S₂`
  in `P₁`.
* `UnitSphere.isInterlaced_of_mem`, `UnitSphere.not_isInterlaced`: two disjoint unit spheres are
  interlaced as soon as `S₂` meets `P₁` both inside and outside `S₁`; otherwise all points of `S₂`
  in `P₁` lie (weakly) on one side of `S₁`.
-/

noncomputable section

open Set Module

namespace UnitSphereFib

variable {d n : ℕ}

/-- In a subspace of dimension at most `1`, two vectors of the same norm are equal or opposite. -/
theorem eq_or_eq_neg_of_finrank_le_one {V : Submodule ℝ (Euc d)} (hV : finrank ℝ V ≤ 1)
    {u w : Euc d} (hu : u ∈ V) (hw : w ∈ V) (h : ‖u‖ = ‖w‖) : u = w ∨ u = -w := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hV
  obtain ⟨a, ha⟩ := hv ⟨u, hu⟩
  obtain ⟨b, hb⟩ := hv ⟨w, hw⟩
  have hu' : u = a • (v : Euc d) := by
    have := congrArg Subtype.val ha; simpa using this.symm
  have hw' : w = b • (v : Euc d) := by
    have := congrArg Subtype.val hb; simpa using this.symm
  subst hu' hw'
  rcases eq_or_ne (v : Euc d) 0 with h0 | h0
  · left; simp [h0]
  rw [norm_smul, norm_smul] at h
  have hab : |a| = |b| := by
    have := mul_right_cancel₀ (norm_ne_zero_iff.2 h0) h
    simpa using this
  rcases abs_eq_abs.1 hab with h' | h'
  · left; rw [h']
  · right; rw [h', neg_smul]

/-- A round sphere in an affine plane `m + V` with `dim V ≥ 2` is path connected. -/
theorem isPathConnected_roundSphere {V : Submodule ℝ (Euc d)} (hV : 1 < finrank ℝ V)
    (m : Euc d) {r : ℝ} (hr : 0 ≤ r) : IsPathConnected {x | x - m ∈ V ∧ ‖x - m‖ = r} := by
  have h := (isPathConnected_sphere (one_lt_rank_of_one_lt_finrank hV) (0 : V) hr).image
    (f := fun v : V => m + (v : Euc d)) (continuous_const.add continuous_subtype_val)
  convert h using 1
  ext x
  simp only [mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨hxV, hxr⟩
    exact ⟨⟨x - m, hxV⟩, by simpa using hxr, by simp⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv

namespace UnitSphere

/-- The center `m = p + π_V (c − p)`, `V = W ∩ W_S`, of the round sphere `S ∩ (p + W)`. -/
def interCenter (S : UnitSphere d n) (W : Submodule ℝ (Euc d)) (p : Euc d) : Euc d :=
  p + (W ⊓ S.plane).starProjection (S.center - p)

theorem interCenter_sub_mem (S : UnitSphere d n) (W : Submodule ℝ (Euc d)) (p : Euc d) :
    S.interCenter W p - p ∈ W ⊓ S.plane := by
  rw [interCenter, add_sub_cancel_left]
  exact Submodule.starProjection_apply_mem _ _

/-- **A unit sphere meets an affine plane in a round sphere.** If `p` lies on the unit sphere
`S`, then `x` lies on `S` and in the affine plane `p + W` iff `x` lies in the plane `m + V`,
`V = W ∩ W_S`, at distance `‖p − m‖` from `m = p + π_V (c − p)`. -/
theorem mem_carrier_and_sub_mem_iff (S : UnitSphere d n) (W : Submodule ℝ (Euc d)) {p : Euc d}
    (hp : p ∈ S.carrier) (x : Euc d) :
    x ∈ S.carrier ∧ x - p ∈ W ↔
      x - S.interCenter W p ∈ W ⊓ S.plane ∧
        ‖x - S.interCenter W p‖ = ‖p - S.interCenter W p‖ := by
  set V := W ⊓ S.plane
  set c := S.center
  set m := S.interCenter W p
  have hmp : m - p ∈ V := S.interCenter_sub_mem W p
  have hcm : c - m ∈ Vᗮ := by
    have : c - m = (c - p) - V.starProjection (c - p) := by
      simp only [m, interCenter, V, c]; abel
    rw [this]; exact V.sub_starProjection_mem_orthogonal _
  -- Pythagoras about `m`
  have pyth : ∀ y, y - m ∈ V → ‖y - c‖ ^ 2 = ‖y - m‖ ^ 2 + ‖c - m‖ ^ 2 := by
    intro y hy
    have h0 : inner ℝ (y - m) (c - m) = 0 := V.inner_right_of_mem_orthogonal hy hcm
    have : y - c = (y - m) - (c - m) := by abel
    rw [this, norm_sub_sq_real, h0]; ring
  have hpV : p - m ∈ V := by
    have := V.neg_mem hmp; rwa [neg_sub] at this
  have hpc := pyth p hpV
  rw [hp.2, one_pow] at hpc
  have hxV : x - p ∈ V ↔ x - m ∈ V := by
    have : x - m = (x - p) - (m - p) := by abel
    rw [this]
    exact ⟨fun h => V.sub_mem h hmp, fun h => by simpa using V.add_mem h hmp⟩
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hxW⟩
    have hxp : x - p ∈ V := by
      refine ⟨hxW, ?_⟩
      have : x - p = (x - c) - (p - c) := by abel
      rw [this]; exact S.plane.sub_mem hx1 hp.1
    have hxm := hxV.1 hxp
    refine ⟨hxm, ?_⟩
    have h1 := pyth x hxm
    rw [hx2, one_pow] at h1
    have h2 : ‖x - m‖ ^ 2 = ‖p - m‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  · rintro ⟨hxm, hxr⟩
    have hxp := hxV.2 hxm
    refine ⟨⟨?_, ?_⟩, hxp.1⟩
    · have : x - c = (x - p) + (p - c) := by abel
      rw [this]; exact S.plane.add_mem hxp.2 hp.1
    · have h1 := pyth x hxm
      rw [hxr, ← hpc] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h1, one_pow])

theorem sub_mem_plane_iff_of_mem_affinePlane (S : UnitSphere d n) {p x : Euc d}
    (hp : p ∈ S.affinePlane) : x ∈ S.affinePlane ↔ x - p ∈ S.plane := by
  rw [mem_affinePlane]
  have : x - p = (x - S.center) - (p - S.center) := by abel
  rw [this]
  exact ⟨fun h => S.plane.sub_mem h hp, fun h => by simpa using S.plane.add_mem h hp⟩

variable {S₁ S₂ : UnitSphere d n}

/-- If `S₂` meets the plane `P₁` of a disjoint unit sphere `S₁` at a point `p` inside `S₁` and a
point `q` outside `S₁`, then the subspaces of `S₁` and `S₂` meet in dimension at most `1`: a
round sphere of larger dimension through `p` and `q` is connected, so it would meet `S₁`. -/
theorem finrank_inf_le_one (hdisj : Disjoint S₁.carrier S₂.carrier) {p q : Euc d}
    (hp : p ∈ S₂.carrier) (hp₁ : p ∈ S₁.affinePlane) (hpin : ‖p - S₁.center‖ < 1)
    (hq : q ∈ S₂.carrier) (hq₁ : q ∈ S₁.affinePlane) (hqout : 1 < ‖q - S₁.center‖) :
    finrank ℝ ↥(S₁.plane ⊓ S₂.plane) ≤ 1 := by
  by_contra hV
  push Not at hV
  set m := S₂.interCenter S₁.plane p
  set Z := {x | x - m ∈ S₁.plane ⊓ S₂.plane ∧ ‖x - m‖ = ‖p - m‖}
  have hZ : ∀ x, x ∈ Z ↔ x ∈ S₂.carrier ∧ x ∈ S₁.affinePlane := by
    intro x
    rw [S₁.sub_mem_plane_iff_of_mem_affinePlane hp₁]
    exact (S₂.mem_carrier_and_sub_mem_iff S₁.plane hp x).symm
  have hconn : IsPreconnected Z :=
    (isPathConnected_roundSphere hV m (norm_nonneg _)).isConnected.isPreconnected
  have hpZ : p ∈ Z := (hZ p).2 ⟨hp, hp₁⟩
  have hqZ : q ∈ Z := (hZ q).2 ⟨hq, hq₁⟩
  obtain ⟨x, hxZ, hx⟩ := hconn.intermediate_value hpZ hqZ
    (f := fun x => ‖x - S₁.center‖) (continuous_id.sub continuous_const).norm.continuousOn
    ⟨hpin.le, hqout.le⟩
  obtain ⟨hx2, hx1⟩ := (hZ x).1 hxZ
  exact Set.disjoint_left.1 hdisj ⟨hx1, hx⟩ hx2

/-- Under the hypotheses of `finrank_inf_le_one`, `p` and `q` are the only points of `S₂` in the
plane of `S₁`. -/
theorem eq_or_eq_of_mem (hdisj : Disjoint S₁.carrier S₂.carrier) {p q : Euc d}
    (hp : p ∈ S₂.carrier) (hp₁ : p ∈ S₁.affinePlane) (hpin : ‖p - S₁.center‖ < 1)
    (hq : q ∈ S₂.carrier) (hq₁ : q ∈ S₁.affinePlane) (hqout : 1 < ‖q - S₁.center‖)
    {x : Euc d} (hx : x ∈ S₂.carrier) (hx₁ : x ∈ S₁.affinePlane) : x = p ∨ x = q := by
  have hV := finrank_inf_le_one hdisj hp hp₁ hpin hq hq₁ hqout
  set m := S₂.interCenter S₁.plane p
  have hZ : ∀ y, y ∈ S₂.carrier ∧ y ∈ S₁.affinePlane →
      y - m ∈ S₁.plane ⊓ S₂.plane ∧ ‖y - m‖ = ‖p - m‖ := by
    intro y hy
    rw [S₁.sub_mem_plane_iff_of_mem_affinePlane hp₁] at hy
    exact (S₂.mem_carrier_and_sub_mem_iff S₁.plane hp y).1 hy
  obtain ⟨hqV, hqn⟩ := hZ q ⟨hq, hq₁⟩
  obtain ⟨hxV, hxn⟩ := hZ x ⟨hx, hx₁⟩
  have hpV : p - m ∈ S₁.plane ⊓ S₂.plane := (hZ p ⟨hp, hp₁⟩).1
  have hpq : p ≠ q := by
    rintro rfl; exact absurd (hpin.trans hqout) (lt_irrefl _)
  have hqp : q - m = -(p - m) := by
    rcases eq_or_eq_neg_of_finrank_le_one hV hqV hpV hqn with h | h
    · exact absurd (sub_left_injective h).symm hpq
    · exact h
  rcases eq_or_eq_neg_of_finrank_le_one hV hxV hpV hxn with h | h
  · exact Or.inl (sub_left_injective h)
  · exact Or.inr (sub_left_injective (h.trans hqp.symm))

/-- Two disjoint unit spheres are interlaced as soon as `S₂` meets the plane of `S₁` both inside
and outside `S₁`. -/
theorem isInterlaced_of_mem (hdisj : Disjoint S₁.carrier S₂.carrier) {p q : Euc d}
    (hp : p ∈ S₂.carrier) (hp₁ : p ∈ S₁.affinePlane) (hpin : ‖p - S₁.center‖ < 1)
    (hq : q ∈ S₂.carrier) (hq₁ : q ∈ S₁.affinePlane) (hqout : 1 < ‖q - S₁.center‖) :
    IsInterlaced S₁ S₂ := by
  refine ⟨⟨p, ⟨hp, hp₁, hpin⟩, ?_⟩, ⟨q, ⟨hq, hq₁, hqout⟩, ?_⟩⟩
  · rintro x ⟨hx, hx₁, hxin⟩
    rcases eq_or_eq_of_mem hdisj hp hp₁ hpin hq hq₁ hqout hx hx₁ with h | h
    · exact h
    · subst h; exact absurd (hxin.trans hqout) (lt_irrefl _)
  · rintro x ⟨hx, hx₁, hxout⟩
    rcases eq_or_eq_of_mem hdisj hp hp₁ hpin hq hq₁ hqout hx hx₁ with h | h
    · subst h; exact absurd (hpin.trans hxout) (lt_irrefl _)
    · exact h

/-- If two disjoint unit spheres are not interlaced, then the points of `S₂` in the plane of
`S₁` all lie outside the open unit ball about the center of `S₁`, or all lie in its closure. -/
theorem not_isInterlaced (hdisj : Disjoint S₁.carrier S₂.carrier) (h : ¬ IsInterlaced S₁ S₂) :
    (∀ x ∈ S₂.carrier, x ∈ S₁.affinePlane → 1 ≤ ‖x - S₁.center‖) ∨
      (∀ x ∈ S₂.carrier, x ∈ S₁.affinePlane → ‖x - S₁.center‖ ≤ 1) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p, hp, hp₁, hpin⟩, ⟨q, hq, hq₁, hqout⟩⟩ := hc
  exact h (isInterlaced_of_mem hdisj hp hp₁ hpin hq hq₁ hqout)

/-- The two points of interlaced unit spheres span a nonzero vector of `W₁ ∩ W₂`. -/
theorem sub_mem_inf_of_mem {p q : Euc d} (hp : p ∈ S₂.carrier) (hp₁ : p ∈ S₁.affinePlane)
    (hq : q ∈ S₂.carrier) (hq₁ : q ∈ S₁.affinePlane) : q - p ∈ S₁.plane ⊓ S₂.plane := by
  refine ⟨(S₁.sub_mem_plane_iff_of_mem_affinePlane hp₁).1 hq₁, ?_⟩
  have : q - p = (q - S₂.center) - (p - S₂.center) := by abel
  rw [this]; exact S₂.plane.sub_mem hq.1 hp.1

/-- For disjoint interlaced unit spheres the subspaces meet in a line. -/
theorem finrank_inf_eq_one_of_isInterlaced (hdisj : Disjoint S₁.carrier S₂.carrier)
    (h : IsInterlaced S₁ S₂) : finrank ℝ ↥(S₁.plane ⊓ S₂.plane) = 1 := by
  obtain ⟨⟨p, ⟨hp, hp₁, hpin⟩, -⟩, ⟨q, ⟨hq, hq₁, hqout⟩, -⟩⟩ := h
  refine le_antisymm (finrank_inf_le_one hdisj hp hp₁ hpin hq hq₁ hqout) ?_
  refine Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (finrank_pos_iff_exists_ne_zero.2
    ⟨⟨q - p, sub_mem_inf_of_mem hp hp₁ hq hq₁⟩, ?_⟩))
  intro h0
  have hqp : q = p := sub_eq_zero.1 (congrArg Subtype.val h0)
  subst hqp
  exact absurd (hpin.trans hqout) (lt_irrefl _)

/-- For disjoint interlaced unit spheres the subspaces span a space of dimension `2n + 1`. -/
theorem finrank_sup_eq_of_isInterlaced (hdisj : Disjoint S₁.carrier S₂.carrier)
    (h : IsInterlaced S₁ S₂) : finrank ℝ ↥(S₁.plane ⊔ S₂.plane) = 2 * n + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S₁.plane S₂.plane
  rw [finrank_inf_eq_one_of_isInterlaced hdisj h, S₁.finrank_plane, S₂.finrank_plane] at h1
  omega

/-- Disjoint interlaced unit `n`-spheres live in dimension at least `2n + 1`. -/
theorem two_mul_add_one_le_of_isInterlaced (hdisj : Disjoint S₁.carrier S₂.carrier)
    (h : IsInterlaced S₁ S₂) : 2 * n + 1 ≤ d := by
  rw [← finrank_sup_eq_of_isInterlaced hdisj h]
  simpa using Submodule.finrank_le (S₁.plane ⊔ S₂.plane)

end UnitSphere

end UnitSphereFib

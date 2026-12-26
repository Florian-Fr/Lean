module

public import TopComb.CurvatureOfGluings.TreesAndGraphs
public import TopComb.TangentCones.Overview

/-!
# Chapter 9, Section 1: a space with little information in the tangent cone

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 321: Remark 9.1.42, for the space
`Y` of Example 9.1.41.

The space `Y` is the ray `[0, ∞)` with a segment of length `x` attached at every point `x`. It is
the type `Comb` of the pairs `(x, s)` with `0 ≤ s ≤ x`: the point at the height `s` on the segment
at `x`. The distance of two points of the same segment is `|s - s'|`, and points on different
segments have the distance `s + |x - x'| + s'`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricAngles TopComb.TangentCones
  TopComb.MetricCones TopComb.CurvatureOfGluings
open scoped Topology

namespace MetricGeometry

/-- The space `Y` of Example 9.1.41: the ray `[0, ∞)` with a segment of length `x` attached at every
point `x`. -/
@[ext] structure Comb where
  /-- The point of the ray. -/
  base : ℝ
  /-- The height on the segment at this point. -/
  height : ℝ
  height_nonneg : 0 ≤ height
  height_le : height ≤ base

namespace Comb

variable {p q r : Comb}

theorem base_nonneg (p : Comb) : 0 ≤ p.base := p.height_nonneg.trans p.height_le

/-- The distance from the origin of the point where the shortest paths from the origin to `p` and to
`q` separate. -/
noncomputable def branch (p q : Comb) : ℝ :=
  if p.base = q.base then p.base + min p.height q.height else min p.base q.base

theorem branch_comm (p q : Comb) : branch p q = branch q p := by
  unfold branch
  by_cases h : p.base = q.base
  · rw [ite_eq_left h, ite_eq_left h.symm, min_comm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), min_comm]

theorem branch_self (p : Comb) : branch p p = p.base + p.height := by simp [branch]

theorem branch_le_left (p q : Comb) : branch p q ≤ p.base + p.height := by
  unfold branch
  split_ifs
  · linarith [min_le_left p.height q.height]
  · linarith [min_le_left p.base q.base, p.height_nonneg]

theorem branch_le_right (p q : Comb) : branch p q ≤ q.base + q.height := by
  rw [branch_comm]; exact branch_le_left q p

/-- The branching heights satisfy the ultrametric inequality. -/
theorem le_branch (p q r : Comb) : branch p q ≤ branch p r ∨ branch q r ≤ branch p r := by
  have h1 := p.height_nonneg
  have h2 := q.height_nonneg
  have h3 := r.height_nonneg
  unfold branch
  by_cases hpq : p.base = q.base <;> by_cases hqr : q.base = r.base
  · rw [ite_eq_left hpq, ite_eq_left hqr, ite_eq_left (hpq.trans hqr)]
    rcases le_total p.height r.height with h | h
    · left; rw [min_eq_left h]; linarith [min_le_left p.height q.height]
    · right; rw [min_eq_right h]; linarith [min_le_right q.height r.height]
  · rw [ite_eq_left hpq, ite_eq_right hqr, ite_eq_right (hpq ▸ hqr), hpq]
    exact .inr le_rfl
  · rw [ite_eq_right hpq, ite_eq_left hqr, ite_eq_right (hqr ▸ hpq), hqr]
    exact .inl le_rfl
  · rw [ite_eq_right hpq, ite_eq_right hqr]
    split_ifs with h
    · left; linarith [min_le_left p.base q.base, le_min h1 h3]
    · rcases le_total p.base r.base with h | h
      · left; rw [min_eq_left h]; exact min_le_left _ _
      · right; rw [min_eq_right h]; exact min_le_right _ _

noncomputable instance : Dist Comb :=
  ⟨fun p q => if p.base = q.base then |p.height - q.height| else
    p.height + |p.base - q.base| + q.height⟩

theorem dist_of_eq (h : p.base = q.base) : dist p q = |p.height - q.height| := ite_eq_left h

theorem dist_of_ne (h : p.base ≠ q.base) :
    dist p q = p.height + |p.base - q.base| + q.height := ite_eq_right h

theorem dist_eq_branch (p q : Comb) :
    dist p q = (p.base + p.height) + (q.base + q.height) - 2 * branch p q := by
  by_cases h : p.base = q.base
  · rw [dist_of_eq h, branch, ite_eq_left h, ← h, ← max_sub_min_eq_abs]
    linarith [max_add_min p.height q.height, max_comm p.height q.height, min_comm p.height q.height]
  · rw [dist_of_ne h, branch, ite_eq_right h, ← max_sub_min_eq_abs]
    linarith [max_add_min p.base q.base, max_comm p.base q.base, min_comm p.base q.base]

noncomputable instance : MetricSpace Comb where
  dist_self p := by rw [dist_eq_branch, branch_self]; ring
  dist_comm p q := by rw [dist_eq_branch, dist_eq_branch, branch_comm]; ring
  dist_triangle p q r := by
    simp only [dist_eq_branch]
    rcases le_branch p q r with h | h
    · linarith [branch_le_left q r]
    · linarith [branch_le_right p q]
  eq_of_dist_eq_zero {p q} h := by
    by_cases hb : p.base = q.base
    · rw [dist_of_eq hb, abs_eq_zero, sub_eq_zero] at h
      exact Comb.ext hb h
    · rw [dist_of_ne hb] at h
      exact absurd h (by
        linarith [abs_pos.2 (sub_ne_zero.2 hb), p.height_nonneg, q.height_nonneg] : (0 : ℝ) < _).ne'

/-- The points of the ray. -/
def ray (x : ℝ) (hx : 0 ≤ x) : Comb := ⟨x, 0, le_rfl, hx⟩

/-- The origin. -/
def origin : Comb := ray 0 le_rfl

theorem dist_origin (p : Comb) : dist origin p = p.base + p.height := by
  have : branch origin p = 0 := le_antisymm
    ((branch_le_left _ _).trans_eq (by simp [origin, ray])) (by
      unfold branch
      split_ifs
      · exact add_nonneg le_rfl (le_min le_rfl p.height_nonneg)
      · exact le_min le_rfl p.base_nonneg)
  rw [dist_eq_branch, this]
  simp [origin, ray]

/-- The path from the end of a segment to a point of another segment. -/
private theorem exists_path (hpq : p.base < q.base) :
    ∃ γ : ℝ → Comb, IsGeodesicSegment γ p q := by
  classical
  have hp0 := p.height_nonneg
  have hp1 := p.height_le
  have hq0 := q.height_nonneg
  have hq1 := q.height_le
  set s := p.height
  set x := p.base
  set y := q.base
  have hD : dist p q = s + (y - x) + q.height := by
    rw [dist_of_ne hpq.ne, abs_sub_comm, abs_of_pos (sub_pos.2 hpq)]
  -- base point and height at the parameter `u`
  let b : ℝ → ℝ := fun u => if u ≤ s then x else if u ≤ s + (y - x) then x + (u - s) else y
  let h : ℝ → ℝ := fun u => if u ≤ s then s - u else if u ≤ s + (y - x) then 0 else u - s - (y - x)
  let P : ℝ → Comb := fun u => if hu : u ∈ Icc 0 (s + (y - x) + q.height) then ⟨b u, h u, by
      simp only [h]; split_ifs <;> linarith, by
      simp only [h, b]; split_ifs <;> linarith [hu.1, hu.2]⟩ else p
  have hPb {u : ℝ} (hu : u ∈ Icc 0 (s + (y - x) + q.height)) : (P u).base = b u := by
    simp only [P]; rw [dite_eq_left hu]
  have hPh {u : ℝ} (hu : u ∈ Icc 0 (s + (y - x) + q.height)) : (P u).height = h u := by
    simp only [P]; rw [dite_eq_left hu]
  have hP : IsShortestOn P (Icc 0 (dist p q)) := by
    rw [hD]
    have key {u v : ℝ} (hu : u ∈ Icc 0 (s + (y - x) + q.height))
        (hv : v ∈ Icc 0 (s + (y - x) + q.height)) (huv : u < v) : dist (P u) (P v) = v - u := by
      by_cases hb : (P u).base = (P v).base
      · rw [dist_of_eq hb, hPh hu, hPh hv]
        rw [hPb hu, hPb hv] at hb
        simp only [b, h] at hb ⊢
        split_ifs at hb ⊢ <;> first
          | (rw [abs_of_nonneg (by linarith)]; linarith)
          | (rw [abs_of_nonpos (by linarith)]; linarith)
      · rw [dist_of_ne hb, hPh hu, hPh hv, hPb hu, hPb hv]
        rw [hPb hu, hPb hv] at hb
        simp only [b, h] at hb ⊢
        split_ifs at hb ⊢ <;> first
          | (exact absurd rfl hb)
          | (rw [abs_of_nonpos (by linarith)]; linarith)
    intro u hu v hv
    rcases lt_trichotomy u v with huv | rfl | huv
    · rw [key hu hv huv, abs_sub_comm, abs_of_pos (sub_pos.2 huv)]
    · simp
    · rw [dist_comm, key hv hu huv, abs_of_pos (sub_pos.2 huv)]
  have e0 : P 0 = p := by
    have m : (0 : ℝ) ∈ Icc 0 (s + (y - x) + q.height) := ⟨le_rfl, by linarith⟩
    refine Comb.ext ?_ ?_
    · rw [hPb m]; simp only [b]; rw [ite_eq_left hp0]
    · rw [hPh m]; simp only [h]; rw [ite_eq_left hp0, sub_zero]
  have e1 : P (dist p q) = q := by
    rw [hD]
    have m : s + (y - x) + q.height ∈ Icc 0 (s + (y - x) + q.height) := ⟨by linarith, le_rfl⟩
    refine Comb.ext ?_ ?_
    · rw [hPb m]; simp only [b]
      split_ifs <;> linarith
    · rw [hPh m]; simp only [h]
      split_ifs <;> linarith
  have := hP.isGeodesicSegment dist_nonneg
  rw [e0, e1] at this
  exact ⟨_, this⟩

instance : IsGeodesicSpace Comb := ⟨fun p q => by
  rcases lt_trichotomy p.base q.base with h | h | h
  · exact exists_path h
  · -- two points of one segment
    have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ p.height + t * (q.height - p.height) ∧
        p.height + t * (q.height - p.height) ≤ p.base := by
      have h1 := p.height_nonneg
      have h2 := q.height_nonneg
      have h3 := p.height_le
      have h4 := q.height_le
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    classical
    let P : ℝ → Comb := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨p.base, p.height + t * (q.height - p.height), (hI ht).1, (hI ht).2⟩ else p
    have hP {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
        P t = ⟨p.base, p.height + t * (q.height - p.height), (hI ht).1, (hI ht).2⟩ :=
      dite_eq_left ht
    refine ⟨P, ?_, ?_, fun s hs t ht => ?_⟩
    · rw [hP ⟨le_rfl, zero_le_one⟩]; exact Comb.ext rfl (by simp)
    · rw [hP ⟨zero_le_one, le_rfl⟩]; exact Comb.ext h (by simp)
    · rw [hP hs, hP ht]
      refine (dist_of_eq (by rfl)).trans ?_
      rw [dist_of_eq h, ← abs_mul, ← abs_neg]
      congr 1; ring
  · obtain ⟨γ, hγ⟩ := exists_path h
    exact ⟨_, hγ.reverse⟩⟩

/-- **The space `Y` is a tree**, and thus a CAT(κ) space for every real number `κ`. -/
instance (κ : ℝ) : IsCATSpace κ Comb := by
  refine isCATSpace_of_forall_dist_le_max (fun x y z m hm => ?_) κ
  have i1 := le_branch z x m
  have i2 := le_branch z y m
  have i3 := le_branch x z y
  have i4 := le_branch x m y
  rw [branch_comm x z] at i3
  rw [branch_comm y m] at i2
  rw [dist_eq_branch, dist_eq_branch, dist_eq_branch] at hm
  rw [le_max_iff, dist_eq_branch, dist_eq_branch, dist_eq_branch, dist_eq_branch, dist_eq_branch]
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  rcases i1 with i1 | i1 <;> rcases i2 with i2 | i2 <;> rcases i3 with i3 | i3 <;>
    rcases i4 with i4 | i4 <;> linarith

/-! ### Shortest paths from the origin -/

/-- A shortest path from the origin runs along the ray at the beginning. -/
theorem apply_eq_ray {γ : ℝ → Comb} {a t : ℝ} (hγ : IsShortestOn γ (Icc 0 a)) (h0 : γ 0 = origin)
    (ht0 : 0 ≤ t) (hta : t ≤ a) (ht : t < (γ a).base) : γ t = ray t ht0 := by
  have h1 : (γ t).base + (γ t).height = t := by
    rw [← dist_origin, ← h0, hγ.dist_zero ⟨ht0, hta⟩]
  have h2 := hγ.dist_add_dist_zero ⟨ht0, hta⟩ ⟨ht0.trans hta, le_rfl⟩ hta
  rw [h0, dist_origin, dist_origin, dist_eq_branch] at h2
  have h3 : branch (γ t) (γ a) = t := by linarith
  have h4 := (γ t).height_nonneg
  have hne : (γ t).base ≠ (γ a).base := fun h => by linarith
  rw [branch, ite_eq_right hne] at h3
  have h5 := min_le_left (γ t).base (γ a).base
  exact Comb.ext (by simp only [ray]; linarith) (by simp only [ray]; linarith)

/-- **Any two shortest paths from the origin form the angle zero.** -/
theorem hasAngle_zero {γ η : ℝ → Comb} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = origin)
    (h0' : η 0 = origin) : HasAngle γ η 0 := by
  have pos {γ : ℝ → Comb} {a : ℝ} (ha : 0 < a) (hγ : IsShortestOn γ (Icc 0 a))
      (h0 : γ 0 = origin) : 0 < (γ a).base := by
    have h1 : (γ a).base + (γ a).height = a := by
      rw [← dist_origin, ← h0, hγ.dist_zero ⟨ha.le, le_rfl⟩]
    linarith [(γ a).height_le]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = η t := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min ha hb) (lt_min (pos ha hγ h0) (pos hb hη h0')))]
      with t ht
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (lt_min_iff.1 ht.2).imp lt_min_iff.1 lt_min_iff.1
    rw [apply_eq_ray hγ h0 ht.1.le h1.le h3, apply_eq_ray hη h0' ht.1.le h2.le h4]
  refine (hasAngle_zero_self ha hγ).congr' ?_
  filter_upwards [tendsto_snd.eventually hev] with q hq
  rw [compAngleAt, compAngleAt, hq, h0, h0']

/-! ### The tangent cone at the origin -/

instance : Subsingleton (SpaceOfDirections origin) := by
  have : Subsingleton (GeodesicDirection origin) := ⟨fun x y => by
    obtain ⟨γ, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨η, rfl⟩ := SeparationQuotient.surjective_mk y
    obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
    obtain ⟨b, hb, hη⟩ := η.exists_isShortestOn
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, ShortestFrom.dist_eq]
    exact (hasAngle_zero ha hb hγ hη γ.source η.source).upperAngle_eq⟩
  refine ⟨fun x y => dist_eq_zero.1 ?_⟩
  refine UniformSpace.Completion.induction_on₂ x y (isClosed_eq continuous_dist continuous_const)
    fun a b => ?_
  rw [Subsingleton.elim a b, dist_self]

instance : Nonempty (SpaceOfDirections origin) := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment origin (ray 1 zero_le_one)
  obtain ⟨τ, h1, h2, -, -⟩ := exists_isShortestOn hγ
  exact ⟨direction ⟨τ, h2, _, by rw [dist_origin]; simp [ray], h1⟩⟩

/-- Balls about the origin are not locally compact. -/
theorem not_locallyCompactSpace_ball {r : ℝ} (hr : 0 < r) :
    ¬LocallyCompactSpace (ball origin r) := by
  intro h
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (⟨origin, mem_ball_self hr⟩ : ball origin r)
  -- a ball about the origin in a compact set
  obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1
    (isOpen_ball.isOpenMap_subtype_val.image_mem_nhds hK0)
  have hK' := hK.image continuous_subtype_val
  -- the points at the height `ρ / 4` on the segments at `ρ / 4 + ρ / (4 (n + 1))`
  have hb (n : ℕ) : 0 < ρ / (4 * (n + 1)) ∧ ρ / (4 * (n + 1)) ≤ ρ / 4 := by
    refine ⟨by positivity, div_le_div_of_nonneg_left hρ.le (by norm_num) ?_⟩
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let p : ℕ → Comb := fun n => ⟨ρ / 4 + ρ / (4 * (n + 1)), ρ / 4, by positivity,
    by linarith [(hb n).1]⟩
  have hp (n : ℕ) : p n ∈ Subtype.val '' K := hρK (by
    rw [mem_ball', dist_origin]
    simp only [p]
    linarith [(hb n).2])
  obtain ⟨x, -, φ, hφ, hlim⟩ := hK'.tendsto_subseq hp
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ρ / 2) (by positivity)
  have h1 := hM M le_rfl (M + 1) (Nat.le_succ M)
  have hne : (p (φ M)).base ≠ (p (φ (M + 1))).base := fun h => by
    simp only [p, add_right_inj] at h
    have hlt : (φ M : ℝ) < φ (M + 1) := by exact_mod_cast hφ (Nat.lt_succ_self M)
    have : ρ / (4 * ((φ (M + 1) : ℝ) + 1)) < ρ / (4 * ((φ M : ℝ) + 1)) :=
      div_lt_div_of_pos_left hρ (by positivity) (by linarith)
    exact this.ne' h
  rw [Function.comp_apply, Function.comp_apply, dist_of_ne hne] at h1
  have h2 := abs_nonneg ((p (φ M)).base - (p (φ (M + 1))).base)
  simp only [p] at h1 h2
  linarith

end Comb

open Comb

/-- The tangent cone of `Y` at the origin is a ray. -/
theorem exists_isometryEquiv_tangentCone_comb :
    Nonempty (Ici (0 : ℝ) ≃ᵢ TangentCone Comb.origin) := by
  obtain ⟨ξ⟩ := (inferInstance : Nonempty (SpaceOfDirections Comb.origin))
  have hs {t : ℝ} : √(0 : ℝ) * t ≤ π := sqrt_zero_mul_le t
  refine ⟨.mk (Equiv.ofBijective (fun t => .mk 0 t.1 ξ) ⟨fun s t h => ?_, fun p => ?_⟩) ?_⟩
  · have := congrArg KCone.radius h
    rwa [KCone.radius_mk s.2 hs, KCone.radius_mk t.2 hs, ← Subtype.ext_iff] at this
  · obtain ⟨x, hx⟩ := KCone.exists_eq_mk p
    exact ⟨⟨KCone.radius p, KCone.radius_nonneg p⟩, by
      rw [Subsingleton.elim ξ x]; exact hx.symm⟩
  · refine Isometry.of_dist_eq fun s t => ?_
    have h0 : dist (KCone.mk 0 s.1 ξ : TangentCone Comb.origin) (.mk 0 t.1 ξ) = |s.1 - t.1| := by
      rw [KCone.dist_mk_mk s.2 hs t.2 hs, angDist_self,
        ← abs_of_nonneg (sideDist_nonneg 0 s.1 t.1 0), ← sq_eq_sq_iff_abs_eq_abs]
      rw [sideDist_zero_curvature_sq s.2 t.2, cos_zero]
      ring
    exact h0

/-- **Remark 9.1.42** (p. 321), by the space `Y` of Example 9.1.41: a small neighbourhood of a point
in a space of curvature bounded above can be more complicated than the tangent cone. The space `Y`
has nonpositive curvature in the large, and even curvature at most `κ` for every `κ`. At the origin
its space of directions is a point and its tangent cone is a ray, which is locally compact, while no
ball about the origin is homeomorphic to a ball about the apex of the tangent cone, or to any other
open subset of it. -/
theorem remark_9_1_42 : (∀ κ : ℝ, IsCATSpace κ Comb) ∧
    (Nonempty (SpaceOfDirections Comb.origin) ∧ Subsingleton (SpaceOfDirections Comb.origin)) ∧
    Nonempty (Ici (0 : ℝ) ≃ᵢ TangentCone Comb.origin) ∧
    ∀ r > 0, ∀ V : Set (TangentCone Comb.origin), IsOpen V →
      ¬Nonempty (ball Comb.origin r ≃ₜ V) := by
  refine ⟨fun κ => inferInstance, ⟨inferInstance, inferInstance⟩,
    exists_isometryEquiv_tangentCone_comb, fun r hr V hV ⟨e⟩ => ?_⟩
  obtain ⟨f⟩ := exists_isometryEquiv_tangentCone_comb
  have : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have : LocallyCompactSpace (TangentCone Comb.origin) :=
    f.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  exact not_locallyCompactSpace_ball hr e.isClosedEmbedding.locallyCompactSpace

end MetricGeometry

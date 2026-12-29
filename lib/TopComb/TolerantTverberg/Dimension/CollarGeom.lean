module

public import TopComb.TolerantTverberg.Dimension.BaseCone
public import TopComb.PLTop.Bump
public import TopComb.PLApprox.Map
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Depth, radial projection and a push towards barycenters

Points of a face `A` are written `x = μ · bary A + (1 - μ) · y` with the depth `μ` and `y` in the
boundary of `A`.

* `depth A x`, `radial A x`: the numbers `μ` and the points `y`.
* `push s ν y`: moves a point `y` of a face `U` with `s` vertices towards the barycenter of `U`;
  near the barycenter it is the homothety `y ↦ (1 - ν) y + ν bary U`, and points with less than `s`
  positive coordinates are fixed. It is continuous on the `(s - 1)`-skeleton (`continuousOn_push`)
  and maps for `ν < 1` only `bary U` to `bary U` (`eq_bary_of_push_eq`).

The map `x ↦ push s μ y` is affine near the points with `y = bary U`; the radial projection
`x ↦ y` is not.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {N s : ℕ} {A U : Finset (Fin (N + 1))} {x y z : Fin (N + 1) → ℝ} {w : Fin (N + 1)}
  {μ ν : ℝ}

/-! ### Depth -/

/-- The depth of `x` in the face `A`: `#A` times the least coordinate on `A`. It is `0` on the
boundary and `1` at the barycenter. -/
def depth (A : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : ℝ :=
  if h : A.Nonempty then (#A : ℝ) * A.inf' h x else 0

theorem continuous_depth (A : Finset (Fin (N + 1))) : Continuous (depth A) := by
  unfold depth
  by_cases h : A.Nonempty
  · simp only [h, dite_true]
    exact continuous_const.mul (Continuous.finset_inf'_apply h fun v _ => continuous_apply v)
  · simp only [h, dite_false]
    exact continuous_const

theorem depth_eq (hw : w ∈ A) (hmin : ∀ v ∈ A, x w ≤ x v) : depth A x = #A * x w := by
  have hA : A.Nonempty := ⟨w, hw⟩
  rw [depth, dite_eq_left hA, inf'_eq_of_le hA hw hmin]

theorem exists_min (hA : A.Nonempty) (x : Fin (N + 1) → ℝ) : ∃ w ∈ A, ∀ v ∈ A, x w ≤ x v :=
  exists_min_image A x hA

theorem card_pos_real (hA : A.Nonempty) : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos

theorem nonempty_of_mem_face (hx : x ∈ TopComb.face A) : A.Nonempty :=
  (supp_nonempty_of_mem_Simplex hx.1).mono hx.2

theorem sum_eq_one_of_mem_face (hx : x ∈ TopComb.face A) : ∑ v ∈ A, x v = 1 := by
  rw [← hx.1.2]
  exact sum_subset (subset_univ A) fun v _ hv => eq_zero_of_mem_face hx hv

theorem depth_nonneg_of_mem (hx : x ∈ Simplex N) : 0 ≤ depth A x := by
  by_cases hA : A.Nonempty
  · obtain ⟨w, hw, hmin⟩ := exists_min hA x
    rw [depth_eq hw hmin]
    exact mul_nonneg (Nat.cast_nonneg _) (hx.1 w)
  · rw [depth, dite_eq_right hA]

theorem depth_nonneg (hx : x ∈ TopComb.face A) : 0 ≤ depth A x := depth_nonneg_of_mem hx.1

/-- The depth is `0` if some vertex of `A` has coordinate `0`. -/
theorem depth_eq_zero_of_card_lt (hx : x ∈ Simplex N) (h : #(supp x) < #A) : depth A x = 0 := by
  obtain ⟨v, hvA, hv⟩ := exists_mem_notMem_of_card_lt_card h
  have h0 : x v = 0 := notMem_supp.1 hv
  rw [depth_eq hvA fun u _ => by rw [h0]; exact hx.1 u, h0, mul_zero]

theorem depth_eq_zero (hx : x ∈ TopComb.face A) (h : #(supp x) < #A) : depth A x = 0 :=
  depth_eq_zero_of_card_lt hx.1 h

theorem depth_pos (hx : x ∈ openFace A) : 0 < depth A x := by
  have hA := nonempty_of_mem_face (openFace_subset_face _ hx)
  obtain ⟨w, hw, hmin⟩ := exists_min hA x
  rw [depth_eq hw hmin]
  exact mul_pos (card_pos_real hA) (pos_of_mem_openFace hx hw)

/-! ### Radial coordinates -/

/-- The point `y` of the boundary of `A` with `x = μ · bary A + (1 - μ) · y`, `μ = depth A x`. -/
def radial (A : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (1 - depth A x)⁻¹ • (x - depth A x • bary A)

theorem radial_apply (hA : A.Nonempty) (hw : w ∈ A) (hmin : ∀ v ∈ A, x w ≤ x v)
    {v : Fin (N + 1)} (hv : v ∈ A) : radial A x v = (1 - depth A x)⁻¹ * (x v - x w) := by
  have h := (card_pos_real hA).ne'
  simp only [radial, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bary_of_mem hv]
  congr 2
  rw [depth_eq hw hmin]
  field_simp

/-- The radial projection of `x` lies in the facet opposite to a vertex with least coordinate. -/
theorem radial_mem_face (hx : x ∈ TopComb.face A) (h : depth A x < 1) (hw : w ∈ A)
    (hmin : ∀ v ∈ A, x w ≤ x v) : radial A x ∈ TopComb.face (A.erase w) := by
  have hA : A.Nonempty := ⟨w, hw⟩
  have h1 : 0 < 1 - depth A x := sub_pos.2 h
  have h0 : ∀ v ∉ A, radial A x v = 0 := fun v hv => by
    simp [radial, eq_zero_of_mem_face hx hv, bary_of_notMem hv]
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · by_cases hv : v ∈ A
    · rw [radial_apply hA hw hmin hv]
      exact mul_nonneg (inv_nonneg.2 h1.le) (sub_nonneg.2 (hmin v hv))
    · rw [h0 v hv]
  · simp only [radial, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib,
      hx.1.2, (bary_mem_simplex hA).2, mul_one]
    exact inv_mul_cancel₀ h1.ne'
  · rw [mem_supp] at hv
    refine mem_erase.2 ⟨fun hvw => hv ?_, by_contra fun hvA => hv (h0 v hvA)⟩
    rw [hvw, radial_apply hA hw hmin hw, sub_self, mul_zero]

theorem eq_add_radial (h : depth A x ≠ 1) :
    x = depth A x • bary A + (1 - depth A x) • radial A x := by
  have h1 : 1 - depth A x ≠ 0 := sub_ne_zero.2 h.symm
  rw [radial, smul_smul, mul_inv_cancel₀ h1, one_smul]
  abel

/-- A point of `A` with fewer positive coordinates is its own radial projection. -/
theorem radial_eq_self (h : depth A x = 0) : radial A x = x := by simp [radial, h]

theorem continuousOn_radial : ContinuousOn (radial A) {x | depth A x ≠ 1} := by
  refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun x (hx : depth A x ≠ 1) =>
    sub_ne_zero.2 hx.symm) ?_
  · exact (continuous_const.sub (continuous_depth A)).continuousOn
  · exact (continuous_id.sub ((continuous_depth A).smul continuous_const)).continuousOn

section Combination

variable (hw : w ∈ A) (hz : z ∈ TopComb.face (A.erase w)) (h0 : 0 ≤ μ) (h1 : μ ≤ 1)

include hw hz

theorem combination_apply_self : (μ • bary A + (1 - μ) • z) w = μ * (#A : ℝ)⁻¹ := by
  simp [bary_of_mem hw, eq_zero_of_mem_face hz (notMem_erase w A)]

include h1

theorem combination_min {v : Fin (N + 1)} (hv : v ∈ A) :
    (μ • bary A + (1 - μ) • z) w ≤ (μ • bary A + (1 - μ) • z) v := by
  rw [combination_apply_self hw hz]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bary_of_mem hv]
  have := mul_nonneg (sub_nonneg.2 h1) (hz.1.1 v)
  linarith

theorem depth_combination : depth A (μ • bary A + (1 - μ) • z) = μ := by
  have h := (card_pos_real ⟨w, hw⟩).ne'
  rw [depth_eq hw fun v hv => combination_min hw hz h1 hv, combination_apply_self hw hz]
  field_simp

include h0 in
theorem combination_mem_face : μ • bary A + (1 - μ) • z ∈ TopComb.face A :=
  PLApprox.convex_face A (bary_mem_face ⟨w, hw⟩) ⟨hz.1, hz.2.trans (erase_subset _ _)⟩ h0
    (sub_nonneg.2 h1) (by ring)

omit h1 in
theorem radial_combination (h1 : μ < 1) : radial A (μ • bary A + (1 - μ) • z) = z := by
  rw [radial, depth_combination hw hz h1.le, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (sub_pos.2 h1).ne', one_smul]

end Combination

/-! ### The homothety with factor `1/2` and center `bary A` -/

/-- The homothety `x ↦ 2 x - bary A` maps the points of depth at least `1/2` to `A`. -/
theorem expand_mem_face (hx : x ∈ TopComb.face A) (h : 1 / 2 ≤ depth A x) :
    (2 : ℝ) • x - bary A ∈ TopComb.face A := by
  have hA := nonempty_of_mem_face hx
  have hc := card_pos_real hA
  obtain ⟨w, hw, hmin⟩ := exists_min hA x
  rw [depth_eq hw hmin] at h
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ A
    · rw [bary_of_mem hv, sub_nonneg, inv_le_iff_one_le_mul₀ hc]
      nlinarith [hmin v hv]
    · rw [bary_of_notMem hv, eq_zero_of_mem_face hx hv]
      simp
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, hx.1.2,
      (bary_mem_simplex hA).2]
    norm_num
  · by_contra hvA
    refine mem_supp.1 hv ?_
    simp [bary_of_notMem hvA, eq_zero_of_mem_face hx hvA]

theorem shrink_mem_face (hx : x ∈ TopComb.face A) : (2⁻¹ : ℝ) • (x + bary A) ∈ TopComb.face A := by
  rw [smul_add]
  exact PLApprox.convex_face A hx (bary_mem_face (nonempty_of_mem_face hx)) (by norm_num)
    (by norm_num) (by norm_num)

theorem depth_shrink (hx : x ∈ TopComb.face A) :
    depth A ((2⁻¹ : ℝ) • (x + bary A)) = (depth A x + 1) / 2 := by
  have hA := nonempty_of_mem_face hx
  have hc := (card_pos_real hA).ne'
  obtain ⟨w, hw, hmin⟩ := exists_min hA x
  rw [depth_eq hw hmin, depth_eq hw fun v hv => ?_]
  · simp only [Pi.smul_apply, Pi.add_apply, bary_of_mem hw, smul_eq_mul]
    field_simp
  · simp only [Pi.smul_apply, Pi.add_apply, bary_of_mem hw, bary_of_mem hv, smul_eq_mul]
    linarith [hmin v hv]

/-! ### The push towards barycenters -/

/-- A function that is `1` near the barycenters of the faces with `s` vertices and `0` at the points
with fewer positive coordinates. -/
def flat (s : ℕ) (y : Fin (N + 1) → ℝ) : ℝ :=
  clamp01 (2 - 2 * s * (s - 1) * (∑ v, y v ^ 2 - (s : ℝ)⁻¹))

theorem continuous_flat (s : ℕ) : Continuous (flat (N := N) s) :=
  continuous_clamp01.comp (continuous_const.sub (continuous_const.mul
    ((continuous_finsetSum _ fun v _ => (continuous_apply v).pow 2).sub continuous_const)))

theorem flat_nonneg (s : ℕ) (y : Fin (N + 1) → ℝ) : 0 ≤ flat s y := clamp01_nonneg _

theorem flat_le_one (s : ℕ) (y : Fin (N + 1) → ℝ) : flat s y ≤ 1 := clamp01_le_one _

theorem flat_eq_zero (hs : 2 ≤ s) (hy : y ∈ Simplex N) (h : #(supp y) < s) : flat s y = 0 := by
  apply clamp01_of_nonpos
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have h1 : (#(supp y) : ℝ) ≤ (s : ℝ) - 1 := by
    have : (#(supp y) : ℝ) + 1 ≤ s := by exact_mod_cast h
    linarith
  have hsq : ∑ v ∈ supp y, y v ^ 2 = ∑ v, y v ^ 2 :=
    sum_subset (subset_univ _) fun v _ hv => by simp [notMem_supp.1 hv]
  have hcs := sq_sum_le_card_mul_sum_sq (s := supp y) (f := y)
  rw [sum_eq_one_of_mem_face (mem_face_supp hy), hsq] at hcs
  have hS : 0 ≤ ∑ v, y v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
  have h2 : 1 ≤ ((s : ℝ) - 1) * ∑ v, y v ^ 2 := by nlinarith
  have h3 : 2 * (s : ℝ) * (s - 1) * (∑ v, y v ^ 2 - (s : ℝ)⁻¹) =
      2 * s * ((s - 1) * ∑ v, y v ^ 2) - 2 * (s - 1) := by
    field_simp
  rw [h3]
  nlinarith

theorem eventually_flat_eq_one (hU : #U = s) (hs : 1 ≤ s) : ∀ᶠ y in 𝓝 (bary U), flat s y = 1 := by
  have h0 : (s : ℝ) ≠ 0 := by positivity
  have hsum : ∑ v, bary U v ^ 2 = (s : ℝ)⁻¹ := by
    rw [← sum_subset (subset_univ U) fun v _ hv => by simp [bary_of_notMem hv],
      sum_congr rfl fun v hv => by rw [bary_of_mem hv, hU], sum_const, hU, nsmul_eq_mul]
    field_simp
  have hc : Continuous fun y : Fin (N + 1) → ℝ =>
      2 - 2 * (s : ℝ) * (s - 1) * (∑ v, y v ^ 2 - (s : ℝ)⁻¹) :=
    continuous_const.sub (continuous_const.mul
      ((continuous_finsetSum _ fun v _ => (continuous_apply v).pow 2).sub continuous_const))
  have h1 : (1 : ℝ) < 2 - 2 * (s : ℝ) * (s - 1) * (∑ v, bary U v ^ 2 - (s : ℝ)⁻¹) := by
    rw [hsum]
    norm_num
  filter_upwards [hc.continuousAt.eventually_const_lt h1] with y hy
  exact clamp01_of_one_le hy.le

/-- The point `y` is moved towards the barycenter of its supporting face. -/
def push (s : ℕ) (ν : ℝ) (y : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  y + ν • (flat s y • (bary (supp y) - y))

theorem push_zero (y : Fin (N + 1) → ℝ) : push s 0 y = y := by simp [push]

theorem push_bary (U : Finset (Fin (N + 1))) : push s ν (bary U) = bary U := by
  simp [push, supp_bary]

theorem push_mem_face (hy : y ∈ Simplex N) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    push s ν y ∈ TopComb.face (supp y) := by
  have h2 : 0 ≤ ν * flat s y := mul_nonneg h0 (flat_nonneg _ _)
  have h3 : ν * flat s y ≤ 1 := 
    (mul_le_of_le_one_right h0 (flat_le_one _ _)).trans h1
  have h : push s ν y = (1 - ν * flat s y) • y + (ν * flat s y) • bary (supp y) := by
    rw [push, smul_smul, sub_smul, one_smul, smul_sub]
    abel
  rw [h]
  exact PLApprox.convex_face _ (mem_face_supp hy) (bary_mem_face (supp_nonempty_of_mem_Simplex hy))
    (sub_nonneg.2 h3) h2 (by ring)

/-- Only the barycenter is moved to the barycenter. -/
theorem eq_bary_of_push_eq (hy : y ∈ Simplex N) (hys : #(supp y) ≤ s) (hU : #U = s) (h0 : 0 ≤ ν)
    (h1 : ν < 1) (h : push s ν y = bary U) : y = bary U := by
  have hsub : U ⊆ supp y := by
    have := (push_mem_face (s := s) hy h0 h1.le).2
    rwa [h, supp_bary] at this
  have hsupp : U = supp y := eq_of_subset_of_card_le hsub (by rw [hU]; exact hys)
  have h2 : ν * flat s y ≤ ν := mul_le_of_le_one_right h0 (flat_le_one _ _)
  have h3 : (1 - ν * flat s y) • (y - bary U) = 0 := by
    have h4 := sub_eq_zero.2 h
    rw [push, ← hsupp, smul_smul] at h4
    rw [← h4, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  rcases smul_eq_zero.1 h3 with h5 | h5
  · linarith
  · exact sub_eq_zero.1 h5

/-- Near the barycenter of a face with `s` vertices the push is a homothety. -/
theorem eventually_push_eq (hU : #U = s) (hs : 1 ≤ s) :
    ∀ᶠ y in 𝓝 (bary U), y ∈ TopComb.face U → ∀ ν : ℝ, push s ν y = y + ν • (bary U - y) := by
  have hpos : ∀ᶠ y : Fin (N + 1) → ℝ in 𝓝 (bary U), ∀ v ∈ U, 0 < y v := by
    refine (Filter.eventually_all_finset U).2 fun v hv => ?_
    refine (continuous_apply v).continuousAt.eventually_const_lt ?_
    change 0 < bary U v
    rw [bary_of_mem hv]
    exact inv_pos.2 (card_pos_real ⟨v, hv⟩)
  filter_upwards [hpos, eventually_flat_eq_one hU hs] with y hy hflat hyU ν
  have hsupp : supp y = U := subset_antisymm hyU.2 fun v hv => mem_supp.2 (hy v hv).ne'
  rw [push, hflat, one_smul, hsupp]

theorem continuousOn_push (hs : 2 ≤ s) :
    ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => push s q.1 q.2)
      (Set.univ ×ˢ (skelCard N s).space) := by
  have h : ContinuousOn (fun y : Fin (N + 1) → ℝ => flat s y • (bary (supp y) - y))
      (skelCard N s).space := by
    rw [Cx.space_eq_biUnion, Set.biUnion_eq_iUnion]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun σ => TopComb.isClosed_face _) fun σ => ?_
    obtain ⟨σ, hσne, hσ⟩ := σ
    change ContinuousOn _ (TopComb.face σ)
    refine ContinuousOn.congr (f := fun y => flat s y • (bary σ - y))
      ((continuous_flat s).smul (continuous_const.sub continuous_id)).continuousOn fun y hy => ?_
    rcases (card_le_card hy.2).lt_or_eq with h | h
    · simp only [flat_eq_zero hs hy.1 (h.trans_le hσ), zero_smul]
    · simp only [eq_of_subset_of_card_le hy.2 h.ge]
  exact continuousOn_snd.add (continuousOn_fst.smul
    (h.comp continuousOn_snd fun q hq => hq.2))

end TopComb.TolerantTverberg.Dimension

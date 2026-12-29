module

public import TopComb.Convex.GeneralPositionBisection
public import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Combination
import TopComb.ConvexPosition.RelativeCups
import TopComb.OrderTypes.PositiveFractionErdosSzekeres

/-!
# Convex independent subsets of sets of points in higher dimensions

Let `X` be a finite set in general position in `ℝ^(d+1)`, `d ≥ 1`, and let `p` be a vertex of the
convex hull of `X`. The rays from `p` through the other points of `X` meet a hyperplane that
separates `p` from these points, and the points of intersection are in general position in this
hyperplane. If some of them are convex independent, then the corresponding points of `X` are convex
independent together with `p`. In this way the theorem of Erdős and Szekeres for `ℝ^(d+1)` is
reduced to the one for `ℝ^d`, at the cost of one point.

## Main results

* `TopComb.ConvexPosition.exists_centralProjection`: the projection from a vertex.
* `TopComb.ConvexPosition.exists_convexIndependent_of_choose_add_le`: **the bound of Károlyi**. For
  `d ≥ 2` and `k ≥ d + 1`, among `C(2 k - 2 d - 1, k - d) + d` points in general position in `ℝ^d`
  there are `k` convex independent points.

## References

* Gy. Károlyi, *Ramsey-remainder for convex sets and the Erdős–Szekeres theorem*, Discrete Applied
  Math. 109 (2001), 163–175.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1.
-/

public section

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb.ConvexPosition

open TopComb.Transversal

variable {d : ℕ}

/-- **A vertex of the convex hull**: a point `p` of a nonempty finite set in a Euclidean space such
that some linear functional is smaller at `p` than at all other points. -/
theorem exists_forall_inner_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Finset E} (hX : X.Nonempty) : ∃ p ∈ X, ∃ u : E, ∀ x ∈ X, x ≠ p → ⟪u, p⟫ < ⟪u, x⟫ := by
  obtain ⟨p, hp, h⟩ := X.exists_max_image (fun x => ‖x‖) hX
  refine ⟨p, hp, -p, fun x hx hxp => ?_⟩
  have h1 : 0 < ‖p - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp.symm)
  have h2 := norm_sub_sq_real p x
  have h3 := h x hx
  have h4 : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 := by gcongr
  rw [inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_pos_of_pos h1]

/-- Affine independence of a finite set of vectors in terms of linear combinations. -/
theorem affineIndependent_coe_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {T : Finset E} :
    AffineIndependent ℝ ((↑) : T → E) ↔
      ∀ w : E → ℝ, ∑ x ∈ T, w x = 0 → ∑ x ∈ T, w x • x = 0 → ∀ x ∈ T, w x = 0 := by
  classical
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h w h0 h1 x hx
    have h2 : ∑ x : T, w x = 0 := by rw [← h0, ← sum_coe_sort T]
    refine h (fun x => w x) h2 ?_ ⟨x, hx⟩
    rw [univ.weightedVSub_eq_linear_combination h2, ← h1, ← sum_coe_sort T fun x => w x • x]
  · intro h w h0 h1 x
    rw [univ.weightedVSub_eq_linear_combination h0] at h1
    have h2 : ∀ y : T, (if h : (y : E) ∈ T then w ⟨y, h⟩ else 0) = w y := fun y => by simp
    rw [← h2]
    refine h (fun y => if h : y ∈ T then w ⟨y, h⟩ else 0) ?_ ?_ x x.2
    · rw [← sum_coe_sort T]
      simpa only [h2] using h0
    · rw [← sum_coe_sort T fun y => (if h : y ∈ T then w ⟨y, h⟩ else 0) • y]
      simpa only [h2] using h1

/-- A linear map onto `ℝ^d` that is injective on the kernel of a nonzero functional on
`ℝ^(d+1)`. -/
private theorem exists_linearMap_injOn_ker {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : u ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ z, ⟪u, z⟫ = 0 → L z = 0 → z = 0 := by
  have h1 : finrank ℝ (ℝ ∙ u)ᗮ = d := by
    have h2 := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h2
    omega
  let e : (ℝ ∙ u)ᗮ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq _ _ (by simp [h1])
  refine ⟨e.toLinearMap ∘ₗ ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto : _ →ₗ[ℝ] _), fun z hz h => ?_⟩
  have h2 : z ∈ (ℝ ∙ u)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hz
  have h3 : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto z = 0 := e.map_eq_zero_iff.1 h
  have h4 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨z, h2⟩ : (ℝ ∙ u)ᗮ)
  exact congrArg Subtype.val (h4.symm.trans h3)

/-- **The projection from a vertex.** Let `X` be a finite set in general position in `ℝ^(d+1)`,
`d ≥ 1`, and let `p ∈ X` be a point such that some linear functional is smaller at `p` than at the
other points of `X`. There is a map to `ℝ^d` that is injective on `X \ {p}`, such that the image of
`X \ {p}` is in general position, and such that all subsets of `X \ {p}` with convex independent
image are convex independent together with `p`. -/
theorem exists_centralProjection (hd : 1 ≤ d) {X : Finset (Pt (d + 1))} (hX : InGeneralPosition X)
    {p u : Pt (d + 1)} (hp : p ∈ X) (hu : ∀ x ∈ X, x ≠ p → ⟪u, p⟫ < ⟪u, x⟫) :
    ∃ π : Pt (d + 1) → Pt d, Set.InjOn π (X.erase p) ∧ InGeneralPosition ((X.erase p).image π) ∧
      ∀ Y ⊆ X.erase p, ConvexIndependent ℝ ((↑) : Y.image π → Pt d) →
        ConvexIndependent ℝ ((↑) : ↥(insert p Y) → Pt (d + 1)) := by
  classical
  rcases (X.erase p).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine ⟨fun _ => 0, by simp [h0], fun S hS _ => ?_, fun Y hY _ => ?_⟩
    · rw [h0, image_empty, subset_empty] at hS
      subst hS
      exact affineIndependent_of_subsingleton ℝ _
    · rw [h0, subset_empty] at hY
      subst hY
      have : Subsingleton (insert p ∅ : Finset (Pt (d + 1))) := by
        rw [insert_empty_eq]
        exact ⟨fun a b => Subtype.ext ((mem_singleton.1 a.2).trans (mem_singleton.1 b.2).symm)⟩
      exact Subsingleton.convexIndependent _
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa using hu x₀ (mem_of_mem_erase hx₀) (ne_of_mem_erase hx₀)
  obtain ⟨L, hL⟩ := exists_linearMap_injOn_ker hu0
  let f : Pt (d + 1) → ℝ := fun x => ⟪u, x - p⟫
  have hf : ∀ x ∈ X.erase p, 0 < f x := fun x hx => by
    simpa [f, inner_sub_right] using hu x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  let π : Pt (d + 1) → Pt d := fun x => (f x)⁻¹ • L (x - p)
  -- the images of at most `d + 1` points are affinely independent
  have key : ∀ T ⊆ X.erase p, #T ≤ d + 1 → ∀ w : Pt (d + 1) → ℝ, ∑ x ∈ T, w x = 0 →
      ∑ x ∈ T, w x • π x = 0 → ∀ x ∈ T, w x = 0 := by
    intro T hT hTd w hw hwπ
    have hpT : p ∉ T := fun h => notMem_erase p X (hT h)
    have h1 : AffineIndependent ℝ ((↑) : ↥(insert p T) → Pt (d + 1)) :=
      hX _ (insert_subset hp (hT.trans (erase_subset _ _))) (by
        rw [card_insert_of_notMem hpT]
        omega)
    let v : Pt (d + 1) → ℝ := fun x => w x * (f x)⁻¹
    have h2 : ∑ x ∈ T, v x • (x - p) = 0 := by
      refine hL _ ?_ ?_
      · rw [inner_sum, ← hw]
        refine sum_congr rfl fun x hx => ?_
        rw [inner_smul_right]
        exact inv_mul_cancel_right₀ (hf x (hT hx)).ne' _
      · rw [map_sum, ← hwπ]
        refine sum_congr rfl fun x _ => ?_
        rw [map_smul, mul_smul]
    let c : Pt (d + 1) → ℝ := fun x => if x = p then -∑ y ∈ T, v y else v x
    have hcT : ∀ x ∈ T, c x = v x := fun x hx =>
      ite_eq_right fun h : x = p => hpT (h ▸ hx)
    have h3 : ∑ x ∈ insert p T, c x = 0 := by
      rw [sum_insert hpT, sum_congr rfl hcT]
      simp [c]
    have h4 : ∑ x ∈ insert p T, c x • x = 0 := by
      rw [sum_insert hpT, sum_congr rfl fun x hx => by rw [hcT x hx]]
      simp only [smul_sub, sum_sub_distrib, ← sum_smul] at h2
      simp only [c, ite_true, neg_smul]
      rw [← h2]
      abel
    intro x hx
    have h5 := affineIndependent_coe_iff.1 h1 c h3 h4 x (mem_insert_of_mem hx)
    have h6 : w x * (f x)⁻¹ = 0 := (hcT x hx).symm.trans h5
    exact (mul_eq_zero.1 h6).resolve_right (inv_ne_zero (hf x (hT hx)).ne')
  have hinj : Set.InjOn π (X.erase p) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := key {x, y} (by exact insert_subset hx (singleton_subset_iff.2 hy))
      (card_le_two.trans (by omega)) (fun z => if z = x then 1 else -1)
      (by simp [sum_pair hne, Ne.symm hne]) (by simp [sum_pair hne, Ne.symm hne, hxy]) x (by simp)
    simp at h1
  refine ⟨π, hinj, fun S hS hSd => ?_, fun Y hY hc => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hS
    have hT' : T ⊆ X.erase p := coe_subset.1 hT
    have hinjT := hinj.mono hT
    rw [card_image_of_injOn hinjT] at hSd
    refine affineIndependent_coe_iff.2 fun w h0 h1 x hx => ?_
    rw [sum_image hinjT] at h0 h1
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact key T hT' hSd (fun y => w (π y)) h0 h1 y hy
  · have hpY : p ∉ Y := fun h => notMem_erase p X (hY h)
    have hc' : ∀ y ∈ Y, π y ∉ convexHull ℝ (π '' (Y \ {y} : Set (Pt (d + 1)))) := by
      intro y hy h
      have hc1 : ConvexIndependent ℝ ((↑) : ↥(Y.image π : Set (Pt d)) → Pt d) := hc
      have h1 := convexIndependent_set_iff_notMem_convexHull_sdiff.1 hc1 (π y)
        (mem_coe.2 (mem_image_of_mem π hy))
      refine h1 (convexHull_mono ?_ h)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_coe.2 (mem_image_of_mem π hz.1), fun h => hz.2 (hinj (hY hz.1) (hY hy) h)⟩
    suffices h : ConvexIndependent ℝ
        ((↑) : ↥((insert p Y : Finset (Pt (d + 1))) : Set (Pt (d + 1))) → Pt (d + 1)) from h
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.2 fun x hx hxc => ?_
    rcases mem_insert.1 hx with rfl | hxY
    · -- the functional separates `p` from the other points
      have h1 : convexHull ℝ ((insert x Y : Finset (Pt (d + 1))) \ {x} : Set (Pt (d + 1))) ⊆
          {z | 0 < ⟪u, z - x⟫} := by
        refine convexHull_min ?_ ?_
        · rintro z ⟨hz, hzx⟩
          exact hf z (hY ((mem_insert.1 (mem_coe.1 hz)).resolve_left hzx))
        · simp only [inner_sub_right, sub_pos]
          exact convex_halfSpace_gt (innerSL ℝ u).toLinearMap.isLinear _
      simpa using h1 hxc
    · refine hc' x hxY ?_
      have hxp : x ≠ p := fun h => hpY (h ▸ hxY)
      have h1 : ((insert p Y : Finset (Pt (d + 1))) \ {x} : Set (Pt (d + 1))) =
          (insert p (Y.erase x) : Finset (Pt (d + 1))) := by
        ext z
        simp only [coe_insert, coe_erase, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun h => h.1.imp_right fun h' => ⟨h', h.2⟩, fun h => ?_⟩
        rcases h with rfl | h
        · exact ⟨Or.inl rfl, hxp.symm⟩
        · exact ⟨Or.inr h.1, h.2⟩
      rw [h1, Finset.mem_convexHull'] at hxc
      obtain ⟨w, hw0, hw1, hwx⟩ := hxc
      have hpY' : p ∉ Y.erase x := fun h => hpY (mem_of_mem_erase h)
      rw [sum_insert hpY'] at hw1 hwx
      have h2 : x - p = ∑ y ∈ Y.erase x, w y • (y - p) := by
        simp only [smul_sub, sum_sub_distrib, ← sum_smul]
        rw [← eq_sub_iff_add_eq'] at hw1
        rw [hw1]
        linear_combination (norm := module) -hwx
      have hfx := hf x (hY hxY)
      have h3 : f x = ∑ y ∈ Y.erase x, w y * f y := by
        simp only [f]
        rw [h2, inner_sum]
        exact sum_congr rfl fun y _ => inner_smul_right _ _ _
      have h4 : π x = ∑ y ∈ Y.erase x, (w y * f y * (f x)⁻¹) • π y := by
        simp only [π]
        rw [h2, map_sum, smul_sum]
        refine sum_congr rfl fun y hy => ?_
        have hfy := (hf y (hY (mem_of_mem_erase hy))).ne'
        rw [map_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      rw [h4]
      refine (convex_convexHull ℝ _).sum_mem (fun y hy => ?_) ?_ fun y hy =>
        subset_convexHull ℝ _ ⟨y, ⟨mem_of_mem_erase hy, ne_of_mem_erase hy⟩, rfl⟩
      · exact mul_nonneg (mul_nonneg (hw0 y (mem_insert_of_mem hy))
          (hf y (hY (mem_of_mem_erase hy))).le) (inv_nonneg.2 hfx.le)
      · rw [← sum_mul, ← h3, mul_inv_cancel₀ hfx.ne']

/-- **The bound of Károlyi** (*Ramsey-remainder for convex sets and the Erdős–Szekeres theorem*,
2001). Let `d ≥ 2` and `k ≥ d + 1`. Among `C(2 k - 2 d - 1, k - d) + d` points in general position
in `ℝ^d` there are `k` convex independent points. J. Matoušek, *Lectures on Discrete Geometry*,
Section 3.1. -/
theorem exists_convexIndependent_of_choose_add_le {k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k)
    {X : Finset (Pt d)} (hX : InGeneralPosition X)
    (hc : (2 * k - 2 * d - 1).choose (k - d) + d ≤ #X) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → Pt d) := by
  classical
  induction d, hd using Nat.le_induction generalizing k with
  | base =>
    refine exists_convexIndependent_of_choose_le hk (OrderTypes.inGeneralPosition_plane_iff.1 hX) ?_
    rwa [show 2 * k - 5 = 2 * k - 2 * 2 - 1 by omega]
  | succ d hd ih =>
    obtain ⟨p, hp, u, hu⟩ := exists_forall_inner_lt (card_pos.1 (by omega : 0 < #X))
    obtain ⟨π, hinj, hgp, hπ⟩ := exists_centralProjection (by omega) hX hp hu
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    obtain ⟨Z, hZ, hZk, hZc⟩ := ih (k := k) (by omega) hgp (by
      rw [card_image_of_injOn hinj, card_erase_of_mem hp]
      rw [show 2 * (k + 1) - 2 * (d + 1) - 1 = 2 * k - 2 * d - 1 by omega,
        show k + 1 - (d + 1) = k - d by omega] at hc
      omega)
    obtain ⟨Y, hY, rfl⟩ := subset_image_iff.1 hZ
    have hY' : Y ⊆ X.erase p := coe_subset.1 hY
    rw [card_image_of_injOn (hinj.mono hY)] at hZk
    refine ⟨insert p Y, insert_subset hp (hY'.trans (erase_subset _ _)), ?_, hπ Y hY' hZc⟩
    rw [card_insert_of_notMem fun h => notMem_erase p X (hY' h), hZk]

end TopComb.ConvexPosition

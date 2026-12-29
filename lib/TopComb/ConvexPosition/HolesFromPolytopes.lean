module

public import TopComb.ConvexPosition.Holes
public import TopComb.Convex.GeneralPositionBisection
import TopComb.Convex.HyperplaneFace
import TopComb.Convex.OddBisection
import TopComb.ConvexPosition.CentralProjections
import TopComb.ConvexPosition.InteriorPoints
import TopComb.OrderTypes.ConvexPosition

/-!
# Holes with `2 d + 1` points in `ℝ^d`

Let `X` be a finite set in general position in `ℝ^d` that contains `4 d + 1` convex independent
points. Then `X` has a hole with `2 d + 1` points. For the proof let `C` be a set of `4 d + 1`
convex independent points of `X` whose convex hull contains as few points of `X` as possible, and
let `I` be the set of the other points of `X` in the convex hull of `C`.

* If a hyperplane contains all points of `I` that lie in one of its closed half-spaces, then the
  points of `C ∪ I` in this half-space form a hole.
* If `I` has at most `d` points, then some hyperplane contains `I`, and one of its two closed
  half-spaces contains at least `2 d + 1` points of `C`.
* If `I` has more than `d` points, then there is a hyperplane that contains `d` points of `I`, has
  no point of `I` on its positive side and at least one point of `C` there. If there are at least
  `d + 1` such points, then they form a hole together with the `d` points of `I`. Otherwise the `d`
  points of `I` can replace them, and the convex hull becomes smaller, which contradicts the choice
  of `C`.

## Main results

* `TopComb.ConvexPosition.exists_isHole_of_convexIndependent`: the statement above.
* `TopComb.ConvexPosition.exists_isHole_card_two_mul_add_one`: **the theorem of Valtr on large
  holes**. For `d ≥ 2`, every set of at least `C(6 d + 1, 3 d + 1) + d` points in general position
  in `ℝ^d` has a hole with `2 d + 1` points.

## References

* P. Valtr, *Sets in `ℝ^d` with no large empty convex subsets*, Discrete Math. 108 (1992), 115–124.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

public section

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb.ConvexPosition

open TopComb.Transversal

variable {d : ℕ} {X C Z I : Finset (Pt d)} {u : Pt d} {c : ℝ}

/-- Points of a convex independent set `C` and points of its convex hull that lie on one hyperplane
are convex independent, if the hyperplane has all these points on one side. -/
private theorem convexIndependent_of_side (hX : InGeneralPosition X)
    (hC : ConvexIndependent ℝ ((↑) : ↥(C : Set (Pt d)) → Pt d)) (hZX : Z ⊆ X)
    (hZC : (Z : Set (Pt d)) ⊆ convexHull ℝ (C : Set (Pt d))) (hu : u ≠ 0)
    (h1 : ∀ z ∈ Z, c ≤ ⟪u, z⟫) (h2 : ∀ z ∈ Z, z ∉ C → ⟪u, z⟫ = c) :
    ConvexIndependent ℝ ((↑) : ↥(Z : Set (Pt d)) → Pt d) := by
  classical
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.2 fun z hz hzc => ?_
  by_cases hzC : z ∈ C
  · exact (mem_of_mem_convexHull_of_subset hC (Set.sdiff_subset.trans hZC) hzC hzc).2 rfl
  -- the points on the hyperplane are affinely independent
  have h3 := h2 z hz hzC
  have hT : AffineIndependent ℝ ((↑) : ({x ∈ X | ⟪u, x⟫ = c} : Finset (Pt d)) → Pt d) :=
    hX _ (filter_subset _ _) ((hX.card_hyperplane_le hu c).trans d.le_succ)
  have h4 : z ∈ convexHull ℝ (({x ∈ X | ⟪u, x⟫ = c} : Finset (Pt d)) \ {z} : Set (Pt d)) := by
    rw [← coe_erase] at hzc
    refine convexHull_mono (fun x hx => ?_) (mem_convexHull_filter_of_inner_eq (u := u) (c := c)
      (fun x hx => h1 x (mem_of_mem_erase hx)) hzc h3)
    obtain ⟨hx, hxc⟩ := mem_filter.1 (mem_coe.1 hx)
    exact ⟨mem_coe.2 (mem_filter.2 ⟨hZX (mem_of_mem_erase hx), hxc⟩), ne_of_mem_erase hx⟩
  have h5 : ConvexIndependent ℝ
      ((↑) : ↥(({x ∈ X | ⟪u, x⟫ = c} : Finset (Pt d)) : Set (Pt d)) → Pt d) :=
    OrderTypes.convexIndependent_of_affineIndependent hT
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.1 h5 z (by simpa using ⟨hZX hz, h3⟩) h4

open scoped Classical in
/-- If a hyperplane contains all points of `X` in the convex hull of `C` that do not belong to `C`
and lie on its closed positive side, then the points of `X` in the convex hull of `C` on this side
form a hole. -/
private theorem isHole_of_side (hX : InGeneralPosition X)
    (hC : ConvexIndependent ℝ ((↑) : ↥(C : Set (Pt d)) → Pt d)) (hu : u ≠ 0)
    (h : ∀ x ∈ X, x ∈ convexHull ℝ (C : Set (Pt d)) → x ∉ C → c ≤ ⟪u, x⟫ → ⟪u, x⟫ = c) :
    IsHole (X : Set (Pt d))
      ({x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ c ≤ ⟪u, x⟫} : Finset (Pt d)) := by
  have h0 := convexIndependent_of_side (u := u) (c := c)
    (Z := {x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ c ≤ ⟪u, x⟫}) hX hC
    (filter_subset _ _) (fun x hx => ?_) hu (fun x hx => ?_) fun x hx hxC => ?_
  refine .of_forall_mem (coe_subset.2 (filter_subset _ _)) h0 fun x hx hx' => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨hx, convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _) hx',
      convexHull_min (fun y hy => ?_)
        (convex_halfSpace_ge (innerSL ℝ u).toLinearMap.isLinear c) hx'⟩)
    · exact (mem_filter.1 (mem_coe.1 hy)).2.1
    · exact (mem_filter.1 (mem_coe.1 hy)).2.2
  · exact (mem_filter.1 (mem_coe.1 hx)).2.1
  · exact (mem_filter.1 hx).2.2
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
    exact h x h1 h2 hxC h3

/-- A nonzero affine form that vanishes at at most `d` given points of `ℝ^d`. -/
private theorem exists_form_eq_zero {T : Finset (Pt d)} (hT : #T ≤ d) :
    ∃ (w : Pt d) (e : ℝ), (w ≠ 0 ∨ e ≠ 0) ∧ ∀ x ∈ T, ⟪w, x⟫ - e = 0 := by
  let F : (Pt d × ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun g x => ⟪g.1, x⟫ - g.2
      map_add' := fun g h => by
        ext x
        simp only [Prod.fst_add, Prod.snd_add, inner_add_left, Pi.add_apply]
        ring
      map_smul' := fun a g => by
        ext x
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have h1 : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_self, finrank_fintype_fun_eq_card,
      Fintype.card_coe]
    omega)
  obtain ⟨⟨w, e⟩, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨w, e, ?_, fun x hx => congrFun (LinearMap.mem_ker.1 hg) ⟨x, hx⟩⟩
  by_contra! h
  exact hg0 (Prod.ext h.1 h.2)

/-- **A facet that separates.** Let `I` be a set of more than `d` points in general position in
`ℝ^d`, and let `y` be a point outside of its convex hull. Some hyperplane contains at least `d`
points of `I`, has no points of `I` on its positive side, and has `y` on its positive side. -/
private theorem exists_separating_facet (hI : InGeneralPosition I) (hd : d < #I) {y : Pt d}
    (hy : y ∉ convexHull ℝ (I : Set (Pt d))) :
    ∃ (u : Pt d) (c : ℝ), (∀ x ∈ I, ⟪u, x⟫ ≤ c) ∧ c < ⟪u, y⟫ ∧ d ≤ #{x ∈ I | ⟪u, x⟫ = c} := by
  classical
  let S : Set ℕ := {n | ∃ (u : Pt d) (c : ℝ), (∀ x ∈ I, ⟪u, x⟫ ≤ c) ∧ c < ⟪u, y⟫ ∧
    #{x ∈ I | ⟪u, x⟫ = c} = n}
  have hS : S.Nonempty := by
    obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (I : Set (Pt d)))
      (I.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hy
    have hf : ∀ z, ⟪(InnerProductSpace.toDual ℝ (Pt d)).symm f, z⟫ = f z := fun z =>
      InnerProductSpace.toDual_symm_apply
    exact ⟨_, (InnerProductSpace.toDual ℝ (Pt d)).symm f, c, fun x hx =>
      (hf x).trans_le (h1 x (subset_convexHull ℝ _ hx)).le, (hf y).symm ▸ h2, rfl⟩
  have hSb : BddAbove S := ⟨#I, by
    rintro _ ⟨u, c, -, -, rfl⟩
    exact card_filter_le _ _⟩
  obtain ⟨u, c, h1, h2, h3⟩ := Nat.sSup_mem hS hSb
  refine ⟨u, c, h1, h2, ?_⟩
  by_contra! h4
  -- a form that vanishes at `y` and at the points of `I` on the hyperplane
  obtain ⟨w, e, hwe, h5⟩ := exists_form_eq_zero (T := insert y {x ∈ I | ⟪u, x⟫ = c})
    ((card_insert_le _ _).trans h4)
  have h6 : ∃ x ∈ I, ⟪w, x⟫ - e ≠ 0 := by
    by_contra! h6
    have hw : w = 0 := by
      by_contra hw
      have h7 := hI.card_hyperplane_le hw e
      rw [filter_true_of_mem fun x hx => sub_eq_zero.1 (h6 x hx)] at h7
      omega
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #I)
    have h7 := h6 x hx
    rw [hw, inner_zero_left, zero_sub, neg_eq_zero] at h7
    exact hwe.elim (fun h => h hw) fun h => h h7
  obtain ⟨w, e, h5, x₀, hx₀, h6⟩ : ∃ (w : Pt d) (e : ℝ),
      (∀ x ∈ insert y {x ∈ I | ⟪u, x⟫ = c}, ⟪w, x⟫ - e = 0) ∧ ∃ x ∈ I, 0 < ⟪w, x⟫ - e := by
    obtain ⟨x, hx, h6⟩ := h6
    rcases h6.lt_or_gt with h7 | h7
    · refine ⟨-w, -e, fun z hz => ?_, x, hx, ?_⟩
      · rw [inner_neg_left]
        linarith [h5 z hz]
      · rw [inner_neg_left]
        linarith
    · exact ⟨w, e, h5, x, hx, h7⟩
  -- the first parameter for which the turned hyperplane meets another point of `I`
  obtain ⟨x₁, hx₁, hmin⟩ := exists_min_image {x ∈ I | 0 < ⟪w, x⟫ - e}
    (fun x => (c - ⟪u, x⟫) / (⟪w, x⟫ - e)) ⟨x₀, mem_filter.2 ⟨hx₀, h6⟩⟩
  obtain ⟨hx₁I, hx₁0⟩ := mem_filter.1 hx₁
  set t := (c - ⟪u, x₁⟫) / (⟪w, x₁⟫ - e) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (h1 x₁ hx₁I)) hx₁0.le
  have hval : ∀ x, ⟪u + t • w, x⟫ - (c + t * e) = (⟪u, x⟫ - c) + t * (⟪w, x⟫ - e) := fun x => by
    rw [inner_add_left, real_inner_smul_left]
    ring
  have h7 : #{x ∈ I | ⟪u + t • w, x⟫ = c + t * e} ∈ S := by
    refine ⟨u + t • w, c + t * e, fun x hx => ?_, ?_, rfl⟩
    · rw [← sub_nonpos, hval]
      rcases le_or_gt (⟪w, x⟫ - e) 0 with h8 | h8
      · linarith [h1 x hx, mul_nonpos_of_nonneg_of_nonpos ht0 h8]
      · have h9 := hmin x (mem_filter.2 ⟨hx, h8⟩)
        rw [le_div_iff₀ h8] at h9
        linarith
    · rw [← sub_pos, hval, h5 y (mem_insert_self _ _), mul_zero, add_zero]
      exact sub_pos.2 h2
  have h8 := le_csSup hSb h7
  rw [← h3] at h8
  refine h8.not_gt (card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨x₁, ?_, ?_⟩))
  · obtain ⟨hxI, hx⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hxI, ?_⟩
    rw [← sub_eq_zero, hval, h5 x (mem_insert_of_mem (mem_filter.2 ⟨hxI, hx⟩)), hx]
    ring
  · refine mem_filter.2 ⟨hx₁I, ?_⟩
    rw [← sub_eq_zero, hval, ht, div_mul_cancel₀ _ hx₁0.ne']
    ring
  · intro h
    exact hx₁0.ne' (h5 x₁ (mem_insert_of_mem h))

/-- **Holes from convex independent sets.** If a finite set in general position in `ℝ^d` contains
`4 d + 1` convex independent points, then it has a hole with `2 d + 1` points. -/
theorem exists_isHole_of_convexIndependent (hd : 0 < d) (hX : InGeneralPosition X)
    (h : ∃ C ⊆ X, #C = 4 * d + 1 ∧ ConvexIndependent ℝ ((↑) : C → Pt d)) :
    ∃ Y ⊆ X, #Y = 2 * d + 1 ∧ IsHole (X : Set (Pt d)) Y := by
  classical
  -- it is enough to find a hole with at least `2 d + 1` points
  suffices h : ∃ Y : Finset (Pt d), 2 * d + 1 ≤ #Y ∧ IsHole (X : Set (Pt d)) Y by
    obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Z, hZ, hZc⟩ := exists_subset_card_eq hY
    exact ⟨Z, hZ.trans (coe_subset.1 h.subset), hZc, h.mono (coe_subset.2 hZ)⟩
  let F : Finset (Finset (Pt d)) :=
    {C ∈ X.powerset | #C = 4 * d + 1 ∧ ConvexIndependent ℝ ((↑) : C → Pt d)}
  obtain ⟨C, hCF, hmin⟩ := F.exists_min_image
    (fun C => #{x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d))}) (by
      obtain ⟨C, h1, h2⟩ := h
      exact ⟨C, mem_filter.2 ⟨mem_powerset.2 h1, h2⟩⟩)
  obtain ⟨hCX, hCc, hC'⟩ := mem_filter.1 hCF
  rw [mem_powerset] at hCX
  have hC : ConvexIndependent ℝ ((↑) : ↥(C : Set (Pt d)) → Pt d) := hC'
  set I : Finset (Pt d) := {x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ x ∉ C} with hI
  have hIX : I ⊆ X := filter_subset _ _
  have hIC : ∀ x ∈ C, x ∉ convexHull ℝ (I : Set (Pt d)) := fun x hx hxI =>
    (mem_filter.1 (mem_coe.1 (mem_of_mem_convexHull_of_subset hC
      (fun y hy => (mem_filter.1 (mem_coe.1 hy)).2.1) (mem_coe.2 hx) hxI))).2.2 hx
  -- the inner points on one side of a hyperplane, and the corresponding hole
  have hole : ∀ (u : Pt d) (c : ℝ), u ≠ 0 → (∀ x ∈ I, c ≤ ⟪u, x⟫ → ⟪u, x⟫ = c) →
      IsHole (X : Set (Pt d))
        ({x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ c ≤ ⟪u, x⟫} : Finset (Pt d)) :=
    fun u c hu h => isHole_of_side hX hC hu fun x h1 h2 h3 => h x (mem_filter.2 ⟨h1, h2, h3⟩)
  rcases le_or_gt #I d with hId | hId
  · -- few inner points
    obtain ⟨S, hIS, hSX, hS⟩ := exists_subsuperset_card_eq hIX hId
      (by have := card_le_card hCX; omega)
    obtain ⟨u, c, huc, hS0⟩ := exists_form_eq_zero hS.le
    have hu : u ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := card_pos.1 (hS ▸ hd)
      have h1 := hS0 x hx
      rw [h0, inner_zero_left, zero_sub, neg_eq_zero] at h1
      exact huc.elim (fun h => h h0) fun h => h h1
    have h1 : #C ≤ #{x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ c ≤ ⟪u, x⟫} +
        #{x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ -c ≤ ⟪-u, x⟫} := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      have h2 := subset_convexHull ℝ (C : Set (Pt d)) hx
      rcases le_total c ⟪u, x⟫ with h3 | h3
      · exact mem_union_left _ (mem_filter.2 ⟨hCX hx, h2, h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hCX hx, h2, by rwa [inner_neg_left, neg_le_neg_iff]⟩)
    rcases le_or_gt (2 * d + 1) #{x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ c ≤ ⟪u, x⟫} with
      h2 | h2
    · exact ⟨_, h2, hole u c hu fun x hx _ => sub_eq_zero.1 (hS0 x (hIS hx))⟩
    · exact ⟨_, by omega, hole (-u) (-c) (neg_ne_zero.2 hu) fun x hx _ => by
        rw [inner_neg_left, sub_eq_zero.1 (hS0 x (hIS hx))]⟩
  · -- many inner points
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #C)
    obtain ⟨u, c, h1, h2, h3⟩ := exists_separating_facet
      (fun S hS => hX S (hS.trans hIX)) hId (hIC y hy)
    have hu : u ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #I)
      have h4 := h1 x hx
      rw [inner_zero_left] at h4 h2
      exact h2.not_ge h4
    set D : Finset (Pt d) := {x ∈ I | ⟪u, x⟫ = c} with hD
    have hDC : ∀ x ∈ D, x ∈ X ∧ x ∈ convexHull ℝ (C : Set (Pt d)) ∧ x ∉ C := fun x hx =>
      mem_filter.1 (mem_filter.1 hx).1
    rcases le_or_gt (d + 1) #{x ∈ C | c < ⟪u, x⟫} with h4 | h4
    · refine ⟨_, ?_, hole u c hu fun x hx h => (h1 x hx).antisymm h⟩
      have h5 : Disjoint {x ∈ C | c < ⟪u, x⟫} D :=
        disjoint_left.2 fun x hx hxD => (hDC x hxD).2.2 (mem_filter.1 hx).1
      have h6 : {x ∈ C | c < ⟪u, x⟫} ∪ D ⊆
          {x ∈ X | x ∈ convexHull ℝ (C : Set (Pt d)) ∧ c ≤ ⟪u, x⟫} := by
        refine union_subset (fun x hx => ?_) fun x hx => ?_
        · obtain ⟨hxC, hx⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hCX hxC, subset_convexHull ℝ _ hxC, hx.le⟩
        · exact mem_filter.2 ⟨(hDC x hx).1, (hDC x hx).2.1, (mem_filter.1 hx).2.ge⟩
      have h7 := card_le_card h6
      rw [card_union_of_disjoint h5] at h7
      omega
    · -- the points on the hyperplane replace those beyond it
      exfalso
      have h5 : Disjoint {x ∈ C | ⟪u, x⟫ ≤ c} D :=
        disjoint_left.2 fun x hx hxD => (hDC x hxD).2.2 (mem_filter.1 hx).1
      have h6 := card_filter_add_card_filter_not (s := C) fun x => ⟪u, x⟫ ≤ c
      simp only [not_le] at h6
      obtain ⟨C', hC'Z, hC'c⟩ := exists_subset_card_eq
        (s := {x ∈ C | ⟪u, x⟫ ≤ c} ∪ D) (n := 4 * d + 1) (by
          rw [card_union_of_disjoint h5]
          omega)
      have hsub : ∀ x ∈ C', x ∈ X ∧ x ∈ convexHull ℝ (C : Set (Pt d)) ∧ ⟪u, x⟫ ≤ c ∧
          (x ∉ C → ⟪u, x⟫ = c) := fun x hx => by
        rcases mem_union.1 (hC'Z hx) with h7 | h7
        · obtain ⟨h8, h9⟩ := mem_filter.1 h7
          exact ⟨hCX h8, subset_convexHull ℝ _ h8, h9, fun h => absurd h8 h⟩
        · have h8 := (mem_filter.1 h7).2
          exact ⟨(hDC x h7).1, (hDC x h7).2.1, h8.le, fun _ => h8⟩
      have h7 : ConvexIndependent ℝ ((↑) : ↥(C' : Set (Pt d)) → Pt d) :=
        convexIndependent_of_side (u := -u) (c := -c) hX hC (fun x hx => (hsub x hx).1)
          (fun x hx => (hsub x hx).2.1) (neg_ne_zero.2 hu)
          (fun x hx => by rw [inner_neg_left, neg_le_neg_iff]; exact (hsub x hx).2.2.1)
          fun x hx hxC => by rw [inner_neg_left, (hsub x hx).2.2.2 hxC]
      have h8 : convexHull ℝ (C' : Set (Pt d)) ⊆ convexHull ℝ (C : Set (Pt d)) :=
        convexHull_min (fun x hx => (hsub x hx).2.1) (convex_convexHull ℝ _)
      refine (hmin C' (mem_filter.2 ⟨mem_powerset.2 fun x hx => (hsub x hx).1, hC'c, h7⟩)).not_gt
        (card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨y, ?_, fun h => ?_⟩))
      · exact mem_filter.2 ⟨(mem_filter.1 hx).1, h8 (mem_filter.1 hx).2⟩
      · exact mem_filter.2 ⟨hCX hy, subset_convexHull ℝ _ hy⟩
      · have h9 := mem_of_mem_convexHull_of_subset hC (fun x hx => (hsub x hx).2.1) hy
          (mem_filter.1 h).2
        exact h2.not_ge (hsub y h9).2.2.1

/-- **The theorem of Valtr on large holes** (*Sets in `ℝ^d` with no large empty convex subsets*,
1992). For `d ≥ 2`, every set of at least `C(6 d + 1, 3 d + 1) + d` points in general position in
`ℝ^d` has a hole with `2 d + 1` points. J. Matoušek, *Lectures on Discrete Geometry*, Section
3.2. -/
theorem exists_isHole_card_two_mul_add_one (hd : 2 ≤ d) (hX : InGeneralPosition X)
    (hc : (6 * d + 1).choose (3 * d + 1) + d ≤ #X) :
    ∃ Y ⊆ X, #Y = 2 * d + 1 ∧ IsHole (X : Set (Pt d)) Y := by
  refine exists_isHole_of_convexIndependent (by omega) hX
    (exists_convexIndependent_of_choose_add_le hd (by omega) hX ?_)
  rwa [show 2 * (4 * d + 1) - 2 * d - 1 = 6 * d + 1 by omega,
    show 4 * d + 1 - d = 3 * d + 1 by omega]

end TopComb.ConvexPosition

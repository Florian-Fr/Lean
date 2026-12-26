module

public import TopComb.HausdorffDimension.SelfSimilar
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The dimension of the Cantor set

The Cantor set is the disjoint union of its images under the maps `x / 3` and `(2 + x) / 3`, so its
Hausdorff dimension is `log 2 / log 3` by Moran's equation.

* `isSplitting_thirds`: the two maps on a subset `S` of `[0, 1]` with `S = S / 3 ∪ (2 + S) / 3`.
* `dimH_cantorSet`: the dimension of the Cantor set.
* `exists_isSplitting_dimH_eq_zero`: the assumption of compactness in Moran's equation is needed.
  The rational points of the Cantor set are split in the same way and have dimension `0`.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace TopComb.HausdorffDimension

/-- The number `x / 3` for `false` and `(2 + x) / 3` for `true`. -/
noncomputable def thirds (b : Bool) (x : ℝ) : ℝ := bif b then (2 + x) / 3 else x / 3

/-- A subset `S` of `[0, 1]` with `S = S / 3 ∪ (2 + S) / 3` is split into two pieces, which are
obtained from `S` by dilations with coefficient `1 / 3`. -/
theorem isSplitting_thirds {S : Set ℝ} (hS : S ⊆ Icc 0 1)
    (h : S = (· / 3) '' S ∪ (fun x => (2 + x) / 3) '' S) :
    ∃ hm : ∀ b, MapsTo (thirds b) S S,
      IsSplitting (fun b => (hm b).restrict (thirds b) S S) fun _ => 1 / 3 := by
  have hm : ∀ b, MapsTo (thirds b) S S := fun b x hx => by
    rw [h]
    cases b
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨x, hx, rfl⟩
  refine ⟨hm, fun _ => by positivity, fun b x y => ?_, ?_, ?_⟩
  · have h1 : dist (thirds b x) (thirds b y) = 1 / 3 * dist (x : ℝ) y := by
      rw [Real.dist_eq, Real.dist_eq, ← abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num), ← abs_mul]
      congr 1
      cases b <;> simp only [thirds, Bool.cond_true, Bool.cond_false] <;> ring
    rw [Subtype.edist_eq, Subtype.edist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      edist_dist, edist_dist, h1, ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num
  · have key (x y : S) : thirds false x ≠ thirds true y := by
      have h1 := (hS x.2).2
      have h2 := (hS y.2).1
      simp only [thirds, Bool.cond_true, Bool.cond_false]
      intro h
      linarith
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact key x y (congrArg Subtype.val hy).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact key y x (congrArg Subtype.val hy)
    · exact absurd rfl hij
  · refine eq_univ_iff_forall.2 fun x => ?_
    have hx : (x : ℝ) ∈ (· / 3) '' S ∪ (fun x => (2 + x) / 3) '' S := h ▸ x.2
    rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
    · exact mem_iUnion.2 ⟨false, ⟨y, hy⟩, Subtype.ext hxy⟩
    · exact mem_iUnion.2 ⟨true, ⟨y, hy⟩, Subtype.ext hxy⟩

/-- The Hausdorff dimension of a subset is the dimension of the subspace. -/
theorem dimH_univ_coe {X : Type*} [EMetricSpace X] (S : Set X) :
    dimH (univ : Set S) = dimH S := by
  rw [← isometry_subtype_coe.dimH_image, image_univ, Subtype.range_coe]

/-- The Hausdorff dimension of the Cantor set is `log 2 / log 3`. -/
theorem dimH_cantorSet : dimH cantorSet = ENNReal.ofReal (Real.logb 3 2) := by
  obtain ⟨hm, h⟩ := isSplitting_thirds cantorSet_subset_unitInterval cantorSet_eq_union_halves
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.1 isCompact_cantorSet
  have : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  have h1 := h.sum_rpow_dimH
  have h2 := h.dimH_lt_top
  rw [dimH_univ_coe] at h1 h2
  rw [← ENNReal.ofReal_toReal h2.ne]
  congr 1
  set d := (dimH cantorSet).toReal
  rw [Fintype.sum_bool] at h1
  push_cast at h1
  rw [Real.div_rpow zero_le_one (by norm_num), Real.one_rpow, ← add_div,
    div_eq_one_iff_eq (Real.rpow_pos_of_pos (by norm_num) d).ne'] at h1
  rw [show (2 : ℝ) = 3 ^ d by linarith, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Moran's equation does not hold without compactness: the set of the rational points of the Cantor
set is split into two pieces by dilations with coefficient `1 / 3`, and its dimension is `0`. -/
theorem exists_isSplitting_dimH_eq_zero : ∃ S : Set ℝ, S.Nonempty ∧ dimH S = 0 ∧
    ∃ φ : Bool → S → S, IsSplitting φ fun _ => 1 / 3 := by
  let S : Set ℝ := cantorSet ∩ range ((↑) : ℚ → ℝ)
  have hS : S = (· / 3) '' S ∪ (fun x => (2 + x) / 3) '' S := by
    ext x
    constructor
    · rintro ⟨hx, q, rfl⟩
      rw [cantorSet_eq_union_halves] at hx
      rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
      · refine .inl ⟨y, ⟨hy, 3 * q, ?_⟩, hxy⟩
        push_cast
        rw [← hxy]
        ring
      · refine .inr ⟨y, ⟨hy, 3 * q - 2, ?_⟩, hxy⟩
        push_cast
        rw [← hxy]
        ring
    · rintro (⟨_, ⟨hy, q, rfl⟩, rfl⟩ | ⟨_, ⟨hy, q, rfl⟩, rfl⟩)
      · refine ⟨?_, q / 3, by push_cast; rfl⟩
        rw [cantorSet_eq_union_halves]
        exact .inl ⟨q, hy, rfl⟩
      · refine ⟨?_, (2 + q) / 3, by push_cast; rfl⟩
        rw [cantorSet_eq_union_halves]
        exact .inr ⟨q, hy, rfl⟩
  obtain ⟨hm, h⟩ := isSplitting_thirds
    (inter_subset_left.trans cantorSet_subset_unitInterval) hS
  exact ⟨S, ⟨0, zero_mem_cantorSet, 0, Rat.cast_zero⟩,
    dimH_countable ((countable_range _).mono inter_subset_right), _, h⟩

end TopComb.HausdorffDimension

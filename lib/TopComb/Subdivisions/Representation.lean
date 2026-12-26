module

public import TopComb.Polytope.PolyhedralComplex
public import TauCeti.Geometry.Convex.Cone.Alternative

import Mathlib.Analysis.Convex.Combination

/-!
# Convex representations over a finite point configuration

Let `a : ι → E` be a finite family of points in a real vector space. The points may coincide, and
the family is indexed: subsets of the configuration are subsets of `ι`.

* `IsRep a w x`: the weights `w` are nonnegative with sum `1`, and `∑ i, w i • a i = x`.
* `exists_affine_le_of_minimal`: duality of linear programming. If `w` has the least cost
  `∑ w i * h i` among the representations of `x`, then there is an affine function `ℓ` with
  `ℓ (a i) ≤ h i` for all `i` and `ℓ x = ∑ w i * h i`.
* `exists_isRep_tight`: for all heights `h` and every point `x` of the convex hull there are an
  affine function `ℓ` below the heights and a representation of `x` by points where `ℓ` agrees with
  `h`.
* `IsCellFace a C F`: `F ⊆ C` is the set of the zeros on `C` of an affine function that is
  nonnegative on `C`.
* `exists_carrier`: every point of the convex hull of a cell is a positive combination of exactly
  one face, `IsCellFace.eq_of_pos`.
* `mem_intrinsicInterior_convexHull_iff`: the relative interior of the convex hull of a finite set
  consists of the convex combinations with positive weights.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset
open Set (range mem_image_of_mem)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι]

section Algebra

variable [AddCommGroup E] [Module ℝ E] {a : ι → E} {w w' h : ι → ℝ} {x y : E} {C D F : Finset ι}

/-- The weights `w` represent the point `x` as a convex combination of the points `a i`. -/
structure IsRep (a : ι → E) (w : ι → ℝ) (x : E) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  sum_eq : ∑ i, w i = 1
  sum_smul : ∑ i, w i • a i = x

/-- An affine function commutes with convex combinations. -/
theorem affineMap_sum_smul (ℓ : E →ᵃ[ℝ] ℝ) (hw : ∑ i, w i = 1) :
    ℓ (∑ i, w i • a i) = ∑ i, w i * ℓ (a i) := by
  have h (z : E) : ℓ z = ℓ.linear z + ℓ 0 := by
    have := ℓ.map_vadd 0 z
    simpa using this
  rw [h, map_sum]
  simp_rw [h (a _), mul_add, sum_add_distrib, ← sum_mul, hw, map_smul, smul_eq_mul, one_mul]

namespace IsRep

theorem affineMap_eq (hw : IsRep a w x) (ℓ : E →ᵃ[ℝ] ℝ) : ℓ x = ∑ i, w i * ℓ (a i) := by
  rw [← hw.sum_smul, affineMap_sum_smul ℓ hw.sum_eq]

/-- Representations of two points give representations of the points of the segment between them. -/
theorem combo (hw : IsRep a w x) (hw' : IsRep a w' y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : IsRep a (s • w + t • w') (s • x + t • y) where
  nonneg i := by
    have := hw.nonneg i; have := hw'.nonneg i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  sum_eq := by
    simp [sum_add_distrib, ← mul_sum, hw.sum_eq, hw'.sum_eq, hst]
  sum_smul := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib,
      ← smul_sum, hw.sum_smul, hw'.sum_smul]

/-- The value of an affine function below the heights is a lower bound for the cost. -/
theorem le_cost (hw : IsRep a w x) {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i, w i ≠ 0 → ℓ (a i) ≤ h i) :
    ℓ x ≤ ∑ i, w i * h i := by
  rw [hw.affineMap_eq ℓ]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (hℓ i hi) (hw.nonneg i)

/-- The lower bound is attained if and only if the weights live where the affine function agrees
with the heights. -/
theorem cost_eq_iff (hw : IsRep a w x) {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i, w i ≠ 0 → ℓ (a i) ≤ h i) :
    ∑ i, w i * h i = ℓ x ↔ ∀ i, w i ≠ 0 → ℓ (a i) = h i := by
  rw [hw.affineMap_eq ℓ, eq_comm, sum_eq_sum_iff_of_le]
  · refine ⟨fun H i hi => mul_left_cancel₀ hi (H i (mem_univ i)), fun H i _ => ?_⟩
    by_cases hi : w i = 0
    · simp [hi]
    · rw [H i hi]
  · intro i _
    by_cases hi : w i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_left (hℓ i hi) (hw.nonneg i)

theorem exists_ne_zero (hw : IsRep a w x) : ∃ i, w i ≠ 0 := by
  by_contra H
  push Not at H
  simpa [H] using hw.sum_eq

end IsRep

/-- The convex hull of a part of the configuration in terms of weights. -/
theorem mem_convexHull_image_iff :
    x ∈ convexHull ℝ (a '' (C : Set ι)) ↔ ∃ w, IsRep a w x ∧ ∀ i, w i ≠ 0 → i ∈ C := by
  classical
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ w, IsRep a w x ∧ ∀ i, w i ≠ 0 → i ∈ C}) ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single i 1, ⟨fun j => ?_, by simp, ?_⟩, fun j hj => ?_⟩
      · by_cases h : j = i
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply, ite_smul]
      · by_contra hjC
        exact hj (Pi.single_eq_of_ne (by rintro rfl; exact hjC hi) 1)
    · rintro x ⟨w, hw, hwC⟩ y ⟨w', hw', hwC'⟩ s t hs ht hst
      refine ⟨_, hw.combo hw' hs ht hst, fun i hi => ?_⟩
      by_contra hiC
      exact hi (by simp [not_not.1 (mt (hwC i) hiC), not_not.1 (mt (hwC' i) hiC)])
  · rintro ⟨w, hw, hwC⟩
    have hs : ∑ i ∈ C, w i = 1 := by
      rw [← hw.sum_eq]
      exact sum_subset (subset_univ C) fun i _ hi => not_not.1 (mt (hwC i) hi)
    have hx : ∑ i ∈ C, w i • a i = x := by
      rw [← hw.sum_smul]
      exact sum_subset (subset_univ C) fun i _ hi => by simp [not_not.1 (mt (hwC i) hi)]
    rw [← hx]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.nonneg i) hs
      fun i hi => subset_convexHull ℝ _ (mem_image_of_mem a hi)

theorem mem_convexHull_range_iff : x ∈ convexHull ℝ (range a) ↔ ∃ w, IsRep a w x := by
  have := mem_convexHull_image_iff (a := a) (x := x) (C := univ)
  simpa using this

/-- **Duality of linear programming** for representations of a point: if the cost of `w` is minimal
among the representations of `x`, there is an affine function below the heights whose value at `x`
is this cost. -/
theorem exists_affine_le_of_minimal (hw : IsRep a w x)
    (hmin : ∀ w', IsRep a w' x → ∑ i, w i * h i ≤ ∑ i, w' i * h i) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ h i) ∧ ℓ x = ∑ i, w i * h i := by
  set g := ∑ i, w i * h i with hg
  let v : Option (Option ι) → E × ℝ × ℝ
    | none => (0, 0, 1)
    | some none => (-x, -1, -g)
    | some (some i) => (a i, 1, h i)
  obtain ⟨c, Y, hc, hsum, hY, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) v none
  -- the first vector does not occur in a relation
  have hc0 : c none = 0 := by
    by_contra hne
    have hcpos : 0 < c none := lt_of_le_of_ne (hc none) (Ne.symm hne)
    simp only [Fintype.sum_option, v] at hsum
    have h1 := congrArg Prod.fst hsum
    have h2 := congrArg (fun z => z.2.1) hsum
    have h3 := congrArg (fun z => z.2.2) hsum
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul, smul_zero, zero_add, mul_zero, mul_one, mul_neg,
      smul_neg] at h1 h2 h3
    set t := c (some none)
    have ht : 0 ≤ t := hc _
    have hct (i : ι) : 0 ≤ c (some (some i)) := hc _
    have hs : ∑ i, c (some (some i)) = t := by linarith
    rcases ht.eq_or_lt with ht0 | ht0
    · have hz : ∀ i, c (some (some i)) = 0 := fun i =>
        (sum_eq_zero_iff_of_nonneg fun i _ => hct i).1 (hs.trans ht0.symm) i (mem_univ i)
      simp only [hz, ← ht0, zero_mul, sum_const_zero] at h3
      linarith
    · have hr : IsRep a (fun i => t⁻¹ * c (some (some i))) x :=
        { nonneg := fun i => mul_nonneg (inv_nonneg.2 ht) (hct i)
          sum_eq := by rw [← mul_sum, hs, inv_mul_cancel₀ ht0.ne']
          sum_smul := by
            have : ∑ i, c (some (some i)) • a i = t • x := by
              rw [neg_add_eq_zero] at h1; exact h1.symm
            simp_rw [mul_smul, ← smul_sum, this, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] }
      have hle := hmin _ hr
      have : ∑ i, t⁻¹ * c (some (some i)) * h i = t⁻¹ * ∑ i, c (some (some i)) * h i := by
        rw [mul_sum]; simp_rw [mul_assoc]
      rw [this, ← mul_le_mul_iff_of_pos_left ht0, mul_inv_cancel_left₀ ht0.ne'] at hle
      linarith
  rw [hc0, zero_add] at hpos
  set e := Y (0, 0, 1) with he
  have hYv (z : E) (r s : ℝ) : Y (z, r, s) = Y (z, 0, 0) + r * Y (0, 1, 0) + s * e := by
    have : ((z, r, s) : E × ℝ × ℝ) = (z, 0, 0) + r • (0, 1, 0) + s • (0, 0, 1) := by simp
    rw [this, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let m : E →ₗ[ℝ] ℝ := Y ∘ₗ LinearMap.inl ℝ E (ℝ × ℝ)
  have hm (z : E) : m z = Y (z, 0, 0) := rfl
  have hepos : 0 < e := hpos
  refine ⟨(-e⁻¹) • (m.toAffineMap + AffineMap.const ℝ E (Y (0, 1, 0))), fun i => ?_, ?_⟩
  · have := hY (some (some i))
    simp only [v] at this
    rw [hYv] at this
    simp only [smul_apply, add_apply, LinearMap.coe_toAffineMap, hm,
      AffineMap.const_apply, smul_eq_mul]
    rw [← mul_le_mul_iff_of_pos_left hepos, neg_mul, mul_neg, mul_inv_cancel_left₀ hepos.ne']
    linarith
  · refine le_antisymm ?_ ?_
    · refine hw.le_cost fun i _ => ?_
      have := hY (some (some i))
      simp only [v] at this
      rw [hYv] at this
      simp only [smul_apply, add_apply, LinearMap.coe_toAffineMap, hm,
        AffineMap.const_apply, smul_eq_mul]
      rw [← mul_le_mul_iff_of_pos_left hepos, neg_mul, mul_neg, mul_inv_cancel_left₀ hepos.ne']
      linarith
    · have := hY (some none)
      simp only [v] at this
      rw [hYv, ← hm, map_neg, hm] at this
      simp only [smul_apply, add_apply, LinearMap.coe_toAffineMap, hm,
        AffineMap.const_apply, smul_eq_mul]
      rw [← mul_le_mul_iff_of_pos_left hepos, neg_mul, mul_neg, mul_inv_cancel_left₀ hepos.ne']
      linarith

end Algebra

section Topology

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ι → E} {w w' h : ι → ℝ} {x y : E}
  {C D F : Finset ι}

theorem isClosed_isRep (a : ι → E) : IsClosed {p : E × (ι → ℝ) | IsRep a p.2 p.1} := by
  have : {p : E × (ι → ℝ) | IsRep a p.2 p.1} = (⋂ i, {p | 0 ≤ p.2 i}) ∩
      ({p | ∑ i, p.2 i = 1} ∩ {p | ∑ i, p.2 i • a i = p.1}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem IsRep.mem_Icc [AddCommGroup E] [Module ℝ E] {a : ι → E} {x : E} (hw : IsRep a w x) :
    w ∈ Set.Icc (0 : ι → ℝ) 1 :=
  ⟨fun i => hw.nonneg i, fun i => by
    rw [Pi.one_apply, ← hw.sum_eq]
    exact single_le_sum (fun j _ => hw.nonneg j) (mem_univ i)⟩

theorem isCompact_isRep (a : ι → E) (x : E) : IsCompact {w | IsRep a w x} :=
  isCompact_Icc.of_isClosed_subset
    ((isClosed_isRep a).preimage (f := fun w => (x, w)) (by fun_prop)) fun _ hw => hw.mem_Icc

/-- For all heights `h` and every point `x` of the convex hull there are an affine function below
the heights and a representation of `x` by points at which this function agrees with the heights. -/
theorem exists_isRep_tight (h : ι → ℝ) (hx : x ∈ convexHull ℝ (range a)) :
    ∃ (ℓ : E →ᵃ[ℝ] ℝ) (w : ι → ℝ), (∀ i, ℓ (a i) ≤ h i) ∧ IsRep a w x ∧
      ∀ i, w i ≠ 0 → ℓ (a i) = h i := by
  obtain ⟨w₀, hw₀⟩ := mem_convexHull_range_iff.1 hx
  obtain ⟨w, hw, hmin⟩ := (isCompact_isRep a x).exists_isMinOn ⟨w₀, hw₀⟩
    (f := fun w : ι → ℝ => ∑ i, w i * h i) (by fun_prop)
  obtain ⟨ℓ, hℓ, hx⟩ := exists_affine_le_of_minimal hw fun w' hw' => hmin hw'
  exact ⟨ℓ, w, hℓ, hw, (hw.cost_eq_iff fun i _ => hℓ i).1 hx.symm⟩

end Topology

/-! ### Faces of cells -/

section Faces

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ι → E} {w w' h : ι → ℝ} {x y : E}
  {C D F G : Finset ι}

/-- A set `F` of labels is a face of the set `C` if it is the set of the zeros on `C` of an affine
function that is nonnegative on `C`. The empty set is a face. -/
def IsCellFace (a : ι → E) (C F : Finset ι) : Prop :=
  ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i ∈ C, 0 ≤ ℓ (a i)) ∧ ∀ i, i ∈ F ↔ i ∈ C ∧ ℓ (a i) = 0

omit [Fintype ι] in
theorem IsCellFace.subset (hF : IsCellFace a C F) : F ⊆ C := by
  obtain ⟨ℓ, -, h⟩ := hF
  exact fun i hi => ((h i).1 hi).1

omit [Fintype ι] in
theorem IsCellFace.refl (a : ι → E) (C : Finset ι) : IsCellFace a C C :=
  ⟨0, by simp, by simp⟩

/-- A representation of a point on a face by points of the cell uses points of the face only. -/
theorem IsCellFace.mem_of_isRep (hF : IsCellFace a C F) (hw : IsRep a w x)
    (hwF : ∀ i, w i ≠ 0 → i ∈ F) (hw' : IsRep a w' x) (hwC : ∀ i, w' i ≠ 0 → i ∈ C) (i : ι)
    (hi : w' i ≠ 0) : i ∈ F := by
  obtain ⟨ℓ, hℓ, h⟩ := hF
  have hx : ℓ x = 0 := by
    rw [hw.affineMap_eq ℓ]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : w j = 0
    · simp [hj]
    · rw [((h j).1 (hwF j hj)).2, mul_zero]
  rw [hw'.affineMap_eq ℓ, sum_eq_zero_iff_of_nonneg] at hx
  · exact (h i).2 ⟨hwC i hi, (mul_eq_zero.1 (hx i (mem_univ i))).resolve_left hi⟩
  · intro j _
    by_cases hj : w' j = 0
    · simp [hj]
    · exact mul_nonneg (hw'.nonneg j) (hℓ j (hwC j hj))

/-- Two faces of a cell that contain a common point in their relative interiors are equal. -/
theorem IsCellFace.eq_of_pos (hF : IsCellFace a C F) (hG : IsCellFace a C G) (hw : IsRep a w x)
    (hwF : ∀ i, w i ≠ 0 ↔ i ∈ F) (hw' : IsRep a w' x) (hwG : ∀ i, w' i ≠ 0 ↔ i ∈ G) : F = G := by
  ext i
  constructor
  · intro hi
    exact hG.mem_of_isRep hw' (fun j => (hwG j).1) hw (fun j hj => hF.subset ((hwF j).1 hj)) i
      ((hwF i).2 hi)
  · intro hi
    exact hF.mem_of_isRep hw (fun j => (hwF j).1) hw' (fun j hj => hG.subset ((hwG j).1 hj)) i
      ((hwG i).2 hi)

private theorem exists_carrier_univ (hx : x ∈ convexHull ℝ (range a)) :
    ∃ (F : Finset ι) (w : ι → ℝ), IsCellFace a univ F ∧ IsRep a w x ∧ ∀ i, w i ≠ 0 ↔ i ∈ F := by
  classical
  -- the labels that occur in some representation
  let F : Finset ι := {i | ∃ w, IsRep a w x ∧ w i ≠ 0}
  have hFmem (i : ι) : i ∈ F ↔ ∃ w, IsRep a w x ∧ w i ≠ 0 := by simp [F]
  obtain ⟨w₀, hw₀⟩ := mem_convexHull_range_iff.1 hx
  have hne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hw₀.exists_ne_zero
    exact ⟨i, (hFmem i).2 ⟨w₀, hw₀, hi⟩⟩
  -- an affine function that vanishes at `x` and is positive at the other labels
  have key (j : ι) : ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i, 0 ≤ ℓ (a i)) ∧ ℓ x = 0 ∧ (j ∉ F → 0 < ℓ (a j)) := by
    by_cases hj : j ∈ F
    · exact ⟨0, by simp, by simp, fun h => (h hj).elim⟩
    obtain ⟨ℓ, w, hℓ, hw, hwℓ⟩ := exists_isRep_tight (fun i => if i = j then (-1 : ℝ) else 0) hx
    have hwj : w j = 0 := by
      by_contra h
      exact hj ((hFmem j).2 ⟨w, hw, h⟩)
    refine ⟨-ℓ, fun i => ?_, ?_, fun _ => ?_⟩
    · have := hℓ i
      simp only [neg_apply, Left.nonneg_neg_iff]
      split_ifs at this <;> linarith
    · rw [neg_apply, neg_eq_zero, hw.affineMap_eq ℓ]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      · rw [hwℓ i hi, ite_eq_right (by rintro rfl; exact hi hwj), mul_zero]
    · have := hℓ j
      simp only [↓reduceIte] at this
      simp only [neg_apply, Left.neg_pos_iff]
      linarith
  choose ℓ hℓ hℓx hℓj using key
  choose! W hW hWi using fun i => (hFmem i).1
  have hF : ∀ i, i ∈ F ↔ i ∈ univ ∧ (∑ j, ℓ j) (a i) = 0 := by
    intro i
    have happ (z : E) : (∑ j, ℓ j) z = ∑ j, ℓ j z := by
      induction (univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [sum_insert hj, sum_insert hj, add_apply, ih]
    simp only [mem_univ, true_and, happ]
    constructor
    · intro hi
      refine sum_eq_zero fun j _ => ?_
      have h0 := hℓx j
      rw [(hW i hi).affineMap_eq, sum_eq_zero_iff_of_nonneg
        fun k _ => mul_nonneg ((hW i hi).nonneg k) (hℓ j k)] at h0
      exact (mul_eq_zero.1 (h0 i (mem_univ i))).resolve_left (hWi i hi)
    · intro h0
      by_contra hi
      have := (sum_eq_zero_iff_of_nonneg fun j _ => hℓ j i).1 h0 i (mem_univ i)
      exact (hℓj i hi).ne' this
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  refine ⟨F, fun i => ∑ j ∈ F, (F.card : ℝ)⁻¹ * W j i, ⟨∑ j, ℓ j, fun i _ => ?_, hF⟩, ⟨?_, ?_, ?_⟩,
    fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have happ (z : E) : (∑ j, ℓ j) z = ∑ j, ℓ j z := by
      induction (univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [sum_insert hj, sum_insert hj, add_apply, ih]
    rw [happ]
    exact sum_nonneg fun j _ => hℓ j i
  · exact fun i => sum_nonneg fun j hj => mul_nonneg (inv_nonneg.2 hc.le) ((hW j hj).nonneg i)
  · rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_congr rfl fun j hj => (hW j hj).sum_eq]
    simp [hc.ne']
  · simp_rw [sum_smul, mul_smul]
    rw [sum_comm]
    simp_rw [← smul_sum]
    rw [sum_congr rfl fun j hj => (hW j hj).sum_smul, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  · obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact (hFmem i).2 ⟨W j, hW j hj, right_ne_zero_of_mul hne⟩
  · refine (lt_of_lt_of_le ?_ (single_le_sum (f := fun j => (F.card : ℝ)⁻¹ * W j i)
      (fun j hj => mul_nonneg (inv_nonneg.2 hc.le) ((hW j hj).nonneg i)) hi)).ne'
    exact mul_pos (inv_pos.2 hc) (lt_of_le_of_ne ((hW i hi).nonneg i) (hWi i hi).symm)

/-- A sum over all labels whose terms outside of `C` vanish. -/
theorem sum_attach_cell {M : Type*} [AddCommMonoid M] (f : ι → M) (hf : ∀ i ∉ C, f i = 0) :
    ∑ i : C, f i = ∑ i, f i := by
  rw [sum_coe_sort C f]
  exact sum_subset (subset_univ C) fun i _ hi => hf i hi

/-- **The carrier of a point.** Every point of the convex hull of a cell is a combination, with
positive weights, of the points of a face. By `IsCellFace.eq_of_pos` this face is unique. -/
theorem exists_carrier (hx : x ∈ convexHull ℝ (a '' (C : Set ι))) :
    ∃ (F : Finset ι) (w : ι → ℝ), IsCellFace a C F ∧ IsRep a w x ∧ ∀ i, w i ≠ 0 ↔ i ∈ F := by
  classical
  obtain ⟨w₀, hw₀, hC⟩ := mem_convexHull_image_iff.1 hx
  have hx' : x ∈ convexHull ℝ (range fun i : C => a i) := by
    refine mem_convexHull_range_iff.2 ⟨fun i => w₀ i, fun i => hw₀.nonneg i, ?_, ?_⟩
    · exact (sum_attach_cell w₀ fun i hi => not_not.1 (mt (hC i) hi)).trans hw₀.sum_eq
    · exact (sum_attach_cell (fun i => w₀ i • a i) fun i hi => by
        simp [not_not.1 (mt (hC i) hi)]).trans hw₀.sum_smul
  obtain ⟨F, w, ⟨ℓ, hℓ, hF⟩, hw, hwF⟩ := exists_carrier_univ hx'
  let W : ι → ℝ := fun i => if h : i ∈ C then w ⟨i, h⟩ else 0
  have hW (i : C) : W i = w i := by simp [W]
  have hW0 : ∀ i ∉ C, W i = 0 := fun i hi => by simp [W, hi]
  refine ⟨F.map (Function.Embedding.subtype _), W, ⟨ℓ, fun i hi => hℓ ⟨i, hi⟩ (mem_univ _),
    fun i => ?_⟩, ⟨fun i => ?_, ?_, ?_⟩, fun i => ?_⟩
  · constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact ⟨j.2, ((hF j).1 hj).2⟩
    · rintro ⟨hi, h0⟩
      exact mem_map.2 ⟨⟨i, hi⟩, (hF ⟨i, hi⟩).2 ⟨mem_univ _, h0⟩, rfl⟩
  · by_cases hi : i ∈ C
    · exact (hw.nonneg ⟨i, hi⟩).trans_eq (hW ⟨i, hi⟩).symm
    · rw [hW0 i hi]
  · rw [← sum_attach_cell W hW0, ← hw.sum_eq]
    exact sum_congr rfl fun i _ => hW i
  · rw [← sum_attach_cell (fun i => W i • a i) fun i hi => by simp [hW0 i hi], ← hw.sum_smul]
    exact sum_congr rfl fun i _ => by rw [hW i]
  · constructor
    · intro hi
      by_cases h : i ∈ C
      · exact mem_map.2 ⟨⟨i, h⟩, (hwF ⟨i, h⟩).1 (by rwa [← hW ⟨i, h⟩]), rfl⟩
      · exact (hi (hW0 i h)).elim
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      rw [Function.Embedding.subtype_apply, hW j]
      exact (hwF j).2 hj

/-- Every nonempty set of labels carries a representation with positive weights: the barycenter. -/
theorem exists_isRep_pos (a : ι → E) (hC : C.Nonempty) :
    ∃ (x : E) (w : ι → ℝ), IsRep a w x ∧ ∀ i, w i ≠ 0 ↔ i ∈ C := by
  classical
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  refine ⟨_, fun i => if i ∈ C then (C.card : ℝ)⁻¹ else 0, ⟨fun i => ?_, ?_, rfl⟩, fun i => ?_⟩
  · split_ifs <;> positivity
  · simp [hc.ne']
  · simp [hC.ne_empty]

omit [Fintype ι] in
theorem isPolytope_convexHull_image (a : ι → E) (C : Finset ι) :
    Convex.IsPolytope (convexHull ℝ (a '' (C : Set ι))) := by
  classical
  have := Convex.isPolytope_convexHull_finset (C.image a)
  rwa [coe_image] at this

variable [FiniteDimensional ℝ E]

/-- The relative interior of the convex hull of a finite set of points consists of the convex
combinations of these points with positive weights. -/
theorem mem_intrinsicInterior_convexHull_iff :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (a '' (C : Set ι))) ↔
      ∃ w, IsRep a w x ∧ ∀ i, w i ≠ 0 ↔ i ∈ C := by
  have hP := isPolytope_convexHull_image a C
  constructor
  · intro hx
    obtain ⟨F, w, hF, hw, hwF⟩ := exists_carrier (intrinsicInterior_subset hx)
    refine ⟨w, hw, fun i => (hwF i).trans ⟨fun h => hF.subset h, fun hi => ?_⟩⟩
    obtain ⟨ℓ, hℓ, hFℓ⟩ := hF
    have hx0 : ℓ x = 0 := by
      rw [hw.affineMap_eq ℓ]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : w j = 0
      · simp [hj]
      · rw [((hFℓ j).1 ((hwF j).1 hj)).2, mul_zero]
    have hlin (z : E) : ℓ z = ℓ.linear z + ℓ 0 := by
      have := ℓ.map_vadd 0 z
      simpa using this
    have hnn : ∀ y ∈ convexHull ℝ (a '' (C : Set ι)), 0 ≤ ℓ y := by
      intro y hy
      obtain ⟨w', hw', hwC⟩ := mem_convexHull_image_iff.1 hy
      rw [hw'.affineMap_eq ℓ]
      refine sum_nonneg fun j _ => ?_
      by_cases hj : w' j = 0
      · simp [hj]
      · exact mul_nonneg (hw'.nonneg j) (hℓ j (hwC j hj))
    have hface : Convex.IsFace (convexHull ℝ (a '' (C : Set ι)))
        {y ∈ convexHull ℝ (a '' (C : Set ι)) | ∀ z ∈ convexHull ℝ (a '' (C : Set ι)),
          (-LinearMap.toContinuousLinearMap ℓ.linear) z ≤
            (-LinearMap.toContinuousLinearMap ℓ.linear) y} := fun _ => ⟨_, rfl⟩
    have heq := (mem_intrinsicInterior_iff hP (intrinsicInterior_subset hx)).1 hx _ hface
      ⟨intrinsicInterior_subset hx, fun z hz => by
        have h1 := hnn z hz
        rw [hlin] at h1 hx0
        simp only [neg_apply, LinearMap.coe_toContinuousLinearMap']
        linarith⟩
    have hi' : a i ∈ convexHull ℝ (a '' (C : Set ι)) :=
      subset_convexHull ℝ _ (mem_image_of_mem a hi)
    rw [← heq] at hi'
    have h2 := hi'.2 x (intrinsicInterior_subset hx)
    simp only [neg_apply, LinearMap.coe_toContinuousLinearMap'] at h2
    have h3 := hℓ i hi
    rw [hlin] at h3 hx0
    exact (hFℓ i).2 ⟨hi, by rw [hlin]; linarith⟩
  · rintro ⟨w, hw, hwC⟩
    have hx : x ∈ convexHull ℝ (a '' (C : Set ι)) :=
      mem_convexHull_image_iff.2 ⟨w, hw, fun i => (hwC i).1⟩
    refine (mem_intrinsicInterior_iff hP hx).2 fun F hF hxF => ?_
    obtain ⟨l, hl⟩ := hF ⟨x, hxF⟩
    have hmax : ∀ y ∈ convexHull ℝ (a '' (C : Set ι)), l y ≤ l x := by
      have := hxF
      rw [hl] at this
      exact this.2
    refine hF.subset.antisymm (convexHull_min ?_ (hF.convex hP.convex))
    rintro _ ⟨i, hi, rfl⟩
    have hmem (j : ι) (hj : j ∈ C) : a j ∈ convexHull ℝ (a '' (C : Set ι)) :=
      subset_convexHull ℝ _ (mem_image_of_mem a hj)
    have h0 := (hw.cost_eq_iff (h := fun _ => l x) (ℓ := l.toLinearMap.toAffineMap)
      fun j hj => hmax _ (hmem j ((hwC j).1 hj))).1 (by simp [← sum_mul, hw.sum_eq])
    rw [hl]
    refine ⟨hmem i hi, fun y hy => (hmax y hy).trans_eq (h0 i ((hwC i).2 hi)).symm⟩

end Faces

/-- The trivial representation of a point of the configuration. -/
theorem isRep_single {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (a : ι → V) (i : ι) : IsRep a (Pi.single i 1) (a i) where
  nonneg j := by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  sum_eq := by simp
  sum_smul := by simp [Pi.single_apply]

end TopComb.Subdivisions

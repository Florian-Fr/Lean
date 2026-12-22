module

public import TopComb.TransformationGroups.ArrangementTube
public import TopComb.Dimension.Hausdorff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dimension of images under the arrangement deformation

On each piece with fixed minimizing index and fixed active inequalities,
all nonzero weights are differentiable. This controls the dimension of
arbitrary subsets, including subsets crossing the walls between pieces.
-/

@[expose] public section

open Set Topology Metric NormedSpace
open scoped Classical unitInterval

namespace TopComb.ArrangementTube

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem diff_prod {A : Set E} (f : ι → E → ℝ)
    (hf : ∀ i, DifferentiableOn ℝ (f i) A) (s : Finset ι) :
    DifferentiableOn ℝ (fun x => ∏ i ∈ s, f i x) A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

private theorem dimH_normalize (A : Set E) :
    dimH (NormedSpace.normalize '' A) ≤ dimH A := by
  let B := A \ {0}
  have hid : DifferentiableOn ℝ (id : E → E) B := differentiableOn_id
  have hd : DifferentiableOn ℝ (NormedSpace.normalize : E → E) B :=
    ((hid.norm ℝ (fun _ hx => hx.2)).inv
      (fun _ hx => norm_ne_zero_iff.mpr hx.2)).smul hid
  have h : NormedSpace.normalize '' A ⊆ {0} ∪ NormedSpace.normalize '' B := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases he : x = 0
    · simp [he]
    exact Or.inr ⟨x, ⟨hx, he⟩, rfl⟩
  refine (dimH_mono h).trans ?_
  rw [dimH_union, dimH_singleton]
  exact max_le bot_le (hd.dimH_image_le.trans (dimH_mono sdiff_subset))

variable [Fintype ι] [Nonempty ι] (T : ι → E →L[ℝ] E)

/-- Piece with a chosen minimizer and a fixed set of active inequalities. -/
private def piece (i : ι) (J : Set ι) : Set E :=
  {x | 0 < gauge T x ∧ gauge T x = ‖T i x‖ ∧ ∀ j, j ∈ J ↔ ‖T j x‖ ≤ 2 * gauge T x}

private theorem differentiableOn_weight (i : ι) (J s : Set ι) :
    DifferentiableOn ℝ (fun x => weight T x s) (piece T i J) := by
  let A := piece T i J
  have hd (j : ι) : DifferentiableOn ℝ (fun x => ‖T j x‖) A :=
    (T j).differentiable.differentiableOn.norm ℝ fun x hx =>
      norm_pos_iff.mp (hx.1.trans_le (gauge_le T x j))
  have hg : DifferentiableOn ℝ (gauge T) A := (hd i).congr fun _ hx => hx.2.1
  apply diff_prod (fun j x => if j ∈ s then max 0 (2 * gauge T x - ‖T j x‖)
    else ‖T j x‖ - gauge T x)
  intro j
  by_cases hs : j ∈ s
  · simp only [ite_eq_left hs]
    by_cases hj : j ∈ J
    · exact ((hg.const_mul 2).sub (hd j)).congr fun x hx =>
        max_eq_right (sub_nonneg.mpr ((hx.2.2 j).mp hj))
    · exact (differentiableOn_const (c := (0 : ℝ))).congr fun x hx =>
        max_eq_left (sub_nonpos.mpr (le_of_not_ge (mt (hx.2.2 j).mpr hj)))
  · simp only [ite_eq_right hs]
    exact (hd j).sub hg

variable [FiniteDimensional ℝ E]

private theorem differentiableOn_project (i : ι) (J : Set ι) :
    DifferentiableOn ℝ (project T) (piece T i J) := by
  have hw (s) := differentiableOn_weight T i J s
  have hd : DifferentiableOn ℝ (fun x => ∑ s, weight T x s) (piece T i J) :=
    DifferentiableOn.fun_sum fun s _ => hw s
  have hc (s) : DifferentiableOn ℝ (fun x => coeff T x s) (piece T i J) := by
    simp only [coeff, div_eq_mul_inv]
    exact (hw s).mul (hd.inv fun _ hx => (sum_weight_pos hx.1).ne')
  have h : DifferentiableOn ℝ (fun x => ∑ s, coeff T x s • (flat T s).starProjection x)
      (piece T i J) :=
    DifferentiableOn.fun_sum fun s _ =>
      (hc s).smul (flat T s).starProjection.differentiable.differentiableOn
  exact h.congr fun _ hx => ite_eq_right hx.1.ne'

/-- Each time slice of the deformation does not increase Hausdorff dimension,
even for subsets of the entire ambient vector space. -/
theorem dimH_image_deform_le (t : I) (A : Set E) :
    dimH (deform T t '' A) ≤ dimH A := by
  rw [show deform T t = NormedSpace.normalize ∘ segment T t from rfl, image_comp]
  refine (dimH_normalize _).trans ?_
  let B (p : ι × Set ι) := A ∩ piece T p.1 p.2
  have h : segment T t '' A ⊆ A ∪ ⋃ p, segment T t '' B p := by
    rintro _ ⟨x, hx, rfl⟩
    rcases (gauge_nonneg T x).eq_or_lt with he | hp
    · left
      rwa [segment, project_eq_self T he.symm, ← add_smul, sub_add_cancel, one_smul]
    obtain ⟨i, hi⟩ := exists_min T x
    exact Or.inr (mem_iUnion.mpr
      ⟨(i, {j | ‖T j x‖ ≤ 2 * gauge T x}), x, ⟨hx, hp, hi, fun _ => Iff.rfl⟩, rfl⟩)
  refine (dimH_mono h).trans ?_
  rw [dimH_union, dimH_iUnion]
  refine max_le le_rfl (iSup_le fun p => ?_)
  have hd : DifferentiableOn ℝ (segment T t) (B p) :=
    ((differentiableOn_id.const_smul (1 - (t : ℝ))).add
      ((differentiableOn_project T p.1 p.2).const_smul (t : ℝ))).mono inter_subset_right
  exact hd.dimH_image_le.trans (dimH_mono inter_subset_left)

variable {T} {r : ℝ}

local notation "S" => sphere (0 : E) 1

/-- The dimension bound for the actual homotopy of the closed tube. -/
theorem dimH_image_homotopy_le (hr : 0 < r)
    (hp : ∀ z : S, gauge T z ≤ r → ‖z.val - project T z‖ < 1)
    (t : I) (A : Set (closure (neighborhood T r))) :
    dimH ((fun x => homotopy hr hp (t, x)) '' A) ≤ dimH A := by
  let j : closure (neighborhood T r) → E := fun x => x.val.val
  have hj : Isometry j := isometry_subtype_coe.comp isometry_subtype_coe
  rw [← hj.dimH_image, image_image]
  exact (dimH_image_deform_le T t (j '' A) |>.trans_eq (hj.dimH_image A)) |>.trans'
    (dimH_mono fun _ ⟨x, hx, he⟩ => ⟨j x, mem_image_of_mem j hx, he⟩)

end TopComb.ArrangementTube

module

public import TopComb.CapCovering.Signed
import Mathlib.Data.Finset.Powerset

/-! # Replacing a minimal subfamily by one cap, §2 of arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering
open Finset Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}
  {F : ι → Cap E} {s : Finset ι}

/-- A subfamily with a large signed sum contains a block of at least two caps
which, up to signs, fit into a single cap of the combined radius. -/
theorem block (hp : ∀ i ∈ s, 0 < (F i).radius)
    (hb : ∑ i ∈ s, (F i).radius < π/2) (b : ι → Bool)
    (h : sin (∑ i ∈ s, (F i).radius) < ‖vector s F b‖) :
    ∃ t ⊆ s, 2 ≤ #t ∧ ∃ j ∈ t, ∃ (C : Cap E) (d : ι → Bool),
      C.radius = ∑ i ∈ t, (F i).radius ∧ d j = false ∧
      ∀ i ∈ t, ∀ y ∈ (F i).points, flip (d i) y ∈ C.points := by
  classical
  let A (t : Finset ι) := ∑ i ∈ t, (F i).radius
  let U := s.powerset.filter fun t => sin (A t) < ‖vector t F b‖
  obtain ⟨t,ht,hmin⟩ := exists_min_image U card
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  have hts := mem_powerset.mp (mem_filter.mp ht).1
  have hw := (mem_filter.mp ht).2
  have hn : t.Nonempty := by
    by_contra! he
    simp [he,A,vector] at hw
  have ha : A t < π/2 :=
    (sum_le_sum_of_subset_of_nonneg hts (fun i _ _ => (F i).nonneg)).trans_lt hb
  have hc : 2 ≤ #t := by
    by_contra! hlt
    obtain ⟨i,he⟩ := card_eq_one.mp (show #t = 1 from by have := card_pos.mpr hn; omega)
    subst t
    have hi := hp i (hts (mem_singleton_self _))
    simp only [A,sum_singleton] at ha
    have hsin := sin_pos_of_pos_of_lt_pi hi (by linarith [pi_pos])
    simp [A,vector,weight,norm_smul,abs_of_nonneg hsin.le,(F i).unit] at hw
  have hA : 0 < A t := sum_pos (fun i hi => hp i (hts hi)) hn
  let w := vector t F b
  have hw' : w ≠ 0 :=
    norm_pos_iff.mp ((sin_pos_of_pos_of_lt_pi hA (by linarith [pi_pos])).trans hw)
  let v := ‖w‖⁻¹ • w
  obtain ⟨j,hj⟩ := hn
  refine ⟨t,hts,hc,j,hj,⟨flip (b j) v,by simp [v,norm_smul,hw'],A t,hA.le⟩,
    fun i => b j ^^ b i,rfl,by simp,?_⟩
  intro i hi y hy
  have her : ‖vector (t.erase i) F b‖ ≤ sin (A (t.erase i)) := by
    by_contra! hgt
    have hm := hmin (t.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i t).trans hts),hgt⟩)
    exact (card_erase_lt_of_mem hi).not_ge hm
  have hsum : A (t.erase i) + (F i).radius = A t := sum_erase_add _ _ hi
  have hvec : vector (t.erase i) F b + weight (F i) (b i) = w := sum_erase_add _ _ hi
  rw [eq_sub_of_add_eq hsum,eq_sub_of_add_eq hvec] at her
  have hu := angle_of_large_sum (c := flip (b i) (F i).center) (w := w)
    (by rw [norm_flip,(F i).unit]) (hp i (hts hi))
    (single_le_sum (f := fun j => (F j).radius) (fun j _ => (F j).nonneg) hi) ha hw.le her
  refine ⟨by rw [norm_flip,hy.1], ?_⟩
  change angle (flip (b j) v) (flip (b j ^^ b i) y) ≤ A t
  unfold v
  rw [← flip_flip, angle_flip,
    angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hw'))]
  apply (angle_le_angle_add_angle _ (flip (b i) (F i).center) _).trans
  rw [angle_flip]
  exact (add_le_add hu hy.2).trans_eq (sub_add_cancel _ _)

end TopComb.CapCovering

module

public import TopComb.CapCovering.Farthest
public import TopComb.CapCovering.Geometry
import Mathlib.Tactic.Module

/-! # Signed sums with small norm, arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering

open Finset Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}

/-- The vector attached to a cap and a choice of side. -/
def weight (C : Cap E) (b : Bool) := sin C.radius • flip b C.center

/-- A member of the Bang set, equation (1). -/
def vector (s : Finset ι) (F : ι → Cap E) (b : ι → Bool) :=
  ∑ i ∈ s, weight (F i) (b i)

variable {s : Finset ι} {F : ι → Cap E}

/-- Bang's inequality for a farthest signed sum, Lemma 6. -/
theorem margin (b : ι → Bool) (z : E)
    (h : ∀ a, ‖z - vector s F b + vector s F a‖ ≤ ‖z‖)
    {i : ι} (hi : i ∈ s) (hp : 0 < (F i).radius) (ha : (F i).radius < π/2) :
    sin (F i).radius ≤ ⟪z,flip (b i) (F i).center⟫ := by
  classical
  let a := Function.update b i (!b i)
  have he : vector s F a = vector s F b - (2:ℝ) • weight (F i) (b i) := by
    have ht : vector (s.erase i) F a = vector (s.erase i) F b :=
      sum_congr rfl fun j hj => by simp [a,(mem_erase.mp hj).1]
    have hu : weight (F i) (a i) = -weight (F i) (b i) := by
      simp only [a, Function.update_self]
      cases b i <;> simp [weight]
    unfold vector at ht ⊢
    rw [← sum_erase_add s _ hi, ← sum_erase_add s (fun j => weight (F j) (b j)) hi, ht, hu]
    module
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hb : ‖z - (2:ℝ) • weight (F i) (b i)‖ ≤ ‖z‖ := by
    convert h a using 2
    rw [he]
    module
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [norm_sub_sq_real, weight, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, norm_flip, (F i).unit, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hsq
  apply le_of_mul_le_mul_left _ hs
  linarith only [hsq]

variable [Fintype ι]

/-- If all signed sums have norm at most the sine of the total radius,
the unsigned sum gives the center. -/
theorem small (hne : s.Nonempty) (hp : ∀ i ∈ s, 0 < (F i).radius)
    (hn : Nonseparable s F) {A : ℝ} (ha : ∑ i ∈ s, (F i).radius = A) (hb : A < π/2)
    (hs : ∀ b, ‖vector s F b‖ ≤ sin A) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i ∈ s, (F i).points ⊆ ball v A := by
  classical
  have h₀ : 0 ≤ A := ha ▸ sum_nonneg fun i hi => (hp i hi).le
  have h₁ (i) (hi : i ∈ s) : (F i).radius < π/2 :=
    (single_le_sum (f := fun j => (F j).radius) (fun j _ => (F j).nonneg) hi).trans_lt
      (ha.trans_lt hb)
  have h₂ (b) : ‖vector s F b‖ < 1 := by
    refine (hs b).trans_lt ?_
    conv_rhs => rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith [pi_pos],hb.le⟩ ⟨by linarith [pi_pos],le_rfl⟩ hb
  let c := fun _ : ι => false
  let w := vector s F c
  obtain ⟨j,hj⟩ := hne
  have key (z : E) (hz : ‖z‖ < 1) (hz' : ‖w‖^2 ≤ ⟪z,w⟫) :
      ∀ i ∈ s, ∀ y ∈ (F i).points, 0 < ⟪z,y⟫ := by
    have hall : ∀ b, ‖z - w + vector s F b‖ ≤ ‖z‖ := by
      refine farthest _ _ h₂ ?_ z hz hz'
      intro y b hy hm
      have he := hn (y + vector s F b) b fun i hi => side (F i) _ (h₁ i hi) hy
        (margin b _ (fun a => by simpa using hm a) hi (hp i hi) (h₁ i hi)) (hp i hi)
      cases hx : b j
      · left
        exact sum_congr rfl fun i hi => by rw [(he i hi j hj).trans hx]
      · right
        unfold w vector
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i hi => by simp [(he i hi j hj).trans hx, c, weight]
    exact fun i hi => side (F i) false (h₁ i hi) hz
      (margin c z hall hi (hp i hi) (h₁ i hi)) (hp i hi)
  have hw : w ≠ 0 := by
    have hu : (F j).center ≠ 0 := norm_ne_zero_iff.mp (by rw [(F j).unit]; exact one_ne_zero)
    have := key w (h₂ c) (by rw [real_inner_self_eq_norm_sq]) j hj (F j).center
      ⟨(F j).unit, by rw [angle_self hu]; exact (F j).nonneg⟩
    intro h
    simp [h] at this
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw], fun i hi y hy => ⟨hy.1, ?_⟩⟩
  rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hw))]
  exact angle_of_segment hy.1 (norm_pos_iff.mpr hw) (h₂ c) h₀ hb (hs c)
    (fun z hz hz' => key z hz hz' i hi y hy)

end TopComb.CapCovering

module

public import TopologicalFLM.Bounds

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Information
open TopComb

open Set Topology
variable {I : Type*} [Fintype I]
def kl (p u : I → ℝ) := ∑ i, (p i*Real.log (p i) + (-Real.log (u i))*p i)

theorem kl_eq (p u : I → ℝ) (hu : ∀ i, 0 < u i) :
    kl p u = ∑ i, p i*Real.log (p i/u i) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p i = 0
  · simp [h]
  rw [Real.log_div h (hu i).ne']; ring

theorem kl_nonneg {p u : I → ℝ} (hp : p ∈ simplex I) (hu : u ∈ interiorSimplex I) :
    0 ≤ kl p u := by
  rw [kl_eq p u hu.2]
  have h i : p i-u i ≤ p i*Real.log (p i/u i) := by
    have hh := Real.self_sub_one_le_mul_log (div_nonneg (hp.1 i) (hu.2 i).le)
    have he := mul_le_mul_of_nonneg_right hh (hu.2 i).le
    rwa [sub_mul,div_mul_cancel₀ _ (hu.2 i).ne',one_mul,mul_right_comm,div_mul_cancel₀ _ (hu.2 i).ne'] at he
  simpa [sum_sub_distrib,hp.2,hu.1.2] using sum_le_sum (s := univ) (fun i _ => h i)

theorem continuous_kl (u : I → ℝ) : Continuous (fun p => kl p u) :=
  continuous_finsetSum _ fun i _ => (Real.continuous_mul_log.comp (continuous_apply i)).add
    (continuous_const.mul (continuous_apply i))

def shift (b : ℝ) (u z : I → ℝ) (i : I) := b*Real.log (u i)+z i
def soft (b : ℝ) (u z : I → ℝ) := b * Real.log (partitionSum b (shift b u z))
variable [Nonempty I]
theorem soft_le_dual {b : ℝ} (hb : 0 < b) {p : I → ℝ} (hp : p ∈ simplex I) (u z : I → ℝ) :
    ∑ i, p i*z i ≤ soft b u z + b*kl p u := by
  let v := shift b u z
  let q := prob b v
  let Z := partitionSum b v
  have hZ : 0 < Z := partitionSum_pos b v
  have hq i : 0 < q i := div_pos (Real.exp_pos _) hZ
  have hl i : b * Real.log (q i) = b*Real.log (u i) + z i - soft b u z := by
    change b*Real.log (Real.exp (b⁻¹*v i)/Z) = v i - b*Real.log Z
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne',Real.log_exp,mul_sub,mul_inv_cancel_left₀ hb.ne']
  have he : b*kl p q = b*kl p u + soft b u z - ∑ i, p i*z i := by
    have key i : b*(p i*Real.log (p i)+(-Real.log (q i))*p i) =
        b*(p i*Real.log (p i)+(-Real.log (u i))*p i)+p i*soft b u z - p i*z i := by
      linear_combination -p i * hl i
    unfold kl; simp_rw [mul_sum,key,sum_sub_distrib,sum_add_distrib,← sum_mul,hp.2,one_mul]
  have h := kl_nonneg hp (show q ∈ interiorSimplex I from ⟨⟨fun i => (hq i).le,prob_sum _ _⟩,hq⟩)
  linarith [mul_nonneg hb.le h]

omit [Nonempty I] in
theorem soft_zero {b : ℝ} (hb : 0 < b) {u : I → ℝ} (hu : u ∈ interiorSimplex I) : soft b u 0 = 0 := by
  have he i : weight b (shift b u 0) i = u i := by
    simp [weight,shift,hb.ne',Real.exp_log (hu.2 i)]
  simp [soft,partitionSum,he,hu.1.2]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
def worst (P : X → I → ℝ) (u : I → ℝ) : ℝ := sSup (Set.range (fun x => kl (P x) u))
def radius (P : X → I → ℝ) : ℝ := sInf (worst P '' interiorSimplex I)
theorem unif : uniform I ∈ interiorSimplex I := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact ⟨⟨fun _ => (one_div_pos.mpr hn).le,by simp [uniform,hn.ne']⟩,fun _ => one_div_pos.mpr hn⟩
omit [Nonempty I] [Nonempty X] in
theorem kl_le_worst (P : C(X,I → ℝ)) (u : I → ℝ) (x : X) : kl (P x) u ≤ worst P u :=
  le_csSup (isCompact_range ((continuous_kl u).comp P.continuous)).bddAbove (mem_range_self x)
theorem radius_bounds (P : C(X,I → ℝ)) (hp : ∀ x, P x ∈ simplex I) :
    0 ≤ radius P ∧ radius P ≤ Real.log (Fintype.card I) := by
  have lo : 0 ∈ lowerBounds (worst P '' interiorSimplex I) := by
    rintro _ ⟨u,hu,rfl⟩
    let x := Classical.arbitrary X
    exact (kl_nonneg (hp x) hu).trans (kl_le_worst P u x)
  have hi : worst P (uniform I) ≤ Real.log (Fintype.card I) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have h := (entropy_bounds (hp x)).2
    simp only [kl,uniform,one_div,Real.log_inv,neg_neg,sum_add_distrib,← mul_sum,(hp x).2,mul_one]
    linarith
  have hu : worst P (uniform I) ∈ worst P '' interiorSimplex I := ⟨_,unif,rfl⟩
  exact ⟨le_csInf ⟨_,hu⟩ lo,(csInf_le ⟨0,lo⟩ hu).trans hi⟩
omit [Nonempty X] in
theorem reference (P : C(X,I → ℝ)) {a : ℝ} (ha : radius P < a) :
    ∃ u ∈ interiorSimplex I, ∀ x, kl (P x) u < a := by
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_csInf_lt (show (worst P '' interiorSimplex I).Nonempty from
    ⟨_,_,unif,rfl⟩) ha
  exact ⟨u,hu,fun x => (kl_le_worst P u x).trans_lt he⟩
end TopologicalFLM.Information

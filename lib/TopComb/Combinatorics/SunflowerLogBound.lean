module

public import TopComb.Combinatorics.SpreadMatching
public import TopComb.Combinatorics.Sunflowers

/-!
# The logarithmic sunflower bound

T. Bell, S. Chueluecha and L. Warnke, *Note on Sunflowers*, arXiv:2009.09327.

A family of more than `(128 p log k)^k` distinct sets of size `k ≥ 2` contains a sunflower
with `p ≥ 2` petals. Taking a maximal kernel with a large link reduces this statement to
the disjoint sets estimate of Lemma 2. Passing from the strict inequality to an integer
threshold gives the constant `256` in the bound for `Sun(p,k)`.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace TopComb

variable {α : Type*} [DecidableEq α] {𝓗 : Finset (Finset α)} {p k : ℕ}

private theorem sunflower_of_matching_link {C : Finset α} {𝓜 : Finset (Finset α)}
    (hM : 𝓜 ⊆ familyLink 𝓗 C) (hc : #𝓜 = p)
    (hd : (𝓜 : Set (Finset α)).PairwiseDisjoint id) :
    ∃ 𝓢 ⊆ 𝓗, #𝓢 = p ∧ IsSunflower 𝓢 := by
  have hm (A : Finset α) (ha : A ∈ 𝓜) := mem_familyLink_iff.mp (hM ha)
  refine ⟨𝓜.image (C ∪ ·),image_subset_iff.mpr (fun A hA => (hm A hA).2),?_,?_⟩
  · rw [card_image_of_injOn,hc]
    intro A ha B hb e
    rw [← union_sdiff_cancel_left (hm A ha).1,← union_sdiff_cancel_left (hm B hb).1]
    exact congrArg (· \ C) e
  · apply isSunflower_iff_exists_kernel.mpr
    refine ⟨C,fun X hx Y hy e => ?_⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have hh : Disjoint A B := hd ha hb (fun h => e (by rw [h]))
    rw [← union_inter_distrib_left,disjoint_iff_inter_eq_empty.mp hh,union_empty]

/-- **Logarithmic sunflower bound**, Theorem 1 of arXiv:2009.09327, in the form for a
single family. The logarithm is natural. -/
theorem exists_isSunflower_of_log_bound (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hs : (𝓗 : Set (Finset α)).Sized k)
    (h : (128 * p * log k)^k < #𝓗) :
    ∃ 𝓢 ⊆ 𝓗, #𝓢 = p ∧ IsSunflower 𝓢 := by
  have hlog := log_pos (by exact_mod_cast show 1 < k by omega : (1:ℝ) < k)
  obtain ⟨C,hC,hsp,hsize⟩ := exists_isSpread_familyLink
    (q := (128 * p * log k)⁻¹) (by positivity) hs (by rwa [inv_pow,inv_inv])
  obtain ⟨𝓜,hM,hc,hd⟩ := hsp.exists_matching_log hk (show 1 ≤ p by omega)
    (fun he => by have := hsize he; rw [card_empty] at this; omega)
    (fun A ha => (hsize ha).trans_le (Nat.sub_le _ _))
  exact sunflower_of_matching_link hM hc hd

/-- The thresholds for the sunflower problem, as in arXiv:2009.09327, §1.
The bound is uniform over the ground set. -/
def sunflowerThresholds (p k : ℕ) : Set ℕ :=
  {n | ∀ (α : Type) [DecidableEq α] (𝓗 : Finset (Finset α)),
    (𝓗 : Set (Finset α)).Sized k → n ≤ #𝓗 →
      ∃ 𝓢 ⊆ 𝓗, #𝓢 = p ∧ IsSunflower 𝓢}

/-- The least threshold `Sun(p,k)` in arXiv:2009.09327, §1. -/
def sunflowerNumber (p k : ℕ) : ℕ := sInf (sunflowerThresholds p k)

private theorem threshold_one (p : ℕ) : p ∈ sunflowerThresholds p 1 := by
  intro α _ 𝓗 hs h
  obtain ⟨𝓢,hS,hc⟩ := exists_subset_card_eq h
  refine ⟨𝓢,hS,hc,isSunflower_iff_exists_kernel.mpr ⟨∅,fun A ha B hb e => ?_⟩⟩
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hs (hS ha))
  obtain ⟨y,rfl⟩ := card_eq_one.mp (hs (hS hb))
  exact disjoint_iff_inter_eq_empty.mp (by simpa using e)

private theorem threshold_log (hp : 2 ≤ p) (hk : 2 ≤ k) :
    ⌊(128 * p * log k)^k⌋₊ + 1 ∈ sunflowerThresholds p k := by
  intro α _ 𝓗 hs h
  refine exists_isSunflower_of_log_bound hp hk hs ?_
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h)

/-- The least threshold is attained, including the uniformity-one case of arXiv:2009.09327,
§1. -/
theorem isLeast_sunflowerNumber (hp : 2 ≤ p) (hk : 1 ≤ k) :
    IsLeast (sunflowerThresholds p k) (sunflowerNumber p k) := by
  refine ⟨Nat.sInf_mem ?_,fun _ h => Nat.sInf_le h⟩
  rcases hk.eq_or_lt with h|h
  · subst k
    exact ⟨p,threshold_one p⟩
  · exact ⟨_,threshold_log hp h⟩

/-- Theorem 1 of T. Bell, S. Chueluecha and L. Warnke, arXiv:2009.09327, with explicit
constant `C = 256` and the extension to `k = 1` following the theorem. -/
theorem sunflowerNumber_le_log_pow (hp : 2 ≤ p) (hk : 1 ≤ k) :
    (sunflowerNumber p k : ℝ) ≤ (256 * p * log k + if k = 1 then (p:ℝ) else 0)^k := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simpa using (Nat.cast_le (α := ℝ)).mpr (show sunflowerNumber p 1 ≤ p from
      Nat.sInf_le (threshold_one p))
  rw [ite_eq_right h.ne',add_zero]
  have he : sunflowerNumber p k ≤ ⌊(128 * p * log k)^k⌋₊ + 1 :=
    Nat.sInf_le (threshold_log hp h)
  have hlog : 1/2 ≤ log k :=
    (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (by exact_mod_cast show 2 ≤ k from h))
  have hr : 1 ≤ 128 * p * log k := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have ht : (2:ℝ) ≤ 2^k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 2
  calc
    _ ≤ (⌊(128 * p * log k)^k⌋₊ : ℝ) + 1 := by exact_mod_cast he
    _ ≤ (128 * p * log k)^k + (128 * p * log k)^k :=
      add_le_add (Nat.floor_le (by positivity)) (one_le_pow₀ hr)
    _ ≤ 2^k * (128 * p * log k)^k := by rw [← two_mul]; gcongr
    _ = _ := by rw [← mul_pow]; ring

/-- **Theorem 1 of arXiv:2009.09327**. An absolute constant suffices for every number
of petals and every uniformity starting at two. -/
theorem exists_sunflowerNumber_le_log_pow :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ p k : ℕ, 2 ≤ p → 2 ≤ k →
      (sunflowerNumber p k : ℝ) ≤ (C * p * log k)^k := by
  refine ⟨256,by norm_num,fun p k hp hk => ?_⟩
  simpa [show k ≠ 1 by omega] using sunflowerNumber_le_log_pow hp (by omega : 1 ≤ k)

end TopComb

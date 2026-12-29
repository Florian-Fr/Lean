module

public import TopComb.Combinatorics.SpreadSampling

/-!
# Disjoint sets in spread families

T. Bell, S. Chueluecha, L. Warnke, *Note on Sunflowers*, arXiv:2009.09327, Lemma 2.

Choose twice as many classes as the target number of disjoint sets. Each class has marginal
probability at least one half of containing a member. Linearity of expectation is implemented
by averaging over the possible classes of one vertex at a time. When the sum of the densities
is less than one, a vertex may also be left outside the classes.
-/

@[expose] public section
noncomputable section

open Finset

namespace TopComb.FiniteSample

variable {α ι : Type*} [DecidableEq α] {θ : ℝ} {I : Finset ι}

private theorem best_gain (hθ : 0 ≤ θ) (hI : θ * #I ≤ 1) (d : ι → ℝ) :
    θ * ∑ i ∈ I, d i ≤ 0 ∨ ∃ i ∈ I, θ * ∑ j ∈ I, d j ≤ d i := by
  by_cases h : ∀ i ∈ I, d i ≤ 0
  · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hθ (sum_nonpos h))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  obtain ⟨i,hi,hm⟩ := exists_max_image I d ⟨j,hj⟩
  refine Or.inr ⟨i,hi,?_⟩
  calc
    _ ≤ θ * ∑ _k ∈ I, d i := mul_le_mul_of_nonneg_left (sum_le_sum hm) hθ
    _ ≤ d i := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_of_le_one_left (hj'.le.trans (hm j hj)) hI

/-- **Linearity of expectation for disjoint samples** (arXiv:2009.09327, proof of Lemma 2).
An assignment attains at least the sum of the Bernoulli expectations when the sum of the
inclusion probabilities over classes is at most one. -/
theorem exists_pairwiseDisjoint_sum_ge (hθ : 0 ≤ θ) (hI : θ * #I ≤ 1)
    (V : Finset α) (f : ι → Finset α → ℝ) :
    ∃ A : ι → Finset α, (∀ i ∈ I, A i ⊆ V) ∧ (I : Set ι).PairwiseDisjoint A ∧
      ∑ i ∈ I, bernoulliMean θ V (f i) ≤ ∑ i ∈ I, f i (A i) := by
  classical
  induction V using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => ∅, fun _ _ => Subset.rfl, fun _ _ _ _ _ => disjoint_empty_left _,?_⟩
    simp
  | insert a V ha ih =>
    let d (i : ι) := bernoulliMean θ V (fun U => f i (insert a U)) - bernoulliMean θ V (f i)
    have he : ∑ i ∈ I, bernoulliMean θ (insert a V) (f i) =
        ∑ i ∈ I, bernoulliMean θ V (f i) + θ * ∑ i ∈ I, d i := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [bernoulliMean_insert ha]
      unfold d
      ring
    rw [he]
    rcases best_gain hθ hI d with h|⟨i,hi,h⟩
    · obtain ⟨A,hA,hd,hg⟩ := ih f
      exact ⟨A,fun j hj => (hA j hj).trans (subset_insert _ _),hd,
        (add_le_of_nonpos_right h).trans hg⟩
    let ins (j : ι) (U : Finset α) := if j = i then insert a U else U
    let g (j : ι) (U : Finset α) := f j (ins j U)
    obtain ⟨A,hA,hd,hg⟩ := ih g
    refine ⟨fun j => ins j (A j), fun j hj => ?_,?_,le_trans ?_ hg⟩
    · dsimp only [ins]
      split
      · exact insert_subset_insert a (hA j hj)
      · exact (hA j hj).trans (subset_insert _ _)
    · intro j hj k hk hne
      change Disjoint (ins j (A j)) (ins k (A k))
      have dj : a ∉ A j := fun e => ha (hA j hj e)
      have dk : a ∉ A k := fun e => ha (hA k hk e)
      have dd : Disjoint (A j) (A k) := hd hj hk hne
      by_cases hj' : j = i
      · have hk' : k ≠ i := fun hk' => hne (hj'.trans hk'.symm)
        simpa [ins,hj',hk'] using disjoint_insert_left.mpr ⟨dk,dd⟩
      by_cases hk' : k = i
      · simpa [ins,hj',hk'] using disjoint_insert_right.mpr ⟨dj,dd⟩
      simpa [ins,hj',hk'] using dd
    · have hh (j : ι) : bernoulliMean θ V (g j) =
          bernoulliMean θ V (f j) + if j = i then d i else 0 := by
        by_cases hj : j = i
        · simp [g,ins,hj,d]
        · simp [g,ins,hj]
      simp_rw [hh]
      rw [sum_add_distrib,sum_ite_eq' _ i _]
      simpa [hi] using h

/-- A family hit with probability at least half by each of `2p` disjoint samples
has `p` pairwise disjoint members, as in arXiv:2009.09327, Lemma 2. -/
theorem exists_disjoint_of_hit {𝓖 : Finset (Finset α)} {p : ℕ} {V : Finset α}
    (he : ∅ ∉ 𝓖) (hθ : 0 ≤ θ) (hp : θ * (2*p) ≤ 1)
    (h : 1/2 ≤ bernoulliProb θ V (fun W => ∃ A ∈ 𝓖, A ⊆ W)) :
    ∃ 𝓜 ⊆ 𝓖, #𝓜 = p ∧ (𝓜 : Set (Finset α)).PairwiseDisjoint id := by
  classical
  let hit (W : Finset α) : Prop := ∃ A ∈ 𝓖, A ⊆ W
  let I := range (2*p)
  have hI : θ * #I ≤ 1 := by simpa [I] using hp
  obtain ⟨A,_,hd,hg⟩ := exists_pairwiseDisjoint_sum_ge hθ hI V
    (fun _ W => if hit W then 1 else 0)
  let J := {i ∈ I | hit (A i)}
  have hJ : p ≤ #J := by
    suffices (p:ℝ) ≤ #J by exact_mod_cast this
    calc
      _ = ∑ _i ∈ I, (1/2:ℝ) := by simp [I]; ring
      _ ≤ ∑ _i ∈ I, bernoulliProb θ V hit := sum_le_sum fun _ _ => h
      _ ≤ ∑ i ∈ I, if hit (A i) then (1:ℝ) else 0 := by
        refine le_trans ?_ hg
        exact le_of_eq (sum_congr rfl (fun _ _ =>
          bernoulliMean_congr (fun W _ => by split_ifs <;> rfl)))
      _ = #J := by simp [J]
  obtain ⟨L,hL,hc⟩ := exists_subset_card_eq hJ
  have hm (i : ℕ) (hi : i ∈ L) : ∃ B ∈ 𝓖, B ⊆ A i := (mem_filter.mp (hL hi)).2
  choose! B hB hsub using hm
  have hdis : (L : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj e
    exact (hd (mem_filter.mp (hL hi)).1 (mem_filter.mp (hL hj)).1 e).mono
      (hsub i hi) (hsub j hj)
  refine ⟨L.image B,image_subset_iff.mpr hB,?_,?_⟩
  · rw [card_image_of_injOn,hc]
    intro i hi j hj hij
    by_contra hne
    have hh : Disjoint (B i) (B j) := hdis hi hj hne
    rw [hij, disjoint_self] at hh
    change B j = ∅ at hh
    exact he (hh ▸ hB j hj)
  · rintro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hdis hi hj (fun e => hxy (congrArg B e))

end TopComb.FiniteSample

namespace TopComb

open FiniteSample

variable {α : Type*} [DecidableEq α] {𝓖 : Finset (Finset α)} {p k : ℕ}

/-- A normalized form of Lemma 2 of arXiv:2009.09327 allowing different set sizes.
Every nonempty subconfiguration of `t` points occurs in at most a fraction
`(128 p log k)⁻ᵗ` of the members. -/
theorem IsSpread.exists_matching_log (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hs : IsSpread (128 * p * Real.log k)⁻¹ 𝓖) (he : ∅ ∉ 𝓖) (hl : ∀ A ∈ 𝓖, #A ≤ k) :
    ∃ 𝓜 ⊆ 𝓖, #𝓜 = p ∧ (𝓜 : Set (Finset α)).PairwiseDisjoint id := by
  have hv (A : Finset α) (hA : A ∈ 𝓖) : A ⊆ 𝓖.biUnion id :=
    fun _ hx => mem_biUnion.mpr ⟨A,hA,hx⟩
  obtain ⟨θ,hθ,ht,h⟩ := exists_rate_of_spread hk hp hs hl hv
  exact exists_disjoint_of_hit he hθ ht h.le

/-- Lemma 2 of T. Bell, S. Chueluecha, L. Warnke, arXiv:2009.09327, with `C = 128`.
For `r = 128 p log k`, if at least `r^k` sets have size `k` and at most `r^(k-|T|)`
contain each nonempty `T`, then `p` members are pairwise disjoint. The condition need
only be tested for `|T| ≤ k`. -/
theorem exists_matching_of_spread_log (hk : 2 ≤ k) (hp : 2 ≤ p)
    (hs : (𝓖 : Set (Finset α)).Sized k)
    (hsize : (128 * p * Real.log k)^k ≤ #𝓖)
    (hspread : ∀ T : Finset α, T.Nonempty → #T ≤ k →
      (#{A ∈ 𝓖 | T ⊆ A} : ℝ) ≤ (128 * p * Real.log k)^(k - #T)) :
    ∃ 𝓜 ⊆ 𝓖, #𝓜 = p ∧ (𝓜 : Set (Finset α)).PairwiseDisjoint id := by
  let r := 128 * p * Real.log k
  have hlog := Real.log_pos (by exact_mod_cast show 1 < k by omega : (1:ℝ) < k)
  have hr : 0 < r := by unfold r; positivity
  apply IsSpread.exists_matching_log hk (by omega : 1 ≤ p) _
    (fun he => by have := hs he; rw [card_empty] at this; omega) (fun A ha => (hs ha).le)
  refine ⟨card_pos.mp (Nat.cast_pos.mp ((pow_pos hr k).trans_le hsize)), fun T hT => ?_⟩
  by_cases ht : #T ≤ k
  · refine (hspread T hT ht).trans ?_
    change r^(k - #T) ≤ r⁻¹ ^ #T * #𝓖
    rw [inv_pow,le_inv_mul_iff₀ (by positivity), ← pow_add, Nat.add_sub_of_le ht]
    exact hsize
  · have he : {A ∈ 𝓖 | T ⊆ A} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨ha,h⟩ := mem_filter.mp hA
      exact ht ((card_le_card h).trans_eq (hs ha))
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) (by positivity)

end TopComb

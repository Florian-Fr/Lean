module

public import TopComb.Probability.BernoulliSamples
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Encoding the large fragments of a spread family

This is the one-sample estimate towards Theorem 3 of arXiv:2009.09327, at fixed error
probability. For a sample `W` and a member `A`, choose the first member `B` contained in
`W ∪ A`. The fragment `T = B ∖ W` is contained in `A`. Knowing `U = W ∪ T` also determines
`B`, so the number of possible `T` for a fixed `U` is at most two to the size of `B`.
Keeping the indices of the members allows repeated fragments.
-/

@[expose] public section
noncomputable section

open Finset

namespace TopComb.FiniteSample

variable {α ι : Type*} [DecidableEq α] [LinearOrder ι]
  {s : Finset ι} {F : ι → Finset α} {V W U T : Finset α}
  {δ q N : ℝ} {l : ℕ}

/-- The first member contained in `U`, or the empty set when no member is contained in it. -/
def firstInside (s : Finset ι) (F : ι → Finset α) (U : Finset α) : Finset α :=
  if h : {i ∈ s | F i ⊆ U}.Nonempty then F (min' _ h) else ∅

/-- The part of the chosen member missing from the random sample. -/
def fragment (s : Finset ι) (F : ι → Finset α) (W : Finset α) (i : ι) : Finset α :=
  firstInside s F (W ∪ F i) \ W

theorem firstInside_subset (s : Finset ι) (F : ι → Finset α) (U : Finset α) :
    firstInside s F U ⊆ U := by
  unfold firstInside
  split
  · rename_i h
    exact (mem_filter.mp (min'_mem _ h)).2
  · exact empty_subset _

theorem fragment_subset {i : ι} :
    fragment s F W i ⊆ F i := by
  intro x hx
  obtain ⟨hx',h⟩ := mem_sdiff.mp hx
  exact (mem_union.mp (firstInside_subset _ _ _ hx')).resolve_left h

theorem exists_subset_union_fragment {i : ι} (hi : i ∈ s) (F : ι → Finset α) (W : Finset α) :
    ∃ j ∈ s, F j ⊆ W ∪ fragment s F W i := by
  have h : {j ∈ s | F j ⊆ W ∪ F i}.Nonempty :=
    ⟨i,mem_filter.mpr ⟨hi,subset_union_right⟩⟩
  refine ⟨_,(mem_filter.mp (min'_mem _ h)).1,?_⟩
  rw [fragment, firstInside, dite_eq_left h]
  intro x hx
  by_cases hx' : x ∈ W
  · exact mem_union_left _ hx'
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hx'⟩)

private theorem stable (h : U ⊆ W) (h' : firstInside s F W ⊆ U) :
    firstInside s F U = firstInside s F W := by
  let u := {i ∈ s | F i ⊆ U}
  let w := {i ∈ s | F i ⊆ W}
  have sub : u ⊆ w := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hf.trans h⟩
  by_cases hw : w.Nonempty
  · rw [firstInside, dite_eq_left hw] at h'
    have hm : w.min' hw ∈ u := mem_filter.mpr ⟨(mem_filter.mp (min'_mem _ hw)).1,h'⟩
    have hu : u.Nonempty := ⟨_,hm⟩
    rw [firstInside, dite_eq_left hu, firstInside, dite_eq_left hw]
    exact congrArg F (le_antisymm (min'_le u _ hm) (min'_le w _ (sub (min'_mem u hu))))
  · have hu : ¬ u.Nonempty := fun e => hw (e.mono sub)
    rw [firstInside, dite_eq_right hu, firstInside, dite_eq_right hw]

private theorem encode_fragment {i : ι} (F : ι → Finset α) (W : Finset α) :
    fragment s F W i ⊆ firstInside s F (W ∪ fragment s F W i) := by
  have he : firstInside s F (W ∪ F i) ⊆ W ∪ fragment s F W i := by
    intro x hx
    by_cases hx' : x ∈ W
    · exact mem_union_left _ hx'
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hx'⟩)
  rw [stable (union_subset_union (Subset.refl W) fragment_subset) he]
  exact sdiff_subset

private def weight (δ : ℝ) (V W : Finset α) := δ ^ #W * (1 - δ) ^ (#V - #W)

omit [DecidableEq α] in
private theorem weight_nonneg (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (V W : Finset α) :
    0 ≤ weight δ V W :=
  mul_nonneg (pow_nonneg hδ _) (pow_nonneg (sub_nonneg.mpr hδ') _)

private theorem weight_le (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hq : 0 ≤ q)
    (h : q ≤ δ * (1/16)) (hu : U ⊆ V) (ht : T ⊆ U) (hl : l ≤ #T) :
    weight δ V (U \ T) * q ^ #T ≤ weight δ V U * (1/16) ^ l := by
  have ht' := card_le_card ht
  have hu' := card_le_card hu
  have hpow : (1 - δ) ^ (#V - #(U \ T)) ≤ (1 - δ) ^ (#V - #U) := by
    refine pow_le_pow_of_le_one (sub_nonneg.mpr hδ') (by linarith) ?_
    rw [card_sdiff_of_subset ht]
    omega
  calc
    _ ≤ δ ^ #(U \ T) * (1 - δ) ^ (#V - #U) * (δ * (1/16)) ^ #T := by
      unfold weight
      have : 0 ≤ 1 - δ := by linarith
      gcongr
    _ = weight δ V U * (1/16) ^ #T := by
      rw [mul_pow, mul_mul_mul_comm, ← pow_add, card_sdiff_of_subset ht, Nat.sub_add_cancel ht']
      unfold weight
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (weight_nonneg hδ hδ' _ _)


private theorem encode (s : Finset ι) (F : ι → Finset α) (V : Finset α)
    (hV : ∀ i ∈ s, F i ⊆ V) (l : ℕ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    bernoulliMean δ V (fun W => (#{i ∈ s | l ≤ #(fragment s F W i)} : ℝ)) ≤
      ∑ U ∈ V.powerset, ∑ T ∈ (firstInside s F U).powerset with l ≤ #T,
        ∑ _i ∈ s with T ⊆ F _i, weight δ V (U \ T) := by
  let e (x : Σ _ : Finset α, ι) : Σ _ : Finset α, Σ _ : Finset α, ι :=
    let T := fragment s F x.1 x.2
    ⟨x.1 ∪ T, T, x.2⟩
  let d (y : Σ _ : Finset α, Σ _ : Finset α, ι) : Σ _ : Finset α, ι :=
    ⟨y.1 \ y.2.1,y.2.2⟩
  have dec (W : Finset α) (i : ι) : (W ∪ fragment s F W i) \ fragment s F W i = W :=
    union_sdiff_cancel_right disjoint_sdiff
  have de : Function.LeftInverse d e := by
    rintro ⟨W,i⟩
    simp only [d,e,dec]
  have left (W : Finset α) : weight δ V W * (#{i ∈ s | l ≤ #(fragment s F W i)} : ℝ) =
      ∑ _i ∈ s with l ≤ #(fragment s F W _i), weight δ V W := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  unfold bernoulliMean
  change (∑ W ∈ V.powerset, weight δ V W * (#{i ∈ s | l ≤ #(fragment s F W i)} : ℝ)) ≤ _
  simp_rw [left, sum_sigma']
  apply sum_le_sum_of_injOn e de.injective.injOn
  · refine image_subset_iff.mpr ?_
    rintro ⟨W,i⟩ hw
    simp only [mem_sigma,mem_powerset,mem_filter] at hw
    have hsub : fragment s F W i ⊆ F i := fragment_subset
    have hi := hw.2.1
    simp only [e,mem_sigma,mem_powerset,mem_filter]
    exact ⟨union_subset hw.1 (hsub.trans (hV _ hi)),⟨encode_fragment F W,hw.2.2⟩,hi,hsub⟩
  · rintro ⟨W,i⟩ _
    simp only [e,dec,le_refl]
  · exact fun _ _ _ => weight_nonneg hδ hδ' _ _

private theorem encoding_sum_le (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hq : 0 ≤ q)
    (h : q ≤ δ * (1/16)) (hN : 0 ≤ N)
    (hF : ∀ T : Finset α, (#{i ∈ s | T ⊆ F i} : ℝ) ≤ q ^ #T * N)
    (hl : ∀ i ∈ s, #(F i) < 2*l) (hu : U ⊆ V) :
    (∑ T ∈ (firstInside s F U).powerset with l ≤ #T,
        ∑ _i ∈ s with T ⊆ F _i, weight δ V (U \ T)) ≤
      weight δ V U * ((1/4) ^ l * N) := by
  have hs : #(firstInside s F U) ≤ 2*l := by
    unfold firstInside
    split
    · rename_i he
      exact (hl _ (mem_filter.mp (min'_mem _ he)).1).le
    · simp
  let A := {T ∈ (firstInside s F U).powerset | l ≤ #T}
  have hA : (#A : ℝ) ≤ (2:ℝ)^(2*l) := by
    have hc : #A ≤ 2 ^ (2*l) := by
      apply (card_le_card (filter_subset _ _)).trans
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) hs
    exact_mod_cast hc
  calc
    _ ≤ ∑ _T ∈ A, weight δ V U * (1/16) ^ l * N := by
      apply sum_le_sum
      intro T hT
      rw [sum_const,nsmul_eq_mul,mul_comm]
      have ht := mem_filter.mp hT
      have htu := (mem_powerset.mp ht.1).trans (firstInside_subset s F U)
      refine (mul_le_mul_of_nonneg_left (hF T) (weight_nonneg hδ hδ' _ _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_le hδ hδ' hq h hu htu ht.2) hN
    _ ≤ (2:ℝ)^(2*l) * (weight δ V U * (1/16) ^ l * N) := by
      rw [sum_const,nsmul_eq_mul]
      have := weight_nonneg hδ hδ' V U
      gcongr
    _ = _ := by
      rw [pow_mul,show (1/4:ℝ) = 2^2*(1/16) by norm_num,mul_pow]
      ring

/-- One round of the fixed-error spread estimate in arXiv:2009.09327, Theorem 3.
If the original size bound is strictly below twice `l`, the expected number of fragments of
size at least `l` is at most `4⁻ˡ N`. The bound on the fibers uses the original mass `N`. -/
theorem bernoulliMean_large_fragment_le (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hq : 0 ≤ q)
    (h : q ≤ δ * (1/16)) (hN : 0 ≤ N)
    (hF : ∀ T : Finset α, (#{i ∈ s | T ⊆ F i} : ℝ) ≤ q ^ #T * N)
    (hl : ∀ i ∈ s, #(F i) < 2*l) (hV : ∀ i ∈ s, F i ⊆ V) :
    bernoulliMean δ V (fun W => (#{i ∈ s | l ≤ #(fragment s F W i)} : ℝ)) ≤
      (1/4) ^ l * N := by
  refine (encode s F V hV l hδ hδ').trans ?_
  rw [← bernoulliMean_const δ V ((1/4) ^ l * N)]
  exact sum_le_sum fun U hu => encoding_sum_le hδ hδ' hq h hN hF hl (mem_powerset.mp hu)

end TopComb.FiniteSample

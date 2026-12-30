module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pivotal-column bound for finite Bernoulli sampling

Sample a subset of a finite family of columns by retaining each column with
probability `p`. The essential present columns are linearly independent,
hence at most the ambient rank many. Pairing samples by inserting a specified
missing column gives the probability bound for a column lying outside the sampled
span. The Bernoulli model is expressed by its actual finite product weights.
-/

@[expose] public section
noncomputable section
open Finset Set Submodule
open scoped BigOperators

namespace TopComb.RandomGraph

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The probability weight of the exact subset of retained columns. -/
def bernoulliSubsetWeight (p : ℝ) (S : Finset ι) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card ι - S.card)

omit [DecidableEq ι] in
theorem bernoulliSubsetWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ι) : 0 ≤ bernoulliSubsetWeight p S := by
  unfold bernoulliSubsetWeight
  positivity

theorem sum_bernoulliSubsetWeight (p : ℝ) :
    (∑ S : Finset ι, bernoulliSubsetWeight p S) = 1 := by
  symm
  simpa [bernoulliSubsetWeight, card_sdiff_of_subset (subset_univ _)] using
    (Finset.prod_add (fun _ : ι => p) (fun _ => 1 - p) univ)

theorem bernoulliSubsetWeight_insert_relation (p : ℝ) (S : Finset ι) {i : ι}
    (hi : i ∉ S) :
    p * bernoulliSubsetWeight p S = (1 - p) * bernoulliSubsetWeight p (insert i S) := by
  have hc : S.card < Fintype.card ι := by
    have h := card_insert_of_notMem hi
    have h' := card_le_univ (insert i S)
    omega
  have he : Fintype.card ι - S.card =
      (Fintype.card ι - (S.card + 1)) + 1 := by omega
  unfold bernoulliSubsetWeight
  rw [card_insert_of_notMem hi, he, pow_succ', pow_succ]
  ring

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The linear span of the columns indexed by `S`. -/
def columnSpan (v : ι → E) (S : Finset ι) : Submodule K E :=
  span K (v '' (S : Set ι))

omit [Fintype ι] [DecidableEq ι] in
theorem mem_columnSpan_of_mem (v : ι → E) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    v i ∈ columnSpan (K := K) v S := subset_span ⟨i, hi, rfl⟩

/-- Present columns whose removal strictly changes the span. -/
def essentialColumns (v : ι → E) (S : Finset ι) : Finset ι := by
  classical
  exact S.filter fun i => v i ∉ columnSpan (K := K) v (S.erase i)

omit [Fintype ι] in
theorem essentialColumns_independent (v : ι → E) (S : Finset ι) :
    LinearIndepOn K v (essentialColumns (K := K) v S : Set ι) := by
  classical
  rw [linearIndepOn_iff_notMem_span]
  intro i hi h
  have hi' : i ∈ S ∧ v i ∉ columnSpan (K := K) v (S.erase i) :=
    mem_filter.mp hi
  apply hi'.2
  apply (span_mono (Set.image_mono ?_)) h
  intro j hj
  exact mem_erase.mpr ⟨hj.2, (mem_filter.mp hj.1).1⟩

omit [Fintype ι] in
theorem card_essentialColumns_le_rank [Module.Finite K E] (v : ι → E) (S : Finset ι) :
    (essentialColumns (K := K) v S).card ≤ Module.finrank K E := by
  let T := essentialColumns (K := K) v S
  have h : LinearIndependent K (fun i : (T : Set ι) => v i) :=
    essentialColumns_independent v S
  simpa [T] using h.fintype_card_le_finrank

/-- Probability weight of the event that a fixed column lies outside the sampled span. -/
def outsideSpanProb (p : ℝ) (v : ι → E) (i : ι) : ℝ := by
  classical
  exact ∑ S ∈ univ.filter (fun S => v i ∉ columnSpan (K := K) v S), bernoulliSubsetWeight p S

/-- Probability weight of the event that a fixed column is present and essential. -/
def essentialColumnProb (p : ℝ) (v : ι → E) (i : ι) : ℝ := by
  classical
  exact ∑ S ∈ univ.filter (fun S => i ∈ essentialColumns (K := K) v S), bernoulliSubsetWeight p S

theorem essentialColumnProb_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (v : ι → E) (i : ι) :
    0 ≤ essentialColumnProb (K := K) p v i := by
  classical
  exact sum_nonneg fun S _ => bernoulliSubsetWeight_nonneg hp hp' S

/-- Pair a sample with the sample obtained by inserting the missing column. -/
theorem outsideSpanProb_mul_eq (p : ℝ) (v : ι → E) (i : ι) :
    p * outsideSpanProb (K := K) p v i =
      (1 - p) * essentialColumnProb (K := K) p v i := by
  classical
  unfold outsideSpanProb essentialColumnProb
  rw [mul_sum, mul_sum]
  have habs (S : Finset ι) (h : S ∈ univ.filter (fun S => v i ∉ columnSpan (K := K) v S)) :
      i ∉ S := fun hi => (mem_filter.mp h).2 (mem_columnSpan_of_mem v hi)
  refine sum_nbij' (insert i) (fun S => S.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hs := habs S hS
    exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_insert_self _ _, by simpa [erase_insert hs] using (mem_filter.mp hS).2⟩⟩
  · intro S hS
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hS).2).2⟩
  · intro S hS
    exact erase_insert (habs S hS)
  · intro S hS
    exact insert_erase ((mem_filter.mp (mem_filter.mp hS).2).1)
  · intro S hS
    exact bernoulliSubsetWeight_insert_relation p S (habs S hS)

/-- The expected number of essential columns is at most the ambient rank. -/
theorem sum_essentialColumnProb_le_rank [Module.Finite K E] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (v : ι → E) :
    (∑ i, essentialColumnProb (K := K) p v i) ≤ (Module.finrank K E : ℝ) := by
  classical
  unfold essentialColumnProb
  simp_rw [sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ S : Finset ι, ((essentialColumns (K := K) v S).card : ℝ) *
        bernoulliSubsetWeight p S := by
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, Finset.univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ S : Finset ι, (Module.finrank K E : ℝ) * bernoulliSubsetWeight p S := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (bernoulliSubsetWeight_nonneg hp hp' S)
      exact_mod_cast card_essentialColumns_le_rank (K := K) v S
    _ = _ := by rw [← mul_sum, sum_bernoulliSubsetWeight, mul_one]

/-- Sum of outside-span probabilities, without any transitivity assumption. -/
theorem mul_sum_outsideSpanProb_le_rank [Module.Finite K E] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (v : ι → E) :
    p * (∑ i, outsideSpanProb (K := K) p v i) ≤ (Module.finrank K E : ℝ) := by
  rw [mul_sum]
  calc
    _ = ∑ i, (1 - p) * essentialColumnProb (K := K) p v i := by
      refine sum_congr rfl fun i _ => outsideSpanProb_mul_eq p v i
    _ ≤ ∑ i, essentialColumnProb (K := K) p v i :=
      sum_le_sum fun i _ => by
        have h := mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith)
          (essentialColumnProb_nonneg (K := K) hp hp' v i)
        simpa only [one_mul] using h
    _ ≤ _ := sum_essentialColumnProb_le_rank (K := K) hp hp' v

omit [DecidableEq ι] in
/-- Bernoulli sample weights are permutation-invariant, so a symmetry preserving
membership in column spans gives equal outside-span probabilities. -/
theorem outsideSpanProb_eq_of_perm (p : ℝ) (v : ι → E) (i : ι)
    (e : Equiv.Perm ι) (h : ∀ S : Finset ι,
      v i ∈ columnSpan (K := K) v S ↔ v (e i) ∈ columnSpan (K := K) v (S.map e.toEmbedding)) :
    outsideSpanProb (K := K) p v i = outsideSpanProb (K := K) p v (e i) := by
  classical
  unfold outsideSpanProb
  refine sum_equiv e.finsetCongr ?_ ?_
  · intro S
    simp only [mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply]
    exact not_congr (h S)
  · intro S _
    simp only [bernoulliSubsetWeight, Equiv.finsetCongr_apply, card_map]

omit [DecidableEq ι] in
/-- A permutation of columns realized by an invertible linear map preserves
the respective span probabilities. -/
theorem outsideSpanProb_eq_of_linearEquiv (p : ℝ) (v : ι → E) (i : ι)
    (e : Equiv.Perm ι) (L : E ≃ₗ[K] E) (hL : ∀ j, L (v j) = v (e j)) :
    outsideSpanProb (K := K) p v i = outsideSpanProb (K := K) p v (e i) := by
  apply outsideSpanProb_eq_of_perm p v i e
  intro S
  have himg : v '' (↑(S.map e.toEmbedding) : Set ι) = L '' (v '' (S : Set ι)) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
      exact ⟨v k, ⟨k, hk, rfl⟩, hL k⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨e k, mem_map_of_mem _ hk, (hL k).symm⟩
  unfold columnSpan
  rw [himg, ← hL i]
  exact (Submodule.apply_mem_span_image_iff_mem_span
    (f := (L : E →ₗ[K] E)) L.injective).symm

/-- The fixed-column estimate when the outside-span probabilities coincide. -/
theorem outsideSpanProb_le_rank_div_of_equal [Module.Finite K E] {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (v : ι → E) (i : ι)
    (htrans : ∀ j, outsideSpanProb (K := K) p v j = outsideSpanProb (K := K) p v i) :
    outsideSpanProb (K := K) p v i ≤ (Module.finrank K E : ℝ) / (p * Fintype.card ι) := by
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have h := mul_sum_outsideSpanProb_le_rank (K := K) hp.le hp' v
  simp_rw [htrans, sum_const, card_univ, nsmul_eq_mul] at h
  apply (le_div_iff₀ (mul_pos hp (by exact_mod_cast hc))).mpr
  linarith

/-- A transitive family of span-preserving column symmetries gives the
fixed-column probability bound. -/
theorem outsideSpanProb_le_rank_div_of_transitive [Module.Finite K E] {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (v : ι → E) (i : ι)
    (hsym : ∀ j, ∃ e : Equiv.Perm ι, ∃ L : E ≃ₗ[K] E,
      e j = i ∧ ∀ k, L (v k) = v (e k)) :
    outsideSpanProb (K := K) p v i ≤ (Module.finrank K E : ℝ) / (p * Fintype.card ι) := by
  apply outsideSpanProb_le_rank_div_of_equal hp hp' v i
  intro j
  obtain ⟨e, L, he, hL⟩ := hsym j
  simpa only [he] using outsideSpanProb_eq_of_linearEquiv p v j e L hL

end TopComb.RandomGraph

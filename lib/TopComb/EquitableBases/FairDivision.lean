module

public import TopComb.EquitableBases.Partitions
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! # Fair division under a matroid constraint

The elements of a finite set `U` are goods, and the bundles that are given to the agents have to be
bases of a matroid. Thus a feasible allocation is a partition of `U` into bases that are indexed by
the agents (`TopComb.EquitableBases.IsBasePartition`). The agents have additive valuations, that is,
the value of a bundle is the sum of the values of its elements.

* `exists_isEF1_of_three_values`: if all agents have the same valuation with at most three values
  on the goods and some feasible allocation exists, then there is a feasible allocation that is
  envy-free up to one good. For two agents the valuations may be different
  (`exists_isEF1_of_two_agents`).
* `exists_maximinShare_le`: if every agent has a valuation with at most two values on the goods and
  some feasible allocation exists, then there is a feasible allocation in which every agent
  receives a bundle of at least the value of the agent's maximin share. The valuations may differ.
* `maximinShare_eq_floor`: the maximin share for a valuation with values in `{0, 1}`.

## References

* H. Akrami, S. Liu, R. Raj, L. A. Végh, *Matroids are Equitable*, arXiv:2507.12100.
-/

@[expose] public section

namespace TopComb

namespace EquitableBases

open Set

variable {α ι : Type*} {M : Matroid α} {U : Set α} {B : ι → Set α}

/-! ### Values of bundles -/

/-- The value of a set of goods for an additive valuation. -/
noncomputable def bundleValue (v : α → ℝ) (A : Set α) : ℝ :=
  ∑ᶠ a ∈ A, v a

theorem bundleValue_sdiff_singleton (v : α → ℝ) {A : Set α} (hA : A.Finite) {g : α} (hg : g ∈ A) :
    bundleValue v (A \ {g}) = bundleValue v A - v g := by
  have h := finsum_mem_insert v (show g ∉ A \ {g} from fun h => h.2 rfl) hA.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem hg] at h
  unfold bundleValue
  linarith

theorem bundleValue_eq_add_mul (v : α → ℝ) {A S : Set α} (hA : A.Finite) {c : ℝ}
    (hS : ∀ a ∈ S, v a = c) :
    bundleValue v A = bundleValue v (A \ S) + c * (A ∩ S).ncard := by
  have h := finsum_mem_inter_add_sdiff (f := v) S hA
  have h1 : ∑ᶠ a ∈ A ∩ S, v a = c * (A ∩ S).ncard := by
    rw [finsum_mem_congr rfl (fun a (ha : a ∈ A ∩ S) => hS a ha.2),
      finsum_mem_eq_finite_toFinset_sum _ (hA.inter_of_left S), Finset.sum_const,
      ← ncard_eq_toFinset_card _ (hA.inter_of_left S), nsmul_eq_mul, mul_comm]
  unfold bundleValue
  linarith

theorem bundleValue_nonneg {v : α → ℝ} {A : Set α} (hA : A.Finite) (h : ∀ a ∈ A, 0 ≤ v a) :
    0 ≤ bundleValue v A := by
  rw [bundleValue, finsum_mem_eq_finite_toFinset_sum _ hA]
  exact Finset.sum_nonneg fun a ha => h a (hA.mem_toFinset.mp ha)

/-- If the value of every element of a finite set is one of three different numbers, then the
numbers of elements with these values add up to the number of all elements. -/
theorem ncard_add_ncard_add_ncard {v : α → ℝ} {A : Set α} (hA : A.Finite) {p q r : ℝ} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (h : ∀ g ∈ A, v g = p ∨ v g = q ∨ v g = r) :
    (A ∩ {g | v g = p}).ncard + (A ∩ {g | v g = q}).ncard + (A ∩ {g | v g = r}).ncard =
      A.ncard := by
  rw [← ncard_union_eq _ (hA.inter_of_left _) (hA.inter_of_left _), ← ncard_union_eq _
    ((hA.inter_of_left _).union (hA.inter_of_left _)) (hA.inter_of_left _)]
  · congr 1
    ext g
    have := h g
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    tauto
  · rw [disjoint_left]
    rintro g (h1 | h1) h2
    · exact hpr (h1.2.symm.trans h2.2)
    · exact hqr (h1.2.symm.trans h2.2)
  · rw [disjoint_left]
    exact fun g h1 h2 => hpq (h1.2.symm.trans h2.2)

/-- The value of a bundle if the value of every good in the bundle is one of three different
numbers. -/
theorem bundleValue_eq_of_three_values {v : α → ℝ} {A : Set α} (hA : A.Finite) {p q r : ℝ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (h : ∀ g ∈ A, v g = p ∨ v g = q ∨ v g = r) :
    bundleValue v A = p * (A ∩ {g | v g = p}).ncard + q * (A ∩ {g | v g = q}).ncard +
      r * (A ∩ {g | v g = r}).ncard := by
  have h1 := bundleValue_eq_add_mul v hA (S := {g | v g = p}) (c := p) fun _ h => h
  have h2 := bundleValue_eq_add_mul v (hA.sdiff (t := {g | v g = p})) (S := {g | v g = q})
    (c := q) fun _ h => h
  have h3 := bundleValue_eq_add_mul v ((hA.sdiff (t := {g | v g = p})).sdiff
    (t := {g | v g = q})) (S := {g | v g = r}) (c := r) fun _ h => h
  have e1 : (A \ {g | v g = p}) ∩ {g | v g = q} = A ∩ {g | v g = q} := by
    ext g
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h4 => hpq (h4.symm.trans h.2)⟩, h.2⟩⟩
  have e2 : ((A \ {g | v g = p}) \ {g | v g = q}) ∩ {g | v g = r} = A ∩ {g | v g = r} := by
    ext g
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h => ⟨⟨⟨h.1, fun h4 => hpr (h4.symm.trans h.2)⟩,
      fun h4 => hqr (h4.symm.trans h.2)⟩, h.2⟩⟩
  have e3 : ((A \ {g | v g = p}) \ {g | v g = q}) \ {g | v g = r} = ∅ := by
    ext g
    simp only [mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    have := h g
    tauto
  have h0 : bundleValue v ∅ = 0 := finsum_mem_empty
  rw [e3, e2, h0] at h3
  rw [h1, h2, h3, e1]
  ring

/-! ### Envy-freeness up to one good -/

/-- An allocation `A` is **envy-free up to one good** for the additive valuations `v i` if for all
agents `i` and `j` with `A j` nonempty there is a good `g` in `A j` such that the bundle of `i` has
at least the value of `A j` without `g`, for the valuation of `i`. -/
def IsEF1 (v : ι → α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i j, (A j).Nonempty → ∃ g ∈ A j, bundleValue (v i) (A j \ {g}) ≤ bundleValue (v i) (A i)

/-- An exchange does not decrease the sum of the squares of the values if this sum is minimal. Here
all elements of `S` have the value `c`. -/
theorem IsBasePartition.exists_le_mul_of_minimal [Fintype ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : α → ℝ}
    (hmin : ∀ B' : ι → Set α, IsBasePartition M U B' →
      ∑ l, bundleValue v (B l) ^ 2 ≤ ∑ l, bundleValue v (B' l) ^ 2)
    {i j : ι} {S : Set α} {c : ℝ} (hc : ∀ a ∈ S, v a = c)
    (hS : (B i ∩ S).ncard < (B j ∩ S).ncard) :
    ∃ t ∈ B i \ S, 0 ≤ (c - v t) * (c - v t - (bundleValue v (B j) - bundleValue v (B i))) := by
  obtain ⟨t, ht, B', hB', hl, hi, hj, b1, b2⟩ := h.exists_exchange hS
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hS
  have htj : t ∉ B j \ S := fun h1 => hij (h.eq_of_mem ht.1 h1.1)
  refine ⟨t, ht, ?_⟩
  have h1 := sum_add_add_eq (f := fun l => bundleValue v (B l) ^ 2)
    (g := fun l => bundleValue v (B' l) ^ 2) hij fun l h2 h3 => by rw [hl l h2 h3]
  have h2 := hmin B' hB'
  have e1 := bundleValue_eq_add_mul v (h.isBase i).finite hc
  have e2 := bundleValue_eq_add_mul v (h.isBase j).finite hc
  have e3 := bundleValue_eq_add_mul v (hB'.isBase i).finite hc
  have e4 := bundleValue_eq_add_mul v (hB'.isBase j).finite hc
  rw [hi, bundleValue_sdiff_singleton v (h.isBase i).finite.sdiff ht, b1] at e3
  rw [hj, show bundleValue v (insert t (B j \ S)) = v t + bundleValue v (B j \ S) from
    finsum_mem_insert v htj (h.isBase j).finite.sdiff] at e4
  have b2' : ((B j ∩ S).ncard : ℝ) = (B' j ∩ S).ncard + 1 := by exact_mod_cast b2
  rw [b2'] at e2
  push_cast at e3
  have e5 : bundleValue v (B' i) = bundleValue v (B i) + (c - v t) := by linarith
  have e6 : bundleValue v (B' j) = bundleValue v (B j) - (c - v t) := by linarith
  rw [e5, e6] at h1
  nlinarith

/-- The case of the values `p`, `p + a` and `p + b` with `0 ≤ p` and `0 < a < b`. -/
theorem IsBasePartition.exists_isEF1_aux [Finite ι] [M.RankFinite] (h : IsBasePartition M U B)
    {v : α → ℝ} {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hab : a < b)
    (hv : ∀ g ∈ U, v g = p ∨ v g = p + a ∨ v g = p + b) :
    ∃ A : ι → Set α, IsBasePartition M U A ∧ IsEF1 (fun _ => v) A := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨A, hA, hmin⟩ := h.finite_partitions.exists_minimalFor
    (fun B => ∑ l, bundleValue v (B l) ^ 2) _ ⟨B, h⟩
  have hA : IsBasePartition M U A := hA
  have hmin (B' : ι → Set α) (h' : IsBasePartition M U B') :
      ∑ l, bundleValue v (A l) ^ 2 ≤ ∑ l, bundleValue v (B' l) ^ 2 := by
    by_contra! h1
    exact absurd (hmin h' h1.le) (not_le.mpr h1)
  refine ⟨A, hA, fun i j hne => ?_⟩
  by_contra! hcon
  have hfin (l : ι) := (hA.isBase l).finite
  have hcon (g : α) (hg : g ∈ A j) : bundleValue v (A i) < bundleValue v (A j) - v g := by
    rw [← bundleValue_sdiff_singleton v (hfin j) hg]
    exact hcon g hg
  set H : Set α := {g | v g = p + b} with hH
  set L : Set α := {g | v g = p + a} with hL
  set Z : Set α := {g | v g = p} with hZ
  have n1 : p ≠ p + a := by linarith
  have n2 : p ≠ p + b := by linarith
  have n3 : p + a ≠ p + b := by simpa using hab.ne
  have hval (l : ι) := bundleValue_eq_of_three_values (hfin l) n1 n2 n3
    fun g hg => hv g (hA.subset l hg)
  have hcount (l : ι) := ncard_add_ncard_add_ncard (hfin l) n1 n2 n3
    fun g hg => hv g (hA.subset l hg)
  have hr := (hA.isBase i).ncard_eq_ncard_of_isBase (hA.isBase j)
  have hi := hval i
  have hj := hval j
  have ci := hcount i
  have cj := hcount j
  rw [← hH, ← hL, ← hZ] at hi hj ci cj
  rw [← hr] at cj
  have ci' : ((A i ∩ Z).ncard : ℝ) + (A i ∩ L).ncard + (A i ∩ H).ncard = (A i).ncard := by
    exact_mod_cast ci
  have cj' : ((A j ∩ Z).ncard : ℝ) + (A j ∩ L).ncard + (A j ∩ H).ncard = (A i).ncard := by
    exact_mod_cast cj
  -- the difference of the values in terms of the numbers of elements
  have hdiff : bundleValue v (A j) - bundleValue v (A i) =
      a * ((A j ∩ L).ncard - (A i ∩ L).ncard) + b * ((A j ∩ H).ncard - (A i ∩ H).ncard) := by
    rw [hi, hj]
    linear_combination p * cj' - p * ci'
  have hpos : 0 < bundleValue v (A j) - bundleValue v (A i) := by
    obtain ⟨g, hg⟩ := hne
    have := hcon g hg
    have : 0 ≤ v g := by
      rcases hv g (hA.subset j hg) with h1 | h1 | h1 <;> rw [h1] <;> linarith
    linarith
  -- an exchange that moves an element with the value `p` from the `i`-th to the `j`-th bundle
  have hzero (hz : (A j ∩ Z).ncard < (A i ∩ Z).ncard) : ∃ t ∈ A j,
      bundleValue v (A j) - bundleValue v (A i) ≤ v t - p := by
    obtain ⟨t, ht, h1⟩ := hA.exists_le_mul_of_minimal hmin (fun a (ha : a ∈ Z) => ha) hz
    have h2 : 0 < v t - p := by
      rcases hv t (hA.subset j ht.1) with h1 | h1 | h1
      · exact absurd h1 ht.2
      · rw [h1]; linarith
      · rw [h1]; linarith
    refine ⟨t, ht.1, ?_⟩
    by_contra! h3
    nlinarith
  by_cases hz : (A j ∩ Z).ncard < (A i ∩ Z).ncard
  · obtain ⟨t, ht, h1⟩ := hzero hz
    have := hcon t ht
    linarith
  · -- then the `j`-th bundle has more elements with the value `p + b`
    push Not at hz
    have hz' : ((A i ∩ Z).ncard : ℝ) ≤ (A j ∩ Z).ncard := by exact_mod_cast hz
    have hh : (A i ∩ H).ncard < (A j ∩ H).ncard := by
      by_contra! h1
      have h1' : ((A j ∩ H).ncard : ℝ) ≤ (A i ∩ H).ncard := by exact_mod_cast h1
      nlinarith
    obtain ⟨g, hg⟩ : (A j ∩ H).Nonempty := by
      by_contra! h1
      rw [h1, ncard_empty] at hh
      exact Nat.not_lt_zero _ hh
    have h1 := hcon g hg.1
    have h2 : v g = p + b := hg.2
    obtain ⟨t, ht, h3⟩ := hA.exists_le_mul_of_minimal hmin (fun a (ha : a ∈ H) => ha) hh
    have h4 : 0 < p + b - v t ∧ p + b - v t ≤ b := by
      rcases hv t (hA.subset i ht.1) with h1 | h1 | h1
      · rw [h1]; constructor <;> linarith
      · rw [h1]; constructor <;> linarith
      · exact absurd h1 ht.2
    nlinarith

/-- **Envy-freeness up to one good for three values.** Suppose that `U` is the disjoint union of
bases of a matroid that are indexed by the agents, and that all agents have the same additive
valuation, which takes at most three values on the goods in `U`. Then there is a feasible
allocation, that is, a partition of `U` into bases indexed by the agents, that is envy-free up to
one good. Theorem 1.9 of arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem IsBasePartition.exists_isEF1_of_three_values [Finite ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : α → ℝ} {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hv : ∀ g ∈ U, v g = p ∨ v g = q ∨ v g = r) :
    ∃ A : ι → Set α, IsBasePartition M U A ∧ IsEF1 (fun _ => v) A := by
  -- three numbers in increasing order
  have key (p q r : ℝ) (hp : 0 ≤ p) (h1 : p ≤ q) (h2 : q ≤ r)
      (hv : ∀ g ∈ U, v g = p ∨ v g = q ∨ v g = r) :
      ∃ A : ι → Set α, IsBasePartition M U A ∧ IsEF1 (fun _ => v) A := by
    rcases h1.eq_or_lt with rfl | h1
    · rcases h2.eq_or_lt with rfl | h2
      · refine h.exists_isEF1_aux hp one_pos one_lt_two fun g hg => ?_
        have := hv g hg
        tauto
      · refine h.exists_isEF1_aux (a := (r - p) / 2) (b := r - p) hp (by linarith) (by linarith)
          fun g hg => ?_
        rw [add_sub_cancel]
        have := hv g hg
        tauto
    · rcases h2.eq_or_lt with rfl | h2
      · refine h.exists_isEF1_aux (a := q - p) (b := 2 * (q - p)) hp (by linarith) (by linarith)
          fun g hg => ?_
        rw [add_sub_cancel]
        have := hv g hg
        tauto
      · refine h.exists_isEF1_aux (a := q - p) (b := r - p) hp (by linarith) (by linarith)
          fun g hg => ?_
        rw [add_sub_cancel, add_sub_cancel]
        exact hv g hg
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  · exact key p q r hp h1 h2 hv
  · exact key p q r hp h1 h2 hv
  · exact key p r q hp h3 h2 fun g hg => by have := hv g hg; tauto
  · exact key r p q hr h3 h1 fun g hg => by have := hv g hg; tauto
  · exact key q p r hq h1 h3 fun g hg => by have := hv g hg; tauto
  · exact key q r p hq h2 h3 fun g hg => by have := hv g hg; tauto
  · exact key r q p hr h2 h1 fun g hg => by have := hv g hg; tauto
  · exact key r q p hr h2 h1 fun g hg => by have := hv g hg; tauto

/-- **Envy-freeness up to one good for binary valuations.** The case of a common additive valuation
with values in `{0, 1}`. Corollary 1.8 of arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj,
L. A. Végh). -/
theorem IsBasePartition.exists_isEF1_of_binary [Finite ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : α → ℝ} (hv : ∀ g ∈ U, v g = 0 ∨ v g = 1) :
    ∃ A : ι → Set α, IsBasePartition M U A ∧ IsEF1 (fun _ => v) A :=
  h.exists_isEF1_of_three_values le_rfl zero_le_one zero_le_one fun g hg => by
    have := hv g hg
    tauto

/-- **Two agents.** Suppose that `U` is the disjoint union of two bases of a matroid, and that two
agents have additive valuations each of which takes at most three values on the goods in `U`. Then
there is a feasible allocation that is envy-free up to one good. Corollary 5.2 of arXiv:2507.12100
(H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem IsBasePartition.exists_isEF1_of_two_agents [M.RankFinite] {B : Fin 2 → Set α}
    (h : IsBasePartition M U B) {v : Fin 2 → α → ℝ} {p q r : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, ∀ g ∈ U, v i g = p i ∨ v i g = q i ∨ v i g = r i) :
    ∃ A : Fin 2 → Set α, IsBasePartition M U A ∧ IsEF1 v A := by
  have hnn (i : Fin 2) (g : α) (hg : g ∈ U) : 0 ≤ v i g := by
    rcases hv i g hg with h1 | h1 | h1
    · exact h1 ▸ hp i
    · exact h1 ▸ hq i
    · exact h1 ▸ hr i
  obtain ⟨A, hA, hE⟩ := h.exists_isEF1_of_three_values (hp 0) (hq 0) (hr 0) (hv 0)
  -- a good that is removed does not increase the value
  have hle (i j k : Fin 2) (h1 : bundleValue (v i) (A j) ≤ bundleValue (v i) (A k))
      (hne : (A j).Nonempty) :
      ∃ g ∈ A j, bundleValue (v i) (A j \ {g}) ≤ bundleValue (v i) (A k) := by
    obtain ⟨g, hg⟩ := hne
    refine ⟨g, hg, ?_⟩
    rw [bundleValue_sdiff_singleton _ (hA.isBase j).finite hg]
    linarith [hnn i g (hA.subset j hg)]
  rcases le_total (bundleValue (v 1) (A 0)) (bundleValue (v 1) (A 1)) with h1 | h1
  · refine ⟨A, hA, fun i j hne => ?_⟩
    fin_cases i
    · exact hE 0 j hne
    · fin_cases j
      · exact hle 1 0 1 h1 hne
      · exact hle 1 1 1 le_rfl hne
  · refine ⟨![A 1, A 0], ?_, fun i j hne => ?_⟩
    · have h2 := isBasePartition_pair (hA.isBase 1) (hA.isBase 0) (hA.disjoint (by decide))
      have h3 : A 1 ∪ A 0 = U := by
        rw [← hA.iUnion_eq]
        ext a
        simp [Fin.exists_fin_two, or_comm]
      rwa [h3] at h2
    · fin_cases i
      · fin_cases j
        · exact hE 1 1 hne
        · exact hE 1 0 hne
      · fin_cases j
        · exact hle 1 1 0 h1 hne
        · exact hle 1 0 0 le_rfl hne

/-! ### Maximin shares -/

/-- The **maximin share** for an additive valuation `v` under the matroid constraint: the largest
value of `min_j v (A j)` over all partitions of `U` into bases that are indexed by the agents. -/
noncomputable def maximinShare (ι : Type*) (M : Matroid α) (U : Set α) (v : α → ℝ) : ℝ :=
  ⨆ A : {A : ι → Set α // IsBasePartition M U A}, ⨅ i, bundleValue v (A.1 i)

theorem IsBasePartition.finite_range [Finite ι] [M.RankFinite] (h : IsBasePartition M U B)
    (f : (ι → Set α) → ℝ) :
    (range fun A : {A : ι → Set α // IsBasePartition M U A} => f A.1).Finite :=
  (h.finite_partitions.image f).subset <| by
    rintro _ ⟨A, rfl⟩
    exact ⟨A.1, A.2, rfl⟩

/-- The maximin share is attained: some partition into bases has only sets of at least this
value. -/
theorem IsBasePartition.exists_maximinShare_le_bundleValue [Finite ι] [M.RankFinite]
    (h : IsBasePartition M U B) (v : α → ℝ) :
    ∃ A : ι → Set α, IsBasePartition M U A ∧ ∀ i, maximinShare ι M U v ≤ bundleValue v (A i) := by
  have : Nonempty {A : ι → Set α // IsBasePartition M U A} := ⟨⟨B, h⟩⟩
  obtain ⟨A, hA⟩ := (range_nonempty _).csSup_mem
    (h.finite_range fun A => ⨅ i, bundleValue v (A i))
  refine ⟨A.1, A.2, fun i => ?_⟩
  have h1 : maximinShare ι M U v = ⨅ i, bundleValue v (A.1 i) := hA.symm
  rw [h1]
  exact ciInf_le (Set.finite_range _).bddBelow i

/-- If all sets of a partition into bases have at least the value `c`, then the maximin share is at
least `c`. -/
theorem IsBasePartition.le_maximinShare [Finite ι] [Nonempty ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : α → ℝ} {c : ℝ} (hc : ∀ i, c ≤ bundleValue v (B i)) :
    c ≤ maximinShare ι M U v :=
  (le_ciInf hc).trans
    (le_ciSup (h.finite_range fun A => ⨅ i, bundleValue v (A i)).bddAbove ⟨B, h⟩)

/-- Some set of a partition into `n` bases has at most `⌊|S| / n⌋` elements in `S`. -/
theorem IsBasePartition.exists_ncard_inter_le_div [Fintype ι] [Nonempty ι] [M.RankFinite]
    (h : IsBasePartition M U B) (S : Set α) :
    ∃ i, (B i ∩ S).ncard ≤ (S ∩ U).ncard / Fintype.card ι := by
  by_contra! h1
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Nat.succ_le_of_lt (h1 i)
  rw [h.sum_ncard_inter S, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  exact absurd h2 (not_le.mpr (Nat.lt_mul_div_succ _ Fintype.card_pos))

/-- In some partition into `n` bases every set has at least `⌊|S| / n⌋` elements in `S`. -/
theorem IsBasePartition.exists_forall_div_le_ncard_inter [Fintype ι] [M.RankFinite]
    (h : IsBasePartition M U B) (S : Set α) :
    ∃ A : ι → Set α, IsBasePartition M U A ∧
      ∀ i, (S ∩ U).ncard / Fintype.card ι ≤ (A i ∩ S).ncard := by
  obtain ⟨A, hA, h1⟩ := h.exists_ncard_inter_le_add_one S
  refine ⟨A, hA, fun i => ?_⟩
  have h2 := (floor_le_and_le_ceil h1 i).1
  rwa [hA.sum_ncard_inter S, Nat.floor_div_eq_div] at h2

/-- **An allocation with a prescribed set for every agent.** Let `U` be the disjoint union of `n`
bases that are indexed by the agents, and let `S i` be a set for every agent `i`. There is a
partition of `U` into bases such that the basis with the index `i` has at least `⌊|S i ∩ U| / n⌋`
elements in `S i`, for all `i`. -/
theorem IsBasePartition.exists_forall_div_le [M.RankFinite] :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] {U : Set α} {B : ι → Set α}, Fintype.card ι = n →
      IsBasePartition M U B → ∀ S : ι → Set α, ∃ A : ι → Set α, IsBasePartition M U A ∧
        ∀ i, (S i ∩ U).ncard / n ≤ (A i ∩ S i).ncard := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ U B hn h S
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
  · exact ⟨B, h, fun i => (IsEmpty.false i).elim⟩
  set m : ι → ℕ := fun i => (S i ∩ U).ncard / n with hm
  obtain ⟨E, hE, hEa⟩ := h.exists_forall_div_le_ncard_inter (S a)
  rw [hn] at hEa
  -- the agents that accept some set with an index in `T`
  let N : ι → Finset ι := fun j => {i | m i ≤ (E j ∩ S i).ncard}
  have ha (j : ι) : a ∈ N j := by simpa [N] using hEa j
  -- a smallest set of bases that is accepted by at most as many agents
  obtain ⟨T, hT, hTmin⟩ := (Finset.univ.filter fun T : Finset ι =>
    T.Nonempty ∧ (T.biUnion N).card ≤ T.card).exists_min_image Finset.card
    ⟨Finset.univ, by simpa using ⟨⟨a, Finset.mem_univ a⟩, Finset.card_le_univ _⟩⟩
  obtain ⟨hTne, hTc⟩ := (Finset.mem_filter.mp hT).2
  have hTmin (T' : Finset ι) (h1 : T'.Nonempty) (h2 : T'.card < T.card) :
      T'.card < (T'.biUnion N).card := by
    by_contra! h3
    exact absurd (hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h3⟩)) (not_le.mpr h2)
  have hHall (T' : Finset ι) (h1 : T' ⊆ T) : T'.card ≤ (T'.biUnion N).card := by
    rcases T'.eq_empty_or_nonempty with rfl | h2
    · simp
    rcases h1.eq_or_ssubset with rfl | h3
    · obtain ⟨j, hj⟩ := h2
      rcases (T'.erase j).eq_empty_or_nonempty with h4 | h4
      · have h5 := Finset.card_erase_add_one hj
        rw [h4, Finset.card_empty] at h5
        have : 0 < (T'.biUnion N).card := Finset.card_pos.mpr
          ⟨a, Finset.mem_biUnion.mpr ⟨j, hj, ha j⟩⟩
        lia
      · have h5 := Finset.card_erase_add_one hj
        have h6 := hTmin _ h4 (by lia)
        have h7 := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left N
          (T'.erase_subset j))
        lia
    · exact (hTmin T' h2 (Finset.card_lt_card h3)).le
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun j : T => N j)).mp fun s => by
      have h1 := hHall (s.map (Function.Embedding.subtype _)) fun x hx => by
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
        exact y.2
      have h2 : (s.map (Function.Embedding.subtype _)).biUnion N = s.biUnion fun j => N j := by
        ext x
        simp
      rwa [Finset.card_map, h2] at h1
  -- the accepting agents are exactly those in the range of the matching
  set G : Finset ι := Finset.univ.image f with hG
  have hGc : G.card = T.card := by
    rw [hG, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hGN : G = T.biUnion N := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by lia)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨j, j.2, hfN j⟩
  -- the remaining agents and the remaining bases
  have hcard (K : Finset ι) : Fintype.card {i // i ∉ K} = n - K.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hn]
  let e : {i // i ∉ G} ≃ {j // j ∉ T} := Fintype.equivOfCardEq (by rw [hcard, hcard, hGc])
  let U' : Set α := ⋃ i, E (e i)
  have hU' : IsBasePartition M U' fun i => E (e i) :=
    ⟨fun i => hE.isBase _, fun i j hij => hE.disjoint fun h1 => hij (e.injective (Subtype.ext h1)),
      rfl⟩
  have hTpos : 0 < T.card := hTne.card_pos
  have hTn : T.card ≤ n := hn ▸ T.card_le_univ
  obtain ⟨A', hA', hA'S⟩ := ih (n - T.card) (by lia) (by rw [hcard, hGc]) hU'
    fun i => S i.1
  have hg (i : ι) : ∃ j : ι, i ∈ G → ∃ h : j ∈ T, f ⟨j, h⟩ = i := by
    by_cases hi : i ∈ G
    · obtain ⟨j, -, h1⟩ := Finset.mem_image.mp hi
      exact ⟨j, fun _ => ⟨j.2, h1⟩⟩
    · exact ⟨i, fun h1 => absurd h1 hi⟩
  choose g hg using hg
  have hdis (j : ι) (hj : j ∈ T) : Disjoint (E j) U' := by
    refine disjoint_iUnion_right.mpr fun i => hE.disjoint fun h1 => (e i).2 (h1 ▸ hj)
  have hmem {x : α} {j : ι} (hx : x ∈ E j) (hj : j ∉ T) : x ∈ U' := by
    refine mem_iUnion.mpr ⟨e.symm ⟨j, hj⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact hx
  let A : ι → Set α := fun i => if h : i ∈ G then E (g i) else A' ⟨i, h⟩
  have hA1 {i : ι} (hi : i ∈ G) : A i = E (g i) := by simp [A, hi]
  have hA2 {i : ι} (hi : i ∉ G) : A i = A' ⟨i, hi⟩ := by simp [A, hi]
  refine ⟨A, ⟨fun i => ?_, fun i k hik => ?_, ?_⟩, fun i => ?_⟩
  · by_cases hi : i ∈ G
    · exact hA1 hi ▸ hE.isBase _
    · exact hA2 hi ▸ hA'.isBase _
  · change Disjoint (A i) (A k)
    by_cases hi : i ∈ G <;> by_cases hk : k ∈ G
    · rw [hA1 hi, hA1 hk]
      refine hE.disjoint fun h1 => hik ?_
      obtain ⟨h2, h3⟩ := hg i hi
      obtain ⟨h4, h5⟩ := hg k hk
      rw [← h3, ← h5]
      congr 2
    · rw [hA1 hi, hA2 hk]
      exact (hdis _ (hg i hi).1).mono_right (hA'.subset _)
    · rw [hA2 hi, hA1 hk]
      exact ((hdis _ (hg k hk).1).mono_right (hA'.subset _)).symm
    · rw [hA2 hi, hA2 hk]
      exact hA'.disjoint fun h1 => hik (congrArg Subtype.val h1)
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      by_cases hi : i ∈ G
      · exact hE.subset _ (hA1 hi ▸ hx)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hA'.subset _ (hA2 hi ▸ hx))
        exact hE.subset _ hk
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hE.iUnion_eq.symm ▸ hx)
      by_cases hjT : j ∈ T
      · have h1 : f ⟨j, hjT⟩ ∈ G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨h2, h3⟩ := hg _ h1
        refine ⟨f ⟨j, hjT⟩, ?_⟩
        rw [hA1 h1, show g (f ⟨j, hjT⟩) = j from congrArg Subtype.val (hf h3)]
        exact hj
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hA'.iUnion_eq.symm ▸ hmem hj hjT)
        exact ⟨i, by rw [hA2 i.2]; exact hi⟩
  · by_cases hi : i ∈ G
    · obtain ⟨h2, h3⟩ := hg i hi
      have h4 := hfN ⟨g i, h2⟩
      rw [h3] at h4
      rw [hA1 hi]
      simpa [N] using h4
    · rw [hA2 hi]
      refine le_trans ?_ (hA'S ⟨i, hi⟩)
      have hn0 : T.card < n := by
        have := Fintype.card_pos_iff.mpr ⟨(⟨i, hi⟩ : {i // i ∉ G})⟩
        rw [hcard] at this
        lia
      rw [Nat.le_div_iff_mul_le (by lia)]
      -- the sets with an index in `T` have at most `m i` elements in `S i`
      have h1 : ∑ j ∈ T, (E j ∩ S i).ncard ≤ T.card * m i := by
        rw [← smul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
        by_contra! h2
        exact hi (hGN ▸ Finset.mem_biUnion.mpr ⟨j, hj, by simpa [N] using h2.le⟩)
      have h2 : ∑ j ∈ Tᶜ, (E j ∩ S i).ncard = (S i ∩ U').ncard := by
        rw [← hU'.sum_ncard_inter, Finset.sum_subtype Tᶜ (fun x => Finset.mem_compl)]
        exact (Equiv.sum_comp e fun j => (E j ∩ S i).ncard).symm
      have h3 := hE.sum_ncard_inter (S i)
      rw [← Finset.sum_add_sum_compl T, h2] at h3
      have h4 : m i * n ≤ (S i ∩ U).ncard := Nat.div_mul_le_self _ _
      have h5 : m i * (n - T.card) + T.card * m i = m i * n := by
        rw [mul_comm T.card, ← mul_add, Nat.sub_add_cancel hTn]
      change m i * (n - T.card) ≤ _
      lia

/-- The value of a bundle if the value of every good in the bundle is `p` or `q`. -/
theorem bundleValue_eq_of_two_values {v : α → ℝ} {A : Set α} (hA : A.Finite) {p q : ℝ}
    (h : ∀ g ∈ A, v g = p ∨ v g = q) :
    bundleValue v A = p * A.ncard + (q - p) * (A ∩ {g | v g = q}).ncard := by
  have h1 := bundleValue_eq_add_mul v hA (S := {g | v g = q}) (c := q) fun _ h => h
  have h2 := bundleValue_eq_add_mul v (hA.sdiff (t := {g | v g = q})) (S := {g | v g = p})
    (c := p) fun _ h => h
  have h3 : (A \ {g | v g = q}) \ {g | v g = p} = ∅ := by
    ext g
    simp only [mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    have := h g
    tauto
  have h4 : (A \ {g | v g = q}) ∩ {g | v g = p} = A \ {g | v g = q} := by
    have := sdiff_union_inter (A \ {g | v g = q}) {g | v g = p}
    rwa [h3, empty_union] at this
  have h5 : ((A ∩ {g | v g = q}).ncard : ℝ) + (A \ {g | v g = q}).ncard = A.ncard := by
    exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard A {g | v g = q} hA
  have h0 : bundleValue v ∅ = 0 := finsum_mem_empty
  rw [h3, h4, h0] at h2
  rw [h1, h2, ← h5]
  ring

/-- **The maximin share for two values.** If the additive valuation `v` has only the values `p ≤ q`
on the goods in `U`, then the maximin share is `p r + (q - p) ⌊k / n⌋`, where `r` is the number of
elements of a basis, `n` is the number of agents and `k` is the number of goods of value `q`. -/
theorem IsBasePartition.maximinShare_eq [Fintype ι] [Nonempty ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : α → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hv : ∀ g ∈ U, v g = p ∨ v g = q) (i₀ : ι) :
    maximinShare ι M U v = p * (B i₀).ncard +
      (q - p) * (({g | v g = q} ∩ U).ncard / Fintype.card ι : ℕ) := by
  have hval {A : ι → Set α} (hA : IsBasePartition M U A) (i : ι) : bundleValue v (A i) =
      p * (B i₀).ncard + (q - p) * (A i ∩ {g | v g = q}).ncard := by
    rw [bundleValue_eq_of_two_values (hA.isBase i).finite fun g hg => hv g (hA.subset i hg),
      (hA.isBase i).ncard_eq_ncard_of_isBase (h.isBase i₀)]
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, h1⟩ := h.exists_maximinShare_le_bundleValue v
    obtain ⟨i, hi⟩ := hA.exists_ncard_inter_le_div {g | v g = q}
    refine (h1 i).trans ?_
    rw [hval hA]
    gcongr
  · obtain ⟨A, hA, h1⟩ := h.exists_forall_div_le_ncard_inter {g | v g = q}
    refine hA.le_maximinShare fun i => ?_
    rw [hval hA]
    gcongr
    exact h1 i

/-- **The maximin share for binary valuations.** If `U` is the disjoint union of `n` bases, `n ≥ 1`,
and the additive valuation `v` has values in `{0, 1}` on `U`, then the maximin share is
`⌊v(U) / n⌋`. Corollary 1.11 of arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem IsBasePartition.maximinShare_eq_floor [Fintype ι] [Nonempty ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : α → ℝ} (hv : ∀ g ∈ U, v g = 0 ∨ v g = 1) :
    maximinShare ι M U v = ⌊bundleValue v U / Fintype.card ι⌋ := by
  rw [h.maximinShare_eq zero_le_one hv (Classical.arbitrary ι),
    bundleValue_eq_of_two_values h.finite_ground hv, inter_comm U]
  simp only [zero_mul, zero_add, sub_zero, one_mul]
  rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
  norm_cast

/-- **Maximin share allocations for two values.** Suppose that `U` is the disjoint union of bases of
a matroid that are indexed by the agents, and that the agents have additive valuations, possibly
different ones, each of which takes at most two values on the goods in `U`. Then there is a feasible
allocation such that every agent receives a bundle that has at least the value of the agent's
maximin share. Theorem 1.12 of arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem IsBasePartition.exists_maximinShare_le [Finite ι] [M.RankFinite]
    (h : IsBasePartition M U B) {v : ι → α → ℝ} {p q : ι → ℝ}
    (hv : ∀ i, ∀ g ∈ U, v i g = p i ∨ v i g = q i) :
    ∃ A : ι → Set α, IsBasePartition M U A ∧
      ∀ i, maximinShare ι M U (v i) ≤ bundleValue (v i) (A i) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨A, hA, h1⟩ := IsBasePartition.exists_forall_div_le _ rfl h
    fun i => {g | v i g = max (p i) (q i)}
  refine ⟨A, hA, fun i => ?_⟩
  have : Nonempty ι := ⟨i⟩
  have hv' (g : α) (hg : g ∈ U) : v i g = min (p i) (q i) ∨ v i g = max (p i) (q i) := by
    rcases le_total (p i) (q i) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h2]
      exact hv i g hg
    · rw [min_eq_right h2, max_eq_left h2]
      exact (hv i g hg).symm
  rw [hA.maximinShare_eq min_le_max hv' i,
    bundleValue_eq_of_two_values (hA.isBase i).finite fun g hg => hv' g (hA.subset i hg)]
  gcongr
  · exact sub_nonneg.mpr min_le_max
  · exact h1 i

end EquitableBases

end TopComb

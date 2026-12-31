import RandomThresholds.AdaptiveMerger

/-!
# Actual strict-merger exceptional-label mass

All candidate witnesses are tagged by size and positive surplus before any
random sample or adaptive partition is selected. This avoids double-counting
issues and proves the expected original-label mass bound directly from the
sharp-base encoding count.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped Classical
namespace RandomThresholds

/-- Rooted/unrooted weight identity without a common candidate size. -/
theorem rootCandidateWeight_sum_variable {V ι κ : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (F : Finset κ) (C : κ → TestedCandidate V ι) :
    ∑ v : V, rootCandidateWeight p F C v =
      ∑ x ∈ F, ((C x).labels.card : ℝ)*(p : ℝ)^(C x).tests.card := by
  unfold rootCandidateWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

/-- Distinct size/surplus buckets are tagged before union. -/
def taggedCandidateFamily {κ : Type*} (S K : ℕ) (F : ℕ → ℕ → Finset κ) :
    Finset (ℕ × ℕ × κ) :=
  (range S).biUnion (fun i => (range K).biUnion (fun j =>
    (F i j).map ⟨fun w => (i,j,w),fun _ _ h => congrArg (Prod.snd ∘ Prod.snd) h⟩))

/-- The tag makes each bucket disjoint, so the total weighted count is the
exact iterated sum over size and surplus. -/
theorem taggedCandidateFamily_sum {κ : Type*} (S K : ℕ) (F : ℕ → ℕ → Finset κ)
    (g : ℕ × ℕ × κ → ℝ) :
    ∑ x ∈ taggedCandidateFamily S K F, g x =
      ∑ i ∈ range S, ∑ j ∈ range K, ∑ w ∈ F i j, g (i,j,w) := by
  unfold taggedCandidateFamily
  have hout : (↑(range S) : Set ℕ).PairwiseDisjoint (fun i =>
      (range K).biUnion (fun j => (F i j).map
        ⟨fun w => (i,j,w),fun _ _ h => congrArg (Prod.snd ∘ Prod.snd) h⟩)) := by
    intro i _ i' _ hine
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    obtain ⟨j',_,hj'⟩ := mem_biUnion.mp hx'
    obtain ⟨w,_,hw⟩ := mem_map.mp hj
    obtain ⟨w',_,hw'⟩ := mem_map.mp hj'
    exact hine (congrArg Prod.fst (hw.trans hw'.symm))
  rw [Finset.sum_biUnion hout]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : (↑(range K) : Set ℕ).PairwiseDisjoint (fun j =>
        (F i j).map ⟨fun w => (i,j,w),fun _ _ h => congrArg (Prod.snd ∘ Prod.snd) h⟩) := by
    intro j _ j' _ hjne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w,_,hw⟩ := mem_map.mp hx
    obtain ⟨w',_,hw'⟩ := mem_map.mp hx'
    exact hjne (congrArg (Prod.fst ∘ Prod.snd) (hw.trans hw'.symm))
  rw [Finset.sum_biUnion hin]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_map _ _ _

/-- Shifted polynomial-geometric sum bound over all possible nonsingleton sizes. -/
theorem shifted_weighted_geometric_bound {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℕ,
      (∑ i ∈ range S, (i+2 : ℝ)^k*r^(i+1)) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := weighted_geometric_bound hr.le hr1 k
  refine ⟨C/r,div_nonneg hC hr.le,?_⟩
  intro S
  apply (le_div_iff₀ hr).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ range S, (i+2 : ℝ)^k*r^(i+2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_succ]
    _ ≤ ∑ i ∈ range (2+S), (i : ℝ)^k*r^i := by
      rw [Finset.sum_range_add]
      have hh : 0 ≤ ∑ i ∈ range 2, (i : ℝ)^k*r^i := by positivity
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.add_comm 2] using
        (le_add_of_nonneg_left hh : (∑ i ∈ range S, ((2+i : ℕ) : ℝ)^k*r^(2+i)) ≤ _)
    _ ≤ _ := hbound _

/-- Exact expected-count sum expressed as p-to-the-number-of-tests. -/
theorem strict_merger_weight_count {ι κ : Type*} (u : Set ι)
    {d n : ℕ} {c ν A : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    (s b K : ℕ) (F : ℕ → Finset κ) (T : κ → Finset ι)
    (hT : ∀ j < K, ∀ w ∈ F j, (↑(T w) : Set ι) ⊆ u)
    (hcard : ∀ j < K, ∀ w ∈ F j, d*s+b+j ≤ (T w).card)
    (hcount : ∀ j < K, ((F j).card : ℝ) ≤ (n : ℝ)^(s+1)*ν^s*A^(b+j))
    (ht : A*(scaledParam d c n : ℝ) ≤ 1/2) :
    (∑ j ∈ range K, ∑ w ∈ F j, (scaledParam d c n : ℝ)^(T w).card) ≤
      2*(n : ℝ)*(ν*c^d)^s*(A*(scaledParam d c n : ℝ))^b := by
  have h := strict_merger_expected_count u hd hn hc hc1 hν hA s b K F T hT hcard hcount ht
  have heq : ∑ j ∈ range K, ∑ w ∈ F j, (setBernoulli u (scaledParam d c n)).real (testEvent (T w)) =
      ∑ j ∈ range K, ∑ w ∈ F j, (scaledParam d c n : ℝ)^(T w).card :=
    Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w hw =>
      real_testEvent u _ _ (hT j (mem_range.mp hj) w hw)
  rw [heq] at h
  exact h


/-- Variant with a genuinely surplus-indexed certificate list. Different buckets
may use different actual tests even when their untagged local index coincides. -/
theorem strict_merger_weight_count_dep {ι κ : Type*} (u : Set ι)
    {d n : ℕ} {c ν A : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    (s b K : ℕ) (F : ℕ → Finset κ) (T : ℕ → κ → Finset ι)
    (hT : ∀ j < K, ∀ w ∈ F j, (↑(T j w) : Set ι) ⊆ u)
    (hcard : ∀ j < K, ∀ w ∈ F j, d*s+b+j ≤ (T j w).card)
    (hcount : ∀ j < K, ((F j).card : ℝ) ≤ (n : ℝ)^(s+1)*ν^s*A^(b+j))
    (ht : A*(scaledParam d c n : ℝ) ≤ 1/2) :
    (∑ j ∈ range K, ∑ w ∈ F j, (scaledParam d c n : ℝ)^(T j w).card) ≤
      2*(n : ℝ)*(ν*c^d)^s*(A*(scaledParam d c n : ℝ))^b := by
  let F' (j : ℕ) := (F j).map ⟨fun w => (j,w),fun _ _ h => congrArg Prod.snd h⟩
  let T' (w : ℕ×κ) := T w.1 w.2
  have hT' : ∀ j < K, ∀ w ∈ F' j, (↑(T' w) : Set ι) ⊆ u := by
    intro j hj w hw
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
    exact hT j hj x hx
  have hc' : ∀ j < K, ∀ w ∈ F' j, d*s+b+j ≤ (T' w).card := by
    intro j hj w hw
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
    exact hcard j hj x hx
  have hcount' : ∀ j < K, ((F' j).card : ℝ) ≤ (n : ℝ)^(s+1)*ν^s*A^(b+j) := by
    intro j hj
    simpa [F'] using hcount j hj
  have h := strict_merger_weight_count u hd hn hc hc1 hν hA s b K F' T' hT' hc' hcount' ht
  have he : (∑ j ∈ range K, ∑ w ∈ F' j, (scaledParam d c n : ℝ)^(T' w).card) =
      ∑ j ∈ range K, ∑ w ∈ F j, (scaledParam d c n : ℝ)^(T j w).card := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F'
    rw [Finset.sum_map]
    rfl
  rw [he] at h
  exact h

/-- Given the sharp local encoding count with polynomial per-surplus overhead,
the normalized expected original-label mass of every small nonsingleton
candidate tends to zero. This is the actual input hmass of the adaptive
terminal-merger theorem. The buckets are s=i+2 original labels and H=b+j
genuinely extra tests. -/
theorem tagged_candidate_mass_vanish {ι κ : ℕ → Type*} {d b k : ℕ}
    {c ν A : ℝ} (hd : 0 < d) (hb : 0 < b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hν : 0 ≤ ν) (hA : 0 ≤ A) (hr : 0 < ν*c^d) (hr1 : ν*c^d < 1)
    (u : ∀ n, Set (ι n)) (S K : ℕ → ℕ)
    (F : ∀ n, ℕ → ℕ → Finset (κ n))
    (C : ∀ n, ℕ → ℕ → κ n → TestedCandidate (Fin n) (ι n))
    (hT : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ∀ w ∈ F n i j,
      (↑(C n i j w).tests : Set (ι n)) ⊆ u n)
    (hsize : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ∀ w ∈ F n i j,
      (C n i j w).labels.card=i+2)
    (hcard : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ∀ w ∈ F n i j,
      d*(i+1)+b+j ≤ (C n i j w).tests.card)
    (hcount : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ((F n i j).card : ℝ) ≤
      (n : ℝ)^(i+2)*ν^(i+1)*(A*(i+2 : ℝ)^k)^(b+j))
    (huniform : ∀ᶠ n in atTop, ∀ i < S n,
      A*(i+2 : ℝ)^k*(scaledParam d c n : ℝ) ≤ 1/2) :
    Tendsto (fun n : ℕ =>
      (∑ v : Fin n, rootCandidateWeight (scaledParam d c n)
        (taggedCandidateFamily (S n) (K n) (F n)) (fun w => C n w.1 w.2.1 w.2.2) v) /
        (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBbound⟩ := shifted_weighted_geometric_bound hr hr1 (k*b+1)
  have hp : Tendsto (fun n : ℕ => (scaledParam d c n : ℝ)) atTop (𝓝 0) := by
    simpa using polylog_scaledParam_tends_zero hd hc.le hc1 0
  have hlim : Tendsto (fun n : ℕ => 2*A^b*B*(scaledParam d c n : ℝ)^b) atTop (𝓝 0) := by
    have hh := (hp.pow b).const_mul (2*A^b*B)
    simpa [zero_pow (ne_of_gt hb)] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (Finset.sum_nonneg fun v _ => by
        unfold rootCandidateWeight
        exact Finset.sum_nonneg fun w _ => by
          split_ifs
          · exact pow_nonneg (scaledParam d c n).property.1 _
          · exact le_rfl)
      (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 1,hT,hsize,hcard,hcount,huniform] with n hn hTn hsn hcn hcountn hun
  let p := scaledParam d c n
  have hn0 : (0 : ℝ) < n := by positivity
  rw [rootCandidateWeight_sum_variable,taggedCandidateFamily_sum]
  have hpoint : ∀ i < S n, (∑ j ∈ range (K n), ∑ w ∈ F n i j,
      ((C n i j w).labels.card : ℝ)*(p : ℝ)^(C n i j w).tests.card) ≤
      (i+2 : ℝ)*(2*(n : ℝ)*(ν*c^d)^(i+1)*(A*(i+2 : ℝ)^k*(p : ℝ))^b) := by
    intro i hi
    have hc' := strict_merger_weight_count_dep (u n) hd hn hc.le hc1 hν
      (mul_nonneg hA (pow_nonneg (by positivity) k)) (i+1) b (K n) (F n i)
      (fun j w => (C n i j w).tests) (hTn i hi) (hcn i hi) (hcountn i hi) (hun i hi)
    calc
      _ = (i+2 : ℝ)*(∑ j ∈ range (K n), ∑ w ∈ F n i j, (p : ℝ)^(C n i j w).tests.card) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w hw => ?_
        rw [hsn i hi j (mem_range.mp hj) w hw,Nat.cast_add,Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)
  have htot := Finset.sum_le_sum (fun i hi => hpoint i (mem_range.mp hi))
  calc
    _ ≤ (∑ i ∈ range (S n), (i+2 : ℝ)*(2*(n : ℝ)*(ν*c^d)^(i+1)*(A*(i+2 : ℝ)^k*(p : ℝ))^b))/(n : ℝ) :=
      div_le_div_of_nonneg_right htot hn0.le
    _ = ∑ i ∈ range (S n),
        (2*A^b*(p : ℝ)^b)*((i+2 : ℝ)^(k*b+1)*(ν*c^d)^(i+1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow (A*(i+2:ℝ)^k) (p:ℝ), mul_pow A ((i+2:ℝ)^k),
        pow_succ (i+2:ℝ) (k*b),pow_mul (i+2:ℝ) k b]
      field_simp [hn0.ne']
    _ = (2*A^b*(p : ℝ)^b)*(∑ i ∈ range (S n), (i+2 : ℝ)^(k*b+1)*(ν*c^d)^(i+1)) := by
      rw [Finset.mul_sum]
    _ ≤ (2*A^b*(p : ℝ)^b)*B := mul_le_mul_of_nonneg_left (hBbound (S n))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hA _)) (pow_nonneg p.2.1 _))
    _ = _ := by ring

/-- General version with a varying subpolynomial positional factor A_n, whose
product with p tends to zero. This includes the exact FLAG quasi-polylog factor. -/
theorem tagged_candidate_mass_vanish_general {ι κ : ℕ → Type*} {d b k : ℕ}
    {c ν : ℝ} (hd : 0 < d) (hb : 0 < b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hν : 0 ≤ ν) (A : ℕ → ℝ) (hA0 : ∀ᶠ n in atTop, 0 ≤ A n)
    (hAp : Tendsto (fun n => A n*(scaledParam d c n : ℝ)) atTop (𝓝 0))
    (hr : 0 < ν*c^d) (hr1 : ν*c^d < 1)
    (u : ∀ n, Set (ι n)) (S K : ℕ → ℕ)
    (F : ∀ n, ℕ → ℕ → Finset (κ n))
    (C : ∀ n, ℕ → ℕ → κ n → TestedCandidate (Fin n) (ι n))
    (hT : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ∀ w ∈ F n i j,
      (↑(C n i j w).tests : Set (ι n)) ⊆ u n)
    (hsize : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ∀ w ∈ F n i j,
      (C n i j w).labels.card=i+2)
    (hcard : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ∀ w ∈ F n i j,
      d*(i+1)+b+j ≤ (C n i j w).tests.card)
    (hcount : ∀ᶠ n in atTop, ∀ i < S n, ∀ j < K n, ((F n i j).card : ℝ) ≤
      (n : ℝ)^(i+2)*ν^(i+1)*(A n*(i+2 : ℝ)^k)^(b+j))
    (huniform : ∀ᶠ n in atTop, ∀ i < S n,
      A n*(i+2 : ℝ)^k*(scaledParam d c n : ℝ) ≤ 1/2) :
    Tendsto (fun n : ℕ =>
      (∑ v : Fin n, rootCandidateWeight (scaledParam d c n)
        (taggedCandidateFamily (S n) (K n) (F n)) (fun w => C n w.1 w.2.1 w.2.2) v) /
        (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBbound⟩ := shifted_weighted_geometric_bound hr hr1 (k*b+1)
  have hlim : Tendsto (fun n : ℕ => 2*B*(A n*(scaledParam d c n : ℝ))^b) atTop (𝓝 0) := by
    have hh := (hAp.pow b).const_mul (2*B)
    simpa [zero_pow (ne_of_gt hb)] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (Finset.sum_nonneg fun v _ => by
        unfold rootCandidateWeight
        exact Finset.sum_nonneg fun w _ => by
          split_ifs
          · exact pow_nonneg (scaledParam d c n).property.1 _
          · exact le_rfl)
      (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 1,hA0,hT,hsize,hcard,hcount,huniform] with n hn hAn hTn hsn hcn hcountn hun
  let p := scaledParam d c n
  have hn0 : (0 : ℝ) < n := by positivity
  rw [rootCandidateWeight_sum_variable,taggedCandidateFamily_sum]
  have hpoint : ∀ i < S n, (∑ j ∈ range (K n), ∑ w ∈ F n i j,
      ((C n i j w).labels.card : ℝ)*(p : ℝ)^(C n i j w).tests.card) ≤
      (i+2 : ℝ)*(2*(n : ℝ)*(ν*c^d)^(i+1)*(A n*(i+2 : ℝ)^k*(p : ℝ))^b) := by
    intro i hi
    have hc' := strict_merger_weight_count_dep (u n) hd hn hc.le hc1 hν
      (mul_nonneg hAn (pow_nonneg (by positivity) k)) (i+1) b (K n) (F n i)
      (fun j w => (C n i j w).tests) (hTn i hi) (hcn i hi) (hcountn i hi) (hun i hi)
    calc
      _ = (i+2 : ℝ)*(∑ j ∈ range (K n), ∑ w ∈ F n i j, (p : ℝ)^(C n i j w).tests.card) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w hw => ?_
        rw [hsn i hi j (mem_range.mp hj) w hw,Nat.cast_add,Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)
  have htot := Finset.sum_le_sum (fun i hi => hpoint i (mem_range.mp hi))
  calc
    _ ≤ (∑ i ∈ range (S n), (i+2 : ℝ)*(2*(n : ℝ)*(ν*c^d)^(i+1)*(A n*(i+2 : ℝ)^k*(p : ℝ))^b))/(n : ℝ) :=
      div_le_div_of_nonneg_right htot hn0.le
    _ = ∑ i ∈ range (S n),
        (2*(A n*(p : ℝ))^b)*((i+2 : ℝ)^(k*b+1)*(ν*c^d)^(i+1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow (A n*(i+2:ℝ)^k) (p:ℝ), mul_pow (A n) ((i+2:ℝ)^k), mul_pow (A n) (p:ℝ),
        pow_succ (i+2:ℝ) (k*b),pow_mul (i+2:ℝ) k b]
      field_simp [hn0.ne']
    _ = (2*(A n*(p : ℝ))^b)*(∑ i ∈ range (S n), (i+2 : ℝ)^(k*b+1)*(ν*c^d)^(i+1)) := by
      rw [Finset.mul_sum]
    _ ≤ (2*(A n*(p : ℝ))^b)*B := mul_le_mul_of_nonneg_left (hBbound (S n))
      (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg hAn p.2.1) _))
    _ = _ := by ring

end RandomThresholds

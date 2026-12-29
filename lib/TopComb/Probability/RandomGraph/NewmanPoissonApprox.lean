module

public import TopComb.Probability.RandomGraph.Janson
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # A finite dependency estimate for edge-event counts

For events asserting presence of a specified edge set, disjoint read sets
are independent. For a count `X`, deleting the neighbors of event `i`
gives a count independent of its indicator. The two changes of a bounded
test function cost respectively the sum of neighboring joint probabilities
and the sum of products of neighboring marginal probabilities. This gives
the point-mass recurrence used to identify the Poisson limit, without an
assumed factorial-moment theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology SimpleGraph Finset unitInterval
open scoped Classical

namespace TopComb.RandomGraph

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- The event that all prescribed pairs of a label are graph edges. -/
def graphEventPresent (A : ι → Finset (Sym2 V)) (i : ι) (G : SimpleGraph V) : Prop :=
  ∀ e ∈ A i, e ∈ G.edgeSet

/-- Its real-valued zero-one indicator. -/
def graphEventInd (A : ι → Finset (Sym2 V)) (i : ι) (G : SimpleGraph V) : ℝ :=
  if graphEventPresent A i G then 1 else 0

/-- The integral count of present events. -/
def graphEventCount (A : ι → Finset (Sym2 V)) (S : Finset ι) (G : SimpleGraph V) : ℕ :=
  (S.filter (fun i => graphEventPresent A i G)).card

/-- The neighborhood of an event: itself, and any event sharing a read pair. -/
def graphEventNeighborhood (A : ι → Finset (Sym2 V)) (S : Finset ι) (i : ι) : Finset ι :=
  S.filter fun j => j = i ∨ ¬ Disjoint (A i) (A j)

/-- Finite expectation on the actual binomial graph measure. -/
def graphExpectation (p : I) (f : SimpleGraph V → ℝ) : ℝ :=
  ∑ G : SimpleGraph V, bwt p G * f G

theorem graphExpectation_eq_integral (p : I) (f : SimpleGraph V → ℝ) :
    graphExpectation p f = ∫ G, f G ∂(G(V,p)) :=
  (integral_eq_sum_bwt p f).symm

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem graphEventInd_nonneg (A : ι → Finset (Sym2 V)) (i : ι) (G : SimpleGraph V) :
    0 ≤ graphEventInd A i G := by unfold graphEventInd; split <;> norm_num

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem graphEventCount_cast (A : ι → Finset (Sym2 V)) (S : Finset ι)
    (G : SimpleGraph V) :
    (graphEventCount A S G : ℝ) = ∑ i ∈ S, graphEventInd A i G := by
  unfold graphEventCount graphEventInd
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  split <;> norm_num

/-- Sum and scalar operations for finite expectation. -/
theorem graphExpectation_finset_sum {κ : Type} (p : I) (S : Finset κ)
    (f : κ → SimpleGraph V → ℝ) :
    graphExpectation p (fun G => ∑ i ∈ S, f i G) =
      ∑ i ∈ S, graphExpectation p (f i) := by
  unfold graphExpectation
  simp only [mul_sum]
  exact sum_comm

theorem graphExpectation_const_mul (p : I) (c : ℝ) (f : SimpleGraph V → ℝ) :
    graphExpectation p (fun G => c*f G) = c*graphExpectation p f := by
  unfold graphExpectation
  rw [mul_sum]
  apply sum_congr rfl
  intro G hG
  ring

theorem graphExpectation_abs_sub_le (p : I) {f g h : SimpleGraph V → ℝ}
    (hle : ∀ G, |f G-g G| ≤ h G) :
    |graphExpectation p f - graphExpectation p g| ≤ graphExpectation p h := by
  unfold graphExpectation
  rw [← sum_sub_distrib]
  calc |∑ G : SimpleGraph V, (bwt p G*f G-bwt p G*g G)| ≤
      ∑ G : SimpleGraph V, |bwt p G*f G-bwt p G*g G| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ G : SimpleGraph V, bwt p G*h G := by
      apply sum_le_sum
      intro G hG
      rw [← mul_sub,abs_mul,abs_of_nonneg (bwt_nonneg p G)]
      exact mul_le_mul_of_nonneg_left (hle G) (bwt_nonneg p G)

omit [DecidableEq ι] in
theorem graphExpectation_ind (p : I) (A : ι → Finset (Sym2 V)) (i : ι)
    (hA : ∀ e ∈ A i, ¬ e.IsDiag) :
    graphExpectation p (graphEventInd A i) = (p : ℝ)^(A i).card := by
  rw [← real_forall_mem_edgeSet p hA,real_eq_sum_bwt]
  apply sum_congr rfl
  intro G hG
  by_cases h : graphEventPresent A i G
  · simp [graphEventInd,h,Set.indicator_of_mem (show G ∈
      {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from h)]
  · simp [graphEventInd,h,Set.indicator_of_notMem (show G ∉
      {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from h)]

omit [DecidableEq ι] in
theorem graphExpectation_ind_mul (p : I) (A : ι → Finset (Sym2 V)) (i j : ι)
    (hAi : ∀ e ∈ A i, ¬ e.IsDiag) (hAj : ∀ e ∈ A j, ¬ e.IsDiag) :
    graphExpectation p (fun G => graphEventInd A i G*graphEventInd A j G) =
      (p : ℝ)^(A i ∪ A j).card := by
  rw [← real_forall_mem_edgeSet p (fun e he => (mem_union.1 he).elim (hAi e) (hAj e)),
    real_eq_sum_bwt]
  apply sum_congr rfl
  intro G hG
  have h : G ∈ {G : SimpleGraph V | ∀ e ∈ A i ∪ A j, e ∈ G.edgeSet} ↔
      graphEventPresent A i G ∧ graphEventPresent A j G := by
    constructor
    · intro h
      exact ⟨fun e he => h e (mem_union_left _ he),fun e he => h e (mem_union_right _ he)⟩
    · intro hh e he
      exact (mem_union.1 he).elim (hh.1 e) (hh.2 e)
  by_cases hi : graphEventPresent A i G
  · by_cases hj : graphEventPresent A j G
    · rw [Set.indicator_of_mem (h.2 ⟨hi,hj⟩)]
      simp [graphEventInd,hi,hj]
    · rw [Set.indicator_of_notMem (fun hh => hj (h.1 hh).2)]
      simp [graphEventInd,hi,hj]
  · rw [Set.indicator_of_notMem (fun hh => hi (h.1 hh).1)]
    simp [graphEventInd,hi]

omit [Fintype V] [DecidableEq V] in
/-- If all neighbors are absent, deleting them does not change the count. -/
theorem graphEventCount_sdiff_eq {A : ι → Finset (Sym2 V)} {S N : Finset ι}
    (G : SimpleGraph V) (hN : ∀ j ∈ N, ¬ graphEventPresent A j G) :
    graphEventCount A S G = graphEventCount A (S \ N) G := by
  unfold graphEventCount
  congr 1
  ext j
  simp only [mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨hj,hp⟩
    exact ⟨⟨hj,fun hn => hN j hn hp⟩,hp⟩
  · rintro ⟨⟨hj,_⟩,hp⟩
    exact ⟨hj,hp⟩

omit [Fintype V] [DecidableEq V] in
/-- If exactly the distinguished neighbor is present, deleting the
neighborhood drops the count by one. -/
theorem graphEventCount_sdiff_eq_add_one {A : ι → Finset (Sym2 V)} {S N : Finset ι}
    (G : SimpleGraph V) {i : ι} (hi : i ∈ N) (hiS : i ∈ S)
    (hp : graphEventPresent A i G) (hN : ∀ j ∈ N.erase i, ¬ graphEventPresent A j G) :
    graphEventCount A S G = graphEventCount A (S \ N) G+1 := by
  unfold graphEventCount
  have heq : S.filter (fun j => graphEventPresent A j G) =
      insert i ((S \ N).filter (fun j => graphEventPresent A j G)) := by
    ext j
    simp only [mem_filter,Finset.mem_sdiff,mem_insert]
    constructor
    · rintro ⟨hj,hpj⟩
      by_cases hjN : j ∈ N
      · left
        by_contra hji
        exact hN j (mem_erase.2 ⟨hji,hjN⟩) hpj
      · exact Or.inr ⟨⟨hj,hjN⟩,hpj⟩
    · rintro (rfl | ⟨⟨hj,_⟩,hpj⟩)
      · exact ⟨hiS,hp⟩
      · exact ⟨hj,hpj⟩
  rw [heq,card_insert_of_notMem]
  intro h
  exact (mem_sdiff.1 (mem_filter.1 h).1).2 hi

omit [Fintype V] [DecidableEq V] in
/-- Pointwise charge for deleting all neighbors. -/
theorem graphEventCount_delete_bound {A : ι → Finset (Sym2 V)} {S N : Finset ι}
    (G : SimpleGraph V) (f : ℕ → ℝ) (hf : ∀ x y, |f x-f y| ≤ 1) :
    |f (graphEventCount A (S \ N) G+1)-f (graphEventCount A S G+1)| ≤
      ∑ j ∈ N, graphEventInd A j G := by
  by_cases hN : ∃ j ∈ N, graphEventPresent A j G
  · obtain ⟨j,hj,hp⟩ := hN
    calc |f (graphEventCount A (S \ N) G+1)-f (graphEventCount A S G+1)| ≤ 1 := hf _ _
      _ = graphEventInd A j G := by simp [graphEventInd,hp]
      _ ≤ ∑ l ∈ N, graphEventInd A l G := single_le_sum
        (fun l _ => graphEventInd_nonneg A l G) hj
  · push Not at hN
    rw [← graphEventCount_sdiff_eq (S := S) G hN,sub_self,abs_zero]
    exact sum_nonneg fun j _ => graphEventInd_nonneg A j G

omit [Fintype V] [DecidableEq V] in
/-- Pointwise charge for deleting all neighbors except a present
distinguished event. -/
theorem graphEventCount_delete_ind_bound {A : ι → Finset (Sym2 V)} {S N : Finset ι}
    (G : SimpleGraph V) {i : ι} (hi : i ∈ N) (hiS : i ∈ S)
    (f : ℕ → ℝ) (hf : ∀ x y, |f x-f y| ≤ 1) :
    |graphEventInd A i G*f (graphEventCount A S G) -
      graphEventInd A i G*f (graphEventCount A (S \ N) G+1)| ≤
      ∑ j ∈ N.erase i, graphEventInd A i G*graphEventInd A j G := by
  by_cases hp : graphEventPresent A i G
  · simp only [graphEventInd,ite_eq_left hp,one_mul]
    by_cases hN : ∃ j ∈ N.erase i, graphEventPresent A j G
    · obtain ⟨j,hj,hpj⟩ := hN
      calc |f (graphEventCount A S G)-f (graphEventCount A (S \ N) G+1)| ≤ 1 := hf _ _
        _ = (if graphEventPresent A j G then (1:ℝ) else 0) := by simp [hpj]
        _ ≤ ∑ l ∈ N.erase i, if graphEventPresent A l G then (1:ℝ) else 0 :=
          single_le_sum (fun l _ => graphEventInd_nonneg A l G) hj
    · push Not at hN
      rw [graphEventCount_sdiff_eq_add_one G hi hiS hp hN,sub_self,abs_zero]
      exact sum_nonneg fun j _ => graphEventInd_nonneg A j G
  · simp [graphEventInd,hp]

omit [Fintype V] in
/-- The remaining count reads no specified edge of the distinguished event. -/
theorem graphEventCount_outside_congr {A : ι → Finset (Sym2 V)} {S : Finset ι}
    {i : ι} {G G' : SimpleGraph V}
    (h : G.edgeSet \ ↑(A i) = G'.edgeSet \ ↑(A i)) :
    graphEventCount A (S \ graphEventNeighborhood A S i) G =
      graphEventCount A (S \ graphEventNeighborhood A S i) G' := by
  unfold graphEventCount
  congr 1
  ext j
  simp only [mem_filter]
  by_cases hj : j ∈ S \ graphEventNeighborhood A S i
  · simp only [hj,true_and]
    have hdisj : Disjoint (A i) (A j) := by
      by_contra hd
      exact (mem_sdiff.1 hj).2 (mem_filter.2 ⟨(mem_sdiff.1 hj).1,Or.inr hd⟩)
    have hdisj' : ∀ e ∈ A j, e ∉ A i := by
      intro e he hi
      exact Finset.disjoint_left.1 hdisj hi he
    constructor <;> intro hh e he
    · have hmem : e ∈ G.edgeSet \ ↑(A i) := ⟨hh e he,hdisj' e he⟩
      rw [h] at hmem
      exact hmem.1
    · have hmem : e ∈ G'.edgeSet \ ↑(A i) := ⟨hh e he,hdisj' e he⟩
      rw [← h] at hmem
      exact hmem.1
  · simp [hj]

theorem graphExpectation_ind_outside (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι)
    (i : ι) (hA : ∀ e ∈ A i, ¬ e.IsDiag) (f : ℕ → ℝ) :
    graphExpectation p
      (fun G => graphEventInd A i G*f (graphEventCount A (S \ graphEventNeighborhood A S i) G+1)) =
      (p : ℝ)^(A i).card *
      graphExpectation p (fun G => f (graphEventCount A (S \ graphEventNeighborhood A S i) G+1)) := by
  unfold graphExpectation
  rw [← sum_indicator_mul_eq_of_sdiff p hA (h := fun G =>
      f (graphEventCount A (S \ graphEventNeighborhood A S i) G+1))
      (fun G G' h => congrArg (fun x => f (x+1)) (graphEventCount_outside_congr h))]
  apply sum_congr rfl
  intro G hG
  by_cases h : graphEventPresent A i G
  · simp [graphEventInd,h,Set.indicator_of_mem (show G ∈
      {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from h)]
  · simp [graphEventInd,h,Set.indicator_of_notMem (show G ∉
      {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from h)]


/-- Total dependency error: intersecting-event joint probabilities plus
products of all neighboring marginals, including self-pairs. -/
def graphEventDependencyError (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι) : ℝ :=
  ∑ i ∈ S,
    ((∑ j ∈ (graphEventNeighborhood A S i).erase i, (p : ℝ)^(A i ∪ A j).card) +
    (p : ℝ)^(A i).card * ∑ j ∈ graphEventNeighborhood A S i, (p : ℝ)^(A j).card)

/-- The Stein-type finite expectation estimate. Only the oscillation of
the test function needs to be bounded by one. -/
theorem graphEvent_dependency_bound (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι)
    (hA : ∀ i ∈ S, ∀ e ∈ A i, ¬ e.IsDiag) (f : ℕ → ℝ)
    (hf : ∀ x y, |f x-f y| ≤ 1) :
    |graphExpectation p (fun G => (graphEventCount A S G : ℝ)*f (graphEventCount A S G))
      - evMean p A S * graphExpectation p (fun G => f (graphEventCount A S G+1))| ≤
      graphEventDependencyError p A S := by
  let X : SimpleGraph V → ℕ := graphEventCount A S
  have hper (i : ι) (hi : i ∈ S) :
      |graphExpectation p (fun G => graphEventInd A i G*f (X G)) -
        (p : ℝ)^(A i).card * graphExpectation p (fun G => f (X G+1))| ≤
      (∑ j ∈ (graphEventNeighborhood A S i).erase i, (p : ℝ)^(A i ∪ A j).card) +
      (p : ℝ)^(A i).card * ∑ j ∈ graphEventNeighborhood A S i, (p : ℝ)^(A j).card := by
    let N := graphEventNeighborhood A S i
    let Y := graphEventCount A (S \ N)
    have hiN : i ∈ N := mem_filter.2 ⟨hi,Or.inl rfl⟩
    have hNS : N ⊆ S := filter_subset _ _
    have h1 := graphExpectation_abs_sub_le p
      (fun G => graphEventCount_delete_ind_bound (A := A) (S := S) (N := N) (i := i) G hiN hi f hf)
    rw [graphExpectation_finset_sum] at h1
    have h1' : ∑ j ∈ N.erase i,
        graphExpectation p (fun G => graphEventInd A i G*graphEventInd A j G) =
        ∑ j ∈ N.erase i, (p : ℝ)^(A i ∪ A j).card :=
      sum_congr rfl fun j hj => graphExpectation_ind_mul p A i j (hA i hi)
        (hA j (hNS (mem_erase.1 hj).2))
    rw [h1'] at h1
    have h2 := graphExpectation_abs_sub_le p
      (fun G => graphEventCount_delete_bound (A := A) (S := S) (N := N) G f hf)
    rw [graphExpectation_finset_sum] at h2
    have h2' : ∑ j ∈ N, graphExpectation p (graphEventInd A j) =
        ∑ j ∈ N, (p : ℝ)^(A j).card :=
      sum_congr rfl fun j hj => graphExpectation_ind p A j (hA j (hNS hj))
    rw [h2'] at h2
    have hind : graphExpectation p (fun G => graphEventInd A i G*f (Y G+1)) =
        (p : ℝ)^(A i).card * graphExpectation p (fun G => f (Y G+1)) :=
      graphExpectation_ind_outside p A S i (hA i hi) f
    change |graphExpectation p (fun G => graphEventInd A i G*f (X G)) -
      graphExpectation p (fun G => graphEventInd A i G*f (Y G+1))| ≤ _ at h1
    rw [hind] at h1
    calc |graphExpectation p (fun G => graphEventInd A i G*f (X G)) -
        (p : ℝ)^(A i).card * graphExpectation p (fun G => f (X G+1))|
        ≤ |graphExpectation p (fun G => graphEventInd A i G*f (X G)) -
            graphExpectation p (fun G => graphEventInd A i G*f (Y G+1))| +
          |graphExpectation p (fun G => graphEventInd A i G*f (Y G+1)) -
            (p : ℝ)^(A i).card * graphExpectation p (fun G => f (X G+1))| :=
          abs_sub_le _ _ _
      _ ≤ (∑ j ∈ N.erase i, (p : ℝ)^(A i ∪ A j).card) +
          (p : ℝ)^(A i).card * ∑ j ∈ N, (p : ℝ)^(A j).card := by
          rw [hind,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg p.2.1 _)]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg p.2.1 _))
  have hsum : graphExpectation p (fun G => (X G : ℝ)*f (X G)) =
      ∑ i ∈ S, graphExpectation p (fun G => graphEventInd A i G*f (X G)) := by
    rw [← graphExpectation_finset_sum]
    congr 1
    funext G
    rw [show (X G : ℝ) = ∑ i ∈ S, graphEventInd A i G from graphEventCount_cast A S G,
      sum_mul]
  change |graphExpectation p (fun G => (X G : ℝ)*f (X G)) -
    evMean p A S*graphExpectation p (fun G => f (X G+1))| ≤ _
  rw [hsum,evMean,sum_mul,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hper)

/-- The probability mass of the finite count, under the actual measure. -/
def graphCountMass (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι) (k : ℕ) : ℝ :=
  (G(V,p)).real {G | graphEventCount A S G = k}

omit [DecidableEq ι] in
theorem graphCountMass_eq_expectation (p : I) (A : ι → Finset (Sym2 V))
    (S : Finset ι) (k : ℕ) :
    graphCountMass p A S k =
      graphExpectation p (fun G => if graphEventCount A S G = k then 1 else 0) := by
  rw [graphCountMass,real_eq_sum_bwt]
  apply sum_congr rfl
  intro G hG
  by_cases h : graphEventCount A S G = k <;> simp [h]

/-- Approximate Poisson recurrence for every mass of the finite count. -/
theorem graphCountMass_recurrence (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι)
    (hA : ∀ i ∈ S, ∀ e ∈ A i, ¬ e.IsDiag) (k : ℕ) :
    |((k+1 : ℕ) : ℝ)*graphCountMass p A S (k+1) -
        evMean p A S*graphCountMass p A S k| ≤ graphEventDependencyError p A S := by
  let f : ℕ → ℝ := fun x => if x=k+1 then 1 else 0
  have hf (x y : ℕ) : |f x-f y| ≤ 1 := by
    dsimp [f]
    split <;> split <;> norm_num
  have hb := graphEvent_dependency_bound p A S hA f hf
  have hleft : graphExpectation p (fun G => (graphEventCount A S G : ℝ)*
      f (graphEventCount A S G)) =
      ((k+1 : ℕ) : ℝ)*graphCountMass p A S (k+1) := by
    rw [graphCountMass_eq_expectation,← graphExpectation_const_mul]
    congr 1
    funext G
    dsimp [f]
    by_cases h : graphEventCount A S G = k+1 <;> simp [h]
  have hright : graphExpectation p (fun G => f (graphEventCount A S G+1)) =
      graphCountMass p A S k := by
    rw [graphCountMass_eq_expectation]
    congr 1
    funext G
    simp [f]
  rw [hleft,hright] at hb
  exact hb


/-- Point-mass convergence from the approximate recurrence and tightness.
This is an ordinary real-sequence statement: no abstract Poisson
approximation theorem is assumed. -/
theorem tendsto_mass_of_poisson_recurrence {m : ℕ → ℕ → ℝ} {rate : ℝ}
    (hm : ∀ n k, 0 ≤ m n k ∧ m n k ≤ 1)
    (hrec : ∀ k : ℕ, Tendsto (fun n : ℕ =>
      ((k+1 : ℕ) : ℝ)*m n (k+1)-rate*m n k) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |(∑ k ∈ range K, m n k)-1| < ε) (k : ℕ) :
    Tendsto (fun n => m n k) atTop (𝓝 (Real.exp (-rate)*rate^k/k.factorial)) := by
  let a : ℕ → ℝ := fun j => rate^j/(j.factorial : ℝ)
  have hrel (j : ℕ) : Tendsto (fun n : ℕ => m n j-a j*m n 0) atTop (𝓝 0) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have h := ((hrec j).add (ih.const_mul rate)).div_const ((j+1 : ℕ) : ℝ)
      have hpos : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      convert h using 1
      · ext n
        dsimp [a]
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        field_simp
        ring
      · simp
  have hsum (K : ℕ) : Tendsto (fun n : ℕ => (∑ j ∈ range K, m n j)-
      (∑ j ∈ range K, a j)*m n 0) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (range K) (fun j _ => hrel j)
    simpa only [sum_sub_distrib,← sum_mul,sum_const_zero] using h
  have hseries : Tendsto (fun K : ℕ => ∑ j ∈ range K, a j) atTop (𝓝 (Real.exp rate)) := by
    simpa [a,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp rate).tendsto_sum_nat
  have hscaled : Tendsto (fun n : ℕ => Real.exp rate*m n 0-1) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε/3 := by positivity
    have hs := (Metric.tendsto_nhds.1 hseries) (ε/3) hε3
    obtain ⟨K,hK,hT⟩ := (hs.and (htight (ε/3) hε3)).exists
    have hd := (Metric.tendsto_nhds.1 (hsum K)) (ε/3) hε3
    filter_upwards [hT,hd] with n hnT hnD
    rw [Real.dist_eq,sub_zero] at hnD ⊢
    rw [Real.dist_eq] at hK
    have hbound : |Real.exp rate*m n 0-(∑ j ∈ range K,a j)*m n 0| < ε/3 := by
      rw [← sub_mul,abs_mul,abs_of_nonneg (hm n 0).1,abs_sub_comm]
      calc |(∑ j ∈ range K,a j)-Real.exp rate| * m n 0 ≤
          |(∑ j ∈ range K,a j)-Real.exp rate| * 1 :=
            mul_le_mul_of_nonneg_left (hm n 0).2 (abs_nonneg _)
        _ < ε/3 := by simpa using hK
    calc |Real.exp rate*m n 0-1| ≤
        |Real.exp rate*m n 0-(∑ j ∈ range K,a j)*m n 0| +
        |(∑ j ∈ range K,a j)*m n 0-1| := abs_sub_le _ _ _
      _ ≤ |Real.exp rate*m n 0-(∑ j ∈ range K,a j)*m n 0| +
          (|(∑ j ∈ range K,a j)*m n 0-(∑ j ∈ range K,m n j)| +
           |(∑ j ∈ range K,m n j)-1|) := add_le_add_right (abs_sub_le _ _ _) _
      _ < ε := by rw [abs_sub_comm ((∑ j ∈ range K,a j)*m n 0)]; linarith
  have hp : 0 < Real.exp rate := Real.exp_pos _
  have h0diff : Tendsto (fun n : ℕ => m n 0-Real.exp (-rate)) atTop (𝓝 0) := by
    have hh := hscaled.const_mul (Real.exp rate)⁻¹
    convert hh using 1
    · ext n
      rw [Real.exp_neg]
      field_simp
    · simp
  have h0 : Tendsto (fun n : ℕ => m n 0) atTop (𝓝 (Real.exp (-rate))) := by
    simpa using h0diff.add (tendsto_const_nhds (x := Real.exp (-rate)))
  have h := (hrel k).add (h0.const_mul (a k))
  convert h using 1
  · ext n
    ring
  · dsimp [a]
    ring_nf

/-- A vanishing error and convergence of the means give the recurrence
with the limiting mean, since all masses lie in the unit interval. -/
theorem tendsto_poisson_recurrence_of_error {m : ℕ → ℕ → ℝ} {mean error : ℕ → ℝ}
    {rate : ℝ} (hm : ∀ n k, 0 ≤ m n k ∧ m n k ≤ 1)
    (hmean : Tendsto mean atTop (𝓝 rate)) (herr : Tendsto error atTop (𝓝 0))
    (hrec : ∀ n k, |((k+1 : ℕ) : ℝ)*m n (k+1)-mean n*m n k| ≤ error n) (k : ℕ) :
    Tendsto (fun n : ℕ => ((k+1 : ℕ) : ℝ)*m n (k+1)-rate*m n k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => error n+|mean n-rate|) atTop (𝓝 0) := by
    simpa using herr.add ((hmean.sub (tendsto_const_nhds (x := rate))).abs)
  have habs : Tendsto (fun n : ℕ => |((k+1 : ℕ) : ℝ)*m n (k+1)-rate*m n k|)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => abs_nonneg _)
    refine Eventually.of_forall fun n => ?_
    calc |((k+1 : ℕ) : ℝ)*m n (k+1)-rate*m n k| ≤
        |((k+1 : ℕ) : ℝ)*m n (k+1)-mean n*m n k| +
        |mean n*m n k-rate*m n k| := abs_sub_le _ _ _
      _ ≤ error n + |mean n-rate| := by
        rw [← sub_mul,abs_mul,abs_of_nonneg (hm n k).1]
        exact add_le_add (hrec n k)
          (by simpa using mul_le_mul_of_nonneg_left (hm n k).2 (abs_nonneg (mean n-rate)))
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using habs)


omit [DecidableEq V] [DecidableEq ι] in
theorem graphCountMass_unitInterval (p : I) (A : ι → Finset (Sym2 V))
    (S : Finset ι) (k : ℕ) :
    0 ≤ graphCountMass p A S k ∧ graphCountMass p A S k ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

omit [DecidableEq ι] in
theorem graphCountMass_sum_range (p : I) (A : ι → Finset (Sym2 V))
    (S : Finset ι) (K : ℕ) :
    (∑ k ∈ range K, graphCountMass p A S k) =
      graphExpectation p (fun G => if graphEventCount A S G < K then 1 else 0) := by
  simp_rw [graphCountMass_eq_expectation]
  rw [← graphExpectation_finset_sum]
  congr 1
  funext G
  rw [sum_ite_eq]
  simp [mem_range]

omit [DecidableEq ι] in
theorem graphExpectation_count (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι)
    (hA : ∀ i ∈ S, ∀ e ∈ A i, ¬ e.IsDiag) :
    graphExpectation p (fun G => (graphEventCount A S G : ℝ)) = evMean p A S := by
  simp_rw [graphEventCount_cast, graphExpectation_finset_sum,evMean]
  exact sum_congr rfl fun i hi => graphExpectation_ind p A i (hA i hi)

omit [DecidableEq ι] in
/-- Markov's inequality expressed as a finite sum of count masses. -/
theorem graphCountMass_tight_bound (p : I) (A : ι → Finset (Sym2 V)) (S : Finset ι)
    (hA : ∀ i ∈ S, ∀ e ∈ A i, ¬ e.IsDiag) {K : ℕ} (hK : 0 < K) :
    |(∑ k ∈ range K, graphCountMass p A S k)-1| ≤ evMean p A S/(K : ℝ) := by
  have h1 : graphExpectation p (fun _ : SimpleGraph V => 1) = 1 := by
    simp [graphExpectation,sum_bwt]
  rw [graphCountMass_sum_range]
  have hb := graphExpectation_abs_sub_le p
    (f := fun G => if graphEventCount A S G < K then 1 else 0)
    (g := fun _ => 1) (h := fun G => (graphEventCount A S G : ℝ)/(K : ℝ))
    (fun G => by
      have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
      split
      · simp
        positivity
      · rename_i h
        norm_num
        apply (le_div_iff₀ hK').2
        simpa using (show (K : ℝ) ≤ (graphEventCount A S G : ℝ) by
          exact_mod_cast (Nat.le_of_not_gt h)))
  have hh : graphExpectation p (fun G => (graphEventCount A S G : ℝ)/(K : ℝ)) =
      evMean p A S/(K : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [show (fun G => (graphEventCount A S G : ℝ)*(K : ℝ)⁻¹) =
      (fun G => (K : ℝ)⁻¹*(graphEventCount A S G : ℝ)) from funext fun G => mul_comm _ _]
    rw [graphExpectation_const_mul,graphExpectation_count p A S hA,mul_comm]
  rw [h1] at hb
  exact hb.trans_eq hh

/-- Actual Poisson singleton-mass convergence for binomial graph edge
events, assuming only their means converge and the explicitly finite
dependency error vanishes. -/
theorem tendsto_graphCountMass_poisson {κ : ℕ → Type} [∀ n, DecidableEq (κ n)] {p : ℕ → I}
    (A : ∀ n, κ n → Finset (Sym2 (Fin n))) (S : ∀ n, Finset (κ n))
    (hA : ∀ n i, i ∈ S n → ∀ e ∈ A n i, ¬ e.IsDiag)
    {rate : ℝ} (hmean : Tendsto (fun n => evMean (p n) (A n) (S n)) atTop (𝓝 rate))
    (herr : Tendsto (fun n => graphEventDependencyError (p n) (A n) (S n)) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => graphCountMass (p n) (A n) (S n) k) atTop
      (𝓝 (Real.exp (-rate)*rate^k/k.factorial)) := by
  let m := fun n k => graphCountMass (p n) (A n) (S n) k
  have hm (n k : ℕ) : 0 ≤ m n k ∧ m n k ≤ 1 := graphCountMass_unitInterval _ _ _ _
  apply tendsto_mass_of_poisson_recurrence hm
    (tendsto_poisson_recurrence_of_error hm hmean herr (fun n k =>
      graphCountMass_recurrence (p n) (A n) (S n) (hA n) k)) _ k
  intro ε hε
  have hc : rate < |rate|+1 := by linarith [le_abs_self rate]
  have hB := hmean.eventually_lt_const hc
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((|rate|+1)/ε)] with K hK hK'
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  filter_upwards [hB] with n hn
  refine (graphCountMass_tight_bound (p n) (A n) (S n) (hA n) (by omega)).trans_lt ?_
  apply (div_lt_iff₀ hKpos).2
  exact hn.trans (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hK')

end TopComb.RandomGraph

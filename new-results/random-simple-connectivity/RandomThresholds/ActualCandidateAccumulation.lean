import RandomThresholds.ActualMergerTestBudget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι]

/-- Accumulate actual original tests through the true inductive merger
ancestry. Tests from distinct children are disjoint by locality, and top
tests cannot coincide with any child's tests because they cross classes.
The exact baseline d(s−1) and strict excess are thus paid by distinct
random coordinates. -/
theorem mergerCandidate_accumulate_tests
    (E : Finset (Finset V) → Prop) (allowed : ι → Prop) (support : ι → Finset V)
    (d k : ℕ) (hsupport : ∀ t,allowed t → (support t).Nonempty)
    (htop : ∀ F : Finset (Finset V), E F →
      ∃ T : Finset ι, (∀ t∈T,allowed t) ∧
        (∀ t∈T,support t⊆mergeUnion F ∧ ∀ A∈F,¬support t⊆A) ∧
        d*(F.card-1)+k ≤ T.card)
    {A : Finset V} (hA : MergerCandidate E A) :
    ∃ T : Finset ι, (∀ t∈T,allowed t) ∧ (∀ t∈T,support t⊆A) ∧
      d*(A.card-1) ≤ T.card ∧ (2≤A.card → d*(A.card-1)+k ≤ T.card) := by
  induction hA with
  | singleton v =>
    exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | combine F hF hdis hE hc ih =>
    obtain ⟨top,htAllowed,htLocal,htCount⟩ := htop F hE
    let tests (A : Finset V) : Finset ι := if h : A∈F then Classical.choose (ih A h) else ∅
    have htests (A : Finset V) (hA : A∈F) :
        (∀ t∈tests A,allowed t) ∧ (∀ t∈tests A,support t⊆A) ∧
          d*(A.card-1) ≤ (tests A).card ∧ (2≤A.card → d*(A.card-1)+k ≤ (tests A).card) := by
      simpa [tests,hA] using Classical.choose_spec (ih A hA)
    have hdChildren : (↑F : Set (Finset V)).PairwiseDisjoint tests := by
      intro A hA B hB hne
      change Disjoint (tests A) (tests B)
      rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨v,hv⟩ := hsupport t ((htests A hA).1 t ht)
      exact Finset.disjoint_left.mp (hdis hA hB hne)
        ((htests A hA).2.1 t ht hv) ((htests B hB).2.1 t ht' hv)
    let children := F.biUnion tests
    have hdTop : Disjoint children top := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨A,hA,htA⟩ := mem_biUnion.mp ht
      exact ((htLocal t ht').2 A hA) ((htests A hA).2.1 t htA)
    let T := children ∪ top
    have hcT : T.card= (∑ A∈F,(tests A).card) + top.card := by
      rw [show T=children∪top from rfl,card_union_of_disjoint hdTop]
      rw [show children=F.biUnion tests from rfl,card_biUnion hdChildren]
    have hsum : ∑ A∈F,d*(A.card-1) ≤ ∑ A∈F,(tests A).card :=
      sum_le_sum fun A hA => (htests A hA).2.2.1
    have hcard : (mergeUnion F).card=∑ A∈F,A.card := by
      unfold mergeUnion
      exact card_biUnion hdis
    have hdef : ∑ A∈F,(A.card-1) + F.card = (mergeUnion F).card := by
      rw [hcard]
      calc
        _ = (∑ A∈F,(A.card-1)) + ∑ _A∈F,1 := by simp
        _ = ∑ A∈F,((A.card-1)+1) := (sum_add_distrib).symm
        _ = _ := sum_congr rfl fun A hA => by
          have hpos := (hc A hA).nonempty.card_pos
          omega
    have hdef' : ∑ A∈F,(A.card-1)+(F.card-1) = (mergeUnion F).card-1 := by omega
    have hbudget : d*((mergeUnion F).card-1)+k ≤ T.card := by
      rw [← hdef',Nat.mul_add,Finset.mul_sum]
      omega
    refine ⟨T,?_,?_,by omega,fun _ => hbudget⟩
    · intro t ht
      rcases mem_union.mp ht with ht|ht
      · obtain ⟨A,hA,h⟩ := mem_biUnion.mp ht
        exact (htests A hA).1 t h
      · exact htAllowed t ht
    · intro t ht v hv
      rcases mem_union.mp ht with ht|ht
      · obtain ⟨A,hA,h⟩ := mem_biUnion.mp ht
        exact mem_biUnion.mpr ⟨A,hA,(htests A hA).2.1 t h hv⟩
      · exact (htLocal t ht).1 hv

/-- Every certified nontrivial actual flag class pays at least one
distinct original test beyond the 3(s−1) baseline. -/
theorem flag_candidate_actual_tests {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A) :
    ∃ T : Finset (Sym2 (Fin n)), (∀ e∈T,e∈G.edgeSet) ∧
      (∀ e∈T,e.toFinset⊆A) ∧ 3*(A.card-1) ≤ T.card ∧
      (2≤A.card → 3*(A.card-1)+1≤T.card) := by
  apply mergerCandidate_accumulate_tests (flagMergerObstruction G M)
    (fun e => e∈G.edgeSet) Sym2.toFinset 3 1 (fun t _ =>
      Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty t)) _ hA
  intro F hF
  obtain ⟨T,hreal,_,hloc,ht⟩ := flag_merger_test_budget G M F hF
  exact ⟨T,hreal,hloc,ht⟩

/-- Every certified nontrivial actual LM class pays at least two
distinct original triangle tests beyond the 2(s−1) baseline. -/
theorem lm_candidate_actual_tests {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ → ℕ)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A) :
    ∃ T : Finset (Finset (Fin n)), (∀ t∈T,t∈Y ∧ t.card=3) ∧
      (∀ t∈T,t⊆A) ∧ 2*(A.card-1) ≤ T.card ∧
      (2≤A.card → 2*(A.card-1)+2≤T.card) := by
  apply mergerCandidate_accumulate_tests (lmMergerObstruction Y M allow)
    (fun t => t∈Y ∧ t.card=3) id 2 2 (fun t ht => card_pos.mp (by change 0<t.card; rw [ht.2]; omega)) _ hA
  intro F hF
  obtain ⟨T,hreal,hvalid,hloc,ht⟩ := lm_merger_test_budget Y M allow F hF
  exact ⟨T,fun t ht => ⟨hreal t ht,hvalid t ht⟩,hloc,ht⟩

end RandomThresholds

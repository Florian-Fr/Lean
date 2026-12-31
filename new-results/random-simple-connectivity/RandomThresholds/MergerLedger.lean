import RandomThresholds.ActualCandidateAccumulation
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- Actual hierarchical witnesses retain the exact coefficient-independent
test surplus and the finite number of internal merger nodes. Every node
has genuine disjoint children and actual top tests. -/
inductive MergerLedger (eligible : Finset (Finset V) → Finset ι → Prop)
    (support : ι → Finset V) (d k : ℕ) :
    Finset V → Finset ι → ℕ → ℕ → Prop
  | singleton (v : V) : MergerLedger eligible support d k {v} ∅ 0 0
  | combine (F : Finset (Finset V)) (top : Finset ι)
      (T : Finset V → Finset ι) (J H : Finset V → ℕ)
      (hF : 2≤F.card) (hdis : (↑F : Set (Finset V)).PairwiseDisjoint id)
      (hel : eligible F top)
      (htop : ∀ t∈top,support t⊆mergeUnion F ∧ ∀ A∈F,¬support t⊆A)
      (hbudget : d*(F.card-1)+k≤top.card)
      (hchild : ∀ A∈F,MergerLedger eligible support d k A (T A) (J A) (H A)) :
      MergerLedger eligible support d k (mergeUnion F) (F.biUnion T ∪ top)
        ((∑ A∈F,J A)+1) ((∑ A∈F,H A)+(top.card-d*(F.card-1)))

/-- Exact cardinalities, not merely a lower bound on the root surplus. -/
theorem MergerLedger.accounting
    {eligible : Finset (Finset V) → Finset ι → Prop}
    {support : ι → Finset V} {d k : ℕ}
    (hne : ∀ t,support t ≠ ∅)
    {A : Finset V} {T : Finset ι} {J H : ℕ}
    (h : MergerLedger eligible support d k A T J H) :
    A.Nonempty ∧ (∀ t∈T,support t⊆A) ∧
      T.card=d*(A.card-1)+H ∧ J≤A.card-1 ∧ k*J≤H := by
  induction h with
  | singleton v => simp
  | combine F top T J H hF hdis hel htop hb hc ih =>
    have hd : (↑F : Set (Finset V)).PairwiseDisjoint T := by
      intro A hA B hB hneq
      change Disjoint (T A) (T B)
      rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr (hne t)
      exact Finset.disjoint_left.mp (hdis hA hB hneq)
        ((ih A hA).2.1 t ht hv) ((ih B hB).2.1 t ht' hv)
    have hdtop : Disjoint (F.biUnion T) top := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨A,hA,htA⟩ := mem_biUnion.mp ht
      exact (htop t ht').2 A hA ((ih A hA).2.1 t htA)
    have hcard : (mergeUnion F).card=∑ A∈F,A.card :=
      card_biUnion hdis
    have hdef : (∑ A∈F,(A.card-1)) + F.card=(mergeUnion F).card := by
      rw [hcard]
      calc
        _ = (∑ A∈F,(A.card-1)) + ∑ _A∈F,1 := by simp
        _ = ∑ A∈F,((A.card-1)+1) := (sum_add_distrib).symm
        _ = _ := sum_congr rfl fun A hA => by have := (ih A hA).1.card_pos; omega
    have hdef' : (∑ A∈F,(A.card-1))+(F.card-1)=(mergeUnion F).card-1 := by omega
    have hpos : (mergeUnion F).Nonempty := by
      obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0<F.card)
      obtain ⟨v,hv⟩ := (ih A hA).1
      exact ⟨v,mem_biUnion.mpr ⟨A,hA,hv⟩⟩
    refine ⟨hpos,?_,?_,?_,?_⟩
    · intro t ht v hv
      rcases mem_union.mp ht with ht|ht
      · obtain ⟨A,hA,htA⟩ := mem_biUnion.mp ht
        exact mem_biUnion.mpr ⟨A,hA,(ih A hA).2.1 t htA hv⟩
      · exact (htop t ht).1 hv
    · rw [card_union_of_disjoint hdtop,card_biUnion hd]
      rw [show (∑ A∈F,(T A).card) = ∑ A∈F,(d*(A.card-1)+H A) from
        sum_congr rfl (fun A hA => (ih A hA).2.2.1),sum_add_distrib,← Finset.mul_sum,← hdef',Nat.mul_add]
      omega
    · have hj : ∑ A∈F,J A ≤ ∑ A∈F,(A.card-1) :=
        sum_le_sum fun A hA => (ih A hA).2.2.2.1
      omega
    · have hh : ∑ A∈F,k*J A ≤ ∑ A∈F,H A :=
        sum_le_sum fun A hA => (ih A hA).2.2.2.2
      rw [← Finset.mul_sum] at hh
      rw [Nat.mul_add]
      omega
/-- The witness tree required by an exact entropy code exists for every
certified merger candidate, retaining each actual local test family. -/
theorem MergerCandidate.exists_ledger
    {E : Finset (Finset V) → Prop}
    {eligible : Finset (Finset V) → Finset ι → Prop}
    {support : ι → Finset V} {d k : ℕ}
    (htop : ∀ F, E F → ∃ top : Finset ι, eligible F top ∧
      (∀ t∈top,support t⊆mergeUnion F ∧ ∀ A∈F,¬support t⊆A) ∧
      d*(F.card-1)+k≤top.card)
    {A : Finset V} (h : MergerCandidate E A) :
    ∃ T J H,MergerLedger eligible support d k A T J H := by
  induction h with
  | singleton v => exact ⟨∅,0,0,MergerLedger.singleton v⟩
  | combine F hF hdis hE hc ih =>
    obtain ⟨top,hel,hloc,hb⟩ := htop F hE
    choose T J H hh using ih
    let TT (A : Finset V) := if h : A∈F then T A h else ∅
    let JJ (A : Finset V) := if h : A∈F then J A h else 0
    let HH (A : Finset V) := if h : A∈F then H A h else 0
    exact ⟨_,_,_,MergerLedger.combine F top TT JJ HH hF hdis hel hloc hb
      (fun A hA => by simpa [TT,JJ,HH,hA] using hh A hA)⟩

/-- All tests in a ledger are actual sample tests whenever every selected
local test atom is genuine. -/
theorem MergerLedger.all_tests
    {eligible : Finset (Finset V) → Finset ι → Prop}
    {support : ι → Finset V} {d k : ℕ} {actual : ι → Prop}
    (hactual : ∀ F top,eligible F top → ∀ t∈top,actual t)
    {A : Finset V} {T : Finset ι} {J H : ℕ}
    (h : MergerLedger eligible support d k A T J H) : ∀ t∈T,actual t := by
  induction h with
  | singleton v => simp
  | combine F top T J H hF hdis hel htop hb hc ih =>
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨A,hA,htA⟩ := mem_biUnion.mp ht
      exact ih A hA t htA
    · exact hactual F top hel t ht

/-- Actual graph-edge ancestry, with exact finite recorded test surplus. -/
theorem flag_candidate_ledger {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A) :
    ∃ T J H,
      MergerLedger (fun F T => flagMergerObstruction G M F ∧ ∀ e∈T,e∈G.edgeSet)
        Sym2.toFinset 3 1 A T J H ∧
      T.card=3*(A.card-1)+H ∧ J≤A.card-1 ∧ J≤H ∧
      (∀ e∈T,e∈G.edgeSet) := by
  obtain ⟨T,J,H,h⟩ := MergerCandidate.exists_ledger
    (eligible:=fun F T => flagMergerObstruction G M F ∧ ∀ e∈T,e∈G.edgeSet)
    (support:=Sym2.toFinset) (d:=3) (k:=1)
    (fun F hF => by
      obtain ⟨T,hr,_,hloc,hb⟩ := flag_merger_test_budget G M F hF
      exact ⟨T,⟨hF,hr⟩,hloc,hb⟩) hA
  have ha := h.accounting Sym2.toFinset_ne_empty
  exact ⟨T,J,H,h,ha.2.2.1,ha.2.2.2.1,by simpa using ha.2.2.2.2,
    h.all_tests (fun _ _ h => h.2)⟩

/-- The genuine LM test-coordinate subtype permits an exact ledger budget;
every coordinate is a three-element set, so disjoint original supports
really imply independent tests at distinct ancestry nodes. -/
abbrev LMTestCoord (n : ℕ) := {t : Finset (Fin n) // t.card=3}

theorem lm_candidate_ledger {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ → ℕ)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A) :
    ∃ (T : Finset (LMTestCoord n)), ∃ J H,
      MergerLedger (fun F T => lmMergerObstruction Y M allow F ∧ ∀ e∈T,e.1∈Y)
        Subtype.val 2 2 A T J H ∧
      T.card=2*(A.card-1)+H ∧ J≤A.card-1 ∧ 2*J≤H ∧
      (∀ e∈T,e.1∈Y) := by
  obtain ⟨T,J,H,h⟩ := MergerCandidate.exists_ledger
    (eligible:=fun F (T : Finset (LMTestCoord n)) =>
      lmMergerObstruction Y M allow F ∧ ∀ e∈T,e.1∈Y)
    (support:=Subtype.val) (d:=2) (k:=2)
    (fun F hF => by
      obtain ⟨T,hr,hv,hloc,hb⟩ := lm_merger_test_budget Y M allow F hF
      let T' : Finset (LMTestCoord n) := T.attach.map ⟨fun (e : ↥T) => ⟨e.1,hv e.1 e.2⟩,
        fun _ _ h => Subtype.val_injective (congrArg (fun x : LMTestCoord n => x.val) h)⟩
      have hT' : ∀ e∈T',e.1∈T := by
        intro e he
        obtain ⟨x,hx,rfl⟩ := mem_map.mp he
        exact x.2
      refine ⟨T',⟨hF,fun e he => hr e.1 (hT' e he)⟩,?_,?_⟩
      · intro e he
        exact hloc e.1 (hT' e he)
      · simpa [T'] using hb) hA
  have ha := h.accounting (fun t => by
    by_contra hn
    have H := t.property
    rw [hn,card_empty] at H
    omega)
  exact ⟨T,J,H,h,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2,h.all_tests (fun _ _ h => h.2)⟩

end RandomThresholds

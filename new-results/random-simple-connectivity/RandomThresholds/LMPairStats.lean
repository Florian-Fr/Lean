import RandomThresholds.LMActualLeadingPairs
open Finset Set Function Filter Topology MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMPairStats
open LMActualPairPatterns PatternMoments LMWitnessForest LMLeadingChronology
open LMActualPaths LMWitnessCounting LMActualLeadingPairs
variable {K : Type*} (size : K → ℕ) {k : ℕ} (q q' : Fin k → K)

def freeCount (s : Patterns (PairSlots size q q')) : ℕ :=
  Fintype.card (Quotient (s .state))+Fintype.card (Quotient (s .interior))
def mass (s : Patterns (PairSlots size q q')) : ℕ := 2*freeCount size q q' s
def testNum (T : ∀ h,Template (size h)) (s : Patterns (PairSlots size q q')) : ℕ :=
  LMHyperPatterns.classTestCount _ Fixed (slotTests size q q' T) s

theorem field_univ : (Finset.univ : Finset Field)={.state,.interior} := rfl

theorem weight_split (T : ∀ h,Template (size h)) (s : Patterns (PairSlots size q q'))
    (N A : ℕ) (p : ℝ) :
    LMHyperPatterns.patternWeight (PairSlots size q q') (PoolType N A) Fixed
      (slotTests size q q' T) s p =
      ((N-1).descFactorial (Fintype.card (Quotient (s .state))):ℝ) *
        (A.descFactorial (Fintype.card (Quotient (s .interior))):ℝ) *
        p^testNum size q q' T s := by
  unfold LMHyperPatterns.patternWeight testNum
  rw [field_univ]
  simp [PoolType]

variable (T : ∀ h,Template (size h)) {N A : ℕ}
    (f : Labellings size q N A 1) (g : Labellings size q' N A 1)
def pairRun : List (Step (poolStates N A) (poolPole N A false) (poolPole N A true)) :=
  actualRun size T q f ++ actualRun size T q' g

theorem block_vertices_range (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    (mappedBlock size T q f i).vertices=Set.range
      (fun z : Fin 2 ⊕ Fin (size (q i)) => blockMap size q f i (Sum.inr z)) := by
  unfold Block.vertices
  rw [mappedBlock_roots,mappedBlock_interior]
  ext v
  constructor
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨Sum.inl z,rfl⟩
    · exact ⟨Sum.inr z,rfl⟩
  · rintro ⟨z,rfl⟩
    cases z with
    | inl z => exact Or.inl ⟨z,rfl⟩
    | inr z => exact Or.inr ⟨z,rfl⟩

/-- The union of actual path labels consists of the free slot assignments
    and the fixed state root. The two fixed poles are not counted. -/
theorem pairRun_labels :
    runLabels {fixedRoot N A} (pairRun size q q' T f g) \ {fixedRoot N A} =
      Set.range (fun z : Σ i,PairSlots size q q' i =>
        poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) (Sum.inr z))) := by
  rw [runLabels_members]
  ext v
  constructor
  · rintro ⟨(h|⟨a,ha,hv⟩),hn⟩
    · exact (hn h).elim
    · rw [pairRun,List.mem_append] at ha
      rcases ha with ha|ha
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        change v∈(mappedBlock size T q f i).vertices at hv
        rw [block_vertices_range] at hv
        obtain ⟨z,rfl⟩ := hv
        cases z with
        | inl z =>
          let j : Fin (k+1) := ⟨i.val+z.val,by omega⟩
          have hj : j≠0 := by
            intro hj
            apply hn
            change Sum.inr (Sum.inl (stateMap f.1 j))∈{fixedRoot N A}
            rw [hj]
            rfl
          let l := j.pred hj
          have hl : l.succ=j := Fin.succ_pred j hj
          refine ⟨⟨.state,Sum.inl l⟩,?_⟩
          change Sum.inr (Sum.inl (stateMap f.1 l.succ))=Sum.inr (Sum.inl (stateMap f.1 j))
          rw [hl]
        | inr z => exact ⟨⟨.interior,Sum.inl ⟨i,z⟩⟩,rfl⟩
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        change v∈(mappedBlock size T q' g i).vertices at hv
        rw [block_vertices_range] at hv
        obtain ⟨z,rfl⟩ := hv
        cases z with
        | inl z =>
          let j : Fin (k+1) := ⟨i.val+z.val,by omega⟩
          have hj : j≠0 := by
            intro hj
            apply hn
            change Sum.inr (Sum.inl (stateMap g.1 j))∈{fixedRoot N A}
            rw [hj]
            rfl
          let l := j.pred hj
          have hl : l.succ=j := Fin.succ_pred j hj
          refine ⟨⟨.state,Sum.inr l⟩,?_⟩
          change Sum.inr (Sum.inl (stateMap g.1 l.succ))=Sum.inr (Sum.inl (stateMap g.1 j))
          rw [hl]
        | inr z => exact ⟨⟨.interior,Sum.inr ⟨i,z⟩⟩,rfl⟩
  · rintro ⟨⟨field,z⟩,rfl⟩
    constructor
    · right
      have hl (i : Fin k) (z : Fin 2⊕Fin (size (q i))) :
          blockMap size q f i (Sum.inr z)∈{x | ∃ a∈pairRun size q q' T f g,x∈a.block.vertices} := by
        refine ⟨actualStep size T q f i,List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)),?_⟩
        change _∈(mappedBlock size T q f i).vertices
        rw [block_vertices_range]
        exact ⟨z,rfl⟩
      have hr (i : Fin k) (z : Fin 2⊕Fin (size (q' i))) :
          blockMap size q' g i (Sum.inr z)∈{x | ∃ a∈pairRun size q q' T f g,x∈a.block.vertices} := by
        refine ⟨actualStep size T q' g i,List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)),?_⟩
        change _∈(mappedBlock size T q' g i).vertices
        rw [block_vertices_range]
        exact ⟨z,rfl⟩
      cases field with
      | state =>
        rcases z with z|z
        · exact hl z (Sum.inl 1)
        · exact hr z (Sum.inl 1)
      | interior =>
        rcases z with ⟨i,j⟩|⟨i,j⟩
        · exact hl i (Sum.inr j)
        · exact hr i (Sum.inr j)
    · cases field <;> cases z <;> simp [poolEquiv,labelMap,pairRaw,roleLabels,fixedRoot]

theorem pairRun_tests :
    runTests ∅ (pairRun size q q' T f g) =
      ↑(candidateTests size T q f∪candidateTests size T q' g) := by
  rw [runTests_members,empty_union,Finset.coe_union]
  ext e
  constructor
  · rintro ⟨a,ha,he⟩
    rw [pairRun,List.mem_append] at ha
    rcases ha with ha|ha
    · left
      have hh : e∈runTests ∅ (actualRun size T q f) := by
        rw [runTests_members]; exact Or.inr ⟨a,ha,he⟩
      rw [actualRun_tests] at hh
      exact hh
    · right
      have hh : e∈runTests ∅ (actualRun size T q' g) := by
        rw [runTests_members]; exact Or.inr ⟨a,ha,he⟩
      rw [actualRun_tests] at hh
      exact hh
  · rintro (he|he)
    · rw [←actualRun_tests size T q f,runTests_members,empty_union] at he
      obtain ⟨a,ha,he⟩ := he
      exact ⟨a,List.mem_append.mpr (Or.inl ha),he⟩
    · rw [←actualRun_tests size T q' g,runTests_members,empty_union] at he
      obtain ⟨a,ha,he⟩ := he
      exact ⟨a,List.mem_append.mpr (Or.inr ha),he⟩

theorem classes_surjective (s : Patterns (PairSlots size q q')) :
    Function.Surjective (fun z : Σ i,PairSlots size q q' i => (⟨z.1,Quotient.mk (s z.1) z.2⟩ :
      Σ i,Quotient (s i))) := by
  rintro ⟨i,z⟩
  induction z using Quotient.inductionOn
  exact ⟨⟨i,_⟩,rfl⟩

theorem pairRun_exponent (s : Patterns (PairSlots size q q'))
    (hs : kernel _ _ (pairRaw size q q' f g)=s) :
    exponent {fixedRoot N A}
      (runLabels {fixedRoot N A} (pairRun size q q' T f g))
      (runTests ∅ (pairRun size q q' T f g)) =
      (mass size q q' s:ℤ)-(testNum size q q' T s:ℤ) := by
  let E := classEmbedding (PairSlots size q q') (PoolType N A) Fixed s (pairRaw size q q' f g) hs
  let F : (Σ i,Quotient (s i))↪Pool N A :=
    (Function.Embedding.inr.trans E).trans (poolEquiv N A).toEmbedding
  have hR : runLabels {fixedRoot N A} (pairRun size q q' T f g) \ {fixedRoot N A} = Set.range F := by
    rw [pairRun_labels]
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨⟨z.1,Quotient.mk (s z.1) z.2⟩,
        congrArg (poolEquiv N A) (labelMap_factor _ _ Fixed s (pairRaw size q q' f g) hs (Sum.inr z)) |>.symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨u,hu⟩ := classes_surjective size q q' s z
      refine ⟨u,?_⟩
      calc
        _ = F ⟨u.1,Quotient.mk (s u.1) u.2⟩ :=
          congrArg (poolEquiv N A) (labelMap_factor _ _ Fixed s (pairRaw size q q' f g) hs (Sum.inr u))
        _ = _ := congrArg F hu
  have hmass : (runLabels {fixedRoot N A} (pairRun size q q' T f g)\{fixedRoot N A}).ncard=freeCount size q q' s := by
    rw [hR,Set.ncard_range_of_injective F.injective,freeCount,Nat.card_eq_fintype_card,Fintype.card_sigma,field_univ]
    simp
  have htest : (runTests ∅ (pairRun size q q' T f g)).ncard=testNum size q q' T s := by
    rw [pairRun_tests,Set.ncard_coe_finset,slotTests_card,testNum]
    exact LMHyperPatterns.labelTestCount_eq _ _ Fixed _ s _ hs
  unfold exponent mass
  rw [hmass,htest]
  push_cast
  rfl

theorem realize_pattern (s : Patterns (PairSlots size q q')) (hs : admissible size q q' s) :
    ∃ N A : ℕ,∃ f : Labellings size q N A 1,∃ g : Labellings size q' N A 1,
      kernel _ _ (pairRaw size q q' f g)=s := by
  let N := Fintype.card (Quotient (s .state))+1
  let A := Fintype.card (Quotient (s .interior))
  let e (i : Field) : Quotient (s i)↪PoolType N A i := by
    cases i
    · change Quotient (s .state)↪Fin (N-1)
      rw [show N-1=Fintype.card (Quotient (s .state)) by simp [N]]
      exact (Fintype.equivFin _).toEmbedding
    · exact (Fintype.equivFin _).toEmbedding
  let r := (patternFiberEquiv (PairSlots size q q') (PoolType N A) s).symm e
  have hr : admissible size q q' (kernel _ _ r.val) := by rw [r.property]; exact hs
  let z := (pairRawEquiv size q q' N A).symm ⟨r.val,hr⟩
  have hz : pairRaw size q q' z.1 z.2=r.val :=
    congrArg Subtype.val ((pairRawEquiv size q q' N A).apply_symm_apply ⟨r.val,hr⟩)
  exact ⟨N,A,z.1,z.2,by rw [hz]; exact r.property⟩

omit T f g in
theorem stats_no_positive (T : ∀ h,Template (size h)) (s : Patterns (PairSlots size q q'))
    (hs : admissible size q q' s) :
    mass size q q' s≤testNum size q q' T s := by
  obtain ⟨N,A,f,g,hr⟩ := realize_pattern size q q' s hs
  have he := pairRun_exponent size q q' T f g s hr
  have hle := run_nonincreasing {fixedRoot N A} {fixedRoot N A} ∅ Subset.rfl
    (fun _ h => h.elim) (pairRun size q q' T f g) (actualPair_admissible size T q q' f g)
  rw [he] at hle
  have hz : exponent ({fixedRoot N A}:Set (Pool N A)) {fixedRoot N A} ∅=0 := by simp [exponent]
  rw [hz] at hle
  omega

omit T f g in
theorem realized_leading_pair (T : ∀ h,Template (size h)) (s : Patterns (PairSlots size q q'))
    (hs : admissible size q q' s)
    (he : mass size q q' s=testNum size q q' T s) :
    ∃ N A : ℕ,∃ f : Labellings size q N A 1,∃ g : Labellings size q' N A 1,
      kernel _ _ (pairRaw size q q' f g)=s ∧
      ∃ t≤k,
        (∀ i j : Fin (k+1),actualState size q f i=actualState size q' g j↔i.val=j.val∧i.val≤t) ∧
        (∀ i j : Fin k,
          ((actualBlock size T q f i).vertices=(actualBlock size T q' g j).vertices ∧
           (actualBlock size T q f i).tests=(actualBlock size T q' g j).tests)↔i.val=j.val∧i.val<t) ∧
        (∀ i j : Fin k,¬(i.val=j.val∧i.val<t)→
          Disjoint (actualBlock size T q f i).interior (actualBlock size T q' g j).interior) := by
  obtain ⟨N,A,f,g,hr⟩ := realize_pattern size q q' s hs
  have hz := pairRun_exponent size q q' T f g s hr
  rw [he,sub_self] at hz
  exact ⟨N,A,f,g,hr,actual_leading_pair size T q q' f g hz⟩

section Limits
variable [Fintype K]

def leadingPairLimit (T : ∀ h,Template (size h)) (k : ℕ) (a y : ℝ) : ℝ :=
  ∑ q : Fin k→K,∑ q' : Fin k→K,∑ s : Patterns (PairSlots size q q'),
    if admissible size q q' s ∧ mass size q q' s=testNum size q q' T s then
      a^(Fintype.card (Quotient (s .state)))*y^(Fintype.card (Quotient (s .interior))) else 0

omit [Fintype K] in
theorem pattern_weight_limit (T : ∀ h,Template (size h)) (s : Patterns (PairSlots size q q'))
    (hs : admissible size q q' s) (N A : ℕ → ℕ) (p : ℕ → ℝ) (a y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n:ℝ)*(p n)^2) atTop (𝓝 a))
    (hAp : Tendsto (fun n => (A n:ℝ)*(p n)^2) atTop (𝓝 y)) :
    Tendsto (fun n => LMHyperPatterns.patternWeight _ (PoolType (N n) (A n)) Fixed
      (slotTests size q q' T) s (p n)) atTop
      (𝓝 (if mass size q q' s=testNum size q q' T s then
      a^(Fintype.card (Quotient (s .state)))*y^(Fintype.card (Quotient (s .interior))) else 0)) := by
  classical
  let b := Fintype.card (Quotient (s .state))
  let d := Fintype.card (Quotient (s .interior))
  let e := testNum size q q' T s
  have hle : 2*(b+d)≤e := stats_no_positive size q q' T s hs
  have hp2 : Tendsto (fun n => (p n)^2) atTop (𝓝 0) := by simpa using hp.pow 2
  have h1 := WitnessCounting.descFactorial_scaled_tendsto N (fun n => (p n)^2) a 1 b hN hp2 hNp
  have h2 := WitnessCounting.descFactorial_scaled_tendsto A (fun n => (p n)^2) y 0 d hA hp2 hAp
  have H := (h1.mul h2).mul (hp.pow (e-2*(b+d)))
  have hfun : (fun n => LMHyperPatterns.patternWeight _ (PoolType (N n) (A n)) Fixed
      (slotTests size q q' T) s (p n)) =
      fun n => (((N n-1).descFactorial b:ℝ)*(p n^2)^b) *
        (((A n).descFactorial d:ℝ)*(p n^2)^d) * (p n)^(e-2*(b+d)) := by
    funext n
    rw [weight_split]
    change ((N n-1).descFactorial b:ℝ)*((A n).descFactorial d:ℝ)*p n^e=_
    have he : e=2*b+2*d+(e-2*(b+d)) := by omega
    conv_lhs => rw [he]
    simp only [pow_add,pow_mul]
    ring
  rw [hfun]
  by_cases he : mass size q q' s=testNum size q q' T s
  · have he' : e-2*(b+d)=0 := by
      change 2*(b+d)=e at he
      omega
    simpa only [he,ite_true,he',pow_zero,mul_one,Nat.sub_zero,b,d] using H
  · have he' : e-2*(b+d)≠0 := by
      change 2*(b+d)≠e at he
      omega
    simpa only [he,ite_false,zero_pow he',mul_zero,Nat.sub_zero] using H

theorem actual_second_moment_tendsto_leading (T : ∀ h,Template (size h))
    (k : ℕ) (N A : ℕ → ℕ) (p : ℕ → unitInterval) (a y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n:ℝ)*(p n:ℝ)^2) atTop (𝓝 a))
    (hAp : Tendsto (fun n => (A n:ℝ)*(p n:ℝ)^2) atTop (𝓝 y)) :
    Tendsto (fun n => ∫ ω, UpperPathMoments.pathCount
      (pathTests size T (k:=k) (N:=N n) (A:=A n)) ω ^ 2
      ∂(setBernoulli Set.univ (p n))) atTop (𝓝 (leadingPairLimit size T k a y)) := by
  classical
  simp_rw [actual_second_moment]
  unfold leadingPairLimit
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro q' _
  apply tendsto_finsetSum
  intro s _
  by_cases hs : admissible size q q' s
  · simp_rw [ite_eq_left hs,show (admissible size q q' s ∧ mass size q q' s=testNum size q q' T s) ↔ mass size q q' s=testNum size q q' T s from and_iff_right hs]
    exact pattern_weight_limit size q q' T s hs N A (fun n => (p n:ℝ)) a y hN hA hp hNp hAp
  · simp_rw [ite_eq_right hs,ite_eq_right (show ¬(admissible size q q' s ∧ mass size q q' s=testNum size q q' T s) from fun h => hs h.1)]
    exact tendsto_const_nhds
end Limits
end RandomThresholds.LMPairStats

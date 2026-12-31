import RandomThresholds.LeadingPatternShape

open Finset Set Function
open scoped BigOperators
noncomputable section

namespace RandomThresholds.LeadingMomentBound
open ActualPairPatterns PatternMoments PairPatternStats LeadingPatternShape
  WitnessTransport CanonicalWitnessTypes WitnessCounting ActualWitnessPaths

/-- Canonical distinct blocks are all first-path blocks, followed by
    the right-path suffix. -/
def indexEquiv (k t : ℕ) (ht : t ≤ k) :
    (Fin k ⊕ {i : Fin k // t ≤ i.val}) ≃ Fin (2*k-t) := by
  let f : (Fin k ⊕ {i : Fin k // t ≤ i.val}) → Fin (2*k-t) :=
    Sum.elim (fun i => ⟨i.val,by omega⟩) (fun j => ⟨k+j.val.val-t,by have := j.property; omega⟩)
  apply Equiv.ofBijective f
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun x : Fin (2*k-t) => x.val) h))
    · have hh := congrArg (fun x : Fin (2*k-t) => x.val) h
      change i.val=k+j.val.val-t at hh
      have := j.property
      omega
    · have hh := congrArg (fun x : Fin (2*k-t) => x.val) h
      change k+i.val.val-t=j.val at hh
      have := i.property
      omega
    · have hh := congrArg (fun x : Fin (2*k-t) => x.val) h
      change k+i.val.val-t=k+j.val.val-t at hh
      have := i.property
      have := j.property
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))
  · intro i
    by_cases hi : i.val<k
    · exact ⟨Sum.inl ⟨i.val,hi⟩,Fin.ext rfl⟩
    · refine ⟨Sum.inr ⟨⟨i.val-k+t,by have := i.isLt; omega⟩,by change t ≤ i.val-k+t; omega⟩,?_⟩
      apply Fin.ext
      change k+(i.val-k+t)-t=i.val
      omega

variable {K : Type*} (typ : K → DiskType) {k : ℕ}

def mergeTypes (t : ℕ) (ht : t ≤ k) (q q' : Fin k → K) : Fin (2*k-t) → K :=
  fun i => Sum.elim q (fun j : {j : Fin k // t ≤ j.val} => q' j.val) ((indexEquiv k t ht).symm i)

theorem mergeTypes_left (t : ℕ) (ht : t ≤ k) (q q' : Fin k → K) (i : Fin k) :
    mergeTypes t ht q q' (indexEquiv k t ht (Sum.inl i)) = q i := by
  unfold mergeTypes
  rw [Equiv.symm_apply_apply]
  rfl

theorem mergeTypes_right (t : ℕ) (ht : t ≤ k) (q q' : Fin k → K)
    (i : {j : Fin k // t ≤ j.val}) :
    mergeTypes t ht q q' (indexEquiv k t ht (Sum.inr i)) = q' i.val := by
  unfold mergeTypes
  rw [Equiv.symm_apply_apply]
  rfl

theorem mergeTypes_inj (t : ℕ) (ht : t ≤ k) (q q' r r' : Fin k → K)
    (hq : ∀ i : Fin k, i.val<t → q i=q' i) (hr : ∀ i : Fin k, i.val<t → r i=r' i)
    (h : mergeTypes t ht q q' = mergeTypes t ht r r') :
    q=r ∧ q'=r' := by
  have he : q=r := by
    funext i
    rw [← mergeTypes_left t ht q q' i,← mergeTypes_left t ht r r' i,h]
  refine ⟨he,?_⟩
  funext i
  by_cases hi : i.val<t
  · rw [← hq i hi,← hr i hi,he]
  · let j : {j : Fin k // t ≤ j.val} := ⟨i,by omega⟩
    exact (mergeTypes_right t ht q q' j).symm.trans
      ((congrFun h _).trans (mergeTypes_right t ht r r' j))

def roleCount (typ : K → DiskType) (i : Field) (h : K) : ℕ :=
  match i with
  | .state => 1
  | .a => (typ h).a
  | .b => (typ h).b
  | .d => (typ h).d

theorem pathSlots_card (q : Fin k → K) (field : Field) :
    Fintype.card (PathSlots typ q field) = ∑ i : Fin k, roleCount typ field (q i) := by
  cases field <;> simp [PathSlots,roleCount,SlotsA,SlotsB,SlotsD,Fintype.card_sigma]

theorem suffixSlots_card (q : Fin k → K) (t : ℕ) (field : Field) :
    Fintype.card {y : PathSlots typ q field // t ≤ (slotIndex typ q field y).val} =
      ∑ i : {i : Fin k // t ≤ i.val}, roleCount typ field (q i.val) := by
  classical
  cases field with
  | state =>
    change Fintype.card {i : Fin k // t ≤ i.val} = _
    simp [roleCount]
  | a =>
    change Fintype.card {y : (Σ i : Fin k, Fin (typ (q i)).a) // t ≤ y.1.val} = _
    rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i : Fin k => Fin (typ (q i)).a) (fun i => t ≤ i.val)),
      Fintype.card_sigma]
    simp [roleCount]
  | b =>
    change Fintype.card {y : (Σ i : Fin k, Fin (typ (q i)).b) // t ≤ y.1.val} = _
    rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i : Fin k => Fin (typ (q i)).b) (fun i => t ≤ i.val)),
      Fintype.card_sigma]
    simp [roleCount]
  | d =>
    change Fintype.card {y : (Σ i : Fin k, Fin (typ (q i)).d) // t ≤ y.1.val} = _
    rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i : Fin k => Fin (typ (q i)).d) (fun i => t ≤ i.val)),
      Fintype.card_sigma]
    simp [roleCount]

theorem merged_class_card (q q' : Fin k → K) (s : Patterns (PairSlots typ q q'))
    (t : ℕ) (ht : t ≤ k) (hs : admissible typ q q' s) (hsh : Shape typ q q' s t)
    (hp : ∀ i : Fin k, i.val<t → q i=q' i) (field : Field) :
    Fintype.card (Quotient (s field)) =
      ∑ i : Fin (2*k-t), roleCount typ field (mergeTypes t ht q q' i) := by
  classical
  rw [class_card typ q q' s t hs hsh hp field,pathSlots_card,suffixSlots_card]
  calc
    _ = ∑ i : Fin k ⊕ {j : Fin k // t ≤ j.val}, Sum.elim
        (fun i => roleCount typ field (q i)) (fun j => roleCount typ field (q' j.val)) i := by
      rw [Fintype.sum_sum_type]
      rfl
    _ = _ := by
      apply Fintype.sum_equiv (indexEquiv k t ht)
      intro i
      cases i with
      | inl i => rw [mergeTypes_left]; rfl
      | inr i => rw [mergeTypes_right]; rfl

theorem merged_exponent (q q' : Fin k → K) (s : Patterns (PairSlots typ q q'))
    (T : ∀ h, Template (typ h)) (t : ℕ) (ht : t ≤ k) (hs : admissible typ q q' s)
    (hsh : Shape typ q q' s t) (hp : ∀ i : Fin k, i.val<t → q i=q' i) :
    let P := stats typ q q' T s
    P.s+P.a+P.b+P.d = (2*k-t) + countA typ (mergeTypes t ht q q') +
      countB typ (mergeTypes t ht q q') + countD typ (mergeTypes t ht q q') := by
  dsimp [stats]
  rw [merged_class_card typ q q' s t ht hs hsh hp .state,
    merged_class_card typ q q' s t ht hs hsh hp .a,
    merged_class_card typ q q' s t ht hs hsh hp .b,
    merged_class_card typ q q' s t ht hs hsh hp .d]
  simp [roleCount,countA,countB,countD]


section Limit

variable [Fintype K] (T : ∀ h, BalancedTemplate (typ h)) (hc : CanonicalTypes typ T)

abbrev PatternTriples (k : ℕ) := Σ q : Fin k → K, Σ q' : Fin k → K, Patterns (PairSlots typ q q')

abbrev isLeading {k : ℕ} (a : PatternTriples typ k) : Prop :=
  admissible typ a.1 a.2.1 a.2.2 ∧
    (stats typ a.1 a.2.1 (fun h => (T h).toTemplate) a.2.2).mass =
      (stats typ a.1 a.2.1 (fun h => (T h).toTemplate) a.2.2).e

noncomputable instance (k : ℕ) : DecidablePred (isLeading typ T (k:=k)) := Classical.decPred _

abbrev LeadingFamily (k : ℕ) := {a : PatternTriples typ k // isLeading typ T a}

def prefixIndex (a : LeadingFamily typ T k) : Fin (k+1) := by
  have h := leading_shape typ T hc a.val.1 a.val.2.1 a.val.2.2 a.property.1 a.property.2
  exact ⟨Classical.choose h,Nat.lt_succ_of_le (Classical.choose_spec h).1⟩

omit [Fintype K] in theorem prefixIndex_shape (a : LeadingFamily typ T k) :
    Shape typ a.val.1 a.val.2.1 a.val.2.2 (prefixIndex typ T hc a).val ∧
      ∀ i : Fin k, i.val<(prefixIndex typ T hc a).val → a.val.1 i=a.val.2.1 i :=
  (Classical.choose_spec (leading_shape typ T hc a.val.1 a.val.2.1 a.val.2.2 a.property.1 a.property.2)).2

def encodeLeading (a : LeadingFamily typ T k) : Σ t : Fin (k+1), (Fin (2*k-t.val) → K) :=
  ⟨prefixIndex typ T hc a,mergeTypes _ (Nat.le_of_lt_succ (prefixIndex typ T hc a).isLt) a.val.1 a.val.2.1⟩

omit [Fintype K] in
/-- The encoding is injective: the merged type array recovers both
    ordered type arrays, and its prefix length recovers the complete
    equality pattern. -/
theorem encodeLeading_injective : Function.Injective (encodeLeading typ T hc (k:=k)) := by
  rintro ⟨⟨q,q',s⟩,hs⟩ ⟨⟨r,r',z⟩,hz⟩ h
  let a : LeadingFamily typ T k := ⟨⟨q,q',s⟩,hs⟩
  let b : LeadingFamily typ T k := ⟨⟨r,r',z⟩,hz⟩
  let t := prefixIndex typ T hc a
  let u := prefixIndex typ T hc b
  have he : (⟨t,mergeTypes t.val (Nat.le_of_lt_succ t.isLt) q q'⟩ :
      Σ t : Fin (k+1), (Fin (2*k-t.val) → K)) =
      ⟨u,mergeTypes u.val (Nat.le_of_lt_succ u.isLt) r r'⟩ := h
  have ht : t=u := congrArg Sigma.fst he
  have h1 : Shape typ q q' s t.val ∧ ∀ i : Fin k, i.val<t.val → q i=q' i :=
    prefixIndex_shape typ T hc a
  have h2 : Shape typ r r' z u.val ∧ ∀ i : Fin k, i.val<u.val → r i=r' i :=
    prefixIndex_shape typ T hc b
  have hTypes : q=r ∧ q'=r' := by
    have hh (t u : Fin (k+1))
        (he : (⟨t,mergeTypes t.val (Nat.le_of_lt_succ t.isLt) q q'⟩ :
          Σ t : Fin (k+1), (Fin (2*k-t.val) → K)) =
          ⟨u,mergeTypes u.val (Nat.le_of_lt_succ u.isLt) r r'⟩)
        (hq : ∀ i : Fin k, i.val<t.val → q i=q' i)
        (hr : ∀ i : Fin k, i.val<u.val → r i=r' i) : q=r ∧ q'=r' := by
      have ht : t=u := congrArg Sigma.fst he
      subst u
      exact mergeTypes_inj t.val (Nat.le_of_lt_succ t.isLt) q q' r r' hq hr
        (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    exact hh t u he h1.2 h2.2
  obtain ⟨hqr,hqr'⟩ := hTypes
  -- Use a helper with ordinary variables, avoiding dependent rewriting
  -- of the proof-bearing prefix choices.
  have hEq (r r' : Fin k → K) (z : Patterns (PairSlots typ r r'))
      (hqr : q=r) (hqr' : q'=r')
      (hs : admissible typ q q' s) (hz : admissible typ r r' z)
      (h1 : Shape typ q q' s t.val) (h2 : Shape typ r r' z t.val) :
      (⟨q,q',s⟩ : PatternTriples typ k) = ⟨r,r',z⟩ := by
    subst r
    subst r'
    rw [shape_unique typ q q' s z t.val hs hz h1 h2]
  apply Subtype.ext
  exact hEq r r' z hqr hqr' hs.1 hz.1 h1.1 (ht.symm ▸ h2.1)

/-- Weight of an admissible zero-deficit pattern, in the limit. -/
def leadWeight (a : LeadingFamily typ T k) (y : ℝ) : ℝ :=
  let P := stats typ a.val.1 a.val.2.1 (fun h => (T h).toTemplate) a.val.2.2
  y^(P.s+P.a+P.b+P.d)

def mergedWeight (a : Σ t : Fin (k+1), (Fin (2*k-t.val) → K)) (y : ℝ) : ℝ :=
  y^(2*k-a.1.val+countA typ a.2+countB typ a.2+countD typ a.2)

omit [Fintype K] in theorem encodeLeading_weight (a : LeadingFamily typ T k) (y : ℝ) :
    leadWeight typ T a y = mergedWeight typ (encodeLeading typ T hc a) y := by
  dsimp only [leadWeight,mergedWeight,encodeLeading]
  rw [merged_exponent typ _ _ _ _ _ _ a.property.1
    (prefixIndex_shape typ T hc a).1 (prefixIndex_shape typ T hc a).2]

include hc

set_option maxHeartbeats 1500000 in
/-- The complete zero-deficit limiting sum is bounded by the sum over
    prefix lengths and independently chosen distinct block types. -/
theorem leadingPairLimit_le (k : ℕ) (y : ℝ) (hy : 0≤y) :
    leadingPairLimit typ T k y ≤ OverlapAsymptotics.momentRatio (lambda typ y) k := by
  classical
  have hf : leadingPairLimit typ T k y = ∑ a : LeadingFamily typ T k, leadWeight typ T a y := by
    let w : PatternTriples typ k → ℝ := fun a =>
      let P := stats typ a.1 a.2.1 (fun h => (T h).toTemplate) a.2.2
      y^(P.s+P.a+P.b+P.d)
    let F : PatternTriples typ k → ℝ := fun a => if isLeading typ T a then w a else 0
    calc
      _ = ∑ q : Fin k → K, ∑ z : Σ q' : Fin k → K, Patterns (PairSlots typ q q'),
          F ⟨q,z⟩ := by
        unfold leadingPairLimit
        apply sum_congr rfl
        intro q _
        calc
          _ = ∑ q' : Fin k → K, ∑ s : Patterns (PairSlots typ q q'), F ⟨q,q',s⟩ := by
            apply sum_congr rfl
            intro q' _
            apply sum_congr rfl
            intro s _
            simp only [F,w,isLeading]
          _ = _ := (Fintype.sum_sigma' (fun q' (s : Patterns (PairSlots typ q q')) => F ⟨q,q',s⟩)).symm
      _ = ∑ a : PatternTriples typ k, F a :=
        (Fintype.sum_sigma' (fun q (z : Σ q' : Fin k → K, Patterns (PairSlots typ q q')) => F ⟨q,z⟩)).symm
      _ = _ := by
        unfold F
        rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
        rfl
  rw [hf]
  calc
    _ = ∑ a : LeadingFamily typ T k, mergedWeight typ (encodeLeading typ T hc a) y :=
      sum_congr rfl fun a _ => encodeLeading_weight typ T hc a y
    _ = ∑ a ∈ Finset.univ.image (encodeLeading typ T hc (k:=k)), mergedWeight typ a y := by
      rw [Finset.sum_image (fun x _ z _ h => encodeLeading_injective typ T hc h)]
    _ ≤ ∑ a : Σ t : Fin (k+1), (Fin (2*k-t.val) → K), mergedWeight typ a y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => pow_nonneg hy _
    _ = _ := by
      calc
        _ = ∑ t : Fin (k+1), ∑ v : Fin (2*k-t.val) → K,
          y^(2*k-t.val+countA typ v+countB typ v+countD typ v) :=
          Fintype.sum_sigma' (fun t (v : Fin (2*k-t.val) → K) => mergedWeight typ ⟨t,v⟩ y)
        _ = _ := by
          simp_rw [leading_type_sum]
          unfold OverlapAsymptotics.momentRatio
          rw [← Fin.sum_univ_eq_sum_range]

end Limit

end RandomThresholds.LeadingMomentBound

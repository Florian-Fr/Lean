import RandomThresholds.LMLeadingPatternShape
open Finset Set Function
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMLeadingMomentBound
open LMActualPairPatterns PatternMoments LMPairStats LMLeadingPatternShape
open LMWitnessCounting LMActualPaths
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

variable {K : Type*} (size : K → ℕ) {k : ℕ}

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

def roleCount (size : K→ℕ) (i : Field) (h : K) : ℕ :=
  match i with
  | .state => 1
  | .interior => size h

theorem pathSlots_card (q : Fin k→K) (field : Field) :
    Fintype.card (PathSlots size q field)=∑ i : Fin k,roleCount size field (q i) := by
  cases field <;> simp [PathSlots,roleCount,LMActualPaths.Slots,Fintype.card_sigma]

theorem suffixSlots_card (q : Fin k→K) (t : ℕ) (field : Field) :
    Fintype.card {y : PathSlots size q field // t≤(slotIndex size q field y).val} =
      ∑ i : {i : Fin k // t ≤ i.val},roleCount size field (q i.val) := by
  classical
  cases field with
  | state =>
    change Fintype.card {i : Fin k // t ≤ i.val}=_
    simp [roleCount]
  | interior =>
    change Fintype.card {y : (Σ i : Fin k,Fin (size (q i))) // t ≤ y.1.val}=_
    rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i : Fin k => Fin (size (q i))) (fun i => t ≤ i.val)),
      Fintype.card_sigma]
    simp [roleCount]

theorem merged_class_card (q q' : Fin k → K) (s : Patterns (PairSlots size q q'))
    (t : ℕ) (ht : t ≤ k) (hs : admissible size q q' s) (hsh : Shape size q q' s t)
    (hp : ∀ i : Fin k, i.val<t → q i=q' i) (field : Field) :
    Fintype.card (Quotient (s field)) =
      ∑ i : Fin (2*k-t), roleCount size field (mergeTypes t ht q q' i) := by
  classical
  rw [class_card size q q' s t hs hsh hp field,pathSlots_card,suffixSlots_card]
  calc
    _ = ∑ i : Fin k ⊕ {j : Fin k // t ≤ j.val}, Sum.elim
        (fun i => roleCount size field (q i)) (fun j => roleCount size field (q' j.val)) i := by
      rw [Fintype.sum_sum_type]
      rfl
    _ = _ := by
      apply Fintype.sum_equiv (indexEquiv k t ht)
      intro i
      cases i with
      | inl i => rw [mergeTypes_left]; rfl
      | inr i => rw [mergeTypes_right]; rfl

section Limit

variable [Fintype K] (T : ∀ h, Template (size h)) (hc : CanonicalTypes size T)

abbrev PatternTriples (k : ℕ) := Σ q : Fin k → K, Σ q' : Fin k → K, Patterns (PairSlots size q q')

abbrev isLeading {k : ℕ} (a : PatternTriples size k) : Prop :=
  admissible size a.1 a.2.1 a.2.2 ∧
    mass size a.1 a.2.1 a.2.2 =
      testNum size a.1 a.2.1 T a.2.2

noncomputable instance (k : ℕ) : DecidablePred (isLeading size T (k:=k)) := Classical.decPred _

abbrev LeadingFamily (k : ℕ) := {a : PatternTriples size k // isLeading size T a}

def prefixIndex (a : LeadingFamily size T k) : Fin (k+1) := by
  have h := leading_shape size T hc a.val.1 a.val.2.1 a.val.2.2 a.property.1 a.property.2
  exact ⟨Classical.choose h,Nat.lt_succ_of_le (Classical.choose_spec h).1⟩

omit [Fintype K] in theorem prefixIndex_shape (a : LeadingFamily size T k) :
    Shape size a.val.1 a.val.2.1 a.val.2.2 (prefixIndex size T hc a).val ∧
      ∀ i : Fin k, i.val<(prefixIndex size T hc a).val → a.val.1 i=a.val.2.1 i :=
  (Classical.choose_spec (leading_shape size T hc a.val.1 a.val.2.1 a.val.2.2 a.property.1 a.property.2)).2

def encodeLeading (a : LeadingFamily size T k) : Σ t : Fin (k+1), (Fin (2*k-t.val) → K) :=
  ⟨prefixIndex size T hc a,mergeTypes _ (Nat.le_of_lt_succ (prefixIndex size T hc a).isLt) a.val.1 a.val.2.1⟩

omit [Fintype K] in
/-- The encoding is injective: the merged type array recovers both
    ordered type arrays, and its prefix length recovers the complete
    equality pattern. -/
theorem encodeLeading_injective : Function.Injective (encodeLeading size T hc (k:=k)) := by
  rintro ⟨⟨q,q',s⟩,hs⟩ ⟨⟨r,r',z⟩,hz⟩ h
  let a : LeadingFamily size T k := ⟨⟨q,q',s⟩,hs⟩
  let b : LeadingFamily size T k := ⟨⟨r,r',z⟩,hz⟩
  let t := prefixIndex size T hc a
  let u := prefixIndex size T hc b
  have he : (⟨t,mergeTypes t.val (Nat.le_of_lt_succ t.isLt) q q'⟩ :
      Σ t : Fin (k+1), (Fin (2*k-t.val) → K)) =
      ⟨u,mergeTypes u.val (Nat.le_of_lt_succ u.isLt) r r'⟩ := h
  have ht : t=u := congrArg Sigma.fst he
  have h1 : Shape size q q' s t.val ∧ ∀ i : Fin k, i.val<t.val → q i=q' i :=
    prefixIndex_shape size T hc a
  have h2 : Shape size r r' z u.val ∧ ∀ i : Fin k, i.val<u.val → r i=r' i :=
    prefixIndex_shape size T hc b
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
  have hEq (r r' : Fin k → K) (z : Patterns (PairSlots size r r'))
      (hqr : q=r) (hqr' : q'=r')
      (hs : admissible size q q' s) (hz : admissible size r r' z)
      (h1 : Shape size q q' s t.val) (h2 : Shape size r r' z t.val) :
      (⟨q,q',s⟩ : PatternTriples size k) = ⟨r,r',z⟩ := by
    subst r
    subst r'
    rw [shape_unique size q q' s z t.val hs hz h1 h2]
  apply Subtype.ext
  exact hEq r r' z hqr hqr' hs.1 hz.1 h1.1 (ht.symm ▸ h2.1)

def leadWeight (s : LeadingFamily size T k) (a y : ℝ) : ℝ :=
  a^(Fintype.card (Quotient (s.val.2.2 .state))) *
    y^(Fintype.card (Quotient (s.val.2.2 .interior)))

def mergedWeight (s : Σ t : Fin (k+1),Fin (2*k-t.val)→K) (a y : ℝ) : ℝ :=
  a^(2*k-s.1.val)*y^(interiorCount size s.2)

omit [Fintype K] in theorem encodeLeading_weight (s : LeadingFamily size T k) (a y : ℝ) :
    leadWeight size T s a y=mergedWeight size (encodeLeading size T hc s) a y := by
  dsimp only [leadWeight,mergedWeight,encodeLeading]
  have ht := Nat.le_of_lt_succ (prefixIndex size T hc s).isLt
  rw [merged_class_card size _ _ _ _ ht s.property.1
      (prefixIndex_shape size T hc s).1 (prefixIndex_shape size T hc s).2 .state,
    merged_class_card size _ _ _ _ ht s.property.1
      (prefixIndex_shape size T hc s).1 (prefixIndex_shape size T hc s).2 .interior]
  simp [roleCount,interiorCount]

include hc
set_option maxHeartbeats 1500000 in
theorem leadingPairLimit_le (k : ℕ) (a y : ℝ) (ha : 0≤a) (hy : 0≤y) :
    leadingPairLimit size T k a y≤OverlapAsymptotics.momentRatio (lambda size a y) k := by
  classical
  have hf : leadingPairLimit size T k a y=∑ s : LeadingFamily size T k, leadWeight size T s a y := by
    let w : PatternTriples size k → ℝ := fun s =>
      a^(Fintype.card (Quotient (s.2.2 .state)))*y^(Fintype.card (Quotient (s.2.2 .interior)))
    let F : PatternTriples size k → ℝ := fun s => if isLeading size T s then w s else 0
    calc
      _ = ∑ q : Fin k→K,∑ z : Σ q' : Fin k→K,Patterns (PairSlots size q q'),F ⟨q,z⟩ := by
        unfold leadingPairLimit
        apply sum_congr rfl
        intro q _
        calc
          _ = ∑ q' : Fin k→K,∑ s : Patterns (PairSlots size q q'),F ⟨q,q',s⟩ := by
            apply sum_congr rfl
            intro q' _
            apply sum_congr rfl
            intro s _
            simp only [F,w,isLeading]
          _ = _ := (Fintype.sum_sigma' (fun q' (s : Patterns (PairSlots size q q')) => F ⟨q,q',s⟩)).symm
      _ = ∑ s : PatternTriples size k,F s :=
        (Fintype.sum_sigma' (fun q (z : Σ q' : Fin k→K,Patterns (PairSlots size q q')) => F ⟨q,z⟩)).symm
      _ = _ := by
        unfold F
        rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
        rfl
  rw [hf]
  calc
    _ = ∑ s : LeadingFamily size T k,mergedWeight size (encodeLeading size T hc s) a y :=
      sum_congr rfl fun s _ => encodeLeading_weight size T hc s a y
    _ = ∑ s∈Finset.univ.image (encodeLeading size T hc (k:=k)),mergedWeight size s a y := by
      rw [Finset.sum_image (fun x _ z _ h => encodeLeading_injective size T hc h)]
    _ ≤ ∑ s : Σ t : Fin (k+1),Fin (2*k-t.val)→K,mergedWeight size s a y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hy _)
    _ = _ := by
      have H (l : ℕ) : (∑ q : Fin l→K,a^l*y^interiorCount size q)=lambda size a y^l := by
        unfold lambda
        rw [Fintype.sum_pow]
        apply sum_congr rfl
        intro q _
        rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
        rfl
      calc
        _ = ∑ t : Fin (k+1),∑ q : Fin (2*k-t.val)→K,a^(2*k-t.val)*y^interiorCount size q :=
          Fintype.sum_sigma' (fun t (q : Fin (2*k-t.val)→K) => mergedWeight size ⟨t,q⟩ a y)
        _ = _ := by
          simp_rw [H]
          unfold OverlapAsymptotics.momentRatio
          rw [←Fin.sum_univ_eq_sum_range]
end Limit
end RandomThresholds.LMLeadingMomentBound

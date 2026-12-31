import RandomThresholds.LMSplitPatterns
open Finset Function Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMSplitMoment
open LMSplitPatterns LMActualPairPatterns PatternMoments LMActualPaths LMWitnessCounting LMPairStats LMLeadingPatternShape
variable {K : Type*} (size : K → ℕ) {k : ℕ} (q q' : Fin k → K)
variable {N A : ℕ} (f : Labellings size q N A 1) (g : Labellings size q' N A 1)
    (T : ∀ h,Template (size h))

abbrev SplitPool (N A : ℕ) := Labels (PoolType N A) SplitFixed

def poolSide (N A : ℕ) (b : Bool) : Pool N A ↪ SplitPool N A :=
  (poolEquiv N A).symm.toEmbedding.trans
    (((Function.Embedding.refl Bool).sumMap
      (⟨fun _ : Unit => b,by intro x y _; cases x; cases y; rfl⟩ : Unit ↪ Bool)).sumMap
      (Function.Embedding.refl _))

def splitCandidateTests (b : Bool) (q : Fin k → K)
    (f : Labellings size q N A 1) : Finset (Finset (SplitPool N A)) :=
  (candidateTests size T q f).image (Finset.image (poolSide N A b))

theorem split_label (b : Bool) (x : PatternMoments.Slots (PairSlots size q q') Fixed) :
    labelMap _ _ SplitFixed (pairRaw size q q' f g) (split size q q' b x) =
      poolSide N A b (poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) x)) := by
  rcases x with (b'|u)|⟨i,x⟩
  · rfl
  · rfl
  · cases i <;> rfl

theorem splitSlotTests_image :
    (splitSlotTests size q q' T).image (Finset.image (labelMap _ _ SplitFixed (pairRaw size q q' f g))) =
      splitCandidateTests size T false q f ∪ splitCandidateTests size T true q' g := by
  unfold splitSlotTests splitCandidateTests candidateTests
  simp only [Finset.image_union,Finset.biUnion_image]
  have hl (i : Fin k) : labelMap _ _ SplitFixed (pairRaw size q q' f g) ∘
      (split size q q' false ∘ leftBlockSlot size q q' i) =
        poolSide N A false ∘ blockMap size q f i := funext fun x => by
    change labelMap _ _ SplitFixed (pairRaw size q q' f g) (split size q q' false (leftBlockSlot size q q' i x)) = _
    rw [split_label,leftBlockSlot_label]
    rfl
  have hr (i : Fin k) : labelMap _ _ SplitFixed (pairRaw size q q' f g) ∘
      (split size q q' true ∘ rightBlockSlot size q q' i) =
        poolSide N A true ∘ blockMap size q' g i := funext fun x => by
    change labelMap _ _ SplitFixed (pairRaw size q q' f g) (split size q q' true (rightBlockSlot size q q' i x)) = _
    rw [split_label,rightBlockSlot_label]
    rfl
  congr 1
  · apply Finset.biUnion_congr rfl
    intro i _
    rw [Finset.image_image,←image_map_comp,hl]
    unfold blockTests
    simp only [Finset.map_eq_image,Finset.image_image,←image_map_comp]
  · apply Finset.biUnion_congr rfl
    intro i _
    rw [Finset.image_image,←image_map_comp,hr]
    unfold blockTests
    simp only [Finset.map_eq_image,Finset.image_image,←image_map_comp]

theorem splitSlotTests_card :
    (splitCandidateTests size T false q f ∪ splitCandidateTests size T true q' g).card =
      LMHyperPatterns.labelTestCount _ _ SplitFixed (splitSlotTests size q q' T) (pairRaw size q q' f g) := by
  rw [← splitSlotTests_image size q q' f g T]
  unfold LMHyperPatterns.labelTestCount
  congr 1
  ext e
  simp only [Finset.mem_image]
  constructor <;> rintro ⟨a,ha,h⟩ <;> refine ⟨a,ha,?_⟩ <;> rw [←h] <;> ext v <;> simp only [Finset.mem_image]

theorem actual_split_pair_grouped (p : ℝ) :
    (∑ fg : Labellings size q N A 1 × Labellings size q' N A 1,
      p^((splitCandidateTests size T false q fg.1) ∪ (splitCandidateTests size T true q' fg.2)).card) =
      ∑ s : Patterns (PairSlots size q q'),
        if admissible size q q' s then LMHyperPatterns.patternWeight _ (PoolType N A) SplitFixed
          (splitSlotTests size q q' T) s p else 0 := by
  rw [← LMHyperPatterns.grouped_test_weight _ _ SplitFixed (splitSlotTests size q q' T) p (admissible size q q')]
  let e := pairRawEquiv size q q' N A
  calc
    _ = ∑ h : {f : RawLabel (PairSlots size q q') (PoolType N A) //
          admissible size q q' (kernel _ _ f)},
        p^(LMHyperPatterns.labelTestCount _ _ SplitFixed (splitSlotTests size q q' T) h.val) := by
      apply Fintype.sum_equiv e
      intro fg
      exact congrArg (fun n => p^n) (splitSlotTests_card size q q' fg.1 fg.2 T)
    _ = _ := by rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem split_weight (s : Patterns (PairSlots size q q')) (p : ℝ) :
    LMHyperPatterns.patternWeight (PairSlots size q q') (PoolType N A) SplitFixed
      (splitSlotTests size q q' T) s p =
      ((N-1).descFactorial (Fintype.card (Quotient (s .state))):ℝ) *
        (A.descFactorial (Fintype.card (Quotient (s .interior))):ℝ) *
        p^splitNum size q q' T s := by
  unfold LMHyperPatterns.patternWeight splitNum splitClassTests LMHyperPatterns.classTestCount
  rw [field_univ]
  simp [PoolType]
  apply Or.inl
  congr 2
  ext e
  simp only [Finset.mem_image]
  constructor <;> rintro ⟨a,ha,h⟩ <;> refine ⟨a,ha,?_⟩ <;> rw [←h] <;> ext v <;> simp only [Finset.mem_image]

theorem split_pattern_weight_limit (T : ∀ h,Template (size h)) (s : Patterns (PairSlots size q q'))
    (hs : admissible size q q' s) (N A : ℕ → ℕ) (p : ℕ → ℝ) (a y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n:ℝ)*(p n)^2) atTop (𝓝 a))
    (hAp : Tendsto (fun n => (A n:ℝ)*(p n)^2) atTop (𝓝 y)) :
    Tendsto (fun n => LMHyperPatterns.patternWeight _ (PoolType (N n) (A n)) SplitFixed
      (splitSlotTests size q q' T) s (p n)) atTop
      (𝓝 (if mass size q q' s=splitNum size q q' T s then
      a^(Fintype.card (Quotient (s .state)))*y^(Fintype.card (Quotient (s .interior))) else 0)) := by
  classical
  let b := Fintype.card (Quotient (s .state))
  let d := Fintype.card (Quotient (s .interior))
  let e := splitNum size q q' T s
  have hle : 2*(b+d)≤e := split_no_positive size q q' T s hs
  have hp2 : Tendsto (fun n => (p n)^2) atTop (𝓝 0) := by simpa using hp.pow 2
  have h1 := WitnessCounting.descFactorial_scaled_tendsto N (fun n => (p n)^2) a 1 b hN hp2 hNp
  have h2 := WitnessCounting.descFactorial_scaled_tendsto A (fun n => (p n)^2) y 0 d hA hp2 hAp
  have H := (h1.mul h2).mul (hp.pow (e-2*(b+d)))
  have hfun : (fun n => LMHyperPatterns.patternWeight _ (PoolType (N n) (A n)) SplitFixed
      (splitSlotTests size q q' T) s (p n)) =
      fun n => (((N n-1).descFactorial b:ℝ)*(p n^2)^b) *
        (((A n).descFactorial d:ℝ)*(p n^2)^d) * (p n)^(e-2*(b+d)) := by
    funext n
    rw [split_weight]
    change ((N n-1).descFactorial b:ℝ)*((A n).descFactorial d:ℝ)*p n^e=_
    have he : e=2*b+2*d+(e-2*(b+d)) := by omega
    conv_lhs => rw [he]
    simp only [pow_add,pow_mul]
    ring
  rw [hfun]
  by_cases he : mass size q q' s=splitNum size q q' T s
  · have he' : e-2*(b+d)=0 := by
      change 2*(b+d)=e at he
      omega
    simpa only [he,ite_true,he',pow_zero,mul_one,Nat.sub_zero,b,d] using H
  · have he' : e-2*(b+d)≠0 := by
      change 2*(b+d)≠e at he
      omega
    simpa only [he,ite_false,zero_pow he',mul_zero,Nat.sub_zero] using H


section Aggregate
variable [Fintype K]

def splitMomentSum (k N A : ℕ) (p : ℝ) : ℝ :=
  ∑ q : Fin k→K,∑ q' : Fin k→K,
    ∑ fg : Labellings size q N A 1 × Labellings size q' N A 1,
      p^((splitCandidateTests size T false q fg.1)∪splitCandidateTests size T true q' fg.2).card

def splitLeadingLimit (k : ℕ) (a y : ℝ) : ℝ :=
  ∑ q : Fin k→K,∑ q' : Fin k→K,∑ s : Patterns (PairSlots size q q'),
    if admissible size q q' s ∧ mass size q q' s=splitNum size q q' T s then
      a^(Fintype.card (Quotient (s .state)))*y^(Fintype.card (Quotient (s .interior))) else 0

theorem splitMoment_tendsto (k : ℕ) (N A : ℕ→ℕ) (p : ℕ→ℝ) (a y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n:ℝ)*(p n)^2) atTop (𝓝 a))
    (hAp : Tendsto (fun n => (A n:ℝ)*(p n)^2) atTop (𝓝 y)) :
    Tendsto (fun n => splitMomentSum size T k (N n) (A n) (p n)) atTop
      (𝓝 (splitLeadingLimit size T k a y)) := by
  unfold splitMomentSum splitLeadingLimit
  simp_rw [actual_split_pair_grouped]
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro q' _
  apply tendsto_finsetSum
  intro s _
  by_cases hs : admissible size q q' s
  · simp_rw [ite_eq_left hs,show (admissible size q q' s ∧ mass size q q' s=splitNum size q q' T s) ↔ mass size q q' s=splitNum size q q' T s from and_iff_right hs]
    exact split_pattern_weight_limit size q q' T s hs N A p a y hN hA hp hNp hAp
  · simp_rw [ite_eq_right hs,ite_eq_right (show ¬(admissible size q q' s ∧ mass size q q' s=splitNum size q q' T s) from fun h => hs h.1)]
    exact tendsto_const_nhds

open LMLeadingMomentBound in
theorem splitLeadingLimit_le (hc : CanonicalTypes size T) (k : ℕ) (a y : ℝ)
    (ha : 0≤a) (hy : 0≤y) :
    splitLeadingLimit size T k a y ≤ (lambda size a y)^(2*k) := by
  unfold splitLeadingLimit
  let w (q : Fin k→K) := a^k*y^interiorCount size q
  have hw (q q' : Fin k→K) :
      (∑ s : Patterns (PairSlots size q q'),
        if admissible size q q' s ∧ mass size q q' s=splitNum size q q' T s then
          a^(Fintype.card (Quotient (s .state)))*y^(Fintype.card (Quotient (s .interior))) else 0) ≤ w q*w q' := by
    let good (s : Patterns (PairSlots size q q')) :=
      admissible size q q' s ∧ mass size q q' s=splitNum size q q' T s
    let U := (Finset.univ : Finset (Patterns (PairSlots size q q'))).filter good
    have hU : U.card≤1 := by
      apply Finset.card_le_one.mpr
      intro s hs z hz
      have h1 : good s := (mem_filter.mp hs).2
      have h2 : good z := (mem_filter.mp hz).2
      exact shape_unique size q q' s z 0 h1.1 h2.1
        (split_leading_shape size q q' T s hc h1.1 h1.2)
        (split_leading_shape size q q' T z hc h2.1 h2.2)
    change (∑ s,if good s then _ else 0)≤_
    rw [←Finset.sum_filter]
    calc
      _ = ∑ _s∈U,w q*w q' := by
        apply sum_congr rfl
        intro s hs
        have hg : good s := (mem_filter.mp hs).2
        have hsh := split_leading_shape size q q' T s hc hg.1 hg.2
        have hpre : ∀ i : Fin k,i.val<0→q i=q' i := by intro i hi; omega
        have hcc (field : Field) : Fintype.card (Quotient (s field))=
            Fintype.card (PathSlots size q field)+Fintype.card (PathSlots size q' field) := by
          rw [class_card size q q' s 0 hg.1 hsh hpre field]
          congr 1
          exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun z : PathSlots size q' field => Nat.zero_le (slotIndex size q' field z).val))
        have hstate : Fintype.card (Quotient (s .state))=k+k := by
          rw [hcc]
          simp [PathSlots]
        have hinterior : Fintype.card (Quotient (s .interior))=
            interiorCount size q+interiorCount size q' := by
          rw [hcc]
          simp [PathSlots,LMActualPaths.Slots,Fintype.card_sigma,interiorCount]
        rw [hstate,hinterior]
        simp only [w,pow_add]
        ring
      _ = (U.card:ℝ)*(w q*w q') := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_of_le_one_left
        · exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hy _))
            (mul_nonneg (pow_nonneg ha _) (pow_nonneg hy _))
        · exact_mod_cast hU
  calc
    _ ≤ ∑ q : Fin k→K,∑ q' : Fin k→K,w q*w q' :=
      sum_le_sum fun q _ => sum_le_sum fun q' _ => hw q q'
    _ = (∑ q : Fin k→K,w q)^2 := by rw [pow_two,sum_mul]; simp_rw [mul_sum]
    _ = _ := by
      have H : (∑ q : Fin k→K,w q)=lambda size a y^k := by
        unfold lambda
        rw [Fintype.sum_pow]
        apply sum_congr rfl
        intro q _
        rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
        rfl
      rw [H,←pow_mul,Nat.mul_comm]
end Aggregate
end RandomThresholds.LMSplitMoment

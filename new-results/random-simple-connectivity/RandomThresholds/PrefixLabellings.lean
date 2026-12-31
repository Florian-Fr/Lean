import RandomThresholds.LeadingPrefixes

noncomputable section

namespace RandomThresholds.PrefixLabellings

/-- The canonical slot of a path's first branch. Root slots are absent
    from this free-label index. -/
def leftSlot (b t : ℕ) (ht : t ≤ b) : Fin b ↪ Fin (2*b-t) :=
  ⟨fun i => ⟨i,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun x : Fin (2*b-t) => x.val) h)⟩


def rightIndex (b t i : ℕ) : ℕ := if i<t then i else b+i-t

/-- The second branch reuses precisely its first t slots. -/
def rightSlot (b t : ℕ) (ht : t ≤ b) : Fin b ↪ Fin (2*b-t) :=
  ⟨fun i => ⟨rightIndex b t i, by unfold rightIndex; split <;> omega⟩,by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun x : Fin (2*b-t) => x.val) h
    change rightIndex b t i = rightIndex b t j at hh
    unfold rightIndex at hh
    by_cases hi : i.val<t <;> by_cases hj : j.val<t <;> simp only [hi,hj,ite_true,ite_false] at hh <;> omega⟩

theorem slots_eq (b t : ℕ) (ht : t ≤ b) (i j : Fin b) :
    leftSlot b t ht i = rightSlot b t ht j ↔ i=j ∧ i.val<t := by
  constructor
  · intro h
    have hh := congrArg (fun x : Fin (2*b-t) => x.val) h
    change i.val = rightIndex b t j at hh
    unfold rightIndex at hh
    by_cases hj : j.val<t
    · rw [ite_eq_left hj] at hh
      exact ⟨Fin.ext hh,by omega⟩
    · rw [ite_eq_right hj] at hh
      omega
  · rintro ⟨rfl,h⟩
    apply Fin.ext
    change i.val = rightIndex b t i
    exact (ite_eq_left h).symm

/-- Ordered pairs of simple state paths with prescribed overlap t
    are exactly two injective state-label assignments with the stated
    equality pattern. The common fixed starting state is omitted. -/
def PairLabels (b t M : ℕ) :=
  {f : (Fin b ↪ Fin M) × (Fin b ↪ Fin M) //
    ∀ i j, f.1 i = f.2 j ↔ i=j ∧ i.val<t}

def mergeLabels (b t M : ℕ) (ht : t ≤ b) (f : PairLabels b t M) :
    Fin (2*b-t) ↪ Fin M := by
  let g : Fin (2*b-t) → Fin M := fun i =>
    if h : i.val < b then f.val.1 ⟨i.val,h⟩ else f.val.2 ⟨i.val-b+t,by omega⟩
  refine ⟨g,?_⟩
  intro i j h
  change (if h : i.val < b then f.val.1 ⟨i.val,h⟩ else f.val.2 ⟨i.val-b+t,by omega⟩) =
      (if h : j.val < b then f.val.1 ⟨j.val,h⟩ else f.val.2 ⟨j.val-b+t,by omega⟩) at h
  split at h <;> split at h
  · exact Fin.ext (congrArg (fun x : Fin b => x.val) (f.val.1.injective h))
  · have hh := (f.property _ _).mp h
    have hv := congrArg (fun x : Fin b => x.val) hh.1
    change i.val = j.val-b+t at hv
    have hlt : i.val<t := hh.2
    omega
  · have hh := (f.property _ _).mp h.symm
    have hv := congrArg (fun x : Fin b => x.val) hh.1
    change j.val = i.val-b+t at hv
    have hlt : j.val<t := hh.2
    omega
  · have hh := congrArg (fun x : Fin b => x.val) (f.val.2.injective h)
    change i.val-b+t = j.val-b+t at hh
    exact Fin.ext (by omega)

theorem mergeLabels_left (b t M : ℕ) (ht : t ≤ b) (f : PairLabels b t M) (i : Fin b) :
    mergeLabels b t M ht f (leftSlot b t ht i) = f.val.1 i := by
  unfold mergeLabels leftSlot
  change (if h : i.val < b then f.val.1 ⟨i.val,h⟩ else f.val.2 ⟨i.val-b+t,by omega⟩) = _
  rw [dite_eq_left i.isLt]

theorem mergeLabels_right (b t M : ℕ) (ht : t ≤ b) (f : PairLabels b t M) (i : Fin b) :
    mergeLabels b t M ht f (rightSlot b t ht i) = f.val.2 i := by
  by_cases h : i.val<t
  · have he : rightSlot b t ht i = leftSlot b t ht i := ((slots_eq b t ht i i).mpr ⟨rfl,h⟩).symm
    rw [he,mergeLabels_left]
    exact (f.property i i).mpr ⟨rfl,h⟩
  · have he : rightSlot b t ht i = ⟨b+i-t,by omega⟩ := by
      apply Fin.ext
      change rightIndex b t i = b+i.val-t
      exact ite_eq_right h
    rw [he]
    unfold mergeLabels
    change (if h : b+i.val-t < b then _ else f.val.2 ⟨b+i.val-t-b+t,by omega⟩) = _
    rw [dite_eq_right (show ¬b+i.val-t<b by omega)]
    apply congrArg f.val.2
    apply Fin.ext
    change b+i.val-t-b+t=i.val
    omega

def splitLabels (b t M : ℕ) (ht : t≤b) (f : Fin (2*b-t) ↪ Fin M) :
    PairLabels b t M :=
  ⟨⟨(leftSlot b t ht).trans f,(rightSlot b t ht).trans f⟩,by
    intro i j
    exact (f.injective.eq_iff).trans (slots_eq b t ht i j)⟩

def pairLabelsEquiv (b t M : ℕ) (ht : t ≤ b) :
    PairLabels b t M ≃ (Fin (2*b-t) ↪ Fin M) where
  toFun := mergeLabels b t M ht
  invFun := splitLabels b t M ht
  left_inv f := by
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      change mergeLabels b t M ht f (leftSlot b t ht i) = f.val.1 i
      exact mergeLabels_left b t M ht f i
    · apply Function.Embedding.ext
      intro i
      change mergeLabels b t M ht f (rightSlot b t ht i) = f.val.2 i
      exact mergeLabels_right b t M ht f i
  right_inv f := by
    apply Function.Embedding.ext
    intro i
    by_cases hi : i.val < b
    · let j : Fin b := ⟨i.val,hi⟩
      have he : leftSlot b t ht j = i := Fin.ext rfl
      rw [← he,mergeLabels_left]
      rfl
    · let j : Fin b := ⟨i.val-b+t,by omega⟩
      have he : rightSlot b t ht j = i := by
        apply Fin.ext
        change rightIndex b t j = i.val
        unfold rightIndex
        rw [ite_eq_right (show ¬j.val<t by dsimp [j]; omega)]
        dsimp [j]
        omega
      rw [← he,mergeLabels_right]
      rfl

/-- Exact falling-factorial count of same-root path pairs with fixed
    common prefix. No asymptotic or unrestricted-label approximation. -/
theorem pair_labels_card (b t M : ℕ) (ht : t≤b) [Fintype (PairLabels b t M)] :
    Fintype.card (PairLabels b t M) = M.descFactorial (2*b-t) := by
  rw [Fintype.card_congr (pairLabelsEquiv b t M ht),Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]


/-- The predicate defining pair labels lives over a finite product of
    injections, so the whole family is finite independently of t≤b. -/
noncomputable instance pairLabelsFintype (b t M : ℕ) : Fintype (PairLabels b t M) := by
  letI : Finite (PairLabels b t M) := Finite.of_injective (fun f => f.val) Subtype.val_injective
  exact Fintype.ofFinite _


section Disjoint

open Set

variable {A B W : Type*}

/-- Disjoint embeddings into the same pool are the same thing as a
    single embedding of the disjoint union. -/
def disjointEmbeddingEquiv :
    {p : (A ↪ W) × (B ↪ W) // Disjoint (Set.range p.1) (Set.range p.2)} ≃
      ((A ⊕ B) ↪ W) where
  toFun p := ⟨Sum.elim p.val.1 p.val.2,by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (p.val.1.injective h)
      | inr j => exact False.elim (Set.disjoint_left.mp p.property ⟨i,rfl⟩ ⟨j,h.symm⟩)
    | inr i =>
      cases j with
      | inl j => exact False.elim (Set.disjoint_left.mp p.property ⟨j,rfl⟩ ⟨i,h⟩)
      | inr j => exact congrArg Sum.inr (p.val.2.injective h)⟩
  invFun f := ⟨⟨⟨fun a => f (Sum.inl a),fun _ _ h => Sum.inl.inj (f.injective h)⟩,
      ⟨fun b => f (Sum.inr b),fun _ _ h => Sum.inr.inj (f.injective h)⟩⟩,by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha⟩ ⟨b,hb⟩
    exact Sum.inl_ne_inr (f.injective (ha.trans hb.symm))⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Function.Embedding.ext <;> intro i <;> rfl
  right_inv p := by
    apply Function.Embedding.ext
    intro i
    cases i <;> rfl

theorem mergeLabels_range (b t M : ℕ) (ht : t≤b) (f : PairLabels b t M) :
    Set.range (mergeLabels b t M ht f) = Set.range f.val.1 ∪ Set.range f.val.2 := by
  ext x
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i.val<b
    · left
      let j : Fin b := ⟨i.val,h⟩
      have he : leftSlot b t ht j = i := Fin.ext rfl
      exact ⟨j,(mergeLabels_left b t M ht f j).symm.trans (he.symm ▸ hi)⟩
    · right
      let j : Fin b := ⟨i.val-b+t,by omega⟩
      have he : rightSlot b t ht j = i := by
        apply Fin.ext
        change rightIndex b t j = i.val
        unfold rightIndex
        rw [ite_eq_right (show ¬j.val<t by dsimp [j]; omega)]
        dsimp [j]
        omega
      exact ⟨j,(mergeLabels_right b t M ht f j).symm.trans (he.symm ▸ hi)⟩
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨leftSlot b t ht i,(mergeLabels_left b t M ht f i).trans hi⟩
    · exact ⟨rightSlot b t ht j,(mergeLabels_right b t M ht f j).trans hj⟩

/-- The four-path distinct-root leading labels, with t and u shared
    prefixes in their respective pairs, are two pair labels with disjoint
    state ranges. -/
def TwoPairLabels (b t u M : ℕ) :=
  {q : PairLabels b t M × PairLabels b u M //
    Disjoint (Set.range q.1.val.1 ∪ Set.range q.1.val.2)
      (Set.range q.2.val.1 ∪ Set.range q.2.val.2)}

def twoPairEquiv (b t u M : ℕ) (ht : t≤b) (hu : u≤b) :
    TwoPairLabels b t u M ≃
      ((Fin (2*b-t) ⊕ Fin (2*b-u)) ↪ Fin M) := by
  let e := Equiv.prodCongr (pairLabelsEquiv b t M ht) (pairLabelsEquiv b u M hu)
  apply Equiv.trans _ disjointEmbeddingEquiv
  refine Equiv.subtypeEquiv e ?_
  intro q
  change Disjoint (Set.range q.1.val.1 ∪ Set.range q.1.val.2)
      (Set.range q.2.val.1 ∪ Set.range q.2.val.2) ↔
    Disjoint (Set.range (mergeLabels b t M ht q.1)) (Set.range (mergeLabels b u M hu q.2))
  rw [mergeLabels_range,mergeLabels_range]

noncomputable instance twoPairLabelsFintype (b t u M : ℕ) : Fintype (TwoPairLabels b t u M) := by
  letI : Finite (TwoPairLabels b t u M) := Finite.of_injective (fun f => f.val) Subtype.val_injective
  exact Fintype.ofFinite _

/-- Exact falling factorial count of disjoint two-root pairs. -/
theorem twoPairLabels_card (b t u M : ℕ) (ht : t≤b) (hu : u≤b) :
    Fintype.card (TwoPairLabels b t u M) = M.descFactorial ((2*b-t)+(2*b-u)) := by
  rw [Fintype.card_congr (twoPairEquiv b t u M ht hu),Fintype.card_embedding_eq,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]

end Disjoint

section PairWeights

open WitnessCounting Filter Topology Finset
open scoped BigOperators

variable {K : Type*} [Fintype K] (typ : K → DiskType)

abbrev PairRealizations (b t : ℕ) (q : Fin (2*b-t) → K) (N A B D roots : ℕ) :=
  PairLabels b t (N-roots) × (Fin (countA typ q) ↪ Fin A) ×
    (Fin (countB typ q) ↪ Fin B) × (Fin (countD typ q) ↪ Fin D)

omit [Fintype K] in
/-- Actual pair realization count with shared state prefix and all
    distinct internal roles. The latter are indexed by the distinct
    blocks, rather than by the repeated occurrences of their templates. -/
theorem pairRealizations_card (b t : ℕ) (ht : t≤b) (q : Fin (2*b-t) → K)
    (N A B D roots : ℕ) :
    Fintype.card (PairRealizations typ b t q N A B D roots) =
      Fintype.card (Labellings typ q N A B D roots) := by
  unfold PairRealizations Labellings
  simp only [Fintype.card_prod,pair_labels_card b t _ ht,Fintype.card_embedding_eq,Fintype.card_fin]

def pairExpected (b t : ℕ) (q : Fin (2*b-t) → K) (N A B D roots : ℕ) (p : ℝ) : ℝ :=
  (Fintype.card (PairRealizations typ b t q N A B D roots) : ℝ)*p^(tests typ q)

omit [Fintype K] in theorem pairExpected_eq (b t : ℕ) (ht : t≤b) (q : Fin (2*b-t) → K)
    (N A B D roots : ℕ) (p : ℝ) :
    pairExpected typ b t q N A B D roots p = leadingWeight typ q N A B D roots p := by
  unfold pairExpected leadingWeight
  rw [pairRealizations_card typ b t ht]

/-- Summed over the b+1 feasible prefixes and all their ordered block
    types, the leading same-root second-moment contribution is exact. -/
def prefixPairMoment (b N A B D roots : ℕ) (p : ℝ) : ℝ :=
  ∑ t : Fin (b+1), ∑ q : Fin (2*b-t.val) → K, pairExpected typ b t q N A B D roots p

theorem prefixPairMoment_tendsto (b : ℕ)
    (N A B D : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*p n) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n)^3) atTop (𝓝 y)) :
    Tendsto (fun n => prefixPairMoment typ b (N n) (A n) (B n) (D n) roots (p n))
      atTop (𝓝 (OverlapAsymptotics.momentRatio (lambda typ y) b)) := by
  unfold prefixPairMoment OverlapAsymptotics.momentRatio
  rw [← Fin.sum_univ_eq_sum_range]
  apply tendsto_finsetSum
  intro t _
  have ht : t.val≤b := Nat.le_of_lt_succ t.isLt
  simp_rw [pairExpected_eq typ b t.val ht]
  exact total_leading_weight_tendsto typ (2*b-t.val) N A B D p y roots
    hN hA hB hD hp hNp hAp hBp hDp


abbrev TwoPairRealizations (b t u : ℕ) (q : Fin ((2*b-t)+(2*b-u)) → K)
    (N A B D roots : ℕ) :=
  TwoPairLabels b t u (N-roots) × (Fin (countA typ q) ↪ Fin A) ×
    (Fin (countB typ q) ↪ Fin B) × (Fin (countD typ q) ↪ Fin D)

omit [Fintype K] in theorem twoPairRealizations_card (b t u : ℕ) (ht : t≤b) (hu : u≤b)
    (q : Fin ((2*b-t)+(2*b-u)) → K) (N A B D roots : ℕ) :
    Fintype.card (TwoPairRealizations typ b t u q N A B D roots) =
      Fintype.card (Labellings typ q N A B D roots) := by
  unfold TwoPairRealizations Labellings
  simp only [Fintype.card_prod,twoPairLabels_card b t u _ ht hu,
    Fintype.card_embedding_eq,Fintype.card_fin]

def twoPairExpected (b t u : ℕ) (q : Fin ((2*b-t)+(2*b-u)) → K)
    (N A B D roots : ℕ) (p : ℝ) : ℝ :=
  (Fintype.card (TwoPairRealizations typ b t u q N A B D roots) : ℝ)*p^(tests typ q)

omit [Fintype K] in theorem twoPairExpected_eq (b t u : ℕ) (ht : t≤b) (hu : u≤b)
    (q : Fin ((2*b-t)+(2*b-u)) → K) (N A B D roots : ℕ) (p : ℝ) :
    twoPairExpected typ b t u q N A B D roots p = leadingWeight typ q N A B D roots p := by
  unfold twoPairExpected leadingWeight
  rw [twoPairRealizations_card typ b t u ht hu]

def prefixTwoPairMoment (b N A B D roots : ℕ) (p : ℝ) : ℝ :=
  ∑ t : Fin (b+1), ∑ u : Fin (b+1), ∑ q : Fin ((2*b-t.val)+(2*b-u.val)) → K,
    twoPairExpected typ b t u q N A B D roots p

/-- The exact leading distinct-root four-path contribution factors in
    the limit into the square of the same-root second-moment constant. -/
theorem prefixTwoPairMoment_tendsto (b : ℕ)
    (N A B D : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*p n) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n)^3) atTop (𝓝 y)) :
    Tendsto (fun n => prefixTwoPairMoment typ b (N n) (A n) (B n) (D n) roots (p n))
      atTop (𝓝 ((OverlapAsymptotics.momentRatio (lambda typ y) b)^2)) := by
  have he : (OverlapAsymptotics.momentRatio (lambda typ y) b)^2 =
      ∑ t : Fin (b+1), ∑ u : Fin (b+1), lambda typ y^((2*b-t.val)+(2*b-u.val)) := by
    unfold OverlapAsymptotics.momentRatio
    rw [← Fin.sum_univ_eq_sum_range,pow_two,sum_mul]
    simp_rw [mul_sum,pow_add]
  rw [he]
  unfold prefixTwoPairMoment
  apply tendsto_finsetSum
  intro t _
  apply tendsto_finsetSum
  intro u _
  have ht : t.val≤b := Nat.le_of_lt_succ t.isLt
  have hu : u.val≤b := Nat.le_of_lt_succ u.isLt
  simp_rw [twoPairExpected_eq typ b t.val u.val ht hu]
  exact total_leading_weight_tendsto typ ((2*b-t.val)+(2*b-u.val)) N A B D p y roots
    hN hA hB hD hp hNp hAp hBp hDp

end PairWeights

end RandomThresholds.PrefixLabellings

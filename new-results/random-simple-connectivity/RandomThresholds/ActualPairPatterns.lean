import RandomThresholds.PatternMoments

open Finset Function Set
open scoped BigOperators
noncomputable section

namespace RandomThresholds.ActualPairPatterns
open WitnessCounting ActualWitnessPaths PatternMoments

inductive Field where
  | state | a | b | d
  deriving DecidableEq

instance : Fintype Field where
  elems := {.state,.a,.b,.d}
  complete := by intro x; cases x <;> simp

def fieldWeight : Field → ℕ
  | .state => 1
  | .a => 2
  | .b => 2
  | .d => 3

variable {K : Type*} (typ : K → DiskType)

abbrev PathSlots {k : ℕ} (q : Fin k → K) : Field → Type
  | .state => Fin k
  | .a => SlotsA typ q
  | .b => SlotsB typ q
  | .d => SlotsD typ q

abbrev PairSlots {k : ℕ} (q q' : Fin k → K) (i : Field) :=
  PathSlots typ q i ⊕ PathSlots typ q' i

abbrev PoolType (N A B D : ℕ) : Field → Type
  | .state => Fin (N-1)
  | .a => Fin A
  | .b => Fin B
  | .d => Fin D

instance {k : ℕ} (q : Fin k → K) (i : Field) : Fintype (PathSlots typ q i) := by
  cases i <;> unfold PathSlots <;> infer_instance

instance {k : ℕ} (q q' : Fin k → K) (i : Field) : Fintype (PairSlots typ q q' i) := by
  unfold PairSlots
  infer_instance

instance (N A B D : ℕ) (i : Field) : Fintype (PoolType N A B D i) := by
  cases i <;> unfold PoolType <;> infer_instance

/-- The generic free-pool labels plus the fixed root are just the
    concrete exposed graph labels, with a different sum association. -/
def poolEquiv (N A B D : ℕ) : Labels (PoolType N A B D) Unit ≃ Pool N A B D where
  toFun
    | Sum.inl _ => Sum.inl (Sum.inl ())
    | Sum.inr ⟨.state,x⟩ => Sum.inl (Sum.inr x)
    | Sum.inr ⟨.a,x⟩ => Sum.inr (Sum.inl x)
    | Sum.inr ⟨.b,x⟩ => Sum.inr (Sum.inr (Sum.inl x))
    | Sum.inr ⟨.d,x⟩ => Sum.inr (Sum.inr (Sum.inr x))
  invFun
    | Sum.inl (Sum.inl _) => Sum.inl ()
    | Sum.inl (Sum.inr x) => Sum.inr ⟨.state,x⟩
    | Sum.inr (Sum.inl x) => Sum.inr ⟨.a,x⟩
    | Sum.inr (Sum.inr (Sum.inl x)) => Sum.inr ⟨.b,x⟩
    | Sum.inr (Sum.inr (Sum.inr x)) => Sum.inr ⟨.d,x⟩
  left_inv := by
    rintro (_|⟨i,x⟩)
    · rfl
    · cases i <;> rfl
  right_inv := by
    rintro ((_ | _) | (_ | (_ | _))) <;> rfl

noncomputable instance (N A B D : ℕ) : DecidableEq (Labels (PoolType N A B D) Unit) := Classical.decEq _

/-- The path labelling data as embeddings of each field's actual
    template-role slots, with no additional enumeration choices. -/
def roleLabels {k N A B D : ℕ} {q : Fin k → K}
    (f : Labellings typ q N A B D 1) : ∀ i, PathSlots typ q i ↪ PoolType N A B D i
  | .state => f.1
  | .a => (slotEquivA typ q).toEmbedding.trans f.2.1
  | .b => (slotEquivB typ q).toEmbedding.trans f.2.2.1
  | .d => (slotEquivD typ q).toEmbedding.trans f.2.2.2

def roleLabelsEquiv {k : ℕ} (q : Fin k → K) (N A B D : ℕ) :
    Labellings typ q N A B D 1 ≃ (∀ i, PathSlots typ q i ↪ PoolType N A B D i) where
  toFun := roleLabels typ
  invFun g := ⟨g .state,(slotEquivA typ q).symm.toEmbedding.trans (g .a),
    (slotEquivB typ q).symm.toEmbedding.trans (g .b),
    (slotEquivD typ q).symm.toEmbedding.trans (g .d)⟩
  left_inv f := by
    rcases f with ⟨s,a,b,d⟩
    simp only [roleLabels,Prod.mk.injEq,true_and]
    refine ⟨?_,?_,?_⟩
    · apply Function.Embedding.ext
      intro x
      change a (slotEquivA typ q ((slotEquivA typ q).symm x)) = a x
      rw [Equiv.apply_symm_apply]
    · apply Function.Embedding.ext
      intro x
      change b (slotEquivB typ q ((slotEquivB typ q).symm x)) = b x
      rw [Equiv.apply_symm_apply]
    · apply Function.Embedding.ext
      intro x
      change d (slotEquivD typ q ((slotEquivD typ q).symm x)) = d x
      rw [Equiv.apply_symm_apply]
  right_inv g := by
    funext i
    cases i <;> apply Function.Embedding.ext <;> intro x
    · rfl
    · change g .a ((slotEquivA typ q).symm ((slotEquivA typ q) x)) = g .a x
      rw [Equiv.symm_apply_apply]
    · change g .b ((slotEquivB typ q).symm ((slotEquivB typ q) x)) = g .b x
      rw [Equiv.symm_apply_apply]
    · change g .d ((slotEquivD typ q).symm ((slotEquivD typ q) x)) = g .d x
      rw [Equiv.symm_apply_apply]

/-- An admissible pair pattern is injective on each separate path's
    slots; collisions are possible only between the two paths. -/
abbrev admissible {k : ℕ} (q q' : Fin k → K) (s : Patterns (PairSlots typ q q')) : Prop :=
  ∀ i, (∀ x y : PathSlots typ q i, (s i).r (Sum.inl x) (Sum.inl y) → x=y) ∧
    (∀ x y : PathSlots typ q' i, (s i).r (Sum.inr x) (Sum.inr y) → x=y)

noncomputable instance {k : ℕ} (q q' : Fin k → K) : DecidablePred (admissible typ q q') := Classical.decPred _

def pairRaw {k N A B D : ℕ} (q q' : Fin k → K)
    (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1) :
    RawLabel (PairSlots typ q q') (PoolType N A B D) :=
  fun i => Sum.elim (roleLabels typ f i) (roleLabels typ g i)

theorem pairRaw_admissible {k N A B D : ℕ} (q q' : Fin k → K)
    (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1) :
    admissible typ q q' (kernel _ _ (pairRaw typ q q' f g)) := by
  intro i
  exact ⟨fun x y h => (roleLabels typ f i).injective h,
    fun x y h => (roleLabels typ g i).injective h⟩

/-- Exact equivalence between actual path pairs and admissible raw
    label assignments. In particular admissibility depends only on the
    equality pattern, not on the numerical pool labels. -/
def pairRawEquiv {k : ℕ} (q q' : Fin k → K) (N A B D : ℕ) :
    (Labellings typ q N A B D 1 × Labellings typ q' N A B D 1) ≃
      {f : RawLabel (PairSlots typ q q') (PoolType N A B D) //
        admissible typ q q' (kernel _ _ f)} where
  toFun fg := ⟨pairRaw typ q q' fg.1 fg.2,pairRaw_admissible typ q q' fg.1 fg.2⟩
  invFun f :=
    ⟨(roleLabelsEquiv typ q N A B D).symm (fun i => ⟨fun x => f.val i (Sum.inl x),
      fun x y h => (f.property i).1 x y h⟩),
     (roleLabelsEquiv typ q' N A B D).symm (fun i => ⟨fun x => f.val i (Sum.inr x),
      fun x y h => (f.property i).2 x y h⟩)⟩
  left_inv fg := by
    apply Prod.ext
    · apply (roleLabelsEquiv typ q N A B D).injective
      rw [Equiv.apply_symm_apply]
      rfl
    · apply (roleLabelsEquiv typ q' N A B D).injective
      rw [Equiv.apply_symm_apply]
      rfl
  right_inv f := by
    apply Subtype.ext
    funext i x
    cases x with
    | inl x =>
      let g : ∀ i, PathSlots typ q i ↪ PoolType N A B D i :=
        fun i => ⟨fun x => f.val i (Sum.inl x),fun x y h => (f.property i).1 x y h⟩
      have he := (roleLabelsEquiv typ q N A B D).apply_symm_apply g
      exact congrArg (fun h => h i x) he
    | inr x =>
      let g : ∀ i, PathSlots typ q' i ↪ PoolType N A B D i :=
        fun i => ⟨fun x => f.val i (Sum.inr x),fun x y h => (f.property i).2 x y h⟩
      have he := (roleLabelsEquiv typ q' N A B D).apply_symm_apply g
      exact congrArg (fun h => h i x) he


section Tests

variable {k : ℕ} (q q' : Fin k → K)

def leftStateSlot : Fin (k+1) → Slots (PairSlots typ q q') Unit :=
  Fin.cases (Sum.inl ()) (fun i => Sum.inr ⟨.state,Sum.inl i⟩)

def rightStateSlot : Fin (k+1) → Slots (PairSlots typ q q') Unit :=
  Fin.cases (Sum.inl ()) (fun i => Sum.inr ⟨.state,Sum.inr i⟩)

def leftBlockSlot (i : Fin k) : Role (typ (q i)) → Slots (PairSlots typ q q') Unit
  | Sum.inl j => leftStateSlot typ q q' ⟨i.val+j.val,by omega⟩
  | Sum.inr (Sum.inl j) => Sum.inr ⟨.a,Sum.inl ⟨i,j⟩⟩
  | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr ⟨.b,Sum.inl ⟨i,j⟩⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr ⟨.d,Sum.inl ⟨i,j⟩⟩

def rightBlockSlot (i : Fin k) : Role (typ (q' i)) → Slots (PairSlots typ q q') Unit
  | Sum.inl j => rightStateSlot typ q q' ⟨i.val+j.val,by omega⟩
  | Sum.inr (Sum.inl j) => Sum.inr ⟨.a,Sum.inr ⟨i,j⟩⟩
  | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr ⟨.b,Sum.inr ⟨i,j⟩⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr ⟨.d,Sum.inr ⟨i,j⟩⟩

variable {N A B D : ℕ}
    (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1)

theorem leftStateSlot_label (i : Fin (k+1)) :
    poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g) (leftStateSlot typ q q' i)) =
      Sum.inl (stateMap f.1 i) := by
  induction i using Fin.cases <;> rfl

theorem rightStateSlot_label (i : Fin (k+1)) :
    poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g) (rightStateSlot typ q q' i)) =
      Sum.inl (stateMap g.1 i) := by
  induction i using Fin.cases <;> rfl

/-- Each actual tested role is exactly the label of its fixed template
    slot under the raw assignment, with the graph pools identified by the
    explicit equivalence. -/
theorem leftBlockSlot_label (i : Fin k) (x : Role (typ (q i))) :
    poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g) (leftBlockSlot typ q q' i x)) =
      blockMap typ q f i x := by
  rcases x with x|x
  · exact leftStateSlot_label typ q q' f g _
  · rcases x with x|x
    · rfl
    · rcases x with x|x <;> rfl

theorem rightBlockSlot_label (i : Fin k) (x : Role (typ (q' i))) :
    poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g) (rightBlockSlot typ q q' i x)) =
      blockMap typ q' g i x := by
  rcases x with x|x
  · exact rightStateSlot_label typ q q' f g _
  · rcases x with x|x
    · rfl
    · rcases x with x|x <;> rfl

variable (T : ∀ h, Template (typ h))

def slotTests : Finset (Sym2 (Slots (PairSlots typ q q') Unit)) := by
  classical
  exact ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q i)).edges.image (Sym2.map (leftBlockSlot typ q q' i)))) ∪
    ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q' i)).edges.image (Sym2.map (rightBlockSlot typ q q' i))))

/-- The actual union of the two paths' edge tests is the image of this
    fixed slot test family. Thus quotient-pattern grouping counts
    precisely the same random event as the original Bernoulli moment. -/
theorem slotTests_image :
    (((slotTests typ q q' T).image
      (Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g)))).image
      (Sym2.map (poolEquiv N A B D))) =
        candidateTests typ T q f ∪ candidateTests typ T q' g := by
  classical
  rw [Finset.image_image,← Sym2.map_comp]
  unfold slotTests candidateTests
  rw [Finset.image_union,Finset.biUnion_image,Finset.biUnion_image]
  congr 1
  · apply Finset.biUnion_congr
    · rfl
    · intro i _
      rw [Finset.image_image,← Sym2.map_comp]
      have he : (poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D)
          ∘ labelMap _ _ Unit (pairRaw typ q q' f g) ∘ leftBlockSlot typ q q' i =
          blockMap typ q f i := funext (leftBlockSlot_label typ q q' f g i)
      rw [Function.comp_assoc,he]
      unfold blockTests
      ext e
      simp only [Finset.mem_image]
  · apply Finset.biUnion_congr
    · rfl
    · intro i _
      rw [Finset.image_image,← Sym2.map_comp]
      have he : (poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D)
          ∘ labelMap _ _ Unit (pairRaw typ q q' f g) ∘ rightBlockSlot typ q q' i =
          blockMap typ q' g i := funext (rightBlockSlot_label typ q q' f g i)
      rw [Function.comp_assoc,he]
      unfold blockTests
      ext e
      simp only [Finset.mem_image]

theorem slotTests_card :
    (candidateTests typ T q f ∪ candidateTests typ T q' g).card =
      labelTestCount _ _ Unit (slotTests typ q q' T) (pairRaw typ q q' f g) := by
  classical
  rw [← slotTests_image typ q q' f g T]
  unfold labelTestCount
  calc
    _ = ((slotTests typ q q' T).image
        (Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g)))).card :=
      card_image_of_injective _ (Sym2.map.injective (poolEquiv N A B D).injective)
    _ = _ := by
      congr 1
      ext e
      simp only [Finset.mem_image]


/-- Fixed-type actual two-path moment sum, grouped over every possible
    equality pattern, with exact falling factorial label multiplicities. -/
theorem actual_pair_grouped (p : ℝ) [DecidablePred (admissible typ q q')] :
    (∑ fg : Labellings typ q N A B D 1 × Labellings typ q' N A B D 1,
      p^((candidateTests typ T q fg.1) ∪ (candidateTests typ T q' fg.2)).card) =
      ∑ s : Patterns (PairSlots typ q q'),
        if admissible typ q q' s then patternWeight _ (PoolType N A B D) Unit
          (slotTests typ q q' T) s p else 0 := by
  classical
  rw [← grouped_test_weight _ _ Unit (slotTests typ q q' T) p (admissible typ q q')]
  let e := pairRawEquiv typ q q' N A B D
  calc
    _ = ∑ h : {f : RawLabel (PairSlots typ q q') (PoolType N A B D) //
          admissible typ q q' (kernel _ _ f)},
        p^(labelTestCount _ _ Unit (slotTests typ q q' T) h.val) := by
      apply Fintype.sum_equiv e
      intro fg
      exact congrArg (fun n => p^n) (slotTests_card typ q q' fg.1 fg.2 T)
    _ = _ := by
      rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter]
      rw [Finset.subtype_univ]

end Tests


section Moment

open MeasureTheory ProbabilityTheory unitInterval

variable [Fintype K] (T : ∀ h, Template (typ h))

/-- The actual second moment of the root path count is the sum over
    all ordered pairs of type arrays and all their admissible equality
    patterns. This formula includes every proper overlap. -/
theorem actual_second_moment (k N A B D : ℕ) (p : unitInterval) :
    (∫ ω, UpperPathMoments.pathCount
      (pathTests typ T (k:=k) (N:=N) (A:=A) (B:=B) (D:=D)) ω ^ 2
      ∂(setBernoulli Set.univ p)) =
    ∑ q : Fin k → K, ∑ q' : Fin k → K, ∑ s : Patterns (PairSlots typ q q'),
      if admissible typ q q' s then patternWeight _ (PoolType N A B D) Unit
        (slotTests typ q q' T) s p else 0 := by
  classical
  rw [UpperPathMoments.pathCount_moment Set.univ p _ (fun _ => Set.subset_univ _) 2]
  let C := Candidates typ k N A B D
  let e : (Fin 2 → C) ≃ C × C := finTwoArrowEquiv C
  calc
    _ = ∑ fg : C × C, (p : ℝ)^((pathTests typ T fg.1) ∪ (pathTests typ T fg.2)).card := by
      apply Fintype.sum_equiv e
      intro f
      have he : (Finset.univ : Finset (Fin 2)).biUnion (fun i =>
            pathTests typ T (f i)) = pathTests typ T (f 0) ∪ pathTests typ T (f 1) := by
        have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
        rw [hu,Finset.biUnion_insert,Finset.singleton_biUnion]
      rw [he]
      rfl
    _ = ∑ q : Fin k → K, ∑ q' : Fin k → K,
        ∑ fg : Labellings typ q N A B D 1 × Labellings typ q' N A B D 1,
          (p : ℝ)^((candidateTests typ T q fg.1) ∪ (candidateTests typ T q' fg.2)).card := by
      let e' : C × C ≃ Σ q : Fin k → K, Σ q' : Fin k → K,
          Labellings typ q N A B D 1 × Labellings typ q' N A B D 1 :=
        ⟨fun fg => ⟨fg.1.1,fg.2.1,fg.1.2,fg.2.2⟩,fun fg => ⟨⟨fg.1,fg.2.2.1⟩,⟨fg.2.1,fg.2.2.2⟩⟩,
          by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,by rintro ⟨_,_,_,_⟩; rfl⟩
      calc
        _ = ∑ fg : Σ q : Fin k → K, Σ q' : Fin k → K,
            Labellings typ q N A B D 1 × Labellings typ q' N A B D 1,
              (p : ℝ)^((candidateTests typ T fg.1 fg.2.2.1) ∪
                (candidateTests typ T fg.2.1 fg.2.2.2)).card :=
          Fintype.sum_equiv e' _ _ fun _ => rfl
        _ = _ := by
          rw [Fintype.sum_sigma' (fun q (fg : Σ q' : Fin k → K,
            Labellings typ q N A B D 1 × Labellings typ q' N A B D 1) =>
              (p : ℝ)^((candidateTests typ T q fg.2.1) ∪ (candidateTests typ T fg.1 fg.2.2)).card)]
          apply sum_congr rfl
          intro q _
          exact Fintype.sum_sigma' (fun q' (fg : Labellings typ q N A B D 1 ×
            Labellings typ q' N A B D 1) =>
              (p : ℝ)^((candidateTests typ T q fg.1) ∪ (candidateTests typ T q' fg.2)).card)
    _ = _ := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro q' _
      exact actual_pair_grouped typ q q' T p

end Moment

end RandomThresholds.ActualPairPatterns

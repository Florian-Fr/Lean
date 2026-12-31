import RandomThresholds.LMActualPaths
import RandomThresholds.LMHyperPatterns
open Finset Function Set
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMActualPairPatterns
open LMWitnessCounting LMActualPaths PatternMoments
inductive Field where
  | state | interior
  deriving DecidableEq
instance : Fintype Field where
  elems := {.state,.interior}
  complete := by intro x; cases x <;> simp
def fieldWeight (_ : Field) : ℕ := 2

variable {K : Type*} (size : K → ℕ)
abbrev PathSlots {k : ℕ} (q : Fin k → K) : Field → Type
  | .state => Fin k
  | .interior => LMActualPaths.Slots size q
abbrev PairSlots {k : ℕ} (q q' : Fin k → K) (i : Field) :=
  PathSlots size q i ⊕ PathSlots size q' i
abbrev PoolType (N A : ℕ) : Field → Type
  | .state => Fin (N-1)
  | .interior => Fin A
instance {k : ℕ} (q : Fin k → K) (i : Field) : Fintype (PathSlots size q i) := by
  cases i <;> unfold PathSlots <;> infer_instance
instance {k : ℕ} (q q' : Fin k → K) (i : Field) : Fintype (PairSlots size q q' i) := by
  unfold PairSlots; infer_instance
instance (N A : ℕ) (i : Field) : Fintype (PoolType N A i) := by
  cases i <;> unfold PoolType <;> infer_instance
abbrev Fixed := Bool ⊕ Unit
def poolEquiv (N A : ℕ) : Labels (PoolType N A) Fixed ≃ Pool N A where
  toFun
    | Sum.inl (Sum.inl b) => Sum.inl b
    | Sum.inl (Sum.inr u) => Sum.inr (Sum.inl (Sum.inl u))
    | Sum.inr ⟨.state,x⟩ => Sum.inr (Sum.inl (Sum.inr x))
    | Sum.inr ⟨.interior,x⟩ => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl b => Sum.inl (Sum.inl b)
    | Sum.inr (Sum.inl (Sum.inl u)) => Sum.inl (Sum.inr u)
    | Sum.inr (Sum.inl (Sum.inr x)) => Sum.inr ⟨.state,x⟩
    | Sum.inr (Sum.inr x) => Sum.inr ⟨.interior,x⟩
  left_inv := by
    rintro ((_ | _) | ⟨i,x⟩)
    all_goals first | rfl | cases i <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _)) <;> rfl
noncomputable instance (N A : ℕ) : DecidableEq (Labels (PoolType N A) Fixed) := Classical.decEq _

def roleLabels {k N A : ℕ} {q : Fin k → K}
    (f : Labellings size q N A 1) : ∀ i,PathSlots size q i ↪ PoolType N A i
  | .state => f.1
  | .interior => (slotEquiv size q).toEmbedding.trans f.2

def roleLabelsEquiv {k : ℕ} (q : Fin k → K) (N A : ℕ) :
    Labellings size q N A 1 ≃ (∀ i,PathSlots size q i ↪ PoolType N A i) where
  toFun := roleLabels size
  invFun g := ⟨g .state,(slotEquiv size q).symm.toEmbedding.trans (g .interior)⟩
  left_inv f := by
    rcases f with ⟨s,a⟩
    apply Prod.ext
    · rfl
    · apply Function.Embedding.ext
      intro x
      change a (slotEquiv size q ((slotEquiv size q).symm x))=a x
      rw [Equiv.apply_symm_apply]
  right_inv g := by
    funext i
    cases i <;> apply Function.Embedding.ext <;> intro x
    · rfl
    · change g .interior ((slotEquiv size q).symm ((slotEquiv size q) x))=g .interior x
      rw [Equiv.symm_apply_apply]
/-- An admissible pair pattern is injective on each separate path's
    slots; collisions are possible only between the two paths. -/
abbrev admissible {k : ℕ} (q q' : Fin k → K) (s : Patterns (PairSlots size q q')) : Prop :=
  ∀ i, (∀ x y : PathSlots size q i, (s i).r (Sum.inl x) (Sum.inl y) → x=y) ∧
    (∀ x y : PathSlots size q' i, (s i).r (Sum.inr x) (Sum.inr y) → x=y)

noncomputable instance {k : ℕ} (q q' : Fin k → K) : DecidablePred (admissible size q q') := Classical.decPred _

def pairRaw {k N A : ℕ} (q q' : Fin k → K)
    (f : Labellings size q N A 1) (g : Labellings size q' N A 1) :
    RawLabel (PairSlots size q q') (PoolType N A) :=
  fun i => Sum.elim (roleLabels size f i) (roleLabels size g i)

theorem pairRaw_admissible {k N A : ℕ} (q q' : Fin k → K)
    (f : Labellings size q N A 1) (g : Labellings size q' N A 1) :
    admissible size q q' (kernel _ _ (pairRaw size q q' f g)) := by
  intro i
  exact ⟨fun x y h => (roleLabels size f i).injective h,
    fun x y h => (roleLabels size g i).injective h⟩

/-- Exact equivalence between actual path pairs and admissible raw
    label assignments. In particular admissibility depends only on the
    equality pattern, not on the numerical pool labels. -/
def pairRawEquiv {k : ℕ} (q q' : Fin k → K) (N A : ℕ) :
    (Labellings size q N A 1 × Labellings size q' N A 1) ≃
      {f : RawLabel (PairSlots size q q') (PoolType N A) //
        admissible size q q' (kernel _ _ f)} where
  toFun fg := ⟨pairRaw size q q' fg.1 fg.2,pairRaw_admissible size q q' fg.1 fg.2⟩
  invFun f :=
    ⟨(roleLabelsEquiv size q N A).symm (fun i => ⟨fun x => f.val i (Sum.inl x),
      fun x y h => (f.property i).1 x y h⟩),
     (roleLabelsEquiv size q' N A).symm (fun i => ⟨fun x => f.val i (Sum.inr x),
      fun x y h => (f.property i).2 x y h⟩)⟩
  left_inv fg := by
    apply Prod.ext
    · apply (roleLabelsEquiv size q N A).injective
      rw [Equiv.apply_symm_apply]
      rfl
    · apply (roleLabelsEquiv size q' N A).injective
      rw [Equiv.apply_symm_apply]
      rfl
  right_inv f := by
    apply Subtype.ext
    funext i x
    cases x with
    | inl x =>
      let g : ∀ i, PathSlots size q i ↪ PoolType N A i :=
        fun i => ⟨fun x => f.val i (Sum.inl x),fun x y h => (f.property i).1 x y h⟩
      have he := (roleLabelsEquiv size q N A).apply_symm_apply g
      exact congrArg (fun h => h i x) he
    | inr x =>
      let g : ∀ i, PathSlots size q' i ↪ PoolType N A i :=
        fun i => ⟨fun x => f.val i (Sum.inr x),fun x y h => (f.property i).2 x y h⟩
      have he := (roleLabelsEquiv size q' N A).apply_symm_apply g
      exact congrArg (fun h => h i x) he


section Tests
variable {k : ℕ} (q q' : Fin k → K)
def leftStateSlot : Fin (k+1) → PatternMoments.Slots (PairSlots size q q') Fixed :=
  Fin.cases (Sum.inl (Sum.inr ())) (fun i => Sum.inr ⟨.state,Sum.inl i⟩)
def rightStateSlot : Fin (k+1) → PatternMoments.Slots (PairSlots size q q') Fixed :=
  Fin.cases (Sum.inl (Sum.inr ())) (fun i => Sum.inr ⟨.state,Sum.inr i⟩)
def leftBlockSlot (i : Fin k) : Role (size (q i)) → PatternMoments.Slots (PairSlots size q q') Fixed
  | Sum.inl b => Sum.inl (Sum.inl b)
  | Sum.inr (Sum.inl j) => leftStateSlot size q q' ⟨i.val+j.val,by omega⟩
  | Sum.inr (Sum.inr j) => Sum.inr ⟨.interior,Sum.inl ⟨i,j⟩⟩
def rightBlockSlot (i : Fin k) : Role (size (q' i)) → PatternMoments.Slots (PairSlots size q q') Fixed
  | Sum.inl b => Sum.inl (Sum.inl b)
  | Sum.inr (Sum.inl j) => rightStateSlot size q q' ⟨i.val+j.val,by omega⟩
  | Sum.inr (Sum.inr j) => Sum.inr ⟨.interior,Sum.inr ⟨i,j⟩⟩
variable {N A : ℕ} (f : Labellings size q N A 1) (g : Labellings size q' N A 1)

theorem leftStateSlot_label (i : Fin (k+1)) :
    poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) (leftStateSlot size q q' i)) =
      Sum.inr (Sum.inl (stateMap f.1 i)) := by
  induction i using Fin.cases <;> rfl

theorem rightStateSlot_label (i : Fin (k+1)) :
    poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) (rightStateSlot size q q' i)) =
      Sum.inr (Sum.inl (stateMap g.1 i)) := by
  induction i using Fin.cases <;> rfl

theorem leftBlockSlot_label (i : Fin k) (x : Role (size (q i))) :
    poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) (leftBlockSlot size q q' i x)) =
      blockMap size q f i x := by
  rcases x with b|j
  · rfl
  · rcases j with j|j
    · exact leftStateSlot_label size q q' f g _
    · rfl

theorem rightBlockSlot_label (i : Fin k) (x : Role (size (q' i))) :
    poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) (rightBlockSlot size q q' i x)) =
      blockMap size q' g i x := by
  rcases x with b|j
  · rfl
  · rcases j with j|j
    · exact rightStateSlot_label size q q' f g _
    · rfl

variable (T : ∀ h,Template (size h))
def slotTests : Finset (Finset (PatternMoments.Slots (PairSlots size q q') Fixed)) :=
  ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q i)).tests.image (Finset.image (leftBlockSlot size q q' i)))) ∪
    ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q' i)).tests.image (Finset.image (rightBlockSlot size q q' i))))

theorem image_map_comp {U V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V→W) (g : U→V) :
    Finset.image (f∘g)=(Finset.image f)∘(Finset.image g) := by
  funext t
  simp [Finset.image_image]

theorem slotTests_image :
    (((slotTests size q q' T).image
      (Finset.image (labelMap _ _ Fixed (pairRaw size q q' f g)))).image
      (Finset.image (poolEquiv N A))) =
        candidateTests size T q f ∪ candidateTests size T q' g := by
  classical
  rw [Finset.image_image,← image_map_comp]
  unfold slotTests candidateTests
  rw [Finset.image_union,Finset.biUnion_image,Finset.biUnion_image]
  congr 1
  · apply Finset.biUnion_congr
    · rfl
    · intro i _
      rw [Finset.image_image,← image_map_comp]
      have he : (poolEquiv N A : Labels (PoolType N A) Fixed → Pool N A)
          ∘ labelMap _ _ Fixed (pairRaw size q q' f g) ∘ leftBlockSlot size q q' i =
          blockMap size q f i := funext (leftBlockSlot_label size q q' f g i)
      rw [Function.comp_assoc,he]
      unfold blockTests
      simp only [Finset.map_eq_image]
  · apply Finset.biUnion_congr
    · rfl
    · intro i _
      rw [Finset.image_image,← image_map_comp]
      have he : (poolEquiv N A : Labels (PoolType N A) Fixed → Pool N A)
          ∘ labelMap _ _ Fixed (pairRaw size q q' f g) ∘ rightBlockSlot size q q' i =
          blockMap size q' g i := funext (rightBlockSlot_label size q q' f g i)
      rw [Function.comp_assoc,he]
      unfold blockTests
      simp only [Finset.map_eq_image]

theorem slotTests_card :
    (candidateTests size T q f ∪ candidateTests size T q' g).card =
      LMHyperPatterns.labelTestCount _ _ Fixed (slotTests size q q' T) (pairRaw size q q' f g) := by
  classical
  rw [← slotTests_image size q q' f g T]
  unfold LMHyperPatterns.labelTestCount
  calc
    _ = ((slotTests size q q' T).image
        (Finset.image (labelMap _ _ Fixed (pairRaw size q q' f g)))).card :=
      card_image_of_injective _ (Finset.image_injective (poolEquiv N A).injective)
    _ = _ := by
      congr 1
      ext e
      simp only [Finset.mem_image]
      constructor <;> rintro ⟨a,ha,h⟩ <;> refine ⟨a,ha,?_⟩
      · rw [←h]
        ext v
        simp only [Finset.mem_image]
      · rw [←h]
        ext v
        simp only [Finset.mem_image]

/-- Fixed-type actual two-path moment sum, grouped over every possible
    equality pattern, with exact falling factorial label multiplicities. -/
theorem actual_pair_grouped (p : ℝ) [DecidablePred (admissible size q q')] :
    (∑ fg : Labellings size q N A 1 × Labellings size q' N A 1,
      p^((candidateTests size T q fg.1) ∪ (candidateTests size T q' fg.2)).card) =
      ∑ s : Patterns (PairSlots size q q'),
        if admissible size q q' s then LMHyperPatterns.patternWeight _ (PoolType N A) Fixed
          (slotTests size q q' T) s p else 0 := by
  classical
  rw [← LMHyperPatterns.grouped_test_weight _ _ Fixed (slotTests size q q' T) p (admissible size q q')]
  let e := pairRawEquiv size q q' N A
  calc
    _ = ∑ h : {f : RawLabel (PairSlots size q q') (PoolType N A) //
          admissible size q q' (kernel _ _ f)},
        p^(LMHyperPatterns.labelTestCount _ _ Fixed (slotTests size q q' T) h.val) := by
      apply Fintype.sum_equiv e
      intro fg
      exact congrArg (fun n => p^n) (slotTests_card size q q' fg.1 fg.2 T)
    _ = _ := by
      rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter]
      rw [Finset.subtype_univ]

end Tests


section Moment

open MeasureTheory ProbabilityTheory unitInterval

variable [Fintype K] (T : ∀ h, Template (size h))

/-- The actual second moment of the root path count is the sum over
    all ordered pairs of type arrays and all their admissible equality
    patterns. This formula includes every proper overlap. -/
theorem actual_second_moment (k N A : ℕ) (p : unitInterval) :
    (∫ ω, UpperPathMoments.pathCount
      (pathTests size T (k:=k) (N:=N) (A:=A)) ω ^ 2
      ∂(setBernoulli Set.univ p)) =
    ∑ q : Fin k → K, ∑ q' : Fin k → K, ∑ s : Patterns (PairSlots size q q'),
      if admissible size q q' s then LMHyperPatterns.patternWeight _ (PoolType N A) Fixed
        (slotTests size q q' T) s p else 0 := by
  classical
  rw [UpperPathMoments.pathCount_moment Set.univ p _ (fun _ => Set.subset_univ _) 2]
  let C := Candidates size k N A
  let e : (Fin 2 → C) ≃ C × C := finTwoArrowEquiv C
  calc
    _ = ∑ fg : C × C, (p : ℝ)^((pathTests size T fg.1) ∪ (pathTests size T fg.2)).card := by
      apply Fintype.sum_equiv e
      intro f
      have he : (Finset.univ : Finset (Fin 2)).biUnion (fun i =>
            pathTests size T (f i)) = pathTests size T (f 0) ∪ pathTests size T (f 1) := by
        have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
        rw [hu,Finset.biUnion_insert,Finset.singleton_biUnion]
      rw [he]
      rfl
    _ = ∑ q : Fin k → K, ∑ q' : Fin k → K,
        ∑ fg : Labellings size q N A 1 × Labellings size q' N A 1,
          (p : ℝ)^((candidateTests size T q fg.1) ∪ (candidateTests size T q' fg.2)).card := by
      let e' : C × C ≃ Σ q : Fin k → K, Σ q' : Fin k → K,
          Labellings size q N A 1 × Labellings size q' N A 1 :=
        ⟨fun fg => ⟨fg.1.1,fg.2.1,fg.1.2,fg.2.2⟩,fun fg => ⟨⟨fg.1,fg.2.2.1⟩,⟨fg.2.1,fg.2.2.2⟩⟩,
          by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,by rintro ⟨_,_,_,_⟩; rfl⟩
      calc
        _ = ∑ fg : Σ q : Fin k → K, Σ q' : Fin k → K,
            Labellings size q N A 1 × Labellings size q' N A 1,
              (p : ℝ)^((candidateTests size T fg.1 fg.2.2.1) ∪
                (candidateTests size T fg.2.1 fg.2.2.2)).card :=
          Fintype.sum_equiv e' _ _ fun _ => rfl
        _ = _ := by
          rw [Fintype.sum_sigma' (fun q (fg : Σ q' : Fin k → K,
            Labellings size q N A 1 × Labellings size q' N A 1) =>
              (p : ℝ)^((candidateTests size T q fg.2.1) ∪ (candidateTests size T fg.1 fg.2.2)).card)]
          apply sum_congr rfl
          intro q _
          exact Fintype.sum_sigma' (fun q' (fg : Labellings size q N A 1 ×
            Labellings size q' N A 1) =>
              (p : ℝ)^((candidateTests size T q fg.1) ∪ (candidateTests size T q' fg.2)).card)
    _ = _ := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro q' _
      exact actual_pair_grouped size q q' T p

end Moment

end RandomThresholds.LMActualPairPatterns

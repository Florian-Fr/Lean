import RandomThresholds.CanonicalWitnessTypes

open Finset Function
open scoped BigOperators
noncomputable section

namespace RandomThresholds.PatternMoments

/- A fixed finite collection of labelled slots, one family per pool.
    The distinguished root labels have already been fixed and are not
    part of the free label assignments. -/
variable {I : Type*} (S P : I → Type*) (R : Type*)

abbrev Slots := R ⊕ (Σ i, S i)
abbrev Labels := R ⊕ (Σ i, P i)
abbrev RawLabel := ∀ i, S i → P i
abbrev Patterns := ∀ i, Setoid (S i)

abbrev kernel (f : RawLabel S P) : Patterns S := fun i => Setoid.ker (f i)

def labelMap (f : RawLabel S P) : Slots S R → Labels P R :=
  Sum.map id (fun x => ⟨x.1,f x.1 x.2⟩)

abbrev ClassSlots (s : Patterns S) := R ⊕ (Σ i, Quotient (s i))

def classMap (s : Patterns S) : Slots S R → ClassSlots S R s :=
  Sum.map id (fun x => ⟨x.1,Quotient.mk (s x.1) x.2⟩)

/-- The actual label map factors through the unique equality classes;
    labels on distinct classes are injective within their pools. -/
def classEmbedding (s : Patterns S) (f : RawLabel S P)
    (h : kernel S P f = s) : ClassSlots S R s ↪ Labels P R := by
  let g (i : I) : Quotient (s i) ↪ P i :=
    IdentificationPatterns.exactPatternEquiv (s i)
      ⟨f i,fun x y => by
        change (Setoid.ker (f i)).r x y ↔ (s i).r x y
        rw [show Setoid.ker (f i) = s i from congrFun h i]⟩
  let gg : (Σ i, Quotient (s i)) ↪ (Σ i,P i) :=
    ⟨fun x => ⟨x.1,g x.1 x.2⟩,by
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      have hij := congrArg Sigma.fst h
      change i=j at hij
      subst j
      have hh : g i x = g i y := by exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact congrArg (Sigma.mk i) ((g i).injective hh)⟩
  exact (Function.Embedding.refl R).sumMap gg

theorem labelMap_factor (s : Patterns S) (f : RawLabel S P)
    (h : kernel S P f = s) (x : Slots S R) :
    labelMap S P R f x = classEmbedding S P R s f h (classMap S R s x) := by
  cases x <;> rfl

/-- All test repetitions in an actual assignment are exactly the
    quotient test repetitions of its equality pattern. -/
theorem test_count_factor [DecidableEq (Sym2 (Labels P R))]
    (s : Patterns S) [DecidableEq (Sym2 (ClassSlots S R s))]
    (f : RawLabel S P) (h : kernel S P f = s) (E : Finset (Sym2 (Slots S R))) :
    (E.image (Sym2.map (labelMap S P R f))).card =
      (E.image (Sym2.map (classMap S R s))).card := by
  have he : labelMap S P R f =
      (classEmbedding S P R s f h) ∘ (classMap S R s) :=
    funext (labelMap_factor S P R s f h)
  rw [he,Sym2.map_comp,← Finset.image_image]
  exact Finset.card_image_of_injective _ (Sym2.map.injective (classEmbedding S P R s f h).injective)


/-- Exactly the assignments with a prescribed equality pattern are
    equivalent to independent injective class labels. -/
def patternFiberEquiv (s : Patterns S) :
    {f : RawLabel S P // kernel S P f = s} ≃ (∀ i, Quotient (s i) ↪ P i) where
  toFun f i := IdentificationPatterns.exactPatternEquiv (s i)
    ⟨f.val i,fun x y => by
      change (Setoid.ker (f.val i)).r x y ↔ (s i).r x y
      rw [show Setoid.ker (f.val i) = s i from congrFun f.property i]⟩
  invFun g := ⟨fun i x => g i (Quotient.mk (s i) x),by
    funext i
    apply Setoid.ext
    intro x y
    change g i (Quotient.mk (s i) x) = g i (Quotient.mk (s i) y) ↔ (s i).r x y
    exact ⟨fun h => Quotient.exact ((g i).injective h),fun h => congrArg (g i) (Quotient.sound h)⟩⟩
  left_inv f := by apply Subtype.ext; funext i x; rfl
  right_inv g := by
    funext i
    apply Function.Embedding.ext
    intro x
    induction x using Quotient.inductionOn
    rfl


section Counting

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (S i)] [∀ i, Fintype (P i)] [Fintype R]

noncomputable instance patternFinite : Fintype (Patterns S) := by
  classical
  letI : ∀ i, Fintype (Setoid (S i)) := fun _ => Fintype.ofFinite _
  unfold Patterns
  infer_instance

noncomputable instance classFinite (s : Patterns S) (i : I) : Fintype (Quotient (s i)) :=
  Fintype.ofFinite _

noncomputable instance rawLabelFintype : Fintype (RawLabel S P) := by
  classical
  unfold RawLabel
  infer_instance

noncomputable instance fiberFinite (s : Patterns S) :
    Fintype {f : RawLabel S P // kernel S P f = s} := by
  classical
  infer_instance

/-- The size of an equality-pattern fiber is the exact product of
    falling factorials of the pool sizes. -/
theorem patternFiber_card (s : Patterns S) :
    Fintype.card {f : RawLabel S P // kernel S P f = s} =
      ∏ i, (Fintype.card (P i)).descFactorial (Fintype.card (Quotient (s i))) := by
  classical
  rw [Fintype.card_congr (patternFiberEquiv S P s),Fintype.card_pi]
  simp only [Fintype.card_embedding_eq]

def labelTestCount (E : Finset (Sym2 (Slots S R))) (f : RawLabel S P) : ℕ := by
  classical
  exact (E.image (Sym2.map (labelMap S P R f))).card

def classTestCount (E : Finset (Sym2 (Slots S R))) (s : Patterns S) : ℕ := by
  classical
  exact (E.image (Sym2.map (classMap S R s))).card

omit [Fintype I] [∀ i, Fintype (S i)] [∀ i, Fintype (P i)] [Fintype R] in
theorem labelTestCount_eq (E : Finset (Sym2 (Slots S R))) (s : Patterns S)
    (f : RawLabel S P) (h : kernel S P f = s) :
    labelTestCount S P R E f = classTestCount S R E s := by
  classical
  exact test_count_factor S P R s f h E

def patternWeight (E : Finset (Sym2 (Slots S R))) (s : Patterns S) (p : ℝ) : ℝ :=
  (∏ i, ((Fintype.card (P i)).descFactorial (Fintype.card (Quotient (s i))) : ℝ)) *
    p^(classTestCount S R E s)

omit [Fintype R] in
/-- Exact grouping of the true test weight by finite equality patterns,
    restricted to any admissibility predicate depending only on those
    patterns. Thus this counting argument applies simultaneously to
    all actual overlaps, not merely a selected finite set of examples. -/
theorem grouped_test_weight (E : Finset (Sym2 (Slots S R))) (p : ℝ)
    (good : Patterns S → Prop) [DecidablePred good] :
    (∑ f : RawLabel S P, if good (kernel S P f) then p^(labelTestCount S P R E f) else 0) =
      ∑ s : Patterns S, if good s then patternWeight S P R E s p else 0 := by
  classical
  let e := Equiv.sigmaFiberEquiv (kernel S P)
  calc
    _ = ∑ q : Σ s : Patterns S, {f : RawLabel S P // kernel S P f=s},
        if good (kernel S P (e q)) then p^(labelTestCount S P R E (e q)) else 0 := by
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ s : Patterns S, ∑ f : {f : RawLabel S P // kernel S P f=s},
        if good s then p^(classTestCount S R E s) else 0 := by
      calc
        _ = ∑ s : Patterns S, ∑ f : {f : RawLabel S P // kernel S P f=s},
            if good (kernel S P f.val) then p^(labelTestCount S P R E f.val) else 0 :=
          Fintype.sum_sigma' (fun s (f : {f : RawLabel S P // kernel S P f=s}) =>
            if good (kernel S P f.val) then p^(labelTestCount S P R E f.val) else 0)
        _ = _ := by
          apply sum_congr rfl
          intro s _
          apply sum_congr rfl
          intro f _
          rw [labelTestCount_eq S P R E s f.val f.property, f.property]
    _ = _ := by
      apply sum_congr rfl
      intro s _
      by_cases h : good s
      · simp only [h,ite_true,sum_const,card_univ,nsmul_eq_mul,patternWeight,patternFiber_card]
        push_cast
        rfl
      · simp [h]

end Counting

end RandomThresholds.PatternMoments

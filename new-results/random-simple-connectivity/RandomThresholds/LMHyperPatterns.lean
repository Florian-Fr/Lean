import RandomThresholds.PatternMoments
open Finset Function
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMHyperPatterns
open PatternMoments
variable {I : Type*} (S P : I → Type*) (R : Type*)

theorem test_count_factor [DecidableEq I] (s : Patterns S) (f : RawLabel S P)
    (h : kernel S P f = s) (E : Finset (Finset (Slots S R))) :
    (E.image (Finset.image (labelMap S P R f))).card =
      (E.image (Finset.image (classMap S R s))).card := by
  classical
  have he : labelMap S P R f =
      (classEmbedding S P R s f h) ∘ (classMap S R s) :=
    funext (labelMap_factor S P R s f h)
  rw [he]
  have hmap : Finset.image ((classEmbedding S P R s f h) ∘ (classMap S R s)) =
      (Finset.image (classEmbedding S P R s f h)) ∘ (Finset.image (classMap S R s)) := by
    funext t
    simp [Finset.image_image]
  rw [hmap,←Finset.image_image]
  exact Finset.card_image_of_injective _ (Finset.image_injective (classEmbedding S P R s f h).injective)

section Counting
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (S i)] [∀ i,Fintype (P i)] [Fintype R]
def labelTestCount (E : Finset (Finset (Slots S R))) (f : RawLabel S P) : ℕ := by
  classical
  exact (E.image (Finset.image (labelMap S P R f))).card

def classTestCount (E : Finset (Finset (Slots S R))) (s : Patterns S) : ℕ := by
  classical
  exact (E.image (Finset.image (classMap S R s))).card

omit [Fintype I] [∀ i, Fintype (S i)] [∀ i, Fintype (P i)] [Fintype R] in
theorem labelTestCount_eq (E : Finset (Finset (Slots S R))) (s : Patterns S)
    (f : RawLabel S P) (h : kernel S P f = s) :
    labelTestCount S P R E f = classTestCount S R E s := by
  classical
  unfold labelTestCount classTestCount
  exact test_count_factor S P R s f h E

def patternWeight (E : Finset (Finset (Slots S R))) (s : Patterns S) (p : ℝ) : ℝ :=
  (∏ i, ((Fintype.card (P i)).descFactorial (Fintype.card (Quotient (s i))) : ℝ)) *
    p^(classTestCount S R E s)

omit [Fintype R] in
/-- Exact grouping of the true test weight by finite equality patterns,
    restricted to any admissibility predicate depending only on those
    patterns. Thus this counting argument applies simultaneously to
    all actual overlaps, not merely a selected finite set of examples. -/
theorem grouped_test_weight (E : Finset (Finset (Slots S R))) (p : ℝ)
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

end RandomThresholds.LMHyperPatterns

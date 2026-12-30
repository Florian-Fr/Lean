module

public import TopComb.Probability.RandomGraph.TorsionPatternProbability
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Harris positive association for finite Bernoulli samples

The finite Bernoulli subset weights are log-modular. The FKG inequality therefore
shows that arbitrary increasing events are positively associated, and induction
gives a lower bound by the product of probabilities for their finite intersection.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped BigOperators Classical

namespace TopComb.RandomGraph

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Exact finite probability of an arbitrary event on the retained subset. -/
def bernoulliEventProb (p : ℝ) (E : Set (Finset ι)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S => S ∈ E), bernoulliSubsetWeight p S

/-- An event is increasing if adding retained indices preserves it. -/
def BernoulliIncreasing (E : Set (Finset ι)) : Prop :=
  ∀ ⦃S T : Finset ι⦄, S ⊆ T → S ∈ E → T ∈ E

/-- Product Bernoulli weights are log-modular on the finite-subset lattice. -/
theorem bernoulliSubsetWeight_logmodular (p : ℝ) (S T : Finset ι) :
    bernoulliSubsetWeight p S * bernoulliSubsetWeight p T =
      bernoulliSubsetWeight p (S ∩ T) * bernoulliSubsetWeight p (S ∪ T) := by
  have h1 : S.card + T.card = (S ∩ T).card + (S ∪ T).card := by
    have h := card_union_add_card_inter S T
    omega
  have h2 : (Fintype.card ι - S.card) + (Fintype.card ι - T.card) =
      (Fintype.card ι - (S ∩ T).card) + (Fintype.card ι - (S ∪ T).card) := by
    have hs := card_le_univ S
    have ht := card_le_univ T
    have hi := card_le_univ (S ∩ T)
    have hu := card_le_univ (S ∪ T)
    omega
  unfold bernoulliSubsetWeight
  calc
    _ = p ^ (S.card + T.card) *
      (1 - p) ^ ((Fintype.card ι - S.card) + (Fintype.card ι - T.card)) := by
      rw [pow_add, pow_add]
      ring
    _ = _ := by rw [h1, h2, pow_add, pow_add]; ring

omit [DecidableEq ι] in
theorem bernoulliEventProb_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E : Set (Finset ι)) : 0 ≤ bernoulliEventProb p E :=
  sum_nonneg fun S _ => bernoulliSubsetWeight_nonneg hp hp' S

omit [DecidableEq ι] in
@[simp] theorem bernoulliEventProb_univ (p : ℝ) :
    bernoulliEventProb p (Set.univ : Set (Finset ι)) = 1 := by
  simp [bernoulliEventProb, sum_bernoulliSubsetWeight]

omit [DecidableEq ι] [Fintype ι] in
private theorem bernoulliIndicator_monotone (E : Set (Finset ι)) (hE : BernoulliIncreasing E) :
    Monotone (fun S : Finset ι => if S ∈ E then (1 : ℝ) else 0) := by
  intro S T hST
  by_cases hS : S ∈ E
  · simp [hS, hE hST hS]
  · by_cases hT : T ∈ E <;> simp [hS, hT]

/-- Harris positive association for two arbitrary increasing events in the
finite Bernoulli subset model. -/
theorem bernoulliEventProb_inter_ge_mul {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E F : Set (Finset ι)) (hE : BernoulliIncreasing E) (hF : BernoulliIncreasing F) :
    bernoulliEventProb p E * bernoulliEventProb p F ≤ bernoulliEventProb p (E ∩ F) := by
  classical
  let f : Finset ι → ℝ := fun S => if S ∈ E then 1 else 0
  let g : Finset ι → ℝ := fun S => if S ∈ F then 1 else 0
  have hf₀ : 0 ≤ f := by intro S; by_cases hS : S ∈ E <;> simp [f, hS]
  have hg₀ : 0 ≤ g := by intro S; by_cases hS : S ∈ F <;> simp [g, hS]
  have h := fkg f g (bernoulliSubsetWeight p)
    (fun S => bernoulliSubsetWeight_nonneg hp hp' S) hf₀ hg₀
    (bernoulliIndicator_monotone E hE) (bernoulliIndicator_monotone F hF)
    (fun S T => (bernoulliSubsetWeight_logmodular p S T).le)
  have he : (∑ S, bernoulliSubsetWeight p S * f S) = bernoulliEventProb p E := by
    rw [bernoulliEventProb, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ E <;> simp [f, hS]
  have hf : (∑ S, bernoulliSubsetWeight p S * g S) = bernoulliEventProb p F := by
    rw [bernoulliEventProb, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ F <;> simp [g, hS]
  have heg : (∑ S, bernoulliSubsetWeight p S * (f S * g S)) =
      bernoulliEventProb p (E ∩ F) := by
    rw [bernoulliEventProb, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ E <;> by_cases hT : S ∈ F <;> simp [f, g, hS, hT]
  rw [he, hf, sum_bernoulliSubsetWeight, one_mul, heg] at h
  exact h

/-- Intersection of a finite set of events. -/
def bernoulliEventsInter {κ : Type*} (s : Finset κ) (E : κ → Set (Finset ι)) :
    Set (Finset ι) :=
  {S | ∀ i ∈ s, S ∈ E i}

omit [DecidableEq ι] [Fintype ι] in
theorem bernoulliEventsInter_increasing {κ : Type*} (s : Finset κ)
    (E : κ → Set (Finset ι)) (hE : ∀ i ∈ s, BernoulliIncreasing (E i)) :
    BernoulliIncreasing (bernoulliEventsInter s E) :=
  by
    intro S T hST hS i hi
    exact hE i hi hST (hS i hi)

/-- Harris bound for the probability of a finite intersection of increasing events. -/
theorem bernoulliEventProb_eventsInter_ge_prod {κ : Type*} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset κ) (E : κ → Set (Finset ι))
    (hE : ∀ i ∈ s, BernoulliIncreasing (E i)) :
    (∏ i ∈ s, bernoulliEventProb p (E i)) ≤ bernoulliEventProb p (bernoulliEventsInter s E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bernoulliEventsInter]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, BernoulliIncreasing (E j) := fun j hj => hE j (mem_insert_of_mem hj)
    have he : bernoulliEventsInter (insert i s) E = E i ∩ bernoulliEventsInter s E := by
      ext S
      simp [bernoulliEventsInter]
    rw [prod_insert hi, he]
    exact (mul_le_mul_of_nonneg_left (ih hs) (bernoulliEventProb_nonneg hp hp' _)).trans
      (bernoulliEventProb_inter_ge_mul hp hp' _ _ (hE i (mem_insert_self _ _))
        (bernoulliEventsInter_increasing s E hs))

/-- Reading a set of coordinates without conditioning is taking the preimage
event under intersection with that set. -/
theorem prescribedReadProb_empty_eq_event (p : ℝ) (R : Finset ι)
    (E : Set (Finset ι)) :
    prescribedReadProb p ∅ ∅ R E =
      bernoulliEventProb p {S | S ∩ R ∈ E} := by
  simp [prescribedReadProb, prescribedPatternSamples, bernoulliEventProb]

/-- Harris for finitely many increasing events read on coordinates disjoint
from a prescribed positive/negative pattern, in cross-multiplied conditional
form. -/
theorem prescribedReadProb_eventsInter_ge_prod {κ : Type*} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P F R : Finset ι)
    (hPF : Disjoint P F) (hsep : Disjoint (P ∪ F) R)
    (s : Finset κ) (E : κ → Set (Finset ι)) (hE : ∀ i ∈ s, BernoulliIncreasing (E i)) :
    prescribedPatternProb p P F * (∏ i ∈ s, prescribedReadProb p ∅ ∅ R (E i)) ≤
      prescribedReadProb p P F R (bernoulliEventsInter s E) := by
  rw [prescribedReadProb_eq_mul p P F R _ hPF hsep]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun S _ => bernoulliSubsetWeight_nonneg hp hp' S)
  simp only [prescribedReadProb_empty_eq_event]
  change (∏ i ∈ s, bernoulliEventProb p {S | S ∩ R ∈ E i}) ≤
    bernoulliEventProb p (bernoulliEventsInter s (fun i => {S | S ∩ R ∈ E i}))
  apply bernoulliEventProb_eventsInter_ge_prod hp hp' s
  intro i hi S T hST hS
  exact hE i hi (fun x hx => mem_inter.mpr ⟨hST (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩) hS

end TopComb.RandomGraph

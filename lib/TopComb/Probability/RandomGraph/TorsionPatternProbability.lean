module

public import TopComb.Probability.RandomGraph.TorsionPivotal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exact probabilities of prescribed Bernoulli patterns

For the actual finite Bernoulli subset weights, specifying disjoint present and
absent index sets has probability `p^a(1-p)^b`. A further pattern using only
disjoint coordinates has its original probability conditional on the first
pattern, stated without division.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical

namespace TopComb.RandomGraph

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The probability weight of a sample from a specified set of available indices. -/
def localBernoulliWeight (p : ℝ) (R T : Finset ι) : ℝ :=
  p ^ T.card * (1 - p) ^ (R.card - T.card)

omit [Fintype ι] in
theorem sum_localBernoulliWeight (p : ℝ) (R : Finset ι) :
    (∑ T ∈ R.powerset, localBernoulliWeight p R T) = 1 := by
  calc
    _ = ∑ T ∈ R.powerset, (∏ _ ∈ T, p) * ∏ _ ∈ R \ T, (1 - p) := by
      refine sum_congr rfl fun T hT => ?_
      simp [localBernoulliWeight, card_sdiff_of_subset (mem_powerset.mp hT)]
    _ = ∏ _ ∈ R, (p + (1 - p)) := (prod_add _ _ _).symm
    _ = 1 := by simp

/-- Samples in which every index of `P` is present and every index of `F` absent. -/
def prescribedPatternSamples (P F : Finset ι) : Finset (Finset ι) := by
  classical
  exact univ.filter fun S => P ⊆ S ∧ Disjoint S F

/-- Actual finite Bernoulli probability of a prescribed pattern. -/
def prescribedPatternProb (p : ℝ) (P F : Finset ι) : ℝ :=
  ∑ S ∈ prescribedPatternSamples P F, bernoulliSubsetWeight p S

/-- Exact cylinder probability, including empty present or absent sets. -/
theorem prescribedPatternProb_eq (p : ℝ) (P F : Finset ι) (hPF : Disjoint P F) :
    prescribedPatternProb p P F = p ^ P.card * (1 - p) ^ F.card := by
  classical
  let R : Finset ι := univ \ (P ∪ F)
  have hRT {T : Finset ι} (hT : T ⊆ R) : Disjoint P T ∧ Disjoint T F := by
    constructor
    · exact disjoint_left.mpr fun x hxP hxT =>
        (mem_sdiff.mp (hT hxT)).2 (mem_union_left _ hxP)
    · exact disjoint_left.mpr fun x hxT hxF =>
        (mem_sdiff.mp (hT hxT)).2 (mem_union_right _ hxF)
  have hbij : prescribedPatternProb p P F =
      ∑ T ∈ R.powerset, bernoulliSubsetWeight p (P ∪ T) := by
    unfold prescribedPatternProb
    refine sum_nbij' (fun S => S \ P) (fun T => P ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hy : P ⊆ S ∧ Disjoint S F := (mem_filter.mp hS).2
      apply mem_powerset.mpr
      intro x hx
      have hx' := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => (Finset.mem_union.mp h).elim hx'.2
        (fun hxF => disjoint_left.mp hy.2 hx'.1 hxF)⟩
    · intro T hT
      have ht := hRT (mem_powerset.mp hT)
      exact mem_filter.mpr ⟨mem_univ _, subset_union_left,
        Finset.disjoint_union_left.mpr ⟨hPF, ht.2⟩⟩
    · intro S hS
      have hy : P ⊆ S ∧ Disjoint S F := (mem_filter.mp hS).2
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hy.1 hx
        · exact (mem_sdiff.mp hx).1
      · intro hx
        by_cases hxP : x ∈ P
        · exact mem_union_left _ hxP
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxP⟩)
    · intro T hT
      exact union_sdiff_cancel_left (hRT (mem_powerset.mp hT)).1
    · intro S hS
      have hy : P ⊆ S ∧ Disjoint S F := (mem_filter.mp hS).2
      have he : P ∪ (S \ P) = S := by
        ext x
        simp [hy.1]
      rw [he]
  have hRcard : R.card = Fintype.card ι - (P.card + F.card) := by
    simp [R, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hPF]
  have hRsum : R.card + (P.card + F.card) = Fintype.card ι := by
    rw [hRcard]
    have h := card_le_univ (P ∪ F)
    rw [card_union_of_disjoint hPF] at h
    omega
  rw [hbij]
  calc
    _ = ∑ T ∈ R.powerset,
        (p ^ P.card * (1 - p) ^ F.card) * localBernoulliWeight p R T := by
      refine sum_congr rfl fun T hT => ?_
      have hTsub := mem_powerset.mp hT
      have hcardT := card_le_card hTsub
      have hPT := (hRT hTsub).1
      have he : Fintype.card ι - (P.card + T.card) = F.card + (R.card - T.card) := by omega
      unfold bernoulliSubsetWeight localBernoulliWeight
      rw [card_union_of_disjoint hPT, he, pow_add, pow_add]
      ring
    _ = _ := by rw [← mul_sum, sum_localBernoulliWeight, mul_one]

/-- Disjoint-coordinate cylinder probabilities factor, hence prescribing another
pattern on unqueried coordinates does not change its probability. -/
theorem prescribedPatternProb_union_eq_mul (p : ℝ) (P F P' F' : Finset ι)
    (hPF : Disjoint P F) (hPF' : Disjoint P' F')
    (hsep : Disjoint (P ∪ F) (P' ∪ F')) :
    prescribedPatternProb p (P ∪ P') (F ∪ F') =
      prescribedPatternProb p P F * prescribedPatternProb p P' F' := by
  have hPP' : Disjoint P P' := hsep.mono subset_union_left subset_union_left
  have hFF' : Disjoint F F' := hsep.mono subset_union_right subset_union_right
  have hP_F' : Disjoint P F' := hsep.mono subset_union_left subset_union_right
  have hP'_F : Disjoint P' F := (hsep.mono subset_union_right subset_union_left).symm
  have hcomb : Disjoint (P ∪ P') (F ∪ F') :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hPF, hP_F'⟩,
       Finset.disjoint_union_right.mpr ⟨hP'_F, hPF'⟩⟩
  rw [prescribedPatternProb_eq p _ _ hcomb, prescribedPatternProb_eq p _ _ hPF,
    prescribedPatternProb_eq p _ _ hPF', card_union_of_disjoint hPP',
    card_union_of_disjoint hFF', pow_add, pow_add]
  ring

/-- The joint event of a prescribed pattern and an arbitrary event read only
on a specified coordinate set `R`. -/
def prescribedReadProb (p : ℝ) (P F R : Finset ι) (E : Set (Finset ι)) : ℝ := by
  classical
  exact ∑ S ∈ (prescribedPatternSamples P F).filter (fun S => S ∩ R ∈ E),
    bernoulliSubsetWeight p S

/-- Partition a read event according to the exact pattern on its coordinate set. -/
theorem prescribedReadProb_partition (p : ℝ) (P F R : Finset ι) (E : Set (Finset ι)) :
    prescribedReadProb p P F R E =
      ∑ T ∈ R.powerset.filter (fun T => T ∈ E),
        prescribedPatternProb p (P ∪ T) (F ∪ (R \ T)) := by
  classical
  let U := (prescribedPatternSamples P F).filter (fun S => S ∩ R ∈ E)
  let W := R.powerset.filter (fun T => T ∈ E)
  have hmaps : ∀ S ∈ U, S ∩ R ∈ W := by
    intro S hS
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, (mem_filter.mp hS).2⟩
  change (∑ S ∈ U, bernoulliSubsetWeight p S) =
    ∑ T ∈ W, prescribedPatternProb p (P ∪ T) (F ∪ (R \ T))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun T hT => ?_
  have hTR : T ⊆ R := mem_powerset.mp (mem_filter.mp hT).1
  have hTE : T ∈ E := (mem_filter.mp hT).2
  have hset : U.filter (fun S => S ∩ R = T) =
      prescribedPatternSamples (P ∪ T) (F ∪ (R \ T)) := by
    ext S
    constructor
    · intro hS
      have hr := (mem_filter.mp hS).2
      have hPF : P ⊆ S ∧ Disjoint S F :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hS).1).1).2
      have hTS : T ⊆ S := by rw [← hr]; exact inter_subset_left
      have hdis : Disjoint S (R \ T) := disjoint_left.mpr fun x hx hxRT =>
        (mem_sdiff.mp hxRT).2 (hr ▸ mem_inter.mpr ⟨hx, (mem_sdiff.mp hxRT).1⟩)
      exact mem_filter.mpr ⟨mem_univ _, union_subset hPF.1 hTS,
        Finset.disjoint_union_right.mpr ⟨hPF.2, hdis⟩⟩
    · intro hS
      have hPF := (mem_filter.mp hS).2
      have hPS := subset_union_left.trans hPF.1
      have hTS := subset_union_right.trans hPF.1
      have hSF := (Finset.disjoint_union_right.mp hPF.2).1
      have hSR := (Finset.disjoint_union_right.mp hPF.2).2
      have hr : S ∩ R = T := by
        ext x
        constructor
        · intro hx
          have hx' := mem_inter.mp hx
          by_contra hxT
          exact disjoint_left.mp hSR hx'.1 (mem_sdiff.mpr ⟨hx'.2, hxT⟩)
        · intro hx
          exact mem_inter.mpr ⟨hTS hx, hTR hx⟩
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hPS, hSF⟩, hr.symm ▸ hTE⟩, hr⟩
  unfold prescribedPatternProb
  rw [hset]

/-- A read-set disjoint from the prescribed history retains its entire Bernoulli
law, not just the probabilities of single cylinder patterns. -/
theorem prescribedReadProb_eq_mul (p : ℝ) (P F R : Finset ι) (E : Set (Finset ι))
    (hPF : Disjoint P F) (hsep : Disjoint (P ∪ F) R) :
    prescribedReadProb p P F R E =
      prescribedPatternProb p P F * prescribedReadProb p ∅ ∅ R E := by
  classical
  rw [prescribedReadProb_partition, prescribedReadProb_partition, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hTR : T ⊆ R := mem_powerset.mp (mem_filter.mp hT).1
  simp only [empty_union]
  exact prescribedPatternProb_union_eq_mul p P F T (R \ T) hPF Finset.disjoint_sdiff
    (hsep.mono_right (union_subset hTR sdiff_subset))

/-- Finite weighted second-moment inequality for the event that a nonnegative
count is positive. This form avoids division by zero. -/
theorem weighted_second_moment_nonzero {Ω : Type*} (s : Finset Ω)
    (w X : Ω → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (hX : ∀ x ∈ s, 0 ≤ X x) :
    (∑ x ∈ s, w x * X x) ^ 2 ≤
      (∑ x ∈ s.filter (fun x => 0 < X x), w x) *
        (∑ x ∈ s, w x * (X x) ^ 2) := by
  classical
  let T := s.filter (fun x => 0 < X x)
  have hsum : (∑ x ∈ T, w x * X x) = ∑ x ∈ s, w x * X x := by
    rw [show T = s.filter (fun x => 0 < X x) from rfl, sum_filter]
    refine sum_congr rfl fun x hx => ?_
    by_cases h : 0 < X x
    · simp [h]
    · have hx0 : X x = 0 := le_antisymm (le_of_not_gt h) (hX x hx)
      simp [hx0]
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (r := fun x => w x * X x) (f := w) (g := fun x => w x * (X x) ^ 2)
    (fun x hx => hw x (mem_filter.mp hx).1)
    (fun x hx => mul_nonneg (hw x (mem_filter.mp hx).1) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hsum] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ =>
      mul_nonneg (hw x hx) (sq_nonneg _)))
    (sum_nonneg fun x hx => hw x (mem_filter.mp hx).1))

/-- The usual second-moment lower bound for positive count probability (the
weights may be the actual Bernoulli subset weights). -/
theorem weighted_positive_prob_ge_second_moment {Ω : Type*} (s : Finset Ω)
    (w X : Ω → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (hX : ∀ x ∈ s, 0 ≤ X x)
    (h₂ : 0 < ∑ x ∈ s, w x * (X x) ^ 2) :
    (∑ x ∈ s, w x * X x) ^ 2 / (∑ x ∈ s, w x * (X x) ^ 2) ≤
      ∑ x ∈ s.filter (fun x => 0 < X x), w x :=
  (div_le_iff₀ h₂).mpr (weighted_second_moment_nonzero s w X hw hX)

end TopComb.RandomGraph

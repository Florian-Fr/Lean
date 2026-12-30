module

public import TopComb.Probability.ColoredPercolation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The product probability space for colored percolation

Two independent fair bits at each coordinate specify one of four colors. The
first and second bits encode the pairs `ab` and `ac`. Their exclusive or encodes
`bc`, and its negation encodes `ad`. All the pair laws below are genuine product
laws on the full configuration space, even for infinitely many coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical symmDiff

namespace TopComb.ColoredPercolation.Product

variable {ι : Type*}

/-- The independent fair bits of a half-percolation. -/
abbrev half (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ : ι => Ber(true, false, ⟨1 / 2, by constructor <;> norm_num⟩)

/-- A four-coloring consists of two independent half-percolations. -/
abbrev colors (ι : Type*) : Measure ((ι → Bool) × (ι → Bool)) := (half ι).prod (half ι)

/-- The third percolation is `bc` for `false`, or `ad` for `true`. -/
def third (c : Bool) (p : (ι → Bool) × (ι → Bool)) (i : ι) : Bool :=
  (p.1 i ^^ p.2 i) ^^ c

@[fun_prop] theorem measurable_third (c : Bool) :
    Measurable (third c (ι := ι)) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (fun p : (ι → Bool) × (ι → Bool) => (p.1 i, p.2 i)) := by fun_prop
  exact (measurable_of_finite (fun b : Bool × Bool => (b.1 ^^ b.2) ^^ c)).comp he

private theorem fair_shift (c x : Bool) :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    Ber(true, false, p).map (fun y => (x ^^ y) ^^ c) = Ber(true, false, p) := by
  intro p
  have h : unitInterval.symm p = p := by
    ext
    change (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  rw [map_bernoulliMeasure]
  cases x <;> cases c <;> simp [bernoulliMeasure_def, h, add_comm]

/-- The pair consisting of `ab` and either third color pair has the product law. -/
theorem measurePreserving_fst_third (c : Bool) :
    MeasurePreserving (fun p => (p.1, third c p)) (colors ι) (colors ι) := by
  refine (MeasurePreserving.id (half ι)).skew_product
    (g := fun x y => third c (x, y)) (measurable_third _) ?_
  refine ae_of_all _ fun x => ?_
  unfold half third
  rw [Measure.infinitePi_map_pi _ (f := fun i y => (x i ^^ y) ^^ c)
    (fun _ => measurable_of_finite _)]
  simp_rw [fair_shift]

/-- The pair consisting of `ac` and either third color pair also has the product law. -/
theorem measurePreserving_snd_third (c : Bool) :
    MeasurePreserving (fun p => (p.2, third c p)) (colors ι) (colors ι) := by
  have he : (fun p : (ι → Bool) × (ι → Bool) => (p.2, third c p)) =
      (fun p => (p.1, third c p)) ∘ Prod.swap := by
    ext p i
    · rfl
    · exact congrArg (· ^^ c) (Bool.xor_comm _ _)
  rw [he]
  exact (measurePreserving_fst_third _).comp Measure.measurePreserving_swap

theorem measurePreserving_third (c : Bool) :
    MeasurePreserving (third c) (colors ι) (half ι) :=
  measurePreserving_snd.comp (measurePreserving_fst_third c)

/-- Pairwise independence for arbitrary measurable events in the three percolations. -/
theorem pairwise_independent (c : Bool) {U V W : Set (ι → Bool)}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W) :
    (colors ι).real (U ×ˢ V) = (half ι).real U * (half ι).real V ∧
    (colors ι).real (Prod.fst ⁻¹' U ∩ third c ⁻¹' W) = (half ι).real U * (half ι).real W ∧
    (colors ι).real (Prod.snd ⁻¹' V ∩ third c ⁻¹' W) = (half ι).real V * (half ι).real W :=
  ⟨measureReal_prod_prod _ _,
    ((measurePreserving_fst_third c).measureReal_preimage
      (hu.prod hw).nullMeasurableSet).trans (measureReal_prod_prod _ _),
    ((measurePreserving_snd_third c).measureReal_preimage
      (hv.prod hw).nullMeasurableSet).trans (measureReal_prod_prod _ _)⟩

section Restriction

variable [DecidableEq ι]

/-- Restrict a configuration to the open edges of a finite set. -/
def cut (s : Finset ι) (x : ι → Bool) : Finset ι := s.filter (fun i => x i)

omit [DecidableEq ι] in
@[simp] theorem mem_cut {i : ι} {s : Finset ι} {x : ι → Bool} :
    i ∈ cut s x ↔ i ∈ s ∧ x i = true := mem_filter

private theorem cut_fiber {s X : Finset ι} (h : X ∈ s.powerset) :
    {x | cut s x = X} = Set.pi (↑s : Set ι) (fun i => {decide (i ∈ X)}) := by
  ext x
  constructor
  · intro hx i hi
    change x i = decide (i ∈ X)
    change cut s x = X at hx
    simp [← hx, show i ∈ s from hi]
  · intro hx
    ext i
    by_cases hi : i ∈ s
    · have h' : x i = decide (i ∈ X) := hx i hi
      simp [hi, h']
    · simp [hi, notMem_mono (mem_powerset.mp h) hi]

private theorem measurable_fiber {s X : Finset ι} (h : X ∈ s.powerset) :
    MeasurableSet {x | cut s x = X} := by
  rw [cut_fiber h]
  exact MeasurableSet.pi s.countable_toSet fun _ _ => measurableSet_singleton _

theorem measurable_cut (s : Finset ι) (U : Set (Finset ι)) :
    MeasurableSet (cut s ⁻¹' U) := by
  let t := s.powerset.filter (· ∈ U)
  have he : cut s ⁻¹' U = ⋃ X ∈ t, {x | cut s x = X} := by
    ext x
    simp [t, cut, filter_subset]
  rw [he]
  exact MeasurableSet.biUnion t.countable_toSet fun _ h => measurable_fiber (mem_filter.mp h).1

private theorem half_fiber {s X : Finset ι} (h : X ∈ s.powerset) :
    (half ι).real {x | cut s x = X} = 1 / 2 ^ s.card := by
  rw [measureReal_def, cut_fiber h, half, Measure.infinitePi_pi _
    (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod]
  have h₀ (b : Bool) :
      Ber(true, false, ⟨1 / 2, by constructor <;> norm_num⟩).real {b} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    cases b <;> norm_num
  simp_rw [← measureReal_def, h₀, prod_const, div_pow, one_pow]

/-- The finite marginal of the product law agrees with the uniform four-coloring model. -/
theorem colors_cut (s : Finset ι) (A : ColorEvent ι) :
    (colors ι).real {p | (cut s p.1, cut s p.2) ∈ A} = colorProb s A := by
  let t := (s.powerset ×ˢ s.powerset).filter (· ∈ A)
  let F (q : Finset ι × Finset ι) := {x | cut s x = q.1} ×ˢ {y | cut s y = q.2}
  have he : {p | (cut s p.1, cut s p.2) ∈ A} = ⋃ q ∈ t, F q := by
    ext p
    simp [F, t, cut, filter_subset]
  have hd : (t : Set _).PairwiseDisjoint F := by
    intro a _ b _ hn
    exact Set.disjoint_left.mpr fun _ ha hb =>
      hn (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))
  have ht (q) (h : q ∈ t) := mem_product.mp (mem_filter.mp h).1
  have hm (q) (h : q ∈ t) : MeasurableSet (F q) :=
    (measurable_fiber (ht q h).1).prod (measurable_fiber (ht q h).2)
  rw [he, measureReal_biUnion_finset hd hm]
  unfold colorProb
  rw [← sum_product _ _ (value A), sum_div]
  unfold t
  rw [sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : q ∈ A
  · unfold F colors
    rw [ite_eq_left h, measureReal_prod_prod, half_fiber (mem_product.mp hq).1,
      half_fiber (mem_product.mp hq).2, value, ite_eq_left h]
    ring
  · simp [h, value]

theorem half_cut (s : Finset ι) (A : Set (Finset ι)) :
    (half ι).real (cut s ⁻¹' A) = halfProb s A := by
  have h := colors_cut s (ab A)
  rw [prob_ab] at h
  exact (measurePreserving_fst.measureReal_preimage
    (measurable_cut s A).nullMeasurableSet).symm.trans h

theorem cut_third_false (s : Finset ι) (p : (ι → Bool) × (ι → Bool)) :
    cut s (third false p) = cut s p.1 ∆ cut s p.2 := by
  ext i
  cases h : p.1 i <;> cases k : p.2 i <;> simp [mem_symmDiff, third, h, k]

theorem cut_third_true (s : Finset ι) (p : (ι → Bool) × (ι → Bool)) :
    cut s (third true p) = s \ (cut s p.1 ∆ cut s p.2) := by
  ext i
  cases h : p.1 i <;> cases k : p.2 i <;> simp [mem_symmDiff, third, h, k]

end Restriction

end TopComb.ColoredPercolation.Product

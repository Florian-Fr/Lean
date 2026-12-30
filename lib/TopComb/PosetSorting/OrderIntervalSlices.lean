module

public import TopComb.PosetSorting.OrderPolytopeSlices
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Coordinates of an order simplex in a prescribed interval

The event that at least k coordinates belong to a given interval is invariant
under relabelling the coordinates. Consequently it has the same volume in every
order simplex of the unit cube. The union bound over all k-element subsets
of coordinates gives the estimate on the cube.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical ENNReal Nat

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X]

namespace IntervalSlice

/-- At least k coordinates take values in the half-open interval [a,b). -/
def region (X : Type*) [Fintype X] (a b : ℝ) (k : ℕ) : Set (X → ℝ) :=
  {z | k ≤ #(univ.filter fun i => z i ∈ Set.Ico a b)}

private theorem region_union (X : Type*) [Fintype X] (a b : ℝ) (k : ℕ) :
    region X a b k = ⋃ S ∈ powersetCard k (univ : Finset X),
      {z : X → ℝ | ∀ i ∈ S, z i ∈ Set.Ico a b} := by
  ext z
  simp only [region, Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, subset_univ,
    true_and, le_card_iff_exists_subset_card]
  constructor
  · rintro ⟨S, hS, he⟩
    exact ⟨S, he, fun i hi => (mem_filter.mp (hS hi)).2⟩
  · rintro ⟨S, he, hS⟩
    exact ⟨S, fun i hi => mem_filter.mpr ⟨mem_univ _, hS i hi⟩, he⟩

theorem measurable_region (X : Type*) [Fintype X] (a b : ℝ) (k : ℕ) :
    MeasurableSet (region X a b k) := by
  rw [region_union]
  refine MeasurableSet.biUnion (countable_toSet _) fun S _ => ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply i) measurableSet_Ico

private noncomputable def box (a b : ℝ) (S : Finset X) : Set (X → ℝ) :=
  Set.univ.pi fun i => if i ∈ S then Set.Ico a b else Set.Icc 0 1

private theorem volume_box (a b : ℝ) (hab : a ≤ b) (S : Finset X) :
    volume.real (box a b S) = (b - a) ^ S.card := by
  rw [box, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  have he (i : X) :
      (volume (if i ∈ S then Set.Ico a b else Set.Icc 0 1)).toReal =
        if i ∈ S then b - a else 1 := by
    split
    · rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    · simp [Real.volume_Icc]
  simp_rw [he]
  have hS : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [prod_ite, hS, prod_const, prod_const, one_pow, mul_one]

private theorem cube_volume (X : Type*) [Fintype X] (a b : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume.real (orderPolytope Eq ∩ region X a b k) ≤
      ((Fintype.card X).choose k : ℝ) * (b - a) ^ k := by
  have he : orderPolytope Eq ∩ region X a b k =
      ⋃ S ∈ powersetCard k (univ : Finset X), box a b S := by
    rw [region_union]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, box, Set.mem_univ_pi]
    constructor
    · rintro ⟨hz, S, hS, hh⟩
      refine ⟨S, hS, fun i => ?_⟩
      split
      · exact hh i ‹_›
      · exact hz.1 i
    · rintro ⟨S, hS, hz⟩
      refine ⟨⟨fun i => ?_, fun _ _ e => (congrArg z e).le⟩, S, hS, fun i hi => ?_⟩
      · specialize hz i
        split at hz
        · exact ⟨ha.trans hz.1, hz.2.le.trans hb⟩
        · exact hz
      · simpa only [ite_eq_left hi] using hz i
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  rw [sum_congr rfl (g := fun _ => (b - a) ^ k)
    (fun S hS => by rw [volume_box a b hab, (mem_powersetCard.mp hS).2]),
    sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

private theorem mem_region_equiv {n : ℕ} (e : X ≃ Fin n) (z : X → ℝ) (a b : ℝ) (k : ℕ) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e z ∈ region (Fin n) a b k ↔
      z ∈ region X a b k := by
  have h (i : X) : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e z (e i) = z i := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e z i
  simp only [region, Set.mem_ofPred_eq]
  symm
  apply iff_of_eq
  apply congrArg (fun n => k ≤ n)
  refine card_bij (fun i _ => e i) ?_ (fun _ _ _ _ he => e.injective he) ?_
  · intro i hi
    simpa only [mem_filter_univ, h] using hi
  · intro i hi
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, by simpa only [mem_filter_univ, h] using hi, rfl⟩

private theorem volume_sort {n : ℕ} (e : X ≃ Fin n) (a b : ℝ) (k : ℕ) :
    volume.real (orderPolytope (ofEquiv e) ∩ region X a b k) =
      volume.real (orderPolytope ((· ≤ ·) : Fin n → Fin n → Prop) ∩ region (Fin n) a b k) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e
  simp only [measureReal_def]
  rw [← h.measure_preimage ((measurableSet_orderPolytope _).inter
    (measurable_region (Fin n) a b k)).nullMeasurableSet]
  congr 2
  ext z
  rw [Set.mem_preimage, Set.mem_inter_iff, Set.mem_inter_iff, mem_region_equiv]
  refine and_congr_left' ?_
  have h₁ (i : X) : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e z (e i) = z i := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e z i
  constructor
  · refine fun hz => ⟨e.forall_congr_right.1 fun i => ?_, ?_⟩
    · rw [h₁]
      exact hz.1 i
    · refine e.forall_congr_right.1 fun i => e.forall_congr_right.1 fun j hij => ?_
      rw [h₁, h₁]
      exact hz.2 i j hij
  · refine fun hz => ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← h₁]
      exact hz.1 (e i)
    · rw [← h₁, ← h₁ j]
      exact hz.2 _ _ hij

/-- Sorting the cube divides every permutation-invariant coordinate count
event into equally large pieces, one for each linear ordering. -/
theorem volume_region (s : X → X → Prop) [IsLinearOrder X s] (a b : ℝ) (k : ℕ) :
    ((Fintype.card X)! : ℝ) * volume.real (orderPolytope s ∩ region X a b k) =
      volume.real (orderPolytope Eq ∩ region X a b k) := by
  have : IsPartialOrder X Eq := { trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  have he : orderPolytope Eq ∩ region X a b k =
      ⋃ u ∈ linearExtensions Eq, orderPolytope u ∩ region X a b k := by
    rw [orderPolytope_eq_biUnion]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    grind
  have heq (u : X → X → Prop) (hu : u ∈ linearExtensions Eq) :
      volume.real (orderPolytope u ∩ region X a b k) =
        volume.real (orderPolytope s ∩ region X a b k) := by
    have := (mem_linearExtensions.mp hu).1
    obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl u
    obtain ⟨f, rfl⟩ := exists_eq_ofEquiv rfl s
    rw [volume_sort e, volume_sort f]
  symm
  rw [he]
  refine (measureReal_biUnion_finset₀ ?_
    (fun u _ => ((measurableSet_orderPolytope u).inter
      (measurable_region X a b k)).nullMeasurableSet)
    (fun u _ => ne_top_of_le_ne_top (volume_orderPolytope_ne_top u)
      (measure_mono Set.inter_subset_left))).trans ?_
  · intro u hu v hv huv
    exact (pairwise_aedisjoint_orderPolytope Eq hu hv huv).mono
      Set.inter_subset_left Set.inter_subset_left
  · rw [sum_eq_card_nsmul heq, card_linearExtensions_eq, nsmul_eq_mul]

end IntervalSlice

open IntervalSlice

/-- Bound on the fraction of an order simplex where at least k coordinates
belong to a given interval. -/
theorem volume_many_in_interval (s : X → X → Prop) [IsLinearOrder X s] (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (k : ℕ) :
    ((Fintype.card X)! : ℝ) *
      volume.real {z ∈ orderPolytope s | k ≤ #(univ.filter fun i => z i ∈ Set.Ico a b)} ≤
        ((Fintype.card X).choose k : ℝ) * (b - a) ^ k :=
  (volume_region s a b k).trans_le (cube_volume X a b k ha hab hb)

theorem measurable_two_in_interval (s : X → X → Prop) (a b : ℝ) :
    MeasurableSet {z ∈ orderPolytope s | 2 ≤ #(univ.filter fun i => z i ∈ Set.Ico a b)} :=
  (measurableSet_orderPolytope s).inter (measurable_region X a b 2)

/-- Two or more coordinates in a short interval contribute at most a quadratic
term to the normalized volume. -/
theorem volume_two_in_interval (s : X → X → Prop) [IsLinearOrder X s] (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((Fintype.card X)! : ℝ) *
      volume.real {z ∈ orderPolytope s | 2 ≤ #(univ.filter fun i => z i ∈ Set.Ico a b)} ≤
        ((Fintype.card X).choose 2 : ℝ) * (b - a) ^ 2 :=
  volume_many_in_interval s a b ha hab hb 2

end TopComb.PosetSorting

module

public import TopComb.PosetSorting.CorrelationInsertion
public import TopComb.PosetSorting.CorrelationVolume
public import TopComb.Convex.ConcaveTail
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order statistics on an order polytope

Cut a unit cube at the same height in each coordinate and sort the points by
the number of coordinates below the cut. Every ordering of the coordinates
occupies the same fraction of each part. On the simplex of a linear extension,
the minimum over a marked subset is above the cut exactly when the first marked
position exceeds this number of coordinates. This gives the Bernstein polynomial
of the tail probabilities of the first marked position.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal Nat

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X]

/-- Number of linear extensions avoiding the marked set in their first k positions. -/
def avoidCount (r : X → X → Prop) (A : Finset X) (k : ℕ) : ℕ :=
  #{s ∈ linearExtensions r | k < Insertion.first s (· ∈ A)}

namespace Slice

variable {t : ℝ} {k : ℕ}

def below (t : ℝ) (x : X → ℝ) : Finset X := univ.filter fun a => x a < t

private def box (t : ℝ) (S : Finset X) : Set (X → ℝ) :=
  Set.univ.pi fun i => if i ∈ S then Set.Ico 0 t else Set.Icc t 1

private theorem mem_box (ht : t ∈ Set.Icc (0:ℝ) 1) {S : Finset X} {x : X → ℝ} :
    x ∈ box t S ↔ x ∈ orderPolytope Eq ∧ below t x = S := by
  rw [box, Set.mem_univ_pi]
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun a b e => le_of_eq (congrArg x e)⟩, ?_⟩
    · specialize h i
      split at h
      · exact ⟨h.1, h.2.le.trans ht.2⟩
      · exact ⟨ht.1.trans h.1, h.2⟩
    · ext i
      rw [below,mem_filter_univ]
      specialize h i
      split at h
      · exact iff_of_true h.2 ‹_›
      · exact iff_of_false (not_lt.mpr h.1) ‹_›
  · rintro ⟨h,rfl⟩ i
    simp only [below, mem_filter_univ]
    split
    · exact ⟨(h.1 i).1, ‹_›⟩
    · exact ⟨le_of_not_gt ‹_›, (h.1 i).2⟩

private theorem measurable_box (t : ℝ) (S : Finset X) : MeasurableSet (box t S) := by
  apply MeasurableSet.pi (Set.to_countable _)
  intro i _
  split
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private theorem volume_box (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Finset X) :
    volume.real (box t S) = t ^ #S * (1-t) ^ (Fintype.card X - #S) := by
  rw [box, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  have he (i : X) :
      (volume (if i ∈ S then Set.Ico 0 t else Set.Icc t 1)).toReal =
        if i ∈ S then t else 1-t := by
    split
    · rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht.1]
    · rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  simp_rw [he]
  rw [prod_ite]
  have hS : univ.filter (fun i => i ∈ S) = S := by ext; simp
  have hSc : univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [hS, hSc, prod_const, prod_const, card_compl]

def part (X : Type*) [Fintype X] (t : ℝ) (k : ℕ) : Set (X → ℝ) :=
  {x ∈ orderPolytope Eq | #(below t x) = k}

private theorem part_union (X : Type*) [Fintype X] (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    part X t k = ⋃ S ∈ powersetCard k (univ : Finset X), box t S := by
  ext x
  simp only [part, Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, subset_univ,
    true_and, mem_box ht]
  exact ⟨fun h => ⟨_, h.2, h.1, rfl⟩, by rintro ⟨S,hS,hx,rfl⟩; exact ⟨hx,hS⟩⟩

theorem measurable_part (X : Type*) [Fintype X] (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    MeasurableSet (part X t k) := by
  rw [part_union X ht]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ => measurable_box _ _

theorem volume_part (X : Type*) [Fintype X] (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    volume.real (part X t k) =
      (Fintype.card X).choose k * t^k * (1-t)^(Fintype.card X-k) := by
  rw [part_union X ht]
  have hd : (↑(powersetCard k (univ : Finset X)) : Set (Finset X)).PairwiseDisjoint (box t) := by
    intro S _ T _ hST
    exact Set.disjoint_left.mpr fun _ hx hy =>
      hST (((mem_box ht).mp hx).2.symm.trans ((mem_box ht).mp hy).2)
  have hf (S : Finset X) : volume (box t S) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_orderPolytope_ne_top Eq)
      (measure_mono (fun _ hx => ((mem_box ht).mp hx).1))
  rw [measureReal_biUnion_finset hd (fun _ _ => measurable_box _ _) (fun S _ => hf S)]
  rw [sum_congr rfl (g := fun _ => t^k * (1-t)^(Fintype.card X-k))
    (fun S hS => by rw [volume_box ht, (mem_powersetCard.mp hS).2]),
    sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_assoc]

private theorem below_card_equiv {n : ℕ} (e : X ≃ Fin n) (x : X → ℝ) (t : ℝ) :
    #(below t (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x)) =
      #(below t x) := by
  symm
  have h (a : X) : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x (e a) = x a := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e x a
  refine card_bij (fun i _ => e i) ?_ (fun _ _ _ _ he => e.injective he) ?_
  · intro i hi
    simpa only [below,mem_filter_univ,h] using hi
  · intro i hi
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,by simpa only [below,mem_filter_univ,h] using hi,rfl⟩

private theorem mem_part_inter {r : X → X → Prop} {x : X → ℝ} :
    x ∈ orderPolytope r ∩ part X t k ↔ x ∈ orderPolytope r ∧ #(below t x) = k :=
  ⟨fun hx => ⟨hx.1,hx.2.2⟩, fun hx => ⟨hx.1,⟨hx.1.1,fun _ _ e => (congrArg x e).le⟩,hx.2⟩⟩

private theorem volume_sort {n : ℕ} (e : X ≃ Fin n) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    volume.real (orderPolytope (ofEquiv e) ∩ part X t k) =
      volume.real (orderPolytope ((· ≤ ·) : Fin n → Fin n → Prop) ∩ part (Fin n) t k) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e
  simp only [measureReal_def]
  rw [← h.measure_preimage ((measurableSet_orderPolytope _).inter
    (measurable_part (Fin n) ht k)).nullMeasurableSet]
  congr 2
  ext x
  rw [Set.mem_preimage, mem_part_inter,mem_part_inter,below_card_equiv]
  refine and_congr_left' ?_
  have h₁ (a : X) : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x (e a) = x a := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) e x a
  constructor
  · refine fun hx => ⟨e.forall_congr_right.1 fun a => ?_, ?_⟩
    · rw [h₁]
      exact hx.1 a
    · refine e.forall_congr_right.1 fun a => e.forall_congr_right.1 fun b hab => ?_
      rw [h₁,h₁]
      exact hx.2 a b hab
  · refine fun hx => ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [← h₁]
      exact hx.1 (e a)
    · rw [← h₁,← h₁ b]
      exact hx.2 _ _ hab

theorem split_volume (r : X → X → Prop) [IsPartialOrder X r]
    {S : Set (X → ℝ)} (hs : MeasurableSet S) :
    volume.real (orderPolytope r ∩ S) =
      ∑ s ∈ linearExtensions r, volume.real (orderPolytope s ∩ S) := by
  have he : orderPolytope r ∩ S = ⋃ s ∈ linearExtensions r, orderPolytope s ∩ S := by
    rw [orderPolytope_eq_biUnion]
    ext
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    grind
  rw [he]
  refine measureReal_biUnion_finset₀ ?_
    (fun s _ => ((measurableSet_orderPolytope s).inter hs).nullMeasurableSet)
    (fun s _ => ne_top_of_le_ne_top (volume_orderPolytope_ne_top s)
      (measure_mono Set.inter_subset_left))
  intro s hs u hu hsu
  exact (pairwise_aedisjoint_orderPolytope r hs hu hsu).mono
    Set.inter_subset_left Set.inter_subset_left

theorem volume_simplex_part (s : X → X → Prop) [IsLinearOrder X s]
    (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    volume.real (orderPolytope s ∩ part X t k) =
      (Fintype.card X).choose k * t^k * (1-t)^(Fintype.card X-k) / (Fintype.card X)! := by
  have : IsPartialOrder X Eq := { trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  have h := split_volume (Eq : X → X → Prop) (measurable_part X ht k)
  have hp : part X t k ⊆ orderPolytope Eq := fun _ hx => hx.1
  rw [Set.inter_eq_self_of_subset_right hp, volume_part X ht] at h
  have he (u : X → X → Prop) (hu : u ∈ linearExtensions Eq) :
      volume.real (orderPolytope u ∩ part X t k) = volume.real (orderPolytope s ∩ part X t k) := by
    have := (mem_linearExtensions.mp hu).1
    obtain ⟨e,rfl⟩ := exists_eq_ofEquiv rfl u
    obtain ⟨f,rfl⟩ := exists_eq_ofEquiv rfl s
    rw [volume_sort e ht, volume_sort f ht]
  rw [sum_eq_card_nsmul he,card_linearExtensions_eq,nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity), mul_comm]
  exact h.symm

theorem rank_cut {s : X → X → Prop} [IsLinearOrder X s]
    {x : X → ℝ} (hx : x ∈ orderPolytope s) (a : X) (t : ℝ) :
    t ≤ x a ↔ #(below t x) < position s a := by
  unfold position below
  constructor
  · intro ha
    apply card_lt_card
    refine ssubset_iff_of_subset (fun b hb => ?_ ) |>.mpr ⟨a, by
      rw [mem_filter_univ]; exact refl_of s a, by simpa using ha⟩
    rw [mem_filter_univ] at hb ⊢
    exact (total_of s b a).resolve_right fun h => hb.not_ge (ha.trans (hx.2 _ _ h))
  · intro h
    by_contra! ha
    apply h.not_ge
    refine card_le_card fun b hb => ?_
    rw [mem_filter_univ] at hb ⊢
    exact (hx.2 _ _ hb).trans_lt ha

private theorem marked_part (r : X → X → Prop) [IsPartialOrder X r]
    (A : Finset X) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    volume.real (orderPolytope r ∩ (part X t k ∩ {x | t ≤ minCoord A x})) =
      (avoidCount r A k : ℝ) *
        ((Fintype.card X).choose k * t^k * (1-t)^(Fintype.card X-k) / (Fintype.card X)!) := by
  rw [split_volume _ ((measurable_part X ht k).inter
    (measurableSet_le measurable_const (continuous_minCoord A).measurable))]
  unfold avoidCount
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have := (mem_linearExtensions.mp hs).1
  have hcut (x : X → ℝ) (hx : x ∈ orderPolytope s) (hk : #(below t x) = k) :
      t ≤ minCoord A x ↔ k < Insertion.first s (· ∈ A) := by
    have hle : k ≤ Fintype.card X := by
      rw [← hk, ← card_univ]
      exact card_filter_le _ _
    rw [le_minCoord_iff, Insertion.lt_first]
    simp only [ht.2, hle, true_and, Finset.mem_coe, rank_cut hx, hk]
  rw [← Set.inter_assoc]
  split
  next h =>
    have hsub : orderPolytope s ∩ part X t k ⊆ {x | t ≤ minCoord A x} :=
      fun x hx => (hcut x hx.1 hx.2.2).mpr h
    rw [Set.inter_eq_self_of_subset_left hsub]
    exact volume_simplex_part s ht k
  next h =>
    have he : (orderPolytope s ∩ part X t k) ∩ {x | t ≤ minCoord A x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ((hcut x hx.1.1 hx.1.2.2).mp hx.2)
    rw [he, measureReal_empty]

private theorem sum_parts (r : X → X → Prop) (S : Set (X → ℝ)) (hS : MeasurableSet S) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    volume.real (orderPolytope r ∩ S) =
      ∑ k ∈ range (Fintype.card X+1),
        volume.real (orderPolytope r ∩ (part X t k ∩ S)) := by
  let B (k : ℕ) := orderPolytope r ∩ (part X t k ∩ S)
  have he : orderPolytope r ∩ S =
      ⋃ k ∈ range (Fintype.card X+1), B k := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hx,hh⟩
      have hk : #(below t x) ≤ Fintype.card X := card_le_univ _
      have hx' : x ∈ orderPolytope Eq := ⟨hx.1,fun _ _ e => (congrArg x e).le⟩
      exact ⟨#(below t x),mem_range.mpr (Nat.lt_succ_of_le hk),hx,⟨hx',rfl⟩,hh⟩
    · rintro ⟨_,_,hx,_,hh⟩
      exact ⟨hx,hh⟩
  have hd : (↑(range (Fintype.card X+1)) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.1.2.symm.trans hj.2.1.2)
  have hm (k) : MeasurableSet (B k) := (measurableSet_orderPolytope r).inter
    ((measurable_part X ht k).inter
      hS)
  have hf (k) : volume (B k) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_orderPolytope_ne_top r) (measure_mono Set.inter_subset_left)
  rw [he]
  exact measureReal_biUnion_finset hd (fun k _ => hm k) (fun k _ => hf k)

end Slice

open Slice in
/-- The survival function of the minimum of a set of coordinates on an order
polytope. Its Bernstein coefficients, multiplied by n!, count linear extensions. -/
theorem concaveTail_minCoord (r : X → X → Prop) [IsPartialOrder X r]
    (A : Finset X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Fintype.card X)! * concaveTail (orderPolytope r) (minCoord A) t =
      ∑ k ∈ range (Fintype.card X+1), (avoidCount r A k : ℝ) *
        (Fintype.card X).choose k * t^k * (1-t)^(Fintype.card X-k) := by
  change _ * volume.real (orderPolytope r ∩ {x | t ≤ minCoord A x}) = _
  rw [sum_parts r _ (measurableSet_le measurable_const (continuous_minCoord A).measurable) ht,
    mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [marked_part r A ht k]
  have hp : (((Fintype.card X)! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_left_comm, mul_div_cancel₀ _ hp]
  ring

end TopComb.PosetSorting

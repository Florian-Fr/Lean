module

public import TopComb.TransformationGroups.TwistedJoin
public import Mathlib.Topology.UnitInterval

/-!
# Compact exhaustion by finite joins

The Milnor join of a compact space is σ-compact. A compact piece is
the image of a closed simplex of weights times a finite product of
the label space. Only positive weights need a label in the join.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval

namespace TopComb.Lashof

variable {L : Type*} [TopologicalSpace L] [Nonempty L] {n : ℕ}

private def simplex (n : ℕ) : Set (Fin n → I) := {t | ∑ i, (t i : ℝ) = 1}

private theorem compact_simplex (n : ℕ) : IsCompact (simplex n) := by
  exact (isClosed_eq (f := fun t : Fin n → I => ∑ i, (t i : ℝ))
    (by fun_prop) (continuous_const (y := (1 : ℝ)))).isCompact

private def weights (t : simplex n) (i : ℕ) : ℝ :=
  if h : i < n then (t.val ⟨i, h⟩ : ℝ) else 0

private def finiteJoin (z : simplex n × (Fin n → L)) : MilnorJoin L where
  weight := weights z.1
  nonneg i := by
    by_cases hi : i < n
    · simpa only [weights, dite_eq_left hi] using (z.1.val ⟨i, hi⟩).property.1
    · simp [weights, hi]
  finite := (finite_Iio n).subset fun i h => by
    by_contra hi
    exact h (dite_eq_right (show ¬ i < n from hi))
  sum := by
    have he : ∑ i ∈ Finset.range n, weights z.1 i = 1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [weights, dite_eq_left (Fin.isLt _)] using
        (show ∑ i, (z.1.val i : ℝ) = 1 from z.1.property)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun i hi => dite_eq_right (by simpa only [Finset.mem_range] using hi)
  label i _ := if h : i < n then z.2 ⟨i, h⟩ else Classical.ofNonempty

private theorem finiteJoin_continuous :
    Continuous (finiteJoin (L := L) (n := n)) := by
  apply MilnorJoin.continuous
  · intro i
    by_cases hi : i < n <;> simp only [finiteJoin, weights, hi, ↓reduceDIte]
    · exact continuous_subtype_val.comp ((continuous_apply _).comp
        (continuous_subtype_val.comp continuous_fst))
    · exact continuous_const
  · intro i
    by_cases hi : i < n <;> simp only [finiteJoin, hi, ↓reduceDIte] <;> fun_prop

omit [TopologicalSpace L] in
private theorem mem_finiteJoin (x : MilnorJoin L)
    (hx : ∀ i, x.weight i ≠ 0 → i < n) :
    x ∈ range (finiteJoin (L := L) (n := n)) := by
  have hle (i : ℕ) : x.weight i ≤ 1 := by
    simpa using sum_le_hasSum ({i} : Finset ℕ) (fun j _ => x.nonneg j) x.sum
  let t : simplex n := ⟨fun i => ⟨x.weight i, x.nonneg i, hle i⟩, by
    change ∑ i : Fin n, x.weight i = 1
    rw [Fin.sum_univ_eq_sum_range]
    refine (hasSum_sum_of_ne_finset_zero (f := x.weight) ?_).unique x.sum
    intro i hi
    exact not_ne_iff.mp fun h => hi (Finset.mem_range.mpr (hx i h))⟩
  let g : Fin n → L := fun i => if h : 0 < x.weight i then x.label i h else Classical.ofNonempty
  refine ⟨(t, g), MilnorJoin.ext (fun i => ?_) (fun i _ hi => ?_)⟩
  · change weights t i = _
    by_cases hi : i < n
    · rw [weights, dite_eq_left hi]
    · rw [weights, dite_eq_right hi]
      exact (not_ne_iff.mp (mt (hx i) hi)).symm
  · simp only [finiteJoin, dite_eq_left (hx i hi.ne'), g, dite_eq_left hi]

/-- σ-compactness of the Milnor join, in particular of the model of `EG`. -/
theorem sigmaCompact_join (L : Type*) [TopologicalSpace L] [Nonempty L] [CompactSpace L] :
    SigmaCompactSpace (MilnorJoin L) := by
  refine ⟨⟨fun n => range (finiteJoin (L := L) (n := n)), fun n => ?_,
    iUnion_eq_univ_iff.mpr (fun x => ?_)⟩⟩
  · have : CompactSpace (simplex n) := isCompact_iff_compactSpace.mp (compact_simplex n)
    exact isCompact_range finiteJoin_continuous
  · obtain ⟨m, hm⟩ := x.finite.bddAbove
    exact ⟨m + 1, mem_finiteJoin x fun _ h => Nat.lt_succ_of_le (hm h)⟩

end TopComb.Lashof

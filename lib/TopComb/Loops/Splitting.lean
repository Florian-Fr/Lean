module

public import TopComb.Necklace.ColoredSplitting
public import TopComb.Loops.ArcLength
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Partitions into loops of equal length

The reductions in Theorem 3.1 and Corollary 4.5 of arXiv:1806.02484 from continuous necklace
splitting, plain or colored, to partitions of a rectifiable loop. Coordinate increments give zero
total displacement in each class, and cumulative arc length gives equal class lengths.
-/

@[expose] public section

noncomputable section
open Set Finset

namespace TopComb.Loops

/-- The coordinates of a loop followed by its cumulative arc length: the functions split in the
proofs of Theorem 3.1 and Corollary 4.5 of arXiv:1806.02484. -/
def loopFns {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ → ℝ :=
  Fin.lastCases (cumulativeLength γ) (fun k s ↦ γ s k)

theorem continuousOn_loopFns {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ContinuousOn γ (Icc 0 1)) (hbv : BoundedVariationOn γ (Icc 0 1)) (k : Fin (d + 1)) :
    ContinuousOn (loopFns γ k) (Icc 0 1) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simpa only [loopFns, Fin.lastCases_last] using continuousOn_cumulativeLength γ hc hbv
  · simp only [loopFns, Fin.lastCases_castSucc]
    fun_prop

/-- Equal class increments of the coordinates and of the cumulative length of a rectifiable
loop give zero class displacements and equal class lengths, as in the proofs of Theorem 3.1 and
Corollary 4.5 of arXiv:1806.02484. -/
theorem equalLength_closed_of_classIncr {d r n : ℕ} (hr : 1 ≤ r)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (h01 : γ 0 = γ 1) (hbv : BoundedVariationOn γ (Icc 0 1))
    {t : Fin (n + 2) → ℝ} (ht : Necklace.IsCutSeq t) (T : Fin (n + 1) → Fin r)
    (hT : ∀ k i i', Necklace.classIncr (loopFns γ k) t T i =
      Necklace.classIncr (loopFns γ k) t T i') :
    (∀ i, ∑ j ∈ univ.filter (fun j ↦ T j = i), (γ (t j.succ) - γ (t j.castSucc)) = 0) ∧
      ∀ i i', ∑ j ∈ univ.filter (fun j ↦ T j = i), arcLen γ (t j.castSucc) (t j.succ) =
        ∑ j ∈ univ.filter (fun j ↦ T j = i'), arcLen γ (t j.castSucc) (t j.succ) := by
  classical
  refine ⟨fun i ↦ ?_, fun i i' ↦ ?_⟩
  · ext k
    have hk := Necklace.classIncr_eq_div hr (loopFns γ k.castSucc) t ht T (hT k.castSucc) i
    have hcoord : γ 1 k = γ 0 k := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) h01.symm
    simp only [loopFns, Fin.lastCases_castSucc, hcoord, sub_self, zero_div] at hk
    simpa [Necklace.classIncr] using hk
  · have hlen := hT (Fin.last d) i i'
    simp only [loopFns, Fin.lastCases_last] at hlen
    have hpiece (j : Fin (n + 1)) :
        arcLen γ (t j.castSucc) (t j.succ) =
          cumulativeLength γ (t j.succ) - cumulativeLength γ (t j.castSucc) :=
      arcLen_eq_sub γ hbv (ht.mem_Icc j.castSucc).1 (ht.1 (Fin.castSucc_le_succ j))
        (ht.mem_Icc j.succ).2
    simpa only [Necklace.classIncr, hpiece] using hlen

/--
Reduction of Theorem 3.1 of arXiv:1806.02484 to continuous necklace splitting. Splitting the
coordinates and cumulative length gives equal class lengths and zero class displacements, the
condition for translating and concatenating the pieces into closed loops.
-/
theorem equalLength_closed_partition_of_splits (d r : ℕ) (hr : 1 ≤ r)
    (hs : Necklace.Splits r) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1)
    (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ∃ t : Fin ((r - 1) * (d + 1) + 2) → ℝ, Necklace.IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * (d + 1) + 1) → Fin r,
        (∀ i, ∑ j ∈ univ.filter (fun j ↦ T j = i),
          (γ (t j.succ) - γ (t j.castSucc)) = 0) ∧
        ∀ i i', ∑ j ∈ univ.filter (fun j ↦ T j = i), arcLen γ (t j.castSucc) (t j.succ) =
          ∑ j ∈ univ.filter (fun j ↦ T j = i'), arcLen γ (t j.castSucc) (t j.succ) := by
  obtain ⟨t, ht, T, hT⟩ := hs (d + 1) (loopFns γ) (continuousOn_loopFns hc hbv)
  exact ⟨t, ht, T, equalLength_closed_of_classIncr hr h01 hbv ht T hT⟩

/--
Reduction of Corollary 4.5 of arXiv:1806.02484 to colored necklace splitting: the partition of
Theorem 3.1 in which the pieces of each color class go to pairwise distinct classes.
-/
theorem equalLength_closed_colored_partition_of_coloredSplits (d r : ℕ) (hr : 1 ≤ r)
    (hs : Necklace.ColoredSplits r) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1)
    (hbv : BoundedVariationOn γ (Icc 0 1)) (ℓ : ℕ) (C : Fin ((r - 1) * (d + 1) + 1) → Fin ℓ)
    (hC : ∀ a, (univ.filter fun v ↦ C v = a).card ≤ r - 1) :
    ∃ t : Fin ((r - 1) * (d + 1) + 2) → ℝ, Necklace.IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * (d + 1) + 1) → Fin r,
        (∀ v w, C v = C w → T v = T w → v = w) ∧
        (∀ i, ∑ j ∈ univ.filter (fun j ↦ T j = i),
          (γ (t j.succ) - γ (t j.castSucc)) = 0) ∧
        ∀ i i', ∑ j ∈ univ.filter (fun j ↦ T j = i), arcLen γ (t j.castSucc) (t j.succ) =
          ∑ j ∈ univ.filter (fun j ↦ T j = i'), arcLen γ (t j.castSucc) (t j.succ) := by
  obtain ⟨t, ht, T, hinj, hT⟩ := hs (d + 1) (loopFns γ) (continuousOn_loopFns hc hbv) ℓ C hC
  exact ⟨t, ht, T, hinj, equalLength_closed_of_classIncr hr h01 hbv ht T hT⟩

end TopComb.Loops

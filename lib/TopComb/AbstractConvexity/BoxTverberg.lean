module

public import TopComb.AbstractConvexity.BoxConvexity
public import TopComb.AbstractConvexity.SeparableTverberg
import Mathlib.Analysis.Convex.Radon

/-!
# Partition numbers of box convexity

The Helly number of boxes in `ℝ^k` is at most two, for every `k`. So the partition numbers `r_t` of
box convexity satisfy `r_t ≤ 256 (r - 1) t`, where `r` is the Radon number. The constant does not
depend on the dimension.

* `TopComb.AbstractConvexity.hellyBound_boxConvexity`: finitely many boxes have a common point if
  any two of them have a common point.
* `TopComb.AbstractConvexity.partitionBound_boxConvexity`,
  `TopComb.AbstractConvexity.partitionNumber_boxConvexity_le`: **the bound for the partition
  numbers**.

## References

* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
* J. Eckhoff, *A partition theorem of Tverberg-type for boxes in ℝ³*, Discrete Math. 241 (2001).
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable (ι : Type*)

/-- **The Helly number of boxes is at most two**: finitely many boxes, any two of which have a
common point, have a common point. In each coordinate this is Helly's theorem for intervals. -/
theorem hellyBound_boxConvexity : HellyBound (boxConvexity ι) 2 := by
  classical
  intro F hF H
  have hne (A) (hA : A ∈ F) : A.Nonempty := by
    simpa using H {A} (singleton_subset_iff.2 hA) (by simp)
  have hI (A : Set (ι → ℝ)) : ∃ I : ι → Set ℝ, A ∈ F →
      (∀ i, (I i).OrdConnected) ∧ A = Set.univ.pi I := by
    by_cases hA : A ∈ F
    · rcases hF A hA with h0 | ⟨I, hI⟩
      · exact absurd h0 (hne A hA).ne_empty
      · exact ⟨I, fun _ => hI⟩
    · exact ⟨fun _ => ∅, fun h => (hA h).elim⟩
  choose I hI using hI
  have key (i : ι) : (⋂ A ∈ F, I A i).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun A hA => ((hI A hA).1 i).convex) fun G hG hGc => ?_
    rw [Module.finrank_self] at hGc
    obtain ⟨x, hx⟩ := H G hG hGc
    refine ⟨x i, Set.mem_iInter₂.2 fun A hA => ?_⟩
    have h1 := hx A hA
    rw [(hI A (hG hA)).2] at h1
    exact h1 i (Set.mem_univ i)
  choose c hc using key
  refine ⟨c, fun A hA => ?_⟩
  rw [(hI A hA).2]
  exact fun i _ => Set.mem_iInter₂.1 (hc i) A hA

variable {ι} {r t : ℕ}

/-- **The partition numbers of box convexity** (remark after Theorem 1.3 of arXiv:2607.29403): if
box convexity on `ℝ^k` has Radon number at most `r`, then any `256 (r - 1) t` points, `t ≥ 1`, which
may coincide, can be divided into `t` parts such that the smallest boxes that contain the parts have
a common point. -/
theorem partitionBound_boxConvexity (hr : (boxConvexity ι).radonNumber 2 ≤ r) (ht : 1 ≤ t) :
    PartitionBound (boxConvexity ι) t (256 * (r - 1) * t) := by
  have hr2 : 2 ≤ r := by
    by_contra! hlt
    -- a single point has no Radon partition
    have h1 := (partitionBound_two_iff.2 hr).mono_right two_pos (n := 1) (by omega)
    obtain ⟨π, z, hz⟩ := h1 fun _ => 0
    obtain ⟨j, hj⟩ : ∃ j, j ≠ π 0 := exists_ne _
    have h2 := Set.mem_iInter.1 hz j
    have h3 : π ⁻¹' {j} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => hj (by
      rw [Subsingleton.elim (0 : Fin 1) i]
      exact hi.symm)
    rw [h3, Set.image_empty, Convex.ClosureSpace.hull_empty] at h2
    exact h2
  exact (isSeparable_boxConvexity ι).partitionBound_of_hellyBound_two hr hr2
    (hellyBound_boxConvexity ι) ht

/-- **The partition numbers of box convexity** in every dimension (remark after Theorem 1.3 of
arXiv:2607.29403): `r_t ≤ 256 r t`, where `r` is the Radon number. -/
theorem partitionNumber_boxConvexity_le [Fintype ι] (ht : 1 ≤ t) :
    partitionNumber (boxConvexity ι) t ≤ 256 * (boxConvexity ι).radonNumber 2 * t := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (radonNumber_boxConvexity_le ι))
  refine ((partitionNumber_le_iff ht).2 (partitionBound_boxConvexity hr.ge ht)).trans ?_
  rw [← hr]
  have h1 : 256 * (r - 1) * t ≤ 256 * r * t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le r 1))
  exact_mod_cast h1

end TopComb.AbstractConvexity

module

public import PaperLib.Geometry.Convex.Tverberg
public import TopComb.AbstractConvexity.Helly
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The convexity of a real vector space

The convex sets of a real vector space `E` form the convexity space
`Convex.ConvexStructure.ofModule E`, whose hull is `convexHull ℝ`. For `E` of dimension `d`:

* `TopComb.AbstractConvexity.partitionBound_ofModule`: any `(k - 1) (d + 1) + 1` points can be
  divided into `k` parts whose convex hulls have a common point. This is Tverberg's theorem.
* `TopComb.AbstractConvexity.radonNumber_two_ofModule`: the Radon number is `d + 2`.
* `TopComb.AbstractConvexity.hellyBound_ofModule`: the Helly number is at most `d + 1`. This is
  Helly's theorem.

## References

* J. Radon, *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*, Math. Ann. 83 (1921),
  113–115.
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. 41 (1966), 123–128.
-/

@[expose] public section

open Module
open scoped Function

namespace TopComb.AbstractConvexity

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Tverberg's theorem** in terms of partition numbers: in a real vector space of dimension `d`
the `k`-th partition number is at most `(k - 1) (d + 1) + 1`. -/
theorem partitionBound_ofModule {k : ℕ} (hk : 0 < k) :
    PartitionBound (Convex.ConvexStructure.ofModule E).toClosureSpace k
      ((k - 1) * (finrank ℝ E + 1) + 1) := by
  intro x
  obtain ⟨P, hd, -, hu, z, hz⟩ := Convex.tverberg_partition (E := E) hk (by simp) x
  have hP (i) : ∃ j, i ∈ P j := Set.mem_iUnion.1 (hu ▸ Set.mem_univ i)
  choose π hπ using hP
  refine ⟨π, z, Set.mem_iInter.2 fun j => ?_⟩
  rw [Convex.ConvexStructure.ofModule_hull]
  refine convexHull_mono (Set.image_mono fun i hi => ?_) (Set.mem_iInter.1 hz j)
  by_contra hne
  exact Set.disjoint_left.1 (hd hne) (hπ i) hi

/-- **The Radon number** of a real vector space of dimension `d` is `d + 2`. -/
theorem radonNumber_two_ofModule :
    (Convex.ConvexStructure.ofModule E).toClosureSpace.radonNumber 2 = (finrank ℝ E + 2 : ℕ) := by
  refine le_antisymm (partitionBound_two_iff.1 ?_) ?_
  · have h := partitionBound_ofModule E two_pos
    rwa [show (2 - 1) * (finrank ℝ E + 1) + 1 = finrank ℝ E + 2 by omega] at h
  · -- the vertices of a simplex have no Radon partition
    obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
      (ι := Fin (finrank ℝ E + 1)) (k := ℝ) (P := E) (by simp)
    refine Convex.ClosureSpace.le_radonNumber_of_witness (n := finrank ℝ E + 1) _
      (P := Set.range b) (by simp [b.ind.injective.encard_range]) fun h => ?_
    obtain ⟨A, B, hAB, hd, z, hzA, hzB⟩ :=
      (Convex.ClosureSpace.hasRadonPartition_two_iff _ _).1 h
    rw [Convex.ConvexStructure.ofModule_hull] at hzA hzB
    have hAf : A.Finite := (Set.finite_range b).subset (hAB ▸ Set.subset_union_left)
    have hBf : B.Finite := (Set.finite_range b).subset (hAB ▸ Set.subset_union_right)
    have hind : AffineIndependent ℝ ((↑) : (Set.range b) → E) := b.ind.range
    classical
    have h2 := hind.mono (s := ((hAf.toFinset ∪ hBf.toFinset : Finset E) : Set E))
      (by simp [hAB])
    have h3 := h2.convexHull_inter' (R := ℝ)
    have h4 : z ∈ convexHull ℝ ((hAf.toFinset ∩ hBf.toFinset : Finset E) : Set E) := by
      rw [Finset.coe_inter, h3]
      exact ⟨by simpa using hzA, by simpa using hzB⟩
    simp [hd.inter_eq] at h4

/-- **Helly's theorem** in terms of the Helly number: in a real vector space of dimension `d` it is
at most `d + 1`. -/
theorem hellyBound_ofModule :
    HellyBound (Convex.ConvexStructure.ofModule E).toClosureSpace (finrank ℝ E + 1) :=
  hellyBound_of_radonNumber_le (r := finrank ℝ E + 2) (radonNumber_two_ofModule E).le

end TopComb.AbstractConvexity

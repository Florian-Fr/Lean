module

public import TopComb.BurnsideRingLie.Characters.IndecomposableIdempotents

/-! # Orthogonal decompositions in the compact Lie Burnside ring -/

@[expose] public section

open Set TopologicalSpace

namespace TopComb.LieBurnsideRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- Orthogonality corresponds exactly to disjointness of the clopen sets. -/
theorem clopenIdempotent_mul_eq_zero_iff (U V : Clopens (perfectClasses G)) :
    clopenIdempotent U * clopenIdempotent V = 0 ↔ Disjoint U V := by
  rw [← clopenIdempotent_inf, ← clopenIdempotent_bot, clopenIdempotent_injective.eq_iff,
    disjoint_iff]

/-- The idempotent of the complementary clopen set. -/
theorem clopenIdempotent_compl (U : Clopens (perfectClasses G)) :
    clopenIdempotent Uᶜ = 1 - clopenIdempotent U := by
  refine ext_mark fun H => ?_
  rw [map_sub, map_one]
  by_cases h : residualClass H ∈ U
  · rw [mark_clopenIdempotent_of_mem h, sub_self]
    exact mark_clopenIdempotent_of_notMem (fun hc => hc h)
  · rw [mark_clopenIdempotent_of_notMem h, sub_zero]
    exact mark_clopenIdempotent_of_mem h

/-- Distinct isolated perfect classes give mutually orthogonal primitive idempotents. -/
theorem classIdempotent_mul_of_ne {c d : perfectClasses G} (hc : IsOpen {c}) (hd : IsOpen {d})
    (h : c ≠ d) : classIdempotent c hc * classIdempotent d hd = 0 := by
  refine ext_mark fun H => ?_
  rw [map_mul, map_zero]
  by_cases he : SubgroupClassSpace.mk H.solvableResidual = c
  · rw [mark_classIdempotent_of_ne hd (fun e => h (Subtype.ext (he.symm.trans e))), mul_zero]
  · rw [mark_classIdempotent_of_ne hc he, zero_mul]

/-- When the space of perfect classes is discrete the primitive idempotents sum to unity. -/
theorem sum_classIdempotent [DiscreteTopology (perfectClasses G)] [Fintype (perfectClasses G)] :
    (∑ c : perfectClasses G, classIdempotent c (isOpen_discrete _)) = 1 := by
  refine ext_mark fun H => ?_
  rw [map_sum, map_one, Finset.sum_eq_single_of_mem (residualClass H) (Finset.mem_univ _)]
  · exact (mark_classIdempotent_eq_one_iff _).mpr rfl
  · exact fun c _ hc => mark_classIdempotent_of_ne _ (fun e => hc (Subtype.ext e.symm))

end TopComb.LieBurnsideRing

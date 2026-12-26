module

public import TopComb.FiniteOrder.IndexMultiple
public import TopComb.IndexClasses.AlmostFramed
public import TopComb.MiddleDimension.HomotopySpheres
public import TopComb.SemifreeCorollaries.FiniteOrder

/-!
# Homotopy spheres that bound parallelizable manifolds

For `n ≥ 2` there is a number `s ≥ 1` such that each homotopy sphere of dimension `4n - 1` that
bounds a compact connected parallelizable manifold with an index divisible by `s` is diffeomorphic
to the standard sphere. This is a part of the theorem of Kervaire and Milnor that these homotopy
spheres form a finite group: the number `s` is the absolute value of the index of a closed manifold
of dimension `4n` with a stable framing of the complement of a finite set.

* `TopComb.SemifreeCorollaries.hasStandardIndexMultiple`: the statement.
-/

@[expose] public section

noncomputable section

namespace TopComb.SemifreeCorollaries

/-- **Homotopy spheres that bound parallelizable manifolds.** For `n ≥ 2` there is `s ≥ 1` such that
each homotopy sphere of dimension `4n - 1` that bounds a compact connected parallelizable manifold
with an index divisible by `s` is diffeomorphic to the standard sphere. -/
theorem hasStandardIndexMultiple {n : ℕ} (hn : 2 ≤ n) : HasStandardIndexMultiple n := by
  obtain ⟨s, hs, h⟩ := FiniteOrder.exists_index_multiple hn
    (IndexClasses.exists_almostFramed_index_ne_zero (by omega))
    fun hm S _ _ _ _ _ V V' _ _ _ _ _ _ _ u P ⟨e⟩ hu hP hi ↦
      MiddleDimension.nonempty_diffeomorph_sphere P e hu (by omega) (by omega) (by omega)
        (even_two_mul n) hP hi
  exact ⟨s, hs, fun hm S _ _ _ _ _ W _ _ _ _ _ _ o i w he hW hP hd ↦ h hm S W o i w he
    hW.isSmoothEmbedding hW.range_eq hW.isRelFundamentalClass hW.boundary_eq hP hd⟩

end TopComb.SemifreeCorollaries

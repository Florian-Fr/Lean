module

public import TopComb.ConvexEquipartitions.ModelMapExistence
public import TopComb.PowerDiagrams.EqualMeasurePartition

@[expose] public section

/-!
# Functions on the space of equal measure partitions if `n` is not a prime power

Let `μ` be a finite measure with a density on `ℝ^d`, `μ ≠ 0`, and let
`EqualMeasurePartition μ (Fin n)` be the space of partitions of `ℝ^d` into `n` convex sets of equal
measure. If `n` is not a prime power, then there are `d - 1` continuous equivariant functions
`F j : EqualMeasurePartition μ (Fin n) → ℝⁿ` such that no partition equalizes the components of all
of them. This is the second half of Theorem 1.4 of arXiv:1202.5504.

* `exists_equivariant_map_partition_Wne`: the equivariant map from the space of partitions to
  `W_n^{⊕(d-1)} ∖ 0`;
* `exists_functions_not_equalized`: the `d - 1` functions.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77 (arXiv:1202.5504).
-/

open MeasureTheory

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]

/-- **An equivariant map from the space of partitions to `W_n^{⊕(d-1)} ∖ 0`** for `d ≥ 2` and
`n ≥ 2` not a prime power: the barycenters of the parts, followed by an equivariant map from the
configuration space. -/
theorem exists_equivariant_map_partition_Wne (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d)
    (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) :
    ∃ F : EqualMeasurePartition μ (Fin n) → Fin n → Fin (d - 1) → ℝ, Continuous F ∧
      (∀ P, F P ∈ Wne n (d - 1)) ∧
      ∀ (σ : Equiv.Perm (Fin n)) P, F (σ • P) = tupAct σ (F P) := by
  obtain ⟨f, hfc, hfW, hfe⟩ := exists_isSrMap_conf_Wne hn hnp hd
  have hc := EqualMeasurePartition.continuous_toSites (ι := Fin n) hμ hμ₀
  exact ⟨fun P => f (P.toSites hμ hμ₀).1,
    hfc.comp_continuous (continuous_subtype_val.comp hc) fun P => (P.toSites hμ hμ₀).2,
    fun P => hfW (P.toSites hμ hμ₀).2, fun σ P => hfe σ _ (P.toSites hμ hμ₀).2⟩

/-- **Theorem 1.4, second half**, of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions
via equivariant obstruction theory*, Israel J. Math. 200 (2014) (arXiv:1202.5504). Let `d ≥ 2`, let
`n ≥ 2` be not a prime power, and let `μ` be a finite measure on `ℝ^d` with a density, `μ ≠ 0`. Then
there are `d - 1` continuous equivariant functions `F j` on the space of partitions of `ℝ^d` into
`n` convex sets of equal measure, with values in `ℝⁿ`, such that no partition equalizes the
components of all the functions `F j`. -/
theorem exists_functions_not_equalized (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d)
    (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) :
    ∃ F : Fin (d - 1) → EqualMeasurePartition μ (Fin n) → Fin n → ℝ,
      (∀ j, Continuous (F j)) ∧
      (∀ j (σ : Equiv.Perm (Fin n)) P, F j (σ • P) = tupAct σ (F j P)) ∧
      ∀ P, ¬∀ j i i', F j P i = F j P i' := by
  obtain ⟨F, hFc, hFW, hFe⟩ := exists_equivariant_map_partition_Wne hn hnp hd hμ hμ₀
  refine ⟨fun j P i => F P i j, fun j => by fun_prop, fun j σ P => ?_, fun P h => ?_⟩
  · ext i
    exact congrFun (congrFun (hFe σ P) i) j
  · refine (hFW P).2 ?_
    rw [← pr_of_mem_W (hFW P).1, pr_eq_zero_iff]
    exact fun i i' => funext fun j => h j i i'

end TopComb.ConvexEquipartitions

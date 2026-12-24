module

public import TopComb.Arrangement.ReducedSingular
public import TopComb.Cohomology.PathConnectedDegreeZero
public import TopComb.HomPlus.CycleCohomology
public import TopComb.HomPlus.CycleConnectivity
public import TopComb.HomPlus.InDegree

/-!
# The reduced cohomology of `Hom₊(C_m, K_n)`

For `m, n ≥ 2` the reduced cohomology of `Hom₊(C_m, K_n)` with coefficients in a commutative ring
`R` is zero in all degrees different from `n k - 1`, `k = ⌊(m + 1) / 3⌋`, and in this degree it is a
free module of rank `2^n` if `3` divides `m` and of rank `1` otherwise.

* `pathConnectedSpace_homPlusComplex`: `Hom₊(T, K_n)` is path-connected for `n ≥ 2`.
* `subsingleton_reducedCohomology_homPlus_cycleGraph`,
  `nonempty_reducedCohomology_homPlus_cycleGraph_equiv`: the reduced cohomology.
* `add_lt_degree_homPlus`: `m + n - 4 < n k - 1` for `m ≥ 5` and `n ≥ 4`, except for `m = 7`,
  `n = 4`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Corollary 20.8 and Proposition
  20.9, p. 353.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory TopologicalSpace

namespace TopComb

/-- The complex `Hom₊(T, K_n)` of a finite graph `T` is path-connected for `n ≥ 2`. -/
theorem pathConnectedSpace_homPlusComplex {V : Type} [Finite V] [DecidableEq V] [Nonempty V]
    (T : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (homPlusComplex T.Adj (⊤ : SimpleGraph (Fin n)).Adj).Realization := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := isConnBelow_homPlusComplex T (n := n + 1) (a := 0)
    ((isConnBelow_zero _).2 ⟨(IndCx.indCx T).vertex (Classical.arbitrary V)⟩)
  exact ((isConnBelow_one_iff _).1 (h.mono (by omega))).2

variable (R : Type) [CommRing R] {m n : ℕ}

/-- **The reduced cohomology of `Hom₊(C_m, K_n)`** is zero in the degrees different from `n k - 1`,
`k = ⌊(m + 1) / 3⌋`. -/
theorem subsingleton_reducedCohomology_homPlus_cycleGraph (hm : 2 ≤ m) (hn : 2 ≤ n) {d : ℤ}
    (hd : d + 1 ≠ (n * ((m + 1) / 3) : ℕ)) :
    Subsingleton (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of
      (homPlusComplex (SimpleGraph.cycleGraph m).Adj
        (⊤ : SimpleGraph (Fin n)).Adj).Realization)) d) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set Y := (homPlusComplex (SimpleGraph.cycleGraph m).Adj
        (⊤ : SimpleGraph (Fin n)).Adj).Realization with hY
  have hp : PathConnectedSpace (TopCat.of Y) := pathConnectedSpace_homPlusComplex _ hn
  have hne : Nonempty (TopCat.of Y) := hp.nonempty
  rcases lt_or_ge d 0 with h | h
  · rcases (show d < -1 ∨ d = -1 by lia) with h | rfl
    · exact subsingleton_augCellCohomology_of_lt R R _ h
    · have : Nonempty ((TopCat.toSSet.obj (TopCat.of Y)).obj
          (Opposite.op (SimplexCategory.mk 0))) := hne.map TopCat.toSSetObj₀Equiv.symm
      exact subsingleton_augCellCohomology_neg_one R R _
  lift d to ℕ using h
  rcases d with _ | d
  · obtain ⟨e⟩ := nonempty_reducedCohomology_zero_equiv R R (TopCat.of Y)
    exact subsingleton_of_prod_equiv
      (e.symm ≪≫ₗ cohomologyZeroEquiv (TopCat.of Y) (ModuleCat.of R R))
  · obtain ⟨e⟩ := nonempty_reducedCohomology_succ_equiv R R (TopCat.of Y) d
    have := JoinComplex.subsingleton_homology_cyclePlus_of (R := R) (ModuleCat.of R R) hm
      (by omega : 1 ≤ n) (Nat.succ_ne_zero d) (by exact_mod_cast hd)
    have e' := (homPlusCohomologyIso (SimpleGraph.cycleGraph m).Adj
      (⊤ : SimpleGraph (Fin n)).Adj (ModuleCat.of R R) (d + 1)).toLinearEquiv
    exact (e ≪≫ₗ e').injective.subsingleton

/-- **The reduced cohomology of `Hom₊(C_m, K_n)`** in the degree `n k - 1`, `k = ⌊(m + 1) / 3⌋`, is
free of rank `2^n` if `3` divides `m`, and of rank `1` otherwise. -/
theorem nonempty_reducedCohomology_homPlus_cycleGraph_equiv (hm : 2 ≤ m) (hn : 2 ≤ n) {d : ℤ}
    (hd : d + 1 = (n * ((m + 1) / 3) : ℕ)) :
    Nonempty (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of
      (homPlusComplex (SimpleGraph.cycleGraph m).Adj
        (⊤ : SimpleGraph (Fin n)).Adj).Realization)) d ≃ₗ[R] (Fin (cycleSphereCount m n) → R)) := by
  have h : 2 * 1 ≤ n * ((m + 1) / 3) := Nat.mul_le_mul hn (by omega)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = j + 1 := ⟨n * ((m + 1) / 3) - 2, by lia⟩
  obtain ⟨e⟩ := nonempty_reducedCohomology_succ_equiv R R (TopCat.of
    (homPlusComplex (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj).Realization) j
  obtain ⟨e'⟩ := JoinComplex.nonempty_homology_cyclePlus_equiv (R := R) (ModuleCat.of R R) hm
    (by omega : 1 ≤ n) (Nat.succ_ne_zero j) (by exact_mod_cast hd)
  exact ⟨e ≪≫ₗ (homPlusCohomologyIso (SimpleGraph.cycleGraph m).Adj
    (⊤ : SimpleGraph (Fin n)).Adj (ModuleCat.of R R) (j + 1)).toLinearEquiv ≪≫ₗ e'⟩

/-- For `m ≥ 5` and `n ≥ 4` the number `m + n - 4` is less than `n k - 1`, `k = ⌊(m + 1) / 3⌋`,
except for `m = 7` and `n = 4`. -/
theorem add_lt_degree_homPlus (hm : 5 ≤ m) (hn : 4 ≤ n) (h : ¬ (m = 7 ∧ n = 4)) :
    m + n < n * ((m + 1) / 3) + 3 := by
  obtain ⟨k, hk⟩ : ∃ k, (m + 1) / 3 = k + 2 := ⟨(m + 1) / 3 - 2, by omega⟩
  have h₁ : 4 * k ≤ n * k := Nat.mul_le_mul_right k hn
  rw [hk, mul_add]
  omega

end TopComb

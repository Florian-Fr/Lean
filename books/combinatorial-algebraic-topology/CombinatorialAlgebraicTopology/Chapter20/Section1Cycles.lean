module

public import TopComb.HomPlus.CycleReduced

/-!
# Chapter 20, Section 1: the complexes `Hom₊(C_m, K_n)`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 20.1.4, p. 353.

The cycle `C_m` is `SimpleGraph.cycleGraph m`, which for `m = 2` is the graph with two vertices and
one edge, and `K_n` is the complete graph on `Fin n`. `TopCat.sphereBouquet b d` is the wedge of `b`
spheres of dimension `d`, and the unit sphere of the Euclidean space of dimension `n k` is the
sphere of dimension `n k - 1`. The reduced cohomology `augCellCohomology R R` of the singular
simplices of a space is defined in all degrees `i ∈ ℤ`.
-/

@[expose] public section

open TopComb
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

/-- **Corollary 20.8** (p. 353): `Hom₊(C_m, K_n)` is homotopy equivalent to the wedge of `2^n`
spheres of dimension `n k - 1` if `m = 3 k`, and to a sphere of dimension `n k - 1` if
`m = 3 k ± 1`. This holds for `m ≥ 2` and `n ≥ 1`; in the book `n ≥ 3`. -/
theorem corollary_20_8 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    (m = 3 * k → Nonempty ((homPlusComplex (SimpleGraph.cycleGraph m).Adj
      (⊤ : SimpleGraph (Fin n)).Adj).Realization ≃ₕ TopCat.sphereBouquet (2 ^ n) (n * k - 1))) ∧
    (m + 1 = 3 * k ∨ m = 3 * k + 1 → Nonempty ((homPlusComplex (SimpleGraph.cycleGraph m).Adj
      (⊤ : SimpleGraph (Fin n)).Adj).Realization ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n * k))) 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := nonempty_homotopyEquiv_homPlus_cycleGraph hm hn
    rwa [cycleSphereCount, ite_eq_left ⟨k, h⟩, show (m + 1) / 3 = k by omega] at h₁
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h₁ := nonempty_homotopyEquiv_sphere_homPlus_cycleGraph (ι := Fin n) (m := m) (k := k)
      (by omega)
    rwa [Fintype.card_fin] at h₁

/-- **Proposition 20.9** (p. 353): for `m ≥ 5` and `n ≥ 4` the reduced cohomology of
`Hom₊(C_m, K_n)` is zero in the degrees `i ≤ m + n - 4`, with the one exception
`(m, n, i) = (7, 4, 7)`. The coefficients are any commutative ring. -/
theorem proposition_20_9 (R : Type) [CommRing R] {m n : ℕ} (hm : 5 ≤ m) (hn : 4 ≤ n) {i : ℤ}
    (hi : i ≤ m + n - 4) (h : ¬ (m = 7 ∧ n = 4 ∧ i = 7)) :
    Subsingleton (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of
      (homPlusComplex (SimpleGraph.cycleGraph m).Adj
        (⊤ : SimpleGraph (Fin n)).Adj).Realization)) i) := by
  refine subsingleton_reducedCohomology_homPlus_cycleGraph R (by omega) (by omega) fun h₁ => ?_
  by_cases h₂ : m = 7 ∧ n = 4
  · obtain ⟨rfl, rfl⟩ := h₂
    exact h ⟨rfl, rfl, by push_cast at h₁; lia⟩
  · have := add_lt_degree_homPlus hm hn h₂
    lia

/-- The exception in **Proposition 20.9** (p. 353): the reduced cohomology of `Hom₊(C_7, K_4)` in
degree `7` is `R`. -/
theorem proposition_20_9_exception (R : Type) [CommRing R] :
    Nonempty (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of
      (homPlusComplex (SimpleGraph.cycleGraph 7).Adj
        (⊤ : SimpleGraph (Fin 4)).Adj).Realization)) 7 ≃ₗ[R] R) := by
  obtain ⟨e⟩ := nonempty_reducedCohomology_homPlus_cycleGraph_equiv R (m := 7) (n := 4) (d := 7)
    (by norm_num) (by norm_num) (by norm_num)
  have h : cycleSphereCount 7 4 = 1 := by norm_num [cycleSphereCount]
  rw [h] at e
  exact ⟨e ≪≫ₗ LinearEquiv.funUnique (Fin 1) R R⟩

/-- The reduced cohomology of `Hom₊(C_m, K_n)` for `m, n ≥ 2`, from which **Proposition 20.9**
follows (p. 353): with `k = ⌊(m + 1) / 3⌋`, that is, `m = 3 k` or `m = 3 k ± 1`, it is zero in the
degrees different from `n k - 1`, and in the degree `n k - 1` it is free of rank `2^n` if `3`
divides `m`, and of rank `1` otherwise. -/
theorem proposition_20_9_all_degrees (R : Type) [CommRing R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i : ℤ) :
    (i + 1 ≠ (n * ((m + 1) / 3) : ℕ) →
      Subsingleton (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of
        (homPlusComplex (SimpleGraph.cycleGraph m).Adj
          (⊤ : SimpleGraph (Fin n)).Adj).Realization)) i)) ∧
    (i + 1 = (n * ((m + 1) / 3) : ℕ) →
      Nonempty (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of
        (homPlusComplex (SimpleGraph.cycleGraph m).Adj
          (⊤ : SimpleGraph (Fin n)).Adj).Realization)) i ≃ₗ[R]
            (Fin (if 3 ∣ m then 2 ^ n else 1) → R))) :=
  ⟨subsingleton_reducedCohomology_homPlus_cycleGraph R hm hn,
    nonempty_reducedCohomology_homPlus_cycleGraph_equiv R hm hn⟩

end CombinatorialAlgebraicTopology

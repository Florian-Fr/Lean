module

public import TopComb.Morse.PartitionLatticeCohomology
public import TopComb.Morse.PartitionLatticeHomology
public import TopComb.Morse.PartitionLatticeMoebius

/-!
# Chapter 11, Section 2, Example 2: the partition lattice

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.2, pp. 195–197: Theorem 11.18, the list
of the critical chains on p. 196, and the basis of the cohomology on pp. 196–197.

The partition lattice `Π_n` is `Setoid (Fin n)`, ordered by refinement, with `0̂ = ⊥` the partition
into points and `1̂ = ⊤` the partition with one block. The poset `Π̄_n = Π_n ∖ {0̂, 1̂}` is
`TopComb.ProperPartition (Fin n)`. The points `1, …, n` of the book are `0, …, n - 1`. For the lists
of simplices let `n = m + 3`. The permutations `(i₁, …, iₙ₋₁)` of the points different from the
first point are given by the permutations `σ` of `Fin (m + 2)`, with `iₖ₊₁ = (σ k).succ`; the
corresponding word `(1, i₁, …, iₙ₋₁)` is `TopComb.permWordEquiv m σ`.
-/

@[expose] public section

open TopComb TauCeti.SetLike TauCeti.AbstractSimplicialComplex CategoryTheory
open scoped ContinuousMap Nat

namespace CombinatorialAlgebraicTopology

/-! ### Theorem 11.18 -/

/-- **Theorem 11.18** (p. 195), with the number of the spheres from the heading of Example 2: for
`n ≥ 3`, the order complex `Δ(Π̄_n)` is homotopy equivalent to a wedge of `(n - 1)!` spheres of
dimension `n - 3`. -/
theorem theorem_11_18 {n : ℕ} (hn : 3 ≤ n) :
    Nonempty ((orderComplex (ProperPartition (Fin n))).Realization ≃ₕ
      TopCat.sphereBouquet (n - 1)! (n - 3)) := by
  have h := nonempty_homotopyEquiv_sphereBouquet_properPartition (V := Fin n)
    (by rwa [Nat.card_fin])
  rwa [Nat.card_fin] at h

/-- The case `n = 3` of **Theorem 11.18** (p. 195): the complex `Δ(Π̄_3)` consists of three points,
the wedge of `2! = 2` spheres of dimension `0`. -/
theorem theorem_11_18_three : Nat.card (ProperPartition (Fin 3)) = 3 ∧
    ∀ σ ∈ orderComplex (ProperPartition (Fin 3)), σ.card = 1 :=
  ⟨natCard_properPartition_of_card_eq_three (Nat.card_fin 3), fun _ hσ => le_antisymm
    (card_le_of_isChain_properPartition (m := 0) (Nat.card_fin 3) (mem_orderComplex_iff.1 hσ).2)
    (Finset.card_pos.2 (mem_orderComplex_iff.1 hσ).1)⟩

/-- The cases `n ≤ 2`, which **Theorem 11.18** (p. 195) does not include: the poset `Π̄_n` is empty,
and so is the realization of its order complex. -/
theorem theorem_11_18_small {n : ℕ} (hn : n ≤ 2) : IsEmpty (ProperPartition (Fin n)) ∧
    IsEmpty (orderComplex (ProperPartition (Fin n))).Realization :=
  ⟨isEmpty_properPartition_iff.2 (by rwa [Nat.card_fin]),
    isEmpty_realization_properPartition (by rwa [Nat.card_fin])⟩

/-! ### The critical chains, p. 196 -/

/-- The chain of a permutation `(i₁, …, iₙ₋₁)` of the points different from the first point, p. 196:
`(1, i₁)(2)…(n) < (1, i₁, i₂)(2)…(n) < ⋯ < (1, i₁, …, iₙ₋₂)(iₙ₋₁)`. -/
noncomputable abbrev permChain {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    Finset (ProperPartition (Fin (m + 3))) :=
  flagChain (permWordEquiv m σ).1

/-- The elements of the chain of a permutation `(i₁, …, iₙ₋₁)`, p. 196: the partitions whose only
block with more than one element is `{1, i₁, …, iⱼ₊₁}`, for `0 ≤ j ≤ n - 3`. -/
theorem mem_permChain {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))} {r : ProperPartition (Fin (m + 3))} :
    r ∈ permChain σ ↔ ∃ j : Fin (m + 1),
      r.1 = blockSetoid (insert 0 ((fun i => (σ i).succ) '' {i | (i : ℕ) ≤ j})) := by
  refine mem_flagChain.trans (exists_congr fun j => ?_)
  rw [← wordBlock_permWordEquiv, eq_comm, Subtype.ext_iff]
  rfl

/-- **The critical chains in the proof of Theorem 11.18**, p. 196. For `n = m + 3` there is an
acyclic matching on the nonempty chains of `Π̄_n` whose critical chains are the vertex
`(1)(2, …, n)` and the chains `permChain σ` of the `(n - 1)!` permutations of the points different
from the first point. These chains are pairwise different and have dimension `n - 3`. -/
theorem theorem_11_18_criticalChains (m : ℕ) :
    ∃ M : PosetMatching
        (Face (orderComplex (ProperPartition (Fin (m + 3)))).toPreAbstractSimplicialComplex),
      M.IsAcyclic ∧
      (∀ c, c ∈ M.critical ↔ (∃ r, c.1 = {r} ∧ r.1 = splitSetoid {0}) ∨
        ∃ σ : Equiv.Perm (Fin (m + 2)), c.1 = permChain σ) ∧
      Function.Injective (permChain (m := m)) ∧
      (∀ σ : Equiv.Perm (Fin (m + 2)), (permChain σ).card = m + 1) ∧
      ∀ (σ : Equiv.Perm (Fin (m + 2))) (r : ProperPartition (Fin (m + 3))),
        r.1 = splitSetoid {0} → permChain σ ≠ {r} := by
  classical
  have hV : Nat.card (Fin (m + 3)) = m + 3 := Nat.card_fin _
  refine ⟨partitionChainMatching 0, isAcyclic_partitionChainMatching 0, fun c => ?_, ?_,
    fun σ => card_flagChain _, fun σ r hr h => ?_⟩
  · refine (mem_critical_partitionChainMatching hV).trans (or_congr ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
      ⟨?_, ?_⟩)
    · rintro ⟨r, h, hr⟩
      rw [h, show r = splitVertex hV 0 from Subtype.ext hr]
    · rintro ⟨w, hw, h⟩
      refine ⟨(permWordEquiv m).symm ⟨w, hw⟩, ?_⟩
      rw [permChain, Equiv.apply_symm_apply, h]
    · rintro ⟨σ, h⟩
      exact ⟨_, (permWordEquiv m σ).2, h.symm⟩
  · exact fun σ τ h => (permWordEquiv m).injective (Subtype.ext (flagChain_injective
      ((permWordEquiv m σ).2.trans (permWordEquiv m τ).2.symm) h))
  · refine flagChain_ne_splitVertex hV (permWordEquiv m σ).1 (h.trans ?_)
    rw [show r = splitVertex hV 0 from Subtype.ext hr, (permWordEquiv m σ).2]

/-! ### The basis of the cohomology, pp. 196–197 -/

/-- **The basis of the cohomology**, pp. 196–197, over `ℤ` and over every other ring `R`. For
`n = m + 3` the classes of the dual cochains of the simplices `permChain σ`, for the permutations
`σ` of the points different from the first point, are a basis of the reduced cohomology group
`H̃ⁿ⁻³(Δ(Π̄_n); R)`. The simplex `flagSimplex w` of the nerve of `Π̄_n` has the vertex set
`flagChain w`. -/
theorem theorem_11_18_cohomologyBasis (m : ℕ) (R : Type) [Ring R] :
    ∃ b : Module.Basis (Equiv.Perm (Fin (m + 2))) R
        (reducedCellCohomology R R (nerve (ProperPartition (Fin (m + 3)))) m),
      ∀ σ, b σ = (pointClasses R R _ m).mkQ (cellClass R R _ m
        ⟨elementaryCochain R (flagSimplex (permWordEquiv m σ).1),
          elementaryCochain_flagSimplex_mem R _⟩) := by
  refine ⟨(partitionCohomologyBasis R (Nat.card_fin _) 0).reindex (permWordEquiv m).symm,
    fun σ => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, partitionCohomologyBasis_apply]

/-- **The basis of the singular cohomology**, pp. 196–197, for `n = m + 4 ≥ 4`: the classes of the
dual cochains of the simplices `permChain σ` give a basis of the singular cohomology
`Hⁿ⁻³(Δ(Π̄_n); R)` of the realization, over `ℤ` and over every other commutative ring `R`. -/
theorem theorem_11_18_singularCohomologyBasis (m : ℕ) (R : Type) [CommRing R] :
    ∃ b : Module.Basis (Equiv.Perm (Fin (m + 3))) R
        ((TopCat.of (orderComplex (ProperPartition (Fin (m + 4)))).Realization).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1)),
      ∀ σ, b σ = nerveCohomologyOrderComplexEquiv R _ (m + 1) (cellClass R R _ (m + 1)
        ⟨elementaryCochain R (flagSimplex (permWordEquiv (m + 1) σ).1),
          elementaryCochain_flagSimplex_mem R _⟩) := by
  refine ⟨(partitionSingularCohomologyBasis R (Nat.card_fin _) 0).reindex
    (permWordEquiv (m + 1)).symm, fun σ => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, partitionSingularCohomologyBasis_apply]

/-! ### The dual basis of the homology -/

/-- **The dual basis of the homology**, an addition to p. 196. For `n = m + 3` the classes of the
cycles `wordCycle R w` of the words `w = (1, i₁, …, iₙ₋₁)` are a basis of the reduced homology group
`H̃ₙ₋₃(Δ(Π̄_n); R)`, over `ℤ` and over every other commutative ring `R`. The cycle of `w` is the
fundamental cycle of the sphere formed by the chains of partitions into intervals of the word `w`.
The coefficient of the cycle of `σ` at the simplex `permChain τ` is `1` for `σ = τ` and `0`
otherwise, so that the basis is dual to the basis of the cohomology. -/
theorem theorem_11_18_homologyBasis (m : ℕ) (R : Type) [CommRing R] :
    (∃ b : Module.Basis (Equiv.Perm (Fin (m + 2))) R
        (SetChain.RedHom R (SetChain.cxFaces (partitionComplex (Fin (m + 3)))) m),
      ∀ σ, b σ = SetChain.homClass R _ m ⟨wordCycle R (permWordEquiv m σ).1,
        wordCycle_mem_cycles R _⟩) ∧
      ∀ σ τ : Equiv.Perm (Fin (m + 2)), wordCycle R (permWordEquiv m σ).1
        (flagVertices (permWordEquiv m τ).1) = if σ = τ then 1 else 0 := by
  classical
  refine ⟨⟨(partitionHomologyBasis R (Nat.card_fin _) 0).reindex (permWordEquiv m).symm,
    fun σ => ?_⟩, fun σ τ => ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, partitionHomologyBasis_apply]
  · rw [wordCycle_apply_flagVertices R
      ((permWordEquiv m σ).2.trans (permWordEquiv m τ).2.symm)]
    exact if_congr (Subtype.ext_iff.symm.trans (permWordEquiv m).injective.eq_iff) rfl rfl

/-- **The dual basis of the singular homology**, an addition to p. 196, for `n = m + 4 ≥ 4`. -/
theorem theorem_11_18_singularHomologyBasis (m : ℕ) (R : Type) [CommRing R] :
    ∃ b : Module.Basis (Equiv.Perm (Fin (m + 3))) R
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj
          (ModuleCat.of R R)).obj (TopCat.of (partitionComplex (Fin (m + 4))).Realization)),
      ∀ σ, b σ = SetChain.redHomSingularLinearEquiv (partitionComplex (Fin (m + 4))) R m
        (SetChain.homClass R _ (m + 1) ⟨wordCycle R (permWordEquiv (m + 1) σ).1,
          wordCycle_mem_cycles R _⟩) := by
  refine ⟨(partitionSingularHomologyBasis R (Nat.card_fin _) 0).reindex
    (permWordEquiv (m + 1)).symm, fun σ => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, partitionSingularHomologyBasis_apply]

/-! ### The Möbius function -/

/-- **The Möbius function of the partition lattice**, an addition to p. 195 that confirms the number
of the spheres: `μ(0̂, 1̂) = (-1)ⁿ⁻¹ (n - 1)!` for `n ≥ 1`. -/
theorem theorem_11_18_moebius (n : ℕ) [LocallyFiniteOrder (Setoid (Fin n))]
    [DecidableEq (Setoid (Fin n))] :
    IncidenceAlgebra.mu ℤ (⊥ : Setoid (Fin n)) ⊤ = (-1) ^ (n - 1) * ((n - 1)! : ℤ) := by
  rw [mu_bot_top_setoid, Nat.card_fin]

end CombinatorialAlgebraicTopology

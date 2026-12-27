module

public import TopComb.PartitionLatticeRepresentation.CyclicPrime
public import TopComb.PartitionLatticeRepresentation.InducedDecomposition

/-!
# The cohomology of configuration spaces and the homology of partition lattices: main results

This module collects the results on the cohomology of the configuration space `F(V, ι)` of the
injective families `ι → V`, where `V` is a real vector space of dimension `d ≥ 2` and `ι` is a set
with `n` elements, as a representation of the permutations of `ι`. They describe it by the reduced
homology of the order complexes of the partition lattices, after Sections 3 and 6 of P. V. M.
Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8
(2015), 414–456, arXiv:1207.2852. The ring `R` of coefficients is an arbitrary commutative ring.

## Main results

* `exists_linearEquiv_topCohomology`: the cohomology in the degree `(d - 1) (n - 1)` is
  `sign^d ⊗ H̃_{n-3}(Π̄_n; R)`.
* `exists_partitionSummandEquiv`: the summand of a partition `π` is the tensor product of the groups
  `H̃_{|B|-3}(Π̄_B; R)` over the blocks `B` of `π`, with the action of the stabilizer of `π`.
* `finrank_cohomology_blockConfiguration`: the rank of this summand is `∏ (|B| - 1)!`.
* `exists_sum_ind_equiv`: the cohomology in the degree `(d - 1) (n - j)` is the product of `sign^d`
  and the sum of the representations induced from the stabilizers of the partitions with `j` blocks.
* `nonempty_equiv_latticeRep`, `nonempty_equiv_topCohomology`: for an odd prime `p`, a field `k` of
  characteristic `p`, and the cyclic group `G` with `p` elements, the homology of the partition
  lattice and the top cohomology for `n = p` are the sum of `((p - 1)! - p + 1) / p` copies of the
  group ring and one copy of the kernel of the augmentation.

## Signs and conventions

A permutation `σ` acts on the cohomology as the pullback along `x ↦ x ∘ σ`. The homology groups are
`H̃_{-2} = H̃_{-1} = R` with the trivial action for sets with one and with two elements. The
permutations of the blocks act on a tensor product over the blocks of `π` by the permutation of the
factors. The sign rule for graded modules, where the factor of `B` has the degree `|B| - 3`, is
contained in the character `blockCharacter d π`.

## Method

The words `u` that contain each element of `ι` once give cycles in the homology of the partition
lattice and products `a_{u₀u₁} a_{u₁u₂} ⋯` of the generators in the cohomology ring. The words with
a given first element form bases on both sides. The products satisfy the relations between the
cycles because of the relations `a_{xy} a_{yz} + a_{yz} a_{zx} + a_{zx} a_{xy} = 0`.
-/

@[expose] public section

noncomputable section

open TauCeti TopComb.ConfigurationCohomology

namespace TopComb.PartitionRep

/-! ### Worked examples -/

/-- For two points a permutation acts on `H^{d-1}(F(ℝ^d, 2); R)` by `sign^d`. The space is homotopy
equivalent to the sphere, and the exchange of the points corresponds to the antipodal map, which has
the degree `(-1)^d`. -/
example (R : Type) [CommRing R] (d : ℕ) (hd : 2 ≤ d) (σ : Equiv.Perm (Fin 2))
    (x : CohomologyGroup R (TopCat.of (InjTuple (EuclideanSpace ℝ (Fin d)) (Fin 2)))
      ((d - 1) * (Fintype.card (Fin 2) - 1))) :
    permuteRep R _ _ _ σ x = Equiv.Perm.sign σ ^ d • x := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_topCohomology R (ι := Fin 2) hd
    (V := EuclideanSpace ℝ (Fin d)) (by simp)
  obtain ⟨y, rfl⟩ := Φ.surjective x
  exact hΦ σ y

/-- For three points and the coefficients `𝔽₃` the group `ℤ/3` of the translations acts on the
homology `H̃₀(Π̄₃; 𝔽₃)` as on the kernel of the augmentation of the group ring: there is no copy of
the group ring. -/
example : ((3 - 1).factorial + 1 - 3) / 3 = 0 ∧
    Nonempty (Representation.Equiv ((latticeRep (ZMod 3) (Multiplicative (ZMod 3)) 3).comp
        (MulAction.toPermHom (Multiplicative (ZMod 3)) _))
      (((Representation.leftRegular (ZMod 3) (Multiplicative (ZMod 3))).finsupp
        (Fin (((3 - 1).factorial + 1 - 3) / 3))).prod
          (augmentationRep (ZMod 3) (Multiplicative (ZMod 3))))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨rfl, nonempty_equiv_latticeRep (ZMod 3) (by simp) hc hc fun h => ?_⟩
  have h₁ := Equiv.congr_fun (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))) 1
  change Multiplicative.ofAdd (1 : ZMod 3) * 1 = 1 at h₁
  rw [mul_one] at h₁
  exact one_ne_zero (α := ZMod 3) (congrArg Multiplicative.toAdd h₁)

/-- For five points there are `(4! - 4) / 5 = 4` copies of the group ring. -/
example : ((5 - 1).factorial + 1 - 5) / 5 = 4 := rfl

/-- The partition of the four points `0, 1, 2, 3` into the blocks `{0, 1}` and `{2, 3}`. The
permutation `(0 2)(1 3)` exchanges the blocks, and the value of the character `blockCharacter` is
`(-1)^(d+1)`. This is the sign in `a₂₃ a₀₁ = (-1)^(d-1) a₀₁ a₂₃` for the generators of the degree
`d - 1`. -/
example (d : ℕ) (π : Setoid (Fin 4))
    (hπ : π = Setoid.ker fun i : Fin 4 => decide ((i : ℕ) < 2))
    (σ : MulAction.stabilizer (Equiv.Perm (Fin 4)) π)
    (hσ : σ.1 = Equiv.swap 0 2 * Equiv.swap 1 3) : blockCharacter d π σ = (-1) ^ (d + 1) := by
  subst hπ
  let f : Fin 4 → Bool := fun i => decide ((i : ℕ) < 2)
  let E : Quotient (Setoid.ker f) ≃ Bool :=
    Setoid.quotientKerEquivOfSurjective f (by decide)
  have := Fintype.ofFinite (Quotient (Setoid.ker f))
  have := Classical.decEq (Quotient (Setoid.ker f))
  have hf : ∀ i, f ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i) =
      Equiv.swap true false (f i) := by decide
  have hcard : ∀ i, Fintype.card {x : Fin 4 // f x = f i} = 2 := by decide
  rw [blockCharacter_eq_pow_succ d σ fun q _ => ?_]
  · congr 1
    rw [← Equiv.Perm.sign_symm_trans_trans _ E]
    have h : (E.symm.trans (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2))).trans E =
        Equiv.swap true false := by
      refine Equiv.ext fun c => ?_
      obtain ⟨i, rfl⟩ := (show Function.Surjective f by decide) c
      have h₁ : E.symm (f i) = Quotient.mk _ i := E.symm_apply_eq.2 rfl
      rw [Equiv.trans_apply, Equiv.trans_apply, h₁, quotientPerm_mk, hσ]
      exact hf i
    rw [h, Equiv.Perm.sign_swap (by simp)]
  · have h : Nat.card (Block (Setoid.ker f) q) = 2 := by
      obtain ⟨i, rfl⟩ := Quotient.exists_rep q
      have h₁ : Nat.card (Block (Setoid.ker f) (Quotient.mk _ i)) =
          Nat.card {x : Fin 4 // f x = f i} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x => Quotient.eq)
      rw [h₁, Nat.card_eq_fintype_card, hcard]
    rw [blockRank, h]
    exact odd_one

end TopComb.PartitionRep

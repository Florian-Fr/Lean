module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RepresentationTheory.Basic
public import TopComb.ConfigurationCohomology.BlockConfiguration
public import TopComb.PartitionLatticeRepresentation.PartitionHomology

/-!
# The tensor product of the homology of the partition lattices of the blocks

Let `π` be a partition of a finite set `ι` with the blocks `B₁, …, B_j`. This module contains the
tensor product `⨂ H̃_{|B|-3}(Π̄_B; R)` over the blocks, with the conventions
`H̃_{-2}(Π̄_B; R) = R` for `|B| = 1` and `H̃_{-1}(Π̄_B; R) = R` for `|B| = 2`, as a representation
of the stabilizer of `π` in the group of the permutations of `ι`. A permutation `σ` that maps the
block `B` to the block `σ B` maps the factor of `B` to the factor of `σ B`.

## Main definitions and results

* `latticeMap R e`: the isomorphism of the homology of the partition lattices for a bijection `e`.
* `Block π q`, `BlockHomology R π q`: a block, and the homology of its partition lattice.
* `blockTensorRep R π`: the representation of the stabilizer on the tensor product.
* `blockTensorBasis R π v`: a basis of the tensor product, indexed by words in the blocks.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain TopComb.ConfigurationCohomology
open scoped TensorProduct

namespace TopComb.PartitionRep

variable (R : Type) [CommRing R]

/-! ### Bijections of the points -/

section Map

variable {V W : Type}

/-- The map of the partitions different from `⊥` and `⊤` that is induced by a bijection of the
points. -/
def vertexMap (e : V ≃ W) : PartitionVertex V → PartitionVertex W := properPartitionCongr e

theorem injective_vertexMap (e : V ≃ W) : Function.Injective (vertexMap e) :=
  (properPartitionCongr e).injective

theorem image_congr_mem (e : V ≃ W) : ∀ s ∈ cxFaces (partitionComplex V),
    s.image (vertexMap e) ∈ cxFaces (partitionComplex W) := by
  intro s hs
  rw [mem_cxFaces_partitionComplex] at hs ⊢
  have h (a : PartitionVertex W) (ha : a ∈ s.image (vertexMap e)) :
      ∃ b ∈ (vertexPartitions s : Set (ProperPartition V)), properPartitionCongr e b = a := by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    exact ⟨b, hb, rfl⟩
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := h a ha
  obtain ⟨b', hb', rfl⟩ := h b hb
  exact (hs ha' hb' fun h => hab (congrArg _ h)).imp (fun h => (properPartitionCongr e).monotone h)
    fun h => (properPartitionCongr e).monotone h

theorem chainMap_congr_wordCycle {m : ℕ} (e : V ≃ W) (w : Fin (m + 3) ≃ V) :
    chainMap R (vertexMap e) (wordCycle R w) = wordCycle R (w.trans e) := by
  rw [wordCycle, wordCycle, map_sum]
  refine sum_congr rfl fun τ _ => ?_
  have hmono : StrictMonoOn (vertexMap e) (wordChain w τ) := by
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := mem_wordChain.1 (mem_coe.1 ha)
    obtain ⟨j, rfl⟩ := mem_wordChain.1 (mem_coe.1 hb)
    have hij : i < j := (wordEmbedding w τ).lt_iff_lt.1 hab
    exact (wordEmbedding (w.trans e) τ).lt_iff_lt.2 hij
  have himg : (wordChain w τ).image (vertexMap e) = wordChain (w.trans e) τ := by
    refine Finset.ext fun r => mem_image.trans (Iff.trans ?_ mem_wordChain.symm)
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨j, rfl⟩ := mem_wordChain.1 hr
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, mem_wordChain.2 ⟨j, rfl⟩, rfl⟩
  rw [map_smul, chainMap_single_of_strictMonoOn R hmono, himg]

/-- The map of the homology of the partition lattices that is induced by a bijection `e` of the
points. -/
def latticeMap (e : V ≃ W) : ∀ n, LatticeHomology R V n →ₗ[R] LatticeHomology R W n
  | 0 => (LinearMap.id : R →ₗ[R] R)
  | 1 => (LinearMap.id : R →ₗ[R] R)
  | 2 => (LinearMap.id : R →ₗ[R] R)
  | m + 3 => RedHom.map (injective_vertexMap e) (image_congr_mem e) m

theorem latticeMap_latticeClass (e : V ≃ W) : ∀ {n : ℕ} (u : Fin n ≃ V),
    latticeMap R e n (latticeClass R u) = latticeClass R (u.trans e)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | m + 3, u => by
    refine (RedHom.map_homClass (injective_vertexMap e) (image_congr_mem e) _).trans ?_
    exact congrArg (homClass R (cxFaces (partitionComplex W)) m)
      (Subtype.ext (chainMap_congr_wordCycle R e u))

/-- For `V = W` this is the action of the permutations. -/
theorem latticeMap_eq_latticeRep (σ : Equiv.Perm V) : ∀ n, latticeMap R σ n = latticeRep R V n σ
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- The map `latticeMap` with an equation for the number of the points. -/
def latticeMapCast (e : V ≃ W) {n n' : ℕ} (h : n = n') :
    LatticeHomology R V n →ₗ[R] LatticeHomology R W n' :=
  h ▸ latticeMap R e n

theorem latticeMapCast_latticeClass (e : V ≃ W) {n n' : ℕ} (h : n = n') (u : Fin n ≃ V) :
    latticeMapCast R e h (latticeClass R u) =
      latticeClass R (((finCongr h.symm).trans u).trans e) := by
  subst h
  exact latticeMap_latticeClass R e u

end Map

/-! ### Blocks -/

section Blocks

variable {ι : Type} (π : Setoid ι)

/-- The block `q` of a partition, as a set of points. -/
abbrev Block (q : Quotient π) : Type := {i : ι // Quotient.mk π i = q}

/-- The number of the elements of a block, minus one. -/
def blockRank (q : Quotient π) : ℕ := Nat.card (Block π q) - 1

/-- **The homology of the partition lattice of a block** `B` in the degree `|B| - 3`. -/
abbrev BlockHomology (q : Quotient π) : Type := LatticeHomology R (Block π q) (blockRank π q + 1)

theorem card_block [Finite ι] (q : Quotient π) : Nat.card (Block π q) = blockRank π q + 1 := by
  have : Nonempty (Block π q) := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep q
    exact ⟨⟨i, hi⟩⟩
  have : 0 < Nat.card (Block π q) := Nat.card_pos
  rw [blockRank]
  omega

/-- The sum of the numbers `|B| - 1` over the blocks. -/
theorem sum_blockRank [Finite ι] [Fintype (Quotient π)] :
    ∑ q, blockRank π q = Nat.card ι - Nat.card (Quotient π) := by
  have h : Nat.card ι = ∑ q, (blockRank π q + 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk π)), Nat.card_sigma]
    exact sum_congr rfl fun q _ => card_block π q
  rw [h, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Nat.add_sub_cancel]

/-- Words in the blocks: each block has a word that contains each element of the block once. -/
abbrev BlockWords : Type := ∀ q : Quotient π, Fin (blockRank π q + 1) ≃ Block π q

variable {π}

/-- The value at a word in each block, as an element of the tensor product. -/
def blockTensorClass (u : BlockWords π) : ⨂[R] q, BlockHomology R π q :=
  PiTensorProduct.tprod R fun q => latticeClass R (u q)

/-- The permutation of the blocks of `π` by a permutation that preserves `π`. -/
def quotientPerm (σ : Equiv.Perm ι) (hσ : ∀ i j, π i j ↔ π (σ i) (σ j)) : Equiv.Perm (Quotient π) :=
  Quotient.congr σ hσ

theorem quotientPerm_mk (σ : Equiv.Perm ι) (hσ : ∀ i j, π i j ↔ π (σ i) (σ j)) (i : ι) :
    quotientPerm σ hσ (Quotient.mk π i) = Quotient.mk π (σ i) := rfl

variable (σ : Equiv.Perm ι) (hσ : ∀ i j, π i j ↔ π (σ i) (σ j))

/-- The bijection from the block that is mapped to `q` to the block `q`. -/
def blockEquiv (q : Quotient π) : Block π ((quotientPerm σ hσ).symm q) ≃ Block π q :=
  σ.subtypeEquiv fun i => by
    rw [Equiv.eq_symm_apply, quotientPerm_mk]

theorem blockRank_symm (q : Quotient π) :
    blockRank π ((quotientPerm σ hσ).symm q) = blockRank π q := by
  rw [blockRank, blockRank, Nat.card_congr (blockEquiv σ hσ q)]

theorem blockRank_quotientPerm (q : Quotient π) :
    blockRank π (quotientPerm σ hσ q) = blockRank π q := by
  have h := blockRank_symm σ hσ (quotientPerm σ hσ q)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The images of words in the blocks under a permutation. -/
def moveWords (u : BlockWords π) : BlockWords π := fun q =>
  ((finCongr (congrArg (· + 1) (blockRank_symm σ hσ q)).symm).trans
    (u ((quotientPerm σ hσ).symm q))).trans (blockEquiv σ hσ q)

theorem coe_moveWords (u : BlockWords π) (q : Quotient π) (i : Fin (blockRank π q + 1)) :
    (moveWords σ hσ u q i).1 = σ (u ((quotientPerm σ hσ).symm q)
      (Fin.cast (congrArg (· + 1) (blockRank_symm σ hσ q)).symm i)).1 := rfl

theorem blockWords_congr (u : BlockWords π) {q q' : Quotient π} (h : q' = q)
    (i : Fin (blockRank π q + 1)) (h' : blockRank π q + 1 = blockRank π q' + 1) :
    (u q' (Fin.cast h' i)).1 = (u q i).1 := by
  subst h
  rfl

theorem blockWords_congr' (u : BlockWords π) {q q' : Quotient π} (h : q' = q)
    {i : Fin (blockRank π q + 1)} {i' : Fin (blockRank π q' + 1)} (hi : i'.1 = i.1) :
    (u q' i').1 = (u q i).1 := by
  subst h
  rw [Fin.ext hi]

theorem moveWords_quotientPerm (u : BlockWords π) (q : Quotient π) (i : Fin (blockRank π q + 1)) :
    (moveWords σ hσ u (quotientPerm σ hσ q)
      (Fin.cast (congrArg (· + 1) (blockRank_quotientPerm σ hσ q)).symm i)).1 = σ (u q i).1 :=
  congrArg σ (blockWords_congr u (Equiv.symm_apply_apply _ _) i
    (by rw [Equiv.symm_apply_apply]))

/-- **The action of a permutation that preserves `π` on the tensor product over the blocks.** -/
def blockTensorMap : (⨂[R] q, BlockHomology R π q) →ₗ[R] ⨂[R] q, BlockHomology R π q :=
  PiTensorProduct.map (fun q => latticeMapCast R (blockEquiv σ hσ q)
    (congrArg (· + 1) (blockRank_symm σ hσ q))) ∘ₗ
      (PiTensorProduct.reindex R (BlockHomology R π) (quotientPerm σ hσ)).toLinearMap

theorem blockTensorMap_blockTensorClass (u : BlockWords π) :
    blockTensorMap R σ hσ (blockTensorClass R u) = blockTensorClass R (moveWords σ hσ u) := by
  rw [blockTensorMap, LinearMap.comp_apply, blockTensorClass, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod, blockTensorClass]
  exact congrArg _ (funext fun q => latticeMapCast_latticeClass R _ _ _)

section Basis

variable [Finite ι] (π)

/-- **A basis of the tensor product**: the classes of the words in the blocks that begin with a
given element of the block. -/
def blockTensorBasis (v : ∀ q, Block π q) :
    Module.Basis (∀ q, RootedWord (Block π q) (blockRank π q) (v q)) R
      (⨂[R] q, BlockHomology R π q) :=
  Basis.piTensorProduct fun q =>
    letI := Fintype.ofFinite (Block π q)
    latticeBasis R (v q) (Nat.card_eq_fintype_card.symm.trans (card_block π q))

theorem blockTensorBasis_apply (v : ∀ q, Block π q)
    (w : ∀ q, RootedWord (Block π q) (blockRank π q) (v q)) :
    blockTensorBasis R π v w = blockTensorClass R fun q => (w q).1 := by
  rw [blockTensorBasis, Basis.piTensorProduct_apply, blockTensorClass]
  refine congrArg _ (funext fun q => ?_)
  let := Fintype.ofFinite (Block π q)
  exact latticeBasis_apply R _ _ _

variable {π}

/-- Linear maps on the tensor product are determined by the values at the classes of words. -/
theorem blockTensor_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (⨂[R] q, BlockHomology R π q) →ₗ[R] M}
    (h : ∀ u : BlockWords π, f (blockTensorClass R u) = g (blockTensorClass R u)) : f = g := by
  have hv (q : Quotient π) : Nonempty (Block π q) := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep q
    exact ⟨⟨i, hi⟩⟩
  refine (blockTensorBasis R π fun q => (hv q).some).ext fun w => ?_
  rw [blockTensorBasis_apply]
  exact h _

end Basis

/-! ### The representation of the stabilizer -/

/-- A permutation in the stabilizer of a partition preserves the relation. -/
theorem rel_iff_of_mem_stabilizer {σ : Equiv.Perm ι} (hσ : σ ∈ MulAction.stabilizer _ π)
    (i j : ι) : π i j ↔ π (σ i) (σ j) := by
  have h : σ • π = π := hσ
  conv_rhs => rw [← h]
  exact (smul_setoid_apply_apply σ π i j).symm

theorem moveWords_one (h : ∀ i j, π i j ↔ π ((1 : Equiv.Perm ι) i) ((1 : Equiv.Perm ι) j))
    (u : BlockWords π) : moveWords 1 h u = u := by
  refine funext fun q => Equiv.ext fun i => Subtype.ext ?_
  have h₁ : quotientPerm 1 h = 1 := Equiv.ext fun q => by
    induction q using Quotient.inductionOn
    rfl
  refine blockWords_congr u ?_ i
    (congrArg (· + 1) (blockRank_symm 1 h q).symm)
  rw [h₁]
  rfl

theorem moveWords_mul {σ τ : Equiv.Perm ι} (hσ : ∀ i j, π i j ↔ π (σ i) (σ j))
    (hτ : ∀ i j, π i j ↔ π (τ i) (τ j)) (h : ∀ i j, π i j ↔ π ((σ * τ) i) ((σ * τ) j))
    (u : BlockWords π) : moveWords (σ * τ) h u = moveWords σ hσ (moveWords τ hτ u) := by
  refine funext fun q => Equiv.ext fun i => Subtype.ext ?_
  have h₁ : quotientPerm (σ * τ) h = quotientPerm σ hσ * quotientPerm τ hτ :=
    Equiv.ext fun q => by
      induction q using Quotient.inductionOn
      rfl
  rw [coe_moveWords, coe_moveWords, coe_moveWords]
  have e : (quotientPerm (σ * τ) h).symm q =
      (quotientPerm τ hτ).symm ((quotientPerm σ hσ).symm q) := by
    rw [h₁]
    rfl
  exact congrArg (fun x => σ (τ x)) (blockWords_congr' u e rfl)

variable (π) in
/-- **The representation of the stabilizer of a partition `π`** on the tensor product of the
homology groups of the partition lattices of the blocks of `π`: a permutation `σ` maps the factor of
the block `B` to the factor of the block `σ B`. -/
def blockTensorRep [Finite ι] : Representation R (MulAction.stabilizer (Equiv.Perm ι) π)
    (⨂[R] q, BlockHomology R π q) where
  toFun σ := blockTensorMap R σ.1 (rel_iff_of_mem_stabilizer σ.2)
  map_one' := blockTensor_ext R fun u => by
    rw [blockTensorMap_blockTensorClass]
    exact congrArg _ (moveWords_one _ u)
  map_mul' σ τ := blockTensor_ext R fun u => by
    rw [blockTensorMap_blockTensorClass, mul_apply_eq_comp, blockTensorMap_blockTensorClass,
      blockTensorMap_blockTensorClass]
    exact congrArg _ (moveWords_mul _ _ _ u)

theorem blockTensorRep_blockTensorClass [Finite ι] (σ : MulAction.stabilizer (Equiv.Perm ι) π)
    (u : BlockWords π) : blockTensorRep R π σ (blockTensorClass R u) =
      blockTensorClass R (moveWords σ.1 (rel_iff_of_mem_stabilizer σ.2) u) :=
  blockTensorMap_blockTensorClass R _ _ u

end Blocks

end TopComb.PartitionRep

module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Extension.Linear
public import TopComb.Morse.PartitionLattice
public import TopComb.Simplicial.OrientedChains

/-!
# A basis of the homology of the partition lattice

Let `V` be a set with `n = m + 3` points, and let `v ∈ V`. For a word `w = (w₀, …, wₙ₋₁)` that
contains every point of `V` once, consider the partitions of `V` whose blocks are intervals of the
word. Such a partition is given by the set of the gaps between neighbouring letters that are not
separated, so that these partitions form a Boolean lattice with `n - 1` atoms. The order complex of
the proper part of this lattice is the barycentric subdivision of the boundary of a simplex of
dimension `n - 2`, a sphere of dimension `n - 3`. Its fundamental cycle is

`ρ_w = ∑ τ, sign τ • [p₀ < p₁ < ⋯ < pₘ]`,

where `τ` runs over the permutations of the `n - 1` gaps, and `pⱼ` is the partition in which exactly
the gaps `τ 0, …, τ j` are closed (`TopComb.wordCycle`).

* `TopComb.bd_wordCycle`: the chain `ρ_w` is a cycle.
* `TopComb.wordCycle_apply_flagVertices`: for words `w` and `w'` with the same first letter, the
  coefficient of `ρ_w` at the chain `flagVertices w'` is `1` for `w = w'` and `0` otherwise.
* `TopComb.partitionHomologyBasis`: over every commutative ring, for instance `ℤ`, the classes of
  the cycles `ρ_w`, for the `(n - 1)!` words `w` that begin with `v`, are a basis of the reduced
  homology in degree `n - 3` of the order complex of the partitions of `V` different from `⊥` and
  `⊤`.
* `TopComb.pairing_partitionHomologyBasis`: this basis is dual to the cocycles `(flagChain w)*`.
* `TopComb.partitionSingularHomologyBasis`: for `n ≥ 4`, the corresponding basis of the singular
  homology of the realization of the order complex.

Chains and cycles are those of `TopComb.SetChain`. The orientation of the faces is given by a linear
extension of the order of the partitions, so that a chain `p₀ < ⋯ < pₘ` has the orientation
`[p₀, …, pₘ]`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: pp. 196–197, for the chains
  `flagChain w`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.AbstractSimplicialComplex
open scoped Nat

namespace TopComb

/-- The boundary of a face that is given by its increasing enumeration. -/
theorem SetChain.bdFace_map_orderEmbedding {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]
    {n : ℕ} (f : Fin n ↪o α) : SetChain.bdFace R (univ.map f.toEmbedding) =
      ∑ j : Fin n, (-1 : R) ^ (j : ℕ) • Finsupp.single ((univ.erase j).map f.toEmbedding) 1 := by
  rw [SetChain.bdFace, sum_map]
  refine sum_congr rfl fun j _ => ?_
  rw [map_erase, SetChain.sgn, SetChain.pos, filter_map, card_map]
  congr 2
  rw [← Fin.card_Iio j]
  refine congrArg card (ext fun i => ?_)
  rw [mem_filter, mem_Iio]
  exact ⟨fun h => f.lt_iff_lt.1 h.2, fun h => ⟨mem_univ i, f.lt_iff_lt.2 h⟩⟩

/-! ### Partitions into intervals of a word -/

section Words

variable {V : Type*} {m : ℕ}

/-- The gaps `τ 0, …, τ j`. -/
def gapPrefix (τ : Equiv.Perm (Fin (m + 2))) (j : ℕ) : Set ℕ :=
  (fun i => (τ i : ℕ)) '' {i | (i : ℕ) ≤ j}

theorem mem_gapPrefix {τ : Equiv.Perm (Fin (m + 2))} {j : ℕ} {k : Fin (m + 2)} :
    (k : ℕ) ∈ gapPrefix τ j ↔ (τ.symm k : ℕ) ≤ j := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain rfl : τ i = k := Fin.ext h
    rwa [τ.symm_apply_apply]
  · exact fun h => ⟨τ.symm k, h, congrArg Fin.val (τ.apply_symm_apply k)⟩

theorem lt_of_mem_gapPrefix {τ : Equiv.Perm (Fin (m + 2))} {j k : ℕ} (h : k ∈ gapPrefix τ j) :
    k < m + 2 := by
  obtain ⟨i, -, rfl⟩ := h
  exact (τ i).2

theorem gapPrefix_subset_iff {τ : Equiv.Perm (Fin (m + 2))} {i j : ℕ} (hi : i < m + 2) :
    gapPrefix τ i ⊆ gapPrefix τ j ↔ i ≤ j := by
  refine ⟨fun h => ?_, fun h => Set.image_mono fun k hk => le_trans hk h⟩
  have := mem_gapPrefix.1 (h (mem_gapPrefix.2 (show (τ.symm (τ ⟨i, hi⟩) : ℕ) ≤ i by simp)))
  simpa using this

/-- The partition into the intervals of the word `w` in which exactly the gaps `τ 0, …, τ j` are
closed. -/
def wordPartition (w : Fin (m + 3) ≃ V) (τ : Equiv.Perm (Fin (m + 2))) (j : Fin (m + 1)) :
    ProperPartition V :=
  ⟨wordSetoid w (gapPrefix τ j), by
    intro h
    have h₀ := (wordSetoid_succ_iff (w := w) (k := τ 0) (by omega)).2
      (mem_gapPrefix.2 (by simp : (τ.symm (τ 0) : ℕ) ≤ j))
    rw [h] at h₀
    have := congrArg Fin.val (w.injective h₀)
    simp only at this
    omega, by
    intro h
    have h₀ := (wordSetoid_succ_iff (w := w) (k := τ (Fin.last _)) (A := gapPrefix τ j)
      (by omega)).1 (by rw [h]; trivial)
    have := mem_gapPrefix.1 h₀
    rw [τ.symm_apply_apply, Fin.val_last] at this
    omega⟩

theorem wordPartition_le_iff {w : Fin (m + 3) ≃ V} {τ : Equiv.Perm (Fin (m + 2))}
    {i j : Fin (m + 1)} : wordPartition w τ i ≤ wordPartition w τ j ↔ i ≤ j :=
  (wordSetoid_le_iff fun _ hk => by have := lt_of_mem_gapPrefix hk; omega).trans
    (gapPrefix_subset_iff (by omega))

theorem strictMono_wordPartition (w : Fin (m + 3) ≃ V) (τ : Equiv.Perm (Fin (m + 2))) :
    StrictMono (wordPartition w τ) :=
  (OrderEmbedding.ofMapLEIff _ fun _ _ => wordPartition_le_iff).strictMono

theorem wordPartition_one (w : Fin (m + 3) ≃ V) (j : Fin (m + 1)) :
    wordPartition w 1 j = flagPartition w j := by
  refine Subtype.ext ((congrArg (wordSetoid w) ?_).trans (wordSetoid_Iio (w := w) (j + 1)))
  ext k
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact Nat.lt_succ_iff.2 hi
  · intro hk
    have hk : k < j + 1 := hk
    exact ⟨⟨k, by omega⟩, Nat.lt_succ_iff.1 hk, rfl⟩

/-- If the set of the closed gaps is not empty and the partition has only one block with more than
one element, which contains the first letter, then the closed gaps are the first gaps. -/
theorem mem_of_wordSetoid_eq_blockSetoid {w : Fin (m + 3) ≃ V} {A : Set ℕ} {B : Set V}
    (hB : w 0 ∈ B) (h : wordSetoid w A = blockSetoid B) {k l : ℕ} (hl : l < m + 2) (hlA : l ∈ A)
    (hkl : k < l) : k ∈ A := by
  have h₁ := (wordSetoid_succ_iff (w := w) (k := l) (by omega)).2 hlA
  rw [h] at h₁
  have h₂ : w ⟨l, by omega⟩ ∈ B := by
    refine h₁.elim (fun e => ?_) And.left
    have := congrArg Fin.val (w.injective e)
    simp only at this
    omega
  have h₃ : wordSetoid w A (w 0) (w ⟨l, by omega⟩) := h ▸ .inr ⟨hB, h₂⟩
  refine wordSetoid_apply.1 h₃ k (.inl ?_)
  simp only [Equiv.symm_apply_apply, Fin.val_zero]
  omega

/-- Among the chains of interval partitions of the word `w`, only the chain for the trivial
permutation of the gaps is of the form `flagChain w'` with a word `w'` that begins as `w`. -/
theorem eq_of_wordPartition_eq {w w' : Fin (m + 3) ≃ V} (h₀ : w 0 = w' 0)
    {τ : Equiv.Perm (Fin (m + 2))} (h : ∀ j, wordPartition w τ j = flagPartition w' j) :
    τ = 1 ∧ w = w' := by
  have hmono : StrictMono τ.symm := by
    refine Monotone.strictMono_of_injective (fun a b hab => ?_) τ.symm.injective
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    by_cases hb : (τ.symm b : ℕ) ≤ m
    · refine Fin.le_def.2 (mem_gapPrefix.1 (mem_of_wordSetoid_eq_blockSetoid (w := w)
        (by rw [h₀]; exact apply_mem_wordBlock.2 (Nat.zero_le _))
        (congrArg Subtype.val (h ⟨τ.symm b, by omega⟩)) b.2 (mem_gapPrefix.2 le_rfl) hab))
    · rw [Fin.le_def]
      omega
  have hτ : τ = 1 := by
    have e : (hmono.orderIsoOfSurjective _ τ.symm.surjective) = OrderIso.refl _ :=
      Subsingleton.elim _ _
    have : τ.symm = 1 := Equiv.ext fun i => congrArg (fun f : Fin (m + 2) ≃o Fin (m + 2) => f i) e
    rw [← τ.symm_symm, this]
    rfl
  refine ⟨hτ, flagChain_injective h₀ (Finset.ext fun r => ?_)⟩
  rw [mem_flagChain, mem_flagChain]
  refine exists_congr fun j => ?_
  rw [← h j, hτ, wordPartition_one]

end Words

/-! ### The complex and the cycles -/

section Cycles

variable {V : Type} {m : ℕ}

/-- The partitions different from `⊥` and `⊤`, with a linear extension of their order. -/
abbrev PartitionVertex (V : Type) : Type := LinearExtension (ProperPartition V)

/-- The order complex of the partitions different from `⊥` and `⊤`, as a complex with linearly
ordered vertices. -/
def partitionComplex (V : Type) : AbstractSimplicialComplex (PartitionVertex V) :=
  orderComplex (ProperPartition V)

/-- The realizations of `partitionComplex V` and of the order complex are the same space. -/
def partitionComplexHomeomorph (V : Type) :
    (partitionComplex V).Realization ≃ₜ (orderComplex (ProperPartition V)).Realization :=
  Homeomorph.refl _

/-- A finite set of vertices as a finite set of partitions. -/
def vertexPartitions (s : Finset (PartitionVertex V)) : Finset (ProperPartition V) := s

theorem mem_cxFaces_partitionComplex {s : Finset (PartitionVertex V)} :
    s ∈ SetChain.cxFaces (partitionComplex V) ↔
      IsChain (· ≤ ·) (vertexPartitions s : Set (ProperPartition V)) := by
  constructor
  · rintro (rfl | h)
    · rw [show vertexPartitions (∅ : Finset (PartitionVertex V)) = ∅ from rfl, Finset.coe_empty]
      exact Set.subsingleton_empty.isChain
    · exact (mem_orderComplex_iff.1 h).2
  · intro h
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact .inl hs
    · exact .inr (mem_orderComplex_iff.2 ⟨hs, h⟩)

/-- The partitions `wordPartition w τ j`, as an increasing sequence of vertices. -/
def wordEmbedding (w : Fin (m + 3) ≃ V) (τ : Equiv.Perm (Fin (m + 2))) :
    Fin (m + 1) ↪o PartitionVertex V :=
  OrderEmbedding.ofStrictMono (fun j => toLinearExtension (wordPartition w τ j))
    ((toLinearExtension.monotone.comp
      (strictMono_wordPartition w τ).monotone).strictMono_of_injective
        (strictMono_wordPartition w τ).injective)

/-- The chain of the partitions `wordPartition w τ j`, for `0 ≤ j ≤ m`. -/
def wordChain (w : Fin (m + 3) ≃ V) (τ : Equiv.Perm (Fin (m + 2))) : Finset (PartitionVertex V) :=
  univ.map (wordEmbedding w τ).toEmbedding

theorem mem_wordChain {w : Fin (m + 3) ≃ V} {τ : Equiv.Perm (Fin (m + 2))}
    {r : PartitionVertex V} : r ∈ wordChain w τ ↔ ∃ j, wordPartition w τ j = r := by
  rw [wordChain, mem_map]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, mem_univ j, h⟩⟩

theorem wordChain_mem (w : Fin (m + 3) ≃ V) (τ : Equiv.Perm (Fin (m + 2))) :
    wordChain w τ ∈ SetChain.faces (SetChain.cxFaces (partitionComplex V)) (m + 1) := by
  refine ⟨mem_cxFaces_partitionComplex.2 ?_, by
    rw [wordChain, card_map, card_univ, Fintype.card_fin]⟩
  rintro r hr s hs -
  obtain ⟨i, rfl⟩ := mem_wordChain.1 (Finset.mem_coe.1 hr)
  obtain ⟨j, rfl⟩ := mem_wordChain.1 (Finset.mem_coe.1 hs)
  exact (le_total i j).imp wordPartition_le_iff.2 wordPartition_le_iff.2

/-- The chain `flagChain w`, as a face with linearly ordered vertices. -/
def flagVertices (w : Fin (m + 3) ≃ V) : Finset (PartitionVertex V) := flagChain w

theorem vertexPartitions_flagVertices (w : Fin (m + 3) ≃ V) :
    vertexPartitions (flagVertices w) = flagChain w := rfl

theorem mem_flagVertices {w : Fin (m + 3) ≃ V} {r : PartitionVertex V} :
    r ∈ flagVertices w ↔ ∃ j, flagPartition w j = r := mem_flagChain

theorem wordChain_one (w : Fin (m + 3) ≃ V) : wordChain w 1 = flagVertices w := by
  refine Finset.ext fun r => mem_wordChain.trans (Iff.trans ?_ mem_flagVertices.symm)
  simp only [wordPartition_one]

theorem wordChain_eq_flagVertices_iff {w w' : Fin (m + 3) ≃ V} (h₀ : w 0 = w' 0)
    {τ : Equiv.Perm (Fin (m + 2))} : wordChain w τ = flagVertices w' ↔ τ = 1 ∧ w = w' := by
  refine ⟨fun h => eq_of_wordPartition_eq h₀ (congrFun ?_), ?_⟩
  · refine ((strictMono_wordPartition w τ).range_inj_of_wellFoundedLT
      (flagEmbedding w').strictMono).1 ?_
    ext r
    exact mem_wordChain.symm.trans ((Finset.ext_iff.1 h r).trans mem_flagVertices)
  · rintro ⟨rfl, rfl⟩
    exact wordChain_one w

variable (R : Type) [CommRing R]

/-- **The cycle of a word** `w`: the fundamental cycle of the sphere that is formed by the chains of
the partitions into intervals of `w`. It is the sum of the chains `wordChain w τ` with the signs of
the permutations `τ` of the gaps. -/
def wordCycle (w : Fin (m + 3) ≃ V) : Finset (PartitionVertex V) →₀ R :=
  ∑ τ : Equiv.Perm (Fin (m + 2)), ((Equiv.Perm.sign τ : ℤ) : R) • Finsupp.single (wordChain w τ) 1

/-- The chain of a word is a cycle: a chain `p₀ < ⋯ < p̂ⱼ < ⋯ < pₘ` of interval partitions appears
for two permutations of the gaps, which have different signs. -/
theorem bd_wordCycle (w : Fin (m + 3) ≃ V) : SetChain.bd R (wordCycle R w) = 0 := by
  have h : ∀ τ : Equiv.Perm (Fin (m + 2)), SetChain.bd R (((Equiv.Perm.sign τ : ℤ) : R) •
      Finsupp.single (wordChain w τ) 1) = ∑ j : Fin (m + 1), ((Equiv.Perm.sign τ : ℤ) : R) •
        ((-1 : R) ^ (j : ℕ) • Finsupp.single ((univ.erase j).map (wordEmbedding w τ).toEmbedding)
          1) := fun τ => by
    rw [map_smul, SetChain.bd_single_one, wordChain, SetChain.bdFace_map_orderEmbedding, smul_sum]
  rw [wordCycle, map_sum, sum_congr rfl fun τ _ => h τ, sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hne : j.castSucc ≠ j.succ := j.castSucc_lt_succ.ne
  refine sum_involution (fun τ _ => τ * Equiv.swap j.castSucc j.succ) (fun τ _ => ?_)
    (fun τ _ _ e => hne ?_) (fun _ _ => mem_univ _) fun τ _ => ?_
  · have : (univ.erase j).map (wordEmbedding w (τ * Equiv.swap j.castSucc j.succ)).toEmbedding =
        (univ.erase j).map (wordEmbedding w τ).toEmbedding := by
      rw [map_eq_image, map_eq_image]
      refine image_congr fun i hi => ?_
      have hi : (i : ℕ) ≠ j := fun e => (mem_erase.1 (mem_coe.1 hi)).1 (Fin.ext e)
      refine Subtype.ext (congrArg (wordSetoid w) (Set.ext fun k => ?_))
      by_cases hk : k < m + 2
      · obtain ⟨k, rfl⟩ : ∃ l : Fin (m + 2), (l : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
        rw [mem_gapPrefix, mem_gapPrefix]
        change ((Equiv.swap j.castSucc j.succ) (τ.symm k) : ℕ) ≤ i ↔ _
        rcases eq_or_ne (τ.symm k) j.castSucc with h₁ | h₁
        · rw [h₁, Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]
          omega
        rcases eq_or_ne (τ.symm k) j.succ with h₂ | h₂
        · rw [h₂, Equiv.swap_apply_right, Fin.val_succ, Fin.val_castSucc]
          omega
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      · exact iff_of_false (fun h => hk (lt_of_mem_gapPrefix h))
          fun h => hk (lt_of_mem_gapPrefix h)
    rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp
  · have := mul_eq_left.1 e
    have h₁ := congrArg (fun σ => σ j.castSucc) this
    exact (by simpa using h₁ : j.succ = j.castSucc).symm
  · rw [mul_assoc, Equiv.swap_mul_self, mul_one]

theorem wordCycle_mem_cycles (w : Fin (m + 3) ≃ V) :
    wordCycle R w ∈ SetChain.cycles R (SetChain.cxFaces (partitionComplex V)) m := by
  refine SetChain.mem_cycles.2 ⟨?_, bd_wordCycle R w⟩
  refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (wordChain_mem w τ)

/-- **The coefficients of the cycle of a word**: for words `w` and `w'` with the same first letter,
the coefficient of the cycle of `w` at the chain `flagVertices w'` is `1` for `w = w'` and `0`
otherwise. -/
theorem wordCycle_apply_flagVertices {w w' : Fin (m + 3) ≃ V} [Decidable (w = w')]
    (h₀ : w 0 = w' 0) :
    wordCycle R w (flagVertices w') = if w = w' then 1 else 0 := by
  rw [wordCycle, Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
  · rw [Finsupp.smul_apply, Finsupp.single_apply]
    simp only [wordChain_eq_flagVertices_iff h₀, true_and]
    simp
  · intro τ _ hτ
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    exact fun h => hτ ((wordChain_eq_flagVertices_iff h₀).1 h.symm).1
  · exact fun h => (h (mem_univ _)).elim

end Cycles

/-! ### The basis -/

section Basis

variable {V : Type} [Finite V] {m : ℕ} (R : Type) [CommRing R]

theorem faces_partitionComplex_eq_empty (hV : Nat.card V = m + 3) :
    SetChain.faces (SetChain.cxFaces (partitionComplex V)) (m + 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  have := card_le_of_isChain_properPartition hV (mem_cxFaces_partitionComplex.1 hs.1)
  have h : s.card = m + 2 := hs.2
  exact absurd (h.ge.trans this) (by omega)

variable {R} in
/-- **A cycle is determined by its coefficients at the chains `flagVertices w`** for the words `w`
that begin with a given letter `v`. -/
theorem eq_zero_of_apply_flagVertices (hV : Nat.card V = m + 3) (v : V)
    {z : Finset (PartitionVertex V) →₀ R}
    (hz : z ∈ SetChain.cycles R (SetChain.cxFaces (partitionComplex V)) m)
    (h : ∀ w : Fin (m + 3) ≃ V, w 0 = v → z (flagVertices w) = 0) : z = 0 := by
  let _ : DecidableEq (ProperPartition V) :=
    inferInstanceAs (DecidableEq (PartitionVertex V))
  obtain ⟨hsupp, hbd⟩ := SetChain.mem_cycles.1 hz
  have hchain : ∀ b, z b ≠ 0 →
      IsChain (· ≤ ·) (vertexPartitions b : Set (ProperPartition V)) ∧ b.card = m + 1 := fun b hb =>
    have := hsupp (Finsupp.mem_support_iff.2 hb)
    ⟨mem_cxFaces_partitionComplex.1 this.1, this.2⟩
  -- every chain in the support contains its pivot
  have htog : ∀ b, z b ≠ 0 → ∃ x ∈ b, IsPartitionToggle v (vertexPartitions b) x := by
    intro b hb
    obtain ⟨hb₁, hb₂⟩ := hchain b hb
    have hS : (partitionStem v (partitionSet (vertexPartitions b)))ᶜ.Nontrivial := by
      by_contra hS
      obtain ⟨w, hw, hwb⟩ := exists_eq_flagChain hV hb₁ (Set.not_nontrivial_iff.1 hS)
      have hwb : flagVertices w = b := hwb
      exact hb (hwb ▸ h w hw)
    obtain ⟨x, hx⟩ := exists_isPartitionToggle hb₁ hS
    refine ⟨x, by_contra fun hxb => ?_, hx⟩
    have h₁ := card_le_of_isChain_properPartition hV hx.isChain_insert
    have h₂ : (insert x (vertexPartitions b)).card = b.card + 1 := card_insert_of_notMem hxb
    exact absurd (h₂.ge.trans h₁) (by omega)
  by_contra hne
  let Φ : Finset (PartitionVertex V) → ℕ ×ₗ (Setoid V)ᵒᵈ := fun b =>
    toLex ((partitionStem v (partitionSet (vertexPartitions b))).ncard,
      OrderDual.toDual (partitionPivot v (partitionSet (vertexPartitions b))))
  obtain ⟨b, hb, hmax⟩ := z.support.exists_maximalFor Φ (Finsupp.support_nonempty_iff.2 hne)
  have hzb := Finsupp.mem_support_iff.1 hb
  obtain ⟨x, hxb, hx⟩ := htog b hzb
  have hxa := hx.erase
  have hxab : insert x (b.erase x) = b := insert_erase hxb
  have hΦ : Φ (b.erase x) = Φ b := by
    have h₁ := (congrArg (fun s => partitionStem v (partitionSet (vertexPartitions s)))
      hxab).symm.trans hxa.insert_eq.1
    have h₂ := (congrArg (fun s => partitionPivot v (partitionSet (vertexPartitions s)))
      hxab).symm.trans hxa.insert_eq.2
    exact (congrArg₂ (fun (S : Set V) (π : Setoid V) => toLex (S.ncard, OrderDual.toDual π))
      h₁ h₂).symm
  -- the coefficient of the boundary of `z` at the chain without the pivot
  have key : SetChain.bd R z (b.erase x) = z b * SetChain.sgn R b x := by
    rw [SetChain.bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single b]
    · rw [Finsupp.smul_apply, smul_eq_mul, SetChain.bdFace_apply, Finset.sum_eq_single x]
      · rw [ite_eq_left rfl]
      · intro y hy hyx
        refine ite_eq_right fun e => ?_
        have : x ∈ b.erase y := mem_erase.2 ⟨hyx.symm, hxb⟩
        rw [e] at this
        exact (mem_erase.1 this).1 rfl
      · exact fun h => (h hxb).elim
    · intro b' hb' hne'
      rw [Finsupp.smul_apply, SetChain.bdFace_apply, Finset.sum_eq_zero, smul_zero]
      intro y hy
      refine ite_eq_right fun e => hne' ?_
      have hsub : b.erase x ⊆ b' := e ▸ erase_subset _ _
      have hle : Φ b ≤ Φ b' := hΦ ▸ partitionStem_lt_or_pivot_le hsub
      have heq : Φ b = Φ b' := le_antisymm hle (hmax hb' hle)
      obtain ⟨x', hx'b, hx'⟩ := htog b' (Finsupp.mem_support_iff.1 hb')
      have hp : partitionPivot v (partitionSet (vertexPartitions b)) =
          partitionPivot v (partitionSet (vertexPartitions b')) :=
        OrderDual.toDual.injective (Prod.mk.inj (toLex.injective heq)).2
      obtain rfl : x' = x := Subtype.ext (hx'.2.2.trans (hp.symm.trans hx.2.2.symm))
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · rw [← hxab]
        exact insert_subset hx'b hsub
      · rw [(hchain b hzb).2, (hchain b' (Finsupp.mem_support_iff.1 hb')).2]
    · exact fun h => (h hb).elim
  rw [hbd, Finsupp.zero_apply] at key
  refine hzb ?_
  rw [← mul_one (z b), ← SetChain.sgn_sq R b x, ← mul_assoc, ← key, zero_mul]

/-- The coefficients of a cycle at the chains `flagVertices w`, for the words `w` that begin with
`v`. -/
def cycleCoeff (v : V) : SetChain.cycles R (SetChain.cxFaces (partitionComplex V)) m →ₗ[R]
    (PointedWord V m v → R) where
  toFun z w := z.1 (flagVertices w.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bijective_cycleCoeff (hV : Nat.card V = m + 3) (v : V) :
    Function.Bijective (cycleCoeff R (m := m) v) := by
  classical
  have := Fintype.ofFinite (PointedWord V m v)
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext
    (eq_zero_of_apply_flagVertices hV v z.2 fun w hw => congrFun hz ⟨w, hw⟩), fun f =>
      ⟨∑ w, f w • ⟨wordCycle R w.1, wordCycle_mem_cycles R w.1⟩, funext fun w' => ?_⟩⟩
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w']
  · change f w' * wordCycle R w'.1 (flagVertices w'.1) = f w'
    rw [wordCycle_apply_flagVertices R rfl, ite_eq_left rfl, mul_one]
  · intro w _ hw
    change f w * wordCycle R w.1 (flagVertices w'.1) = 0
    rw [wordCycle_apply_flagVertices R (w.2.trans w'.2.symm),
      ite_eq_right fun e => hw (Subtype.ext e), mul_zero]
  · exact fun h => (h (mem_univ _)).elim

/-- In degree `n - 3` the cycles are the homology classes, since there are no chains with more than
`n - 2` elements. -/
def partitionCyclesEquiv (hV : Nat.card V = m + 3) :
    SetChain.cycles R (SetChain.cxFaces (partitionComplex V)) m ≃ₗ[R]
      SetChain.RedHom R (SetChain.cxFaces (partitionComplex V)) m :=
  LinearEquiv.ofBijective (SetChain.homClass R _ m) ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨c, hc, hcz⟩ := SetChain.homClass_eq_zero_iff.1 hz
    have hc : c ∈ Finsupp.supported R R
        (SetChain.faces (SetChain.cxFaces (partitionComplex V)) (m + 2)) := hc
    rw [faces_partitionComplex_eq_empty hV, Finsupp.supported_empty, Submodule.mem_bot] at hc
    rw [hc, map_zero] at hcz
    exact Subtype.ext hcz.symm, SetChain.homClass_surjective m⟩

/-- **A basis of the homology of the partition lattice.** Let `V` have `n = m + 3` points, and let
`v ∈ V`. The classes of the cycles `wordCycle R w`, for the `(n - 1)!` words `w` that begin with
`v`, are a basis of the reduced homology in degree `n - 3 = m` of the order complex of the
partitions different from `⊥` and `⊤`, with coefficients in any commutative ring. -/
def partitionHomologyBasis (hV : Nat.card V = m + 3) (v : V) :
    Module.Basis (PointedWord V m v) R
      (SetChain.RedHom R (SetChain.cxFaces (partitionComplex V)) m) :=
  (Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ (bijective_cycleCoeff R hV v))).map
    (partitionCyclesEquiv R hV)

theorem partitionHomologyBasis_apply (hV : Nat.card V = m + 3) (v : V) (w : PointedWord V m v) :
    partitionHomologyBasis R hV v w =
      SetChain.homClass R _ m ⟨wordCycle R w.1, wordCycle_mem_cycles R w.1⟩ := by
  classical
  rw [partitionHomologyBasis, Module.Basis.map_apply, Module.Basis.coe_ofEquivFun]
  refine congrArg (SetChain.homClass R _ m) ((LinearEquiv.symm_apply_eq _).2 (funext fun w' => ?_))
  change _ = wordCycle R w.1 (flagVertices w'.1)
  rw [wordCycle_apply_flagVertices R (w.2.trans w'.2.symm), Pi.single_apply]
  exact if_congr ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩ rfl rfl

open Classical in
/-- The elementary cochain of a chain with `n - 2` elements is a cocycle, since these chains are
maximal. -/
theorem isCocycle_single (hV : Nat.card V = m + 3) (s : Finset (PartitionVertex V)) :
    SetChain.IsCocycle (R := R) (SetChain.cxFaces (partitionComplex V)) (Pi.single s 1) m := by
  intro c hc
  rw [faces_partitionComplex_eq_empty hV, Finsupp.supported_empty, Submodule.mem_bot] at hc
  rw [hc, map_zero, map_zero]

open Classical in
/-- **The dual bases.** The basis of the homology that is given by the cycles of the words that
begin with `v` is dual to the cocycles `(flagVertices w)*`, the elementary cochains of the chains
`flagVertices w`. -/
theorem pairing_partitionHomologyBasis (hV : Nat.card V = m + 3) (v : V)
    (w w' : PointedWord V m v) :
    SetChain.RedHom.pairing (isCocycle_single R hV (flagVertices w'.1))
      (partitionHomologyBasis R hV v w) = if w = w' then 1 else 0 := by
  rw [partitionHomologyBasis_apply, SetChain.RedHom.pairing_homClass, SetChain.pair_apply,
    Finsupp.sum, Finset.sum_eq_single (flagVertices w'.1)]
  · rw [Pi.single_eq_same, mul_one]
    change wordCycle R w.1 (flagVertices w'.1) = _
    rw [wordCycle_apply_flagVertices R (w.2.trans w'.2.symm)]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- The rank of the reduced homology of the partition lattice in degree `n - 3` is `(n - 1)!`. -/
theorem finrank_redHom_properPartition [StrongRankCondition R] (hV : Nat.card V = m + 3) :
    Module.finrank R (SetChain.RedHom R (SetChain.cxFaces (partitionComplex V)) m) = (m + 2)! := by
  obtain ⟨v⟩ : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  rw [Module.finrank_eq_nat_card_basis (partitionHomologyBasis R hV v), natCard_pointedWords hV]

/-- **A basis of the singular homology of the partition lattice.** For a set `V` with `n = m + 4`
points and `v ∈ V`, the basis `partitionHomologyBasis` gives a basis of the singular homology in
degree `n - 3 = m + 1` of the realization of the order complex of the partitions different from `⊥`
and `⊤`. -/
def partitionSingularHomologyBasis (hV : Nat.card V = m + 4) (v : V) :
    Module.Basis (PointedWord V (m + 1) v) R
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (partitionComplex V).Realization)) :=
  (partitionHomologyBasis R hV v).map (SetChain.redHomSingularLinearEquiv (partitionComplex V) R m)

theorem partitionSingularHomologyBasis_apply (hV : Nat.card V = m + 4) (v : V)
    (w : PointedWord V (m + 1) v) :
    partitionSingularHomologyBasis R hV v w =
      SetChain.redHomSingularLinearEquiv (partitionComplex V) R m
        (SetChain.homClass R _ (m + 1) ⟨wordCycle R w.1, wordCycle_mem_cycles R w.1⟩) := by
  rw [partitionSingularHomologyBasis, Module.Basis.map_apply, partitionHomologyBasis_apply]

end Basis

end TopComb

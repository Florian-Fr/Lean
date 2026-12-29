module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import TopComb.GraphAsymptotics.SpechtCharacter
import TauCeti.Data.Fintype.Fiber
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Multiplicities of Specht modules and invariants of labellings

Let `X` be a finite-dimensional representation of the symmetric group on `k` letters over a field of
characteristic zero. The multiplicity of the Specht module of a partition `μ` of `k` in `X` is the
dimension of the space of equivariant maps from the Specht module to `X`; the representation is the
direct sum of the Specht modules with these multiplicities.

A labelling `f : Fin k → I` determines the subgroup `TauCeti.fiberSubgroup f` of the permutations
that preserve `f`, a conjugate of the Young subgroup of the partition `ν` formed by the numbers of
points with the same label. By Young's rule and Frobenius reciprocity the dimension of the space of
its invariants in `X` is `∑ μ, K_{μ,ν} · mult_μ X` with the Kostka numbers `K_{μ,ν}`.

## Main definitions

* `TopComb.GraphAsymptotics.spechtMult`: the multiplicity of a Specht module.
* `TopComb.GraphAsymptotics.labellingInvariants`: the vectors that are fixed by the permutations
  that preserve a labelling.
* `TopComb.GraphAsymptotics.contentPartition`: the multiplicities of the labels in a multiset.

## Main results

* `TopComb.GraphAsymptotics.nonempty_equiv_directSum_iff`: `spechtMult` gives the multiplicities in
  a decomposition into Specht modules.
* `TopComb.GraphAsymptotics.finrank_labellingInvariants`: the dimension of the invariants.
* `TopComb.GraphAsymptotics.sum_kostkaNumber_mul_finrank_spechtModule`: the dimension of the
  permutation module, `∑ β, K_{β,α} · dim V_β = n! / ∏ α_j!`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 5.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer, 1978, Chapter 14.
-/

@[expose] public section

noncomputable section

open TauCeti Finset Module

namespace TopComb.GraphAsymptotics

variable {F : Type*} [Field F] {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y]
  [Module F Y] {n k : ℕ}

/-! ### Multiplicities -/

/-- The multiplicity of the Specht module of the partition `μ` of `n` in a representation of the
symmetric group over a field of characteristic zero: the dimension of the space of equivariant maps
from the Specht module. See `nonempty_equiv_directSum_iff` for the comparison with
decompositions. -/
def spechtMult (μ : n.Partition) (ρ : Representation F (Equiv.Perm (Fin n)) X) : ℕ :=
  finrank F (Representation.IntertwiningMap (spechtModule (R := F) μ).ρ ρ)

/-- The space of vectors that are fixed by all permutations that preserve the labelling `f`. -/
def labellingInvariants {I : Type*} (ρ : Representation F (Equiv.Perm (Fin k)) X) (f : Fin k → I) :
    Submodule F X :=
  Representation.invariants (ρ.comp (fiberSubgroup f).subtype)

theorem mem_labellingInvariants {I : Type*} {ρ : Representation F (Equiv.Perm (Fin k)) X}
    {f : Fin k → I} {x : X} :
    x ∈ labellingInvariants ρ f ↔ ∀ σ ∈ fiberSubgroup f, ρ σ x = x := by
  rw [labellingInvariants, Representation.mem_invariants]
  exact ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ σ.2⟩

section CharZero

variable [CharZero F]

theorem invertible_card_group (G : Type*) [Group G] [Finite G] :
    Nonempty (Invertible (Nat.card G : F)) :=
  ⟨invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')⟩

/-- The multiplicity as a pairing of characters. -/
theorem spechtMult_eq_sum [FiniteDimensional F X] (μ : n.Partition)
    (ρ : Representation F (Equiv.Perm (Fin n)) X) :
    (spechtMult μ ρ : F) = (n.factorial : F)⁻¹ * ∑ σ, ρ.character σ * spechtChar μ σ := by
  obtain ⟨_⟩ := invertible_card_group (F := F) (Equiv.Perm (Fin n))
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (spechtModule (R := F) μ).ρ ρ
  rw [Nat.card_perm, Nat.card_fin] at h
  rw [spechtMult, ← h]
  exact congrArg _ (sum_congr rfl fun σ _ => by rw [character_spechtModule, spechtChar_inv])

theorem character_eq_sum_spechtMult [FiniteDimensional F X]
    (ρ : Representation F (Equiv.Perm (Fin n)) X) (σ : Equiv.Perm (Fin n)) :
    ρ.character σ = ∑ μ : n.Partition, (spechtMult μ ρ : F) * spechtChar μ σ := by
  simp_rw [spechtMult_eq_sum]
  refine eq_sum_mul_spechtChar _ (fun σ τ h => ?_) σ
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact (ρ.char_conj σ g).symm

theorem spechtMult_eq_of_character_eq_sum [FiniteDimensional F X] (m : n.Partition → ℕ)
    (ρ : Representation F (Equiv.Perm (Fin n)) X)
    (h : ∀ σ, ρ.character σ = ∑ μ : n.Partition, (m μ : F) * spechtChar μ σ) (μ : n.Partition) :
    spechtMult μ ρ = m μ := by
  apply Nat.cast_injective (R := F)
  rw [spechtMult_eq_sum]
  simp_rw [h, sum_mul]
  rw [sum_comm]
  have h1 (ν : n.Partition) : ∑ σ, (m ν : F) * spechtChar ν σ * spechtChar μ σ =
      if ν = μ then (m ν : F) * n.factorial else 0 := by
    have h2 := congrArg (Int.cast : ℤ → F) (sum_perm_spechtChar_mul_spechtChar ν μ)
    push_cast at h2
    simp_rw [mul_assoc]
    rw [← mul_sum, h2]
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_ite_eq' univ μ, ite_eq_left (mem_univ μ), mul_comm,
    mul_inv_cancel_right₀ (factorial_ne_zero_of_charZero n)]

/-- **The dimension of the space of equivariant maps from a Specht module is its multiplicity.** A
finite-dimensional representation of the symmetric group over a field of characteristic zero is the
direct sum of `m μ` copies of the Specht module of `μ`, for all partitions `μ`, if and only if
`m μ = spechtMult μ ρ` for all `μ`. -/
theorem nonempty_equiv_directSum_iff [FiniteDimensional F X]
    (ρ : Representation F (Equiv.Perm (Fin n)) X) (m : n.Partition → ℕ) :
    Nonempty (ρ.Equiv (Representation.directSum fun i : Σ μ : n.Partition, Fin (m μ) =>
      (spechtModule (R := F) i.1).ρ)) ↔ ∀ μ, m μ = spechtMult μ ρ := by
  have hsum (σ : Equiv.Perm (Fin n)) :
      (Representation.directSum fun i : Σ μ : n.Partition, Fin (m μ) =>
        (spechtModule (R := F) i.1).ρ).character σ =
          ∑ μ : n.Partition, (m μ : F) * spechtChar μ σ := by
    rw [Representation.char_directSum, Fintype.sum_sigma]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_congr rfl fun _ _ => character_spechtModule μ σ, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  constructor
  · rintro ⟨e⟩ μ
    refine (spechtMult_eq_of_character_eq_sum m ρ (fun σ => ?_) μ).symm
    rw [Representation.char_iso e, hsum]
  · intro h
    -- replace the representation by a representation on a coordinate space
    let e := (finBasis F X).equivFun
    let ρ' : Representation F (Equiv.Perm (Fin n)) (Fin (finrank F X) → F) :=
      (e.conjRingEquiv : (X →ₗ[F] X) →* _).comp ρ
    let E : ρ.Equiv ρ' := .mk e fun σ => by
      ext x
      simp [ρ', LinearEquiv.conjRingEquiv]
    obtain ⟨E'⟩ := Representation.nonempty_equiv_of_character_eq ρ'
      (Representation.directSum fun i : Σ μ : n.Partition, Fin (m μ) =>
        (spechtModule (R := F) i.1).ρ) (funext fun σ => by
          rw [hsum, ← Representation.char_iso E, character_eq_sum_spechtMult]
          simp_rw [h])
    exact ⟨E.trans E'⟩

/-- Isomorphic representations have the same multiplicities. -/
theorem spechtMult_congr [FiniteDimensional F X] {ρ : Representation F (Equiv.Perm (Fin n)) X}
    {ρ' : Representation F (Equiv.Perm (Fin n)) Y} (e : ρ.Equiv ρ') (μ : n.Partition) :
    spechtMult μ ρ = spechtMult μ ρ' := by
  have := Module.Finite.equiv e.toLinearEquiv
  apply Nat.cast_injective (R := F)
  rw [spechtMult_eq_sum, spechtMult_eq_sum, Representation.char_iso e]

/-! ### Invariants of a Young subgroup -/

omit [CharZero F] in
/-- A sum over the elements of a finite group, weighted by the number of fixed points on `G ⧸ H`,
of a function that is constant on conjugacy classes. -/
theorem sum_card_fixedPoints_mul {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    (φ : G → F) (hφ : ∀ g h, φ (h * g * h⁻¹) = φ g) :
    ∑ g, φ g * (Nat.card {q : G ⧸ H // g • q = q} : F) = H.index * ∑ h : H, φ h := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have h1 (g : G) : (Nat.card {q : G ⧸ H // g • q = q} : F) =
      ∑ q : G ⧸ H, if g • q = q then 1 else 0 := by
    rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 (q : G ⧸ H) : ∑ g, φ g * (if g • q = q then 1 else 0) = ∑ h : H, φ h := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← Equiv.sum_comp (MulAut.conj x).toEquiv]
    have h3 (g : G) : (x * g * x⁻¹) • (x : G ⧸ H) = x ↔ g ∈ H := by
      rw [← QuotientGroup.mk_mul_of_mem x H.one_mem, mul_one, MulAction.Quotient.smul_coe,
        eq_comm, QuotientGroup.eq, smul_eq_mul]
      simp [mul_assoc]
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hφ, h3, mul_ite,
      mul_one, mul_zero]
    rw [← sum_filter]
    exact sum_subtype _ (fun g => by simp) φ
  rw [sum_congr rfl fun g _ => by rw [h1 g, mul_sum], sum_comm, sum_congr rfl fun q _ => h2 q,
    sum_const, card_univ, nsmul_eq_mul, Subgroup.index, Nat.card_eq_fintype_card]

/-- **Young's rule and Frobenius reciprocity**: the dimension of the invariants of a Young
subgroup. -/
theorem finrank_labellingInvariants_youngBlock [FiniteDimensional F X]
    (ρ : Representation F (Equiv.Perm (Fin k)) X) (ν : k.Partition) :
    finrank F (labellingInvariants ρ (youngBlock ν)) =
      ∑ μ : k.Partition, kostkaNumber μ ν * spechtMult μ ρ := by
  classical
  have : Fintype (fiberSubgroup (youngBlock ν)) := Fintype.ofFinite _
  obtain ⟨_⟩ := invertible_card_group (F := F) (fiberSubgroup (youngBlock ν))
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank
    (ρ.comp (fiberSubgroup (youngBlock ν)).subtype)
  have h2 := sum_card_fixedPoints_mul (fiberSubgroup (youngBlock ν)) ρ.character
    fun g h => ρ.char_conj g h
  have h3 (σ : Equiv.Perm (Fin k)) :
      (Nat.card {q : Equiv.Perm (Fin k) ⧸ fiberSubgroup (youngBlock ν) // σ • q = q} : F) =
        ∑ μ : k.Partition, (kostkaNumber μ ν : F) * spechtChar μ σ := by
    have h := char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar ν σ
    rw [char_permutationModule, youngSubgroup_eq_fiberSubgroup] at h
    exact_mod_cast congrArg (Int.cast : ℤ → F) (by exact_mod_cast h :
      (Nat.card {q : Equiv.Perm (Fin k) ⧸ fiberSubgroup (youngBlock ν) // σ • q = q} : ℤ) =
        ∑ μ : k.Partition, (kostkaNumber μ ν : ℤ) * spechtChar μ σ)
  have hcard : ((fiberSubgroup (youngBlock ν)).index : F) *
      Nat.card (fiberSubgroup (youngBlock ν)) = k.factorial := by
    rw [← Nat.cast_mul, Subgroup.index_mul_card, Nat.card_perm, Nat.card_fin]
  apply Nat.cast_injective (R := F)
  rw [labellingInvariants, ← h1]
  push_cast
  simp_rw [spechtMult_eq_sum, mul_left_comm (kostkaNumber _ ν : F)]
  rw [← mul_sum]
  have h4 : ∑ μ : k.Partition, (kostkaNumber μ ν : F) * ∑ σ, ρ.character σ * spechtChar μ σ =
      (fiberSubgroup (youngBlock ν)).index * ∑ h : fiberSubgroup (youngBlock ν), ρ.character h := by
    rw [← h2]
    simp_rw [h3, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun μ _ => by ring
  have hk := factorial_ne_zero_of_charZero (F := F) k
  have hH : (Nat.card (fiberSubgroup (youngBlock ν)) : F) ≠ 0 := Invertible.ne_zero _
  rw [h4, ← hcard]
  rw [← hcard] at hk
  have hi := left_ne_zero_of_mul hk
  field_simp
  rfl


/-! ### Invariants of a labelling -/

omit [CharZero F] in
/-- Labellings with conjugate stabilizers have invariants of the same dimension. -/
theorem finrank_labellingInvariants_comp {I J : Type*}
    (ρ : Representation F (Equiv.Perm (Fin k)) X) {f : Fin k → I} {g : Fin k → J}
    (e : Equiv.Perm (Fin k)) (h : ∀ a b, f a = f b ↔ g (e a) = g (e b)) :
    finrank F (labellingInvariants ρ f) = finrank F (labellingInvariants ρ g) := by
  have hmul (σ τ : Equiv.Perm (Fin k)) (x : X) : ρ σ (ρ τ x) = ρ (σ * τ) x := by
    rw [map_mul, mul_apply_eq_comp]
  let E : X ≃ₗ[F] X := LinearEquiv.ofLinearMap (ρ e) (ρ e⁻¹)
    (by ext x; simp [hmul]) (by ext x; simp [hmul])
  have hE : (labellingInvariants ρ f).map (E : X →ₗ[F] X) = labellingInvariants ρ g := by
    ext x
    rw [Submodule.mem_map_equiv, mem_labellingInvariants, mem_labellingInvariants]
    change (∀ σ ∈ fiberSubgroup f, ρ σ (ρ e⁻¹ x) = ρ e⁻¹ x) ↔ _
    constructor
    · intro hx σ hσ
      have h1 := congrArg (ρ e) (hx (e⁻¹ * σ * e) (mem_fiberSubgroup.2 fun a => by
        rw [h]
        simpa using mem_fiberSubgroup.1 hσ (e a)))
      rw [hmul, hmul, hmul] at h1
      have h2 : e * (e⁻¹ * σ * e) * e⁻¹ = σ := by group
      rwa [h2, mul_inv_cancel, map_one, one_apply_eq_self] at h1
    · intro hx σ hσ
      have h1 := congrArg (ρ e⁻¹) (hx (e * σ * e⁻¹) (mem_fiberSubgroup.2 fun a => by
        have := (h _ _).1 (mem_fiberSubgroup.1 hσ (e⁻¹ a))
        simpa using this))
      have h2 : e⁻¹ * (e * σ * e⁻¹) = σ * e⁻¹ := by group
      rwa [hmul, h2, ← hmul] at h1
  rw [← hE, LinearEquiv.finrank_map_eq E]

/-- The multiplicities of the labels in a multiset with `n` elements, as a partition of `n`. -/
def contentPartition (α : Multiset ℕ) (h : Multiset.card α = n) : n.Partition :=
  Nat.Partition.ofSym ⟨α, h⟩

theorem contentPartition_parts (α : Multiset ℕ) (h : Multiset.card α = n) :
    (contentPartition α h).parts = α.dedup.map α.count := rfl

/-- The labels of a multiset in the order of decreasing multiplicity. -/
theorem exists_list_map_count (α : Multiset ℕ) : ∃ L : List ℕ, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ α) ∧
    L.map α.count = (α.dedup.map α.count).sort (· ≥ ·) := by
  let L := α.dedup.toList.mergeSort fun a b => decide (α.count a ≥ α.count b)
  have hperm : L.Perm α.dedup.toList := List.mergeSort_perm _ _
  refine ⟨L, hperm.nodup_iff.2 ?_, fun i => ?_, ?_⟩
  · rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact Multiset.nodup_dedup α
  · rw [hperm.mem_iff, Multiset.mem_toList, Multiset.mem_dedup]
  · refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ?_ (Multiset.pairwise_sort _ _) ?_
    · rw [List.pairwise_map]
      have := List.pairwise_mergeSort (le := fun a b => decide (α.count a ≥ α.count b))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) α.dedup.toList
      exact this.imp fun h => by simpa using h
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe,
        Multiset.coe_eq_coe.2 hperm, Multiset.coe_toList]

/-- A labelling is, up to a permutation of the points, the labelling by the blocks of the partition
of its content. -/
theorem exists_perm_youngBlock (f : Fin k → ℕ) (h : Multiset.card (univ.val.map f) = k) :
    ∃ e : Equiv.Perm (Fin k), ∀ a b, f a = f b ↔
      youngBlock (contentPartition _ h) (e a) = youngBlock (contentPartition _ h) (e b) := by
  obtain ⟨L, hL, hmem, hcount⟩ := exists_list_map_count (univ.val.map f)
  set ν := contentPartition _ h
  have hlen : (ν.parts.sort (· ≥ ·)).length = L.length := by
    have := congrArg List.length hcount
    rw [List.length_map] at this
    exact this.symm
  let g : Fin k → ℕ := fun j => L.get (Fin.cast hlen (youngBlock ν j))
  have hg (i : Fin (ν.parts.sort (· ≥ ·)).length) (j : Fin k) :
      g j = L.get (Fin.cast hlen i) ↔ youngBlock ν j = i := by
    rw [(List.nodup_iff_injective_get.1 hL).eq_iff, (Fin.cast_injective hlen).eq_iff]
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin k), g ∘ e = f := by
    refine Function.exists_perm_of_occCount_eq fun a => ?_
    rw [Function.occCount_eq_count_map_univ]
    by_cases ha : a ∈ L
    · obtain ⟨i, rfl⟩ := List.get_of_mem ha
      obtain ⟨i, rfl⟩ : ∃ i', Fin.cast hlen i' = i := ⟨Fin.cast hlen.symm i, rfl⟩
      rw [Function.occCount_def]
      simp only [hg]
      rw [← Nat.card_congr (youngBlockEquiv ν i), Nat.card_fin]
      have h1 : (L.map (univ.val.map f).count)[(i : ℕ)]? =
          (ν.parts.sort (· ≥ ·))[(i : ℕ)]? := by rw [hcount]; rfl
      rw [List.getElem?_eq_getElem i.2, List.getElem?_map,
        List.getElem?_eq_getElem (hlen ▸ i.2)] at h1
      exact Option.some.inj h1
    · rw [Multiset.count_eq_zero_of_notMem fun h1 => ha ((hmem a).2 h1), Function.occCount_def]
      have : IsEmpty {x // g x = a} := ⟨fun x => ha (x.2 ▸ List.get_mem _ _)⟩
      exact Nat.card_of_isEmpty.symm
  refine ⟨e, fun a b => ?_⟩
  rw [← he, Function.comp_apply, Function.comp_apply, hg]

/-- **The dimension of the invariants of a labelling.** If `ν` is the partition formed by the
numbers of points with the same label, then the dimension of the space of vectors fixed by the
permutations that preserve the labelling is `∑ μ, K_{μ,ν} · mult_μ X`. -/
theorem finrank_labellingInvariants [FiniteDimensional F X]
    (ρ : Representation F (Equiv.Perm (Fin k)) X) (f : Fin k → ℕ) (ν : k.Partition)
    (h : ν.parts = (univ.val.map f).dedup.map (univ.val.map f).count) :
    finrank F (labellingInvariants ρ f) =
      ∑ μ : k.Partition, kostkaNumber μ ν * spechtMult μ ρ := by
  have hk : Multiset.card (univ.val.map f) = k := by simp
  obtain rfl : ν = contentPartition _ hk := Nat.Partition.ext h
  obtain ⟨e, he⟩ := exists_perm_youngBlock f hk
  rw [finrank_labellingInvariants_comp ρ e he, finrank_labellingInvariants_youngBlock]

/-! ### Dimensions -/

/-- **The dimension of a permutation module**: `∑ β, K_{β,α} · dim V_β = n! / ∏ α_j!`, where the
`α_j` are the multiplicities of the labels in the content `α`. The right-hand side is the number
`α.countPerms` of orders of the labels. -/
theorem sum_kostkaNumber_mul_finrank_spechtModule (α : Multiset ℕ) (h : Multiset.card α = n) :
    ∑ β : n.Partition, kostkaNumber β (contentPartition α h) * finrank F (spechtModule (R := F) β) =
      α.countPerms := by
  have h1 := char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar (contentPartition α h) 1
  have h2 := youngSubgroup_index_mul (contentPartition α h)
  rw [Representation.char_one, finrank_permutationModule_eq_index] at h1
  simp only [spechtChar_one] at h1
  have h3 : ((contentPartition α h).parts.map Nat.factorial).prod =
      ∏ i ∈ α.toFinset, (α.count i).factorial := by
    rw [contentPartition_parts, Multiset.map_map]
    rfl
  have h4 : (∏ i ∈ α.toFinset, (α.count i).factorial) * α.countPerms = n.factorial := by
    have h5 := Nat.multinomial_spec α.toFinset α.count
    rw [Multiset.toFinset_sum_count_eq, h] at h5
    rw [← h5, Multiset.countPerms,
      Finsupp.multinomial_eq_of_support_subset (Multiset.toFinsupp_support α).subset]
    rfl
  have h5 : (youngSubgroup (contentPartition α h)).index = α.countPerms := by
    refine Nat.eq_of_mul_eq_mul_left (prod_pos (s := α.toFinset)
      fun i _ => Nat.factorial_pos (α.count i)) ?_
    rw [h4, ← h2, h3, mul_comm]
  simp_rw [finrank_spechtModule_eq (F := F)]
  rw [← h5]
  exact_mod_cast h1.symm

end CharZero

end TopComb.GraphAsymptotics

module

public import TauCeti.Algebra.Lie.ExteriorPower
public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.Data.Finset.Sort
import TauCeti.Order.Hom.PowersetCard
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Additive compound matrices

Let `M` be a square matrix with rows and columns indexed by a finite linearly ordered set `I`. The
`k`-th *additive compound* of `M` is the matrix `additiveCompound k M` indexed by the subsets of `I`
with `k` elements, with the entries

* `∑_{i ∈ σ} M i i` on the diagonal;
* `(-1)^ε M i j` for `σ \ τ = {i}` and `τ \ σ = {j}`, where `ε = ε(σ, τ)` is the number of elements
  of `σ ∩ τ` between `i` and `j` (`betweenCard`);
* `0` otherwise.

It is the matrix of the operator
`v₁ ∧ ⋯ ∧ v_k ↦ ∑_i v₁ ∧ ⋯ ∧ M v_i ∧ ⋯ ∧ v_k`
on the exterior power `⋀ᵏ` (`exteriorPower.lieMap` in Tau Ceti) in the basis of the wedges of basis
vectors:

* `additiveCompound_apply_self`, `additiveCompound_apply_of_sdiff`,
  `additiveCompound_apply_of_card_sdiff_ne`: the entries;
* `additiveCompound_apply_eq_sum`: the entries as one sum with the signs of the simplicial
  boundary;
* `toMatrix_lieMap`: **the additive compound is the matrix of the operator on the exterior power**;
* `additiveCompound_map`, `isHermitian_additiveCompound`: ring homomorphisms, Hermitian matrices.

The notion goes back to H. Wielandt, *Topics in the analytic theory of matrices* (1967); see
M. Fiedler, *Additive compound matrices and an inequality for eigenvalues of symmetric stochastic
matrices*, Czechoslovak Math. J. 24 (1974). The presentation follows Section 2.2 of A. Lew,
*Laplacian eigenvalues of independence complexes via additive compound matrices*
(arXiv:2307.14496).
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.AdditiveCompound

open SetChain

variable {I R : Type*} [LinearOrder I] [CommRing R]

/-! ### The entries -/

/-- The number of elements of `σ ∩ τ` that lie between an element of `σ \ τ` and an element of
`τ \ σ`. For `σ \ τ = {i}` and `τ \ σ = {j}` this is the number of elements of `σ ∩ τ` between `i`
and `j`. -/
def betweenCard (σ τ : Finset I) : ℕ :=
  #{x ∈ σ ∩ τ | ∃ i ∈ σ \ τ, ∃ j ∈ τ \ σ, (i < x ∧ x < j) ∨ (j < x ∧ x < i)}

/-- **The `k`-th additive compound** of a matrix `M`: the matrix indexed by the subsets with `k`
elements whose entry at `(σ, τ)` is `∑_{i ∈ σ} M i i` for `σ = τ`, is `(-1)^ε M i j` for
`σ \ τ = {i}`, `τ \ σ = {j}`, where `ε` is the number of elements of `σ ∩ τ` between `i` and `j`,
and is zero otherwise. -/
def additiveCompound (k : ℕ) (M : Matrix I I R) :
    Matrix (Set.powersetCard I k) (Set.powersetCard I k) R :=
  Matrix.of fun σ τ =>
    if σ.1 = τ.1 then ∑ i ∈ σ.1, M i i
    else if #(σ.1 \ τ.1) = 1 then
      (-1) ^ betweenCard σ.1 τ.1 * ∑ i ∈ σ.1 \ τ.1, ∑ j ∈ τ.1 \ σ.1, M i j
    else 0

variable {k : ℕ} (M : Matrix I I R)

theorem additiveCompound_apply_self (σ : Set.powersetCard I k) :
    additiveCompound k M σ σ = ∑ i ∈ σ.1, M i i := ite_eq_left rfl

theorem additiveCompound_apply_of_sdiff {σ τ : Set.powersetCard I k} {i j : I}
    (hi : σ.1 \ τ.1 = {i}) (hj : τ.1 \ σ.1 = {j}) :
    additiveCompound k M σ τ =
      (-1) ^ #{x ∈ σ.1 ∩ τ.1 | (i < x ∧ x < j) ∨ (j < x ∧ x < i)} * M i j := by
  have h1 : σ.1 ≠ τ.1 := fun h => by simp [h] at hi
  rw [additiveCompound, Matrix.of_apply, ite_eq_right h1, ite_eq_left (by simp [hi]), betweenCard,
    hi, hj]
  simp

theorem additiveCompound_apply_of_card_sdiff_ne {σ τ : Set.powersetCard I k} (h : σ ≠ τ)
    (h1 : #(σ.1 \ τ.1) ≠ 1) : additiveCompound k M σ τ = 0 := by
  rw [additiveCompound, Matrix.of_apply, ite_eq_right fun h' => h (Subtype.ext h'), ite_eq_right h1]

theorem card_sdiff_symm (σ τ : Set.powersetCard I k) : #(τ.1 \ σ.1) = #(σ.1 \ τ.1) := by
  have h1 := Finset.card_sdiff_add_card_inter σ.1 τ.1
  have h2 := Finset.card_sdiff_add_card_inter τ.1 σ.1
  rw [Finset.inter_comm, τ.2] at h2
  rw [σ.2] at h1
  omega

/-- Two sets with `k` elements are equal, or differ in one element, or in more than one. -/
theorem trichotomy (σ τ : Set.powersetCard I k) :
    σ = τ ∨ (∃ (ρ : Finset I) (i j : I), i ∉ ρ ∧ j ∉ ρ ∧ i ≠ j ∧ σ.1 = insert i ρ ∧
      τ.1 = insert j ρ) ∨ (σ ≠ τ ∧ #(σ.1 \ τ.1) ≠ 1) := by
  by_cases h : σ = τ
  · exact Or.inl h
  by_cases h1 : #(σ.1 \ τ.1) = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 ((card_sdiff_symm σ τ).trans h1)
    have hi' := Finset.ext_iff.1 hi
    have hj' := Finset.ext_iff.1 hj
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi' hj'
    refine Or.inr (Or.inl ⟨σ.1 ∩ τ.1, i, j, ?_, ?_, ?_, ?_, ?_⟩)
    · simp [((hi' i).2 rfl).2]
    · simp [((hj' j).2 rfl).2]
    · rintro rfl; exact ((hj' i).2 rfl).2 ((hi' i).2 rfl).1
    · ext x
      have := hi' x
      simp only [Finset.mem_insert, Finset.mem_inter]
      tauto
    · ext x
      have := hj' x
      simp only [Finset.mem_insert, Finset.mem_inter]
      tauto
  · exact Or.inr (Or.inr ⟨h, h1⟩)

omit [CommRing R] in
theorem sdiff_insert_insert {ρ : Finset I} {i j : I} (hi : i ∉ ρ) (hij : i ≠ j) :
    insert i ρ \ insert j ρ = {i} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · tauto
  · rintro rfl; tauto

omit [CommRing R] in
theorem inter_insert_insert {ρ : Finset I} {i j : I} (hij : i ≠ j) :
    insert i ρ ∩ insert j ρ = ρ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩ <;> first | assumption | exact absurd (h1.symm.trans h2) hij
  · tauto

omit [CommRing R] in
theorem pos_insert_self {ρ : Finset I} {i : I} : pos (insert i ρ) i = #{x ∈ ρ | x < i} := by
  rw [pos, Finset.filter_insert, ite_eq_right (lt_irrefl i)]

variable (R) in
/-- The product of the signs of `i` in `ρ ∪ {i}` and of `j` in `ρ ∪ {j}` is `(-1)^ε`, where `ε` is
the number of elements of `ρ` between `i` and `j`. -/
theorem sgn_insert_mul_sgn_insert {ρ : Finset I} {i j : I} (hi : i ∉ ρ) (hj : j ∉ ρ) :
    sgn R (insert i ρ) i * sgn R (insert j ρ) j =
      (-1) ^ #{x ∈ ρ | (i < x ∧ x < j) ∨ (j < x ∧ x < i)} := by
  have key : ∀ {i j : I}, i ∉ ρ → i ≤ j →
      #{x ∈ ρ | x < j} = #{x ∈ ρ | x < i} + #{x ∈ ρ | (i < x ∧ x < j) ∨ (j < x ∧ x < i)} := by
    intro i j hi hij
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy x i with h | h | h
        · exact Or.inl ⟨h1, h⟩
        · exact absurd (h ▸ h1) hi
        · exact Or.inr ⟨h1, Or.inl ⟨h, h2⟩⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
        · exact ⟨h1, h2.trans_le hij⟩
        · exact ⟨h1, h2.2⟩
        · exact ⟨h1, h2.2.trans_le hij⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rcases h2.2 with h | h
      · exact (h.1.trans h1.2).false
      · exact ((h.1.trans h.2).trans_le hij).false
  rw [sgn, sgn, pos_insert_self, pos_insert_self]
  rcases le_total i j with h | h
  · rw [key hi h, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · rw [key hj h, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    simp only [or_comm]
    simp

/-- The entries of the additive compound as a sum over the pairs `i ∈ σ`, `j ∈ τ` with
`σ \ {i} = τ \ {j}`, with the signs of the simplicial boundary. -/
theorem additiveCompound_apply_eq_sum (σ τ : Set.powersetCard I k) :
    additiveCompound k M σ τ = ∑ i ∈ σ.1, ∑ j ∈ τ.1,
      if σ.1.erase i = τ.1.erase j then sgn R σ.1 i * sgn R τ.1 j * M i j else 0 := by
  rcases trichotomy σ τ with rfl | ⟨ρ, i, j, hi, hj, hij, hσ, hτ⟩ | ⟨h, h1⟩
  · rw [additiveCompound_apply_self]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left rfl, sgn_sq, one_mul]
    intro j hj hji
    refine ite_eq_right fun h => hji ?_
    exact ((Finset.erase_inj _ hi).1 h).symm
  · have h1 : σ.1 \ τ.1 = {i} := by rw [hσ, hτ, sdiff_insert_insert hi hij]
    have h2 : τ.1 \ σ.1 = {j} := by rw [hσ, hτ, sdiff_insert_insert hj hij.symm]
    rw [additiveCompound_apply_of_sdiff M h1 h2, hσ, hτ, inter_insert_insert hij,
      ← sgn_insert_mul_sgn_insert R hi hj, Finset.sum_eq_single_of_mem i (by simp),
      Finset.sum_eq_single_of_mem j (by simp), ite_eq_left]
    · rw [Finset.erase_insert hi, Finset.erase_insert hj]
    · intro j' hj' hne
      refine ite_eq_right fun h => ?_
      have h3 := Finset.ext_iff.1 h j
      simp only [Finset.erase_insert hi, Finset.mem_erase, Finset.mem_insert, true_or,
        and_true] at h3
      exact hj (h3.2 hne.symm)
    · intro i' hi' hne
      refine Finset.sum_eq_zero fun j' _ => ite_eq_right fun h => ?_
      have h3 := Finset.ext_iff.1 h i
      simp only [Finset.mem_erase, Finset.mem_insert, true_or, and_true] at h3
      rcases (h3.1 hne.symm).2 with h4 | h4
      · exact hij h4
      · exact hi h4
  · rw [additiveCompound_apply_of_card_sdiff_ne M h h1]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ite_eq_right fun h2 => ?_
      ).symm
    refine h1 (Finset.card_eq_one.2 ⟨i, ?_⟩)
    have h3 := Finset.ext_iff.1 h2
    simp only [Finset.mem_erase] at h3
    have hiτ : i ∉ τ.1 := fun hiτ => by
      have h4 := (h3 i).not
      simp only [ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_iff, not_and] at h4
      have h5 : i = j := by_contra fun h6 => h4 h6 hiτ
      subst h5
      refine h (Subtype.ext (Finset.ext fun x => ?_))
      by_cases hx : x = i
      · subst hx; tauto
      · have := h3 x; tauto
    ext x
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨h4, h5⟩
      by_contra h6
      exact h5 ((h3 x).1 ⟨h6, h4⟩).2
    · rintro rfl; exact ⟨hi, hiτ⟩

/-- Additive compounds commute with ring homomorphisms. -/
theorem additiveCompound_map {S : Type*} [CommRing S] (f : R →+* S) :
    additiveCompound k (M.map f) = (additiveCompound k M).map f := by
  ext σ τ
  simp only [additiveCompound, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp [map_sum]

theorem additiveCompound_transpose :
    additiveCompound k M.transpose = (additiveCompound k M).transpose := by
  ext σ τ
  rw [Matrix.transpose_apply, additiveCompound_apply_eq_sum, additiveCompound_apply_eq_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply]
  simp only [eq_comm (a := σ.1.erase j), mul_comm (sgn R σ.1 j)]

/-- The additive compounds of a Hermitian matrix are Hermitian. -/
theorem isHermitian_additiveCompound [StarRing R] {M : Matrix I I R} (hM : M.IsHermitian) (k : ℕ) :
    (additiveCompound k M).IsHermitian := by
  have h1 := additiveCompound_map (k := k) M.transpose (starRingEnd R)
  rw [additiveCompound_transpose] at h1
  have h2 : M.transpose.map (starRingEnd R) = M := hM
  rw [h2] at h1
  exact h1.symm

/-! ### The operator on the exterior power -/

section Operator

variable {V : Type*} [AddCommGroup V] [Module R V] (b : Basis I R V) {n : ℕ}

theorem coe_orderIsoOfFin_symm_eq_pos {s : Finset I} (h : #s = n) {j : I} (hj : j ∈ s) :
    (((s.orderIsoOfFin h).symm ⟨j, hj⟩ : Fin n) : ℕ) = pos s j := by
  set l := (s.orderIsoOfFin h).symm ⟨j, hj⟩ with hl
  have h1 : s.orderEmbOfFin h l = j :=
    congrArg Subtype.val ((s.orderIsoOfFin h).apply_symm_apply ⟨j, hj⟩)
  have h2 : s.filter (· < j) = (Finset.Iio l).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨m, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin h) := by simpa using h3
      exact ⟨m, (s.orderEmbOfFin h).lt_iff_lt.1 (h4.trans_eq h1.symm), rfl⟩
    · rintro ⟨m, h3, rfl⟩
      exact ⟨s.orderEmbOfFin_mem h m, by rw [← h1]; exact (s.orderEmbOfFin h).lt_iff_lt.2 h3⟩
  rw [pos, h2, Finset.card_map, Fin.card_Iio]

/-- The wedge of a vector `x` and the basis vectors with indices in `ρ`, in this order. -/
def wedgeCons (ρ : Finset I) (h : #ρ = n) (x : V) : ⋀[R]^(n + 1) V :=
  exteriorPower.ιMulti R (n + 1) (Matrix.vecCons x (b ∘ ρ.orderEmbOfFin h))

theorem wedgeCons_sum {ι : Type*} (t : Finset ι) (ρ : Finset I) (h : #ρ = n) (c : ι → R)
    (x : ι → V) :
    wedgeCons b ρ h (∑ i ∈ t, c i • x i) = ∑ i ∈ t, c i • wedgeCons b ρ h (x i) := by
  let F : V →ₗ[R] ⋀[R]^(n + 1) V :=
    { toFun := wedgeCons b ρ h
      map_add' := fun x y => AlternatingMap.map_vecCons_add _ _ _ _
      map_smul' := fun c x => AlternatingMap.map_vecCons_smul _ _ _ _ }
  change F _ = ∑ i ∈ t, c i • F (x i)
  simp

theorem ιMulti_update_eq {s : Finset I} (h : #s = n + 1) {j : I} (hj : j ∈ s)
    (he : #(s.erase j) = n) (x : V) :
    exteriorPower.ιMulti R (n + 1) (Function.update (b ∘ s.orderEmbOfFin h)
      ((s.orderIsoOfFin h).symm ⟨j, hj⟩) x) = sgn R s j • wedgeCons b (s.erase j) he x := by
  have h1 := Finset.removeNth_orderEmbOfFin_symm_eq j s hj h he
  rw [sgn, ← coe_orderIsoOfFin_symm_eq_pos h hj]
  set l := (s.orderIsoOfFin h).symm ⟨j, hj⟩
  have h2 : Function.update (b ∘ s.orderEmbOfFin h) l x =
      l.insertNth x (b ∘ (s.erase j).orderEmbOfFin he) := by
    rw [← h1, ← Fin.insertNth_removeNth]
    rfl
  rw [h2, AlternatingMap.map_insertNth, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

theorem basis_eq_wedgeCons (s : Set.powersetCard I (n + 1)) {j : I} (hj : j ∈ s.1)
    (he : #(s.1.erase j) = n) :
    b.exteriorPower (n + 1) s = sgn R s.1 j • wedgeCons b (s.1.erase j) he (b j) := by
  rw [← ιMulti_update_eq b s.2 hj, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  refine (Function.update_eq_self_iff.2 ?_).symm
  have h1 : s.1.orderEmbOfFin s.2 ((s.1.orderIsoOfFin s.2).symm ⟨j, hj⟩) = j :=
    congrArg Subtype.val ((s.1.orderIsoOfFin s.2).apply_symm_apply ⟨j, hj⟩)
  exact (congrArg b h1).symm

theorem repr_wedgeCons (ρ : Finset I) (h : #ρ = n) (i : I) (σ : Set.powersetCard I (n + 1)) :
    (b.exteriorPower (n + 1)).repr (wedgeCons b ρ h (b i)) σ =
      if i ∈ σ.1 ∧ σ.1.erase i = ρ then sgn R σ.1 i else 0 := by
  by_cases hi : i ∈ ρ
  · have h1 : wedgeCons b ρ h (b i) = 0 := by
      refine AlternatingMap.map_eq_zero_of_eq _ _ (i := 0)
        (j := ((ρ.orderIsoOfFin h).symm ⟨i, hi⟩).succ) ?_ (Fin.succ_ne_zero _).symm
      have h1 : ρ.orderEmbOfFin h ((ρ.orderIsoOfFin h).symm ⟨i, hi⟩) = i :=
        congrArg Subtype.val ((ρ.orderIsoOfFin h).apply_symm_apply ⟨i, hi⟩)
      simp [h1]
    rw [h1, map_zero, Finsupp.zero_apply, ite_eq_right]
    rintro ⟨-, rfl⟩
    simp at hi
  · let s : Set.powersetCard I (n + 1) :=
      ⟨insert i ρ, (Finset.card_insert_of_notMem hi).trans (by rw [h])⟩
    have hs : s.1 = insert i ρ := rfl
    have he : s.1.erase i = ρ := Finset.erase_insert hi
    have h1 := basis_eq_wedgeCons b s (j := i) (by simp [hs]) (by rw [he, h])
    have h2 : wedgeCons b ρ h (b i) = sgn R s.1 i • b.exteriorPower (n + 1) s := by
      rw [h1, smul_smul, sgn_sq, one_smul]
      congr 1
      exact he.symm
    rw [h2, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    by_cases h3 : s = σ
    · subst h3
      rw [ite_eq_left rfl, ite_eq_left ⟨by simp [hs], he⟩]
    · rw [ite_eq_right h3, ite_eq_right]
      rintro ⟨h4, h5⟩
      exact h3 (Subtype.ext (by rw [hs, ← h5, Finset.insert_erase h4]))

variable [Fintype I]

/-- **The additive compound is the matrix of the operator**
`v₁ ∧ ⋯ ∧ v_k ↦ ∑_i v₁ ∧ ⋯ ∧ f v_i ∧ ⋯ ∧ v_k` on the exterior power, in the basis of the wedges of
the basis vectors. Theorem 2.5 of arXiv:2307.14496; see Theorem 2.4 of M. Fiedler, *Additive
compound matrices and an inequality for eigenvalues of symmetric stochastic matrices* (1974). -/
theorem toMatrix_lieMap (k : ℕ) (f : End R V) :
    LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k) (exteriorPower.lieMap k f) =
      additiveCompound k (LinearMap.toMatrix b b f) := by
  ext σ τ
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.lieMap_apply_ιMulti]
  cases k with
  | zero =>
    have h1 : ∀ s : Set.powersetCard I 0, s.1 = ∅ := fun s => Finset.card_eq_zero.1 s.2
    rw [additiveCompound_apply_eq_sum, h1 σ]
    simp
  | succ n =>
    have he : ∀ j ∈ τ.1, #(τ.1.erase j) = n := fun j hj => by
      rw [Finset.card_erase_of_mem hj, τ.2, Nat.add_sub_cancel]
    rw [additiveCompound_apply_eq_sum, Finset.sum_comm, ← Finset.sum_attach τ.1, map_sum,
      Finsupp.finsetSum_apply]
    refine Fintype.sum_equiv (τ.1.orderIsoOfFin τ.2).toEquiv _ _ fun l => ?_
    obtain ⟨⟨j, hj⟩, rfl⟩ := (τ.1.orderIsoOfFin τ.2).symm.surjective l
    have h1 : τ.1.orderEmbOfFin τ.2 ((τ.1.orderIsoOfFin τ.2).symm ⟨j, hj⟩) = j :=
      congrArg Subtype.val ((τ.1.orderIsoOfFin τ.2).apply_symm_apply ⟨j, hj⟩)
    have h2 : f (b j) = ∑ i, LinearMap.toMatrix b b f i j • b i := by
      simp only [LinearMap.toMatrix_apply]
      exact (b.sum_repr _).symm
    have h3 := ιMulti_update_eq b τ.2 hj (he j hj) (f (b j))
    rw [h2, wedgeCons_sum, ← h2] at h3
    have h4 : (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm τ))
        ((τ.1.orderIsoOfFin τ.2).symm ⟨j, hj⟩) = b j := congrArg b h1
    rw [h4]
    refine (congrArg (fun x => (b.exteriorPower (n + 1)).repr x σ) h3).trans ?_
    simp only [map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, repr_wedgeCons,
      smul_eq_mul, Finset.mul_sum, RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]
    rw [← Finset.sum_subset (Finset.subset_univ σ.1)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, true_and, mul_ite, mul_zero]
      split_ifs <;> ring
    · intro i _ hi
      simp [hi]

end Operator

end TopComb.AdditiveCompound

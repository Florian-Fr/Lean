module

public import TopComb.Polytopes.CsMatrixEquation
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Basic

/-!
# The matrix of the vertices of the signed hypersimplex

The rows of the matrix `E' = (E | F)` are the vertices of `E(2 d, k)`, that is, the vectors of
length `2 d` with entries `0` and `± 1` and with exactly `k` entries that are not zero. The block
`(E_l | F_{k - l})` consists of the rows with exactly `l` such entries among the first `d` ones.

* `TopComb.Polytopes.card_signRow`: `E(m, k)` has `2 ^ k * m.choose k` vertices.
* `TopComb.Polytopes.transpose_mul_signRowBlock`: **orthogonality of the columns**. The matrix
  `E_lᵀ E_l` is `2 ^ k * (d - 1).choose (l - 1) * d.choose (k - l)` times the identity matrix, and
  `E_lᵀ F_{k - l} = 0`.

The reflection in a coordinate hyperplane permutes the rows of a block and changes the sign of one
column. So the columns are orthogonal, and only the numbers of the rows with a given entry that is
not zero have to be counted.

## References

* J. Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*,
  arXiv:math/0606748.
-/

@[expose] public section

open Finset Matrix

namespace TopComb.Polytopes

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of the entries of a sign vector that are not zero. -/
def signSupport (e : ι → SignType) : Finset ι := univ.filter fun i => e i ≠ 0

omit [DecidableEq ι] in
theorem mem_signSupport {e : ι → SignType} {i : ι} : i ∈ signSupport e ↔ e i ≠ 0 := by
  rw [signSupport, mem_filter, and_iff_right (mem_univ i)]

/-- There are `2 ^ |T|` sign vectors with the support `T`. -/
theorem card_filter_signSupport_eq (T : Finset ι) :
    (univ.filter fun e : ι → SignType => signSupport e = T).card = 2 ^ T.card := by
  have h : (univ.filter fun e : ι → SignType => signSupport e = T) =
      Fintype.piFinset fun i => if i ∈ T then {1, -1} else {0} := by
    ext e
    rw [mem_filter, and_iff_right (mem_univ e), Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    rw [mem_signSupport]
    by_cases hi : i ∈ T
    · simp only [hi, iff_true, ite_true]
      cases e i <;> decide
    · simp [hi]
  rw [h, Fintype.card_piFinset, ← prod_filter_mul_prod_filter_not univ (· ∈ T)]
  rw [prod_congr rfl (g := fun _ => 2) fun i hi => by simp [(mem_filter.1 hi).2],
    prod_congr rfl (s₁ := univ.filter fun i => i ∉ T) (g := fun _ => 1) fun i hi => by
      simp [(mem_filter.1 hi).2]]
  simp

/-- The number of the sign vectors whose support belongs to a family of sets with `k` elements. -/
theorem card_filter_signSupport_mem {k : ℕ} (𝒯 : Finset (Finset ι)) (h𝒯 : ∀ T ∈ 𝒯, T.card = k) :
    (univ.filter fun e : ι → SignType => signSupport e ∈ 𝒯).card = 2 ^ k * 𝒯.card := by
  have h : ∀ e ∈ univ.filter (fun e : ι → SignType => signSupport e ∈ 𝒯), signSupport e ∈ 𝒯 :=
    fun e he => (mem_filter.1 he).2
  rw [card_eq_sum_card_fiberwise h, sum_congr rfl (g := fun _ => 2 ^ k) fun T hT => ?_, sum_const,
    smul_eq_mul, mul_comm]
  rw [← h𝒯 T hT, ← card_filter_signSupport_eq, filter_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩

/-- **The number of the vertices of `E(m, k)`** is `2 ^ k * m.choose k`. -/
theorem card_signRow (k : ℕ) :
    Fintype.card (SignRow ι k) = 2 ^ k * (Fintype.card ι).choose k := by
  rw [Fintype.card_subtype, ← card_univ, ← card_powersetCard,
    ← card_filter_signSupport_mem _ fun T hT => (mem_powersetCard.1 hT).2]
  congr 1
  ext e
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  rfl

end Count

variable {d : ℕ}

/-- The rows of `E'` with exactly `l` entries that are not zero among the first `d` ones. -/
abbrev SignRowBlock (d k l : ℕ) : Type :=
  {e : SignRow (Fin d ⊕ Fin d) k // (univ.filter fun i => e.1 (Sum.inl i) ≠ 0).card = l}

/-- The block `(E_l | F_{k - l})` of the matrix `E'`. -/
def signRowBlock (d k l : ℕ) : Matrix (SignRowBlock d k l) (Fin d ⊕ Fin d) ℝ :=
  (signRowMatrix (Fin d ⊕ Fin d) k).submatrix Subtype.val id

/-- The reflection in the coordinate hyperplane of `s`. -/
def flipSign {ι : Type*} [DecidableEq ι] (s : ι) (e : ι → SignType) : ι → SignType :=
  Function.update e s (-e s)

theorem flipSign_ne_zero_iff {ι : Type*} [DecidableEq ι] {s t : ι} {e : ι → SignType} :
    flipSign s e t ≠ 0 ↔ e t ≠ 0 := by
  by_cases h : t = s
  · subst h
    rw [flipSign, Function.update_self]
    cases e t <;> decide
  · rw [flipSign, Function.update_of_ne h]

theorem flipSign_flipSign {ι : Type*} [DecidableEq ι] (s : ι) (e : ι → SignType) :
    flipSign s (flipSign s e) = e := by
  rw [flipSign, flipSign, Function.update_self, Function.update_idem, neg_neg,
    Function.update_eq_self]

/-- The columns of a block are orthogonal. -/
theorem sum_signRowBlock_mul_of_ne {k l : ℕ} {s t : Fin d ⊕ Fin d} (hst : t ≠ s) :
    ∑ e, signRowBlock d k l e s * signRowBlock d k l e t = 0 := by
  let σ : SignRowBlock d k l → SignRowBlock d k l := fun e =>
    ⟨⟨flipSign s e.1.1, by simpa only [flipSign_ne_zero_iff] using e.1.2⟩, by
      simpa only [flipSign_ne_zero_iff] using e.2⟩
  have hσ : Function.Involutive σ := fun e =>
    Subtype.ext (Subtype.ext (flipSign_flipSign s e.1.1))
  have h1 : ∀ e, signRowBlock d k l (σ e) s = -signRowBlock d k l e s := fun e => by
    change ((flipSign s e.1.1 s : SignType) : ℝ) = -((e.1.1 s : SignType) : ℝ)
    rw [flipSign, Function.update_self]
    cases e.1.1 s <;> simp
  have h2 : ∀ e, signRowBlock d k l (σ e) t = signRowBlock d k l e t := fun e => by
    change ((flipSign s e.1.1 t : SignType) : ℝ) = ((e.1.1 t : SignType) : ℝ)
    rw [flipSign, Function.update_of_ne hst]
  have h3 := Equiv.sum_comp hσ.toPerm fun e => signRowBlock d k l e s * signRowBlock d k l e t
  simp only [Function.Involutive.coe_toPerm, h1, h2, neg_mul, sum_neg_distrib] at h3
  linarith

/-- The number of the rows of a block in which a given one of the first `d` entries is not zero. -/
theorem sum_signRowBlock_mul_self {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (i : Fin d) :
    ∑ e, signRowBlock d k l e (Sum.inl i) * signRowBlock d k l e (Sum.inl i) =
      2 ^ k * (d - 1).choose (l - 1) * d.choose (k - l) := by
  let 𝒯 : Finset (Finset (Fin d ⊕ Fin d)) :=
    (((powersetCard l univ).filter fun T : Finset (Fin d) => i ∈ T) ×ˢ
      powersetCard (k - l) univ).image fun p => p.1.disjSum p.2
  have hmem : ∀ T : Finset (Fin d ⊕ Fin d), T ∈ 𝒯 ↔
      T.card = k ∧ T.toLeft.card = l ∧ Sum.inl i ∈ T := by
    intro T
    simp only [𝒯, mem_image, mem_product, mem_filter, mem_powersetCard, subset_univ, true_and,
      Prod.exists]
    constructor
    · rintro ⟨A, B, ⟨⟨hA, hi⟩, hB⟩, rfl⟩
      rw [card_disjSum, toLeft_disjSum, inl_mem_disjSum]
      exact ⟨by omega, hA, hi⟩
    · rintro ⟨hT, hA, hi⟩
      have := T.card_toLeft_add_card_toRight
      exact ⟨T.toLeft, T.toRight, ⟨⟨hA, mem_toLeft.2 hi⟩, by omega⟩, toLeft_disjSum_toRight⟩
  have h𝒯 : 𝒯.card = (d - 1).choose (l - 1) * d.choose (k - l) := by
    have h1 := card_filter_powersetCard_subset {i} univ l (singleton_subset_iff.2 (mem_univ i))
      (by simpa)
    simp only [singleton_subset_iff, card_singleton, card_univ, Fintype.card_fin] at h1
    rw [card_image_of_injective, card_product, h1, card_powersetCard, card_univ, Fintype.card_fin]
    rintro ⟨A, B⟩ ⟨A', B'⟩ h
    have h1 := congrArg toLeft h
    have h2 := congrArg toRight h
    simp only [toLeft_disjSum, toRight_disjSum] at h1 h2
    rw [h1, h2]
  have h1 : ∀ e : SignRowBlock d k l, signRowBlock d k l e (Sum.inl i) *
      signRowBlock d k l e (Sum.inl i) = if e.1.1 (Sum.inl i) ≠ 0 then 1 else 0 := fun e => by
    change ((e.1.1 (Sum.inl i) : SignType) : ℝ) * ((e.1.1 (Sum.inl i) : SignType) : ℝ) = _
    cases e.1.1 (Sum.inl i) <;> simp
  rw [sum_congr rfl fun e _ => h1 e, sum_boole, mul_assoc, ← Nat.cast_mul, ← h𝒯]
  have h2 := card_filter_signSupport_mem 𝒯 fun T hT => ((hmem T).1 hT).1
  have h3 : (univ.filter fun e : SignRowBlock d k l => e.1.1 (Sum.inl i) ≠ 0).card =
      (univ.filter fun e : Fin d ⊕ Fin d → SignType => signSupport e ∈ 𝒯).card := by
    refine card_nbij (fun e => e.1.1) ?_ ?_ ?_
    · intro e he
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hmem _).2 ⟨e.1.2, ?_, ?_⟩⟩)
      · refine Eq.trans ?_ e.2
        congr 1
        ext j
        rw [mem_toLeft, mem_signSupport, mem_filter, and_iff_right (mem_univ j)]
      · exact mem_signSupport.2 (mem_filter.1 he).2
    · exact fun e _ e' _ h => Subtype.ext (Subtype.ext h)
    · intro e he
      obtain ⟨he1, he2, he3⟩ := (hmem _).1 (mem_filter.1 he).2
      refine ⟨⟨⟨e, he1⟩, ?_⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_signSupport.1 he3⟩), rfl⟩
      refine Eq.trans ?_ he2
      congr 1
      ext j
      rw [mem_toLeft, mem_signSupport, mem_filter, and_iff_right (mem_univ j)]
  rw [h3, h2]
  push_cast
  rfl

/-- **Orthogonality of the columns** (Proposition 6 of arXiv:math/0606748). For `1 ≤ l ≤ k` the
blocks `E_l` and `F_{k - l}` satisfy
`E_lᵀ E_l = 2 ^ k (d - 1).choose (l - 1) d.choose (k - l) I` and `E_lᵀ F_{k - l} = 0`. These
products do not depend on the order of the rows. For `l = 0` the matrix `E_0` is zero. -/
theorem transpose_mul_signRowBlock {k l : ℕ} (hlk : l ≤ k) :
    (1 ≤ l → (signRowBlock d k l).toCols₁ᵀ * (signRowBlock d k l).toCols₁ =
      (2 ^ k * (d - 1).choose (l - 1) * d.choose (k - l) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (l = 0 → (signRowBlock d k l).toCols₁ = 0) ∧
    (signRowBlock d k l).toCols₁ᵀ * (signRowBlock d k l).toCols₂ = 0 := by
  refine ⟨fun hl => ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [mul_one]
      exact sum_signRowBlock_mul_self hl hlk i
    · rw [mul_zero]
      exact sum_signRowBlock_mul_of_ne fun h' => h (Sum.inl_injective h').symm
  · rintro rfl
    ext e i
    have h := (filter_eq_empty_iff.1 (card_eq_zero.1 e.2)) (mem_univ i)
    change ((e.1.1 (Sum.inl i) : SignType) : ℝ) = 0
    rw [not_not.1 h, SignType.coe_zero]
  · ext i j
    rw [Matrix.mul_apply]
    exact sum_signRowBlock_mul_of_ne (by simp)

end TopComb.Polytopes

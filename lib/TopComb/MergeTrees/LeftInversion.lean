module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The left inversion vector of a permutation

For a permutation `σ` of `{1, …, n}`, J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari,
B. Mallery, *From trees to barcodes and back again II*, arXiv:2107.11212, Definition 3.1, set
`l_i(σ) = #{j ≤ i | σ(j) ≥ σ(i)}`, and the tree realization number of a barcode of permutation
type `σ` is `R(σ) = ∏ l_i(σ)` (Lemma 3.4). Positions and values are `0`-indexed here: position
`i : Fin n` is the paper's `i + 1`.

* `leftInv σ i`: the entry `l_i(σ)`, with `1 ≤ leftInv σ i ≤ i + 1`.
* `permRealization σ = ∏ i, leftInv σ i`: the function `R : S_n → ℕ` after Lemma 3.4.
* `insertLast j τ`: the map `κ^j` of the proof of Theorem 4.1, which inserts the value `j` at the
  last position and shifts the values `≥ j` of `τ` up by one. `insertLastEquiv` shows that
  `(j, τ) ↦ κ^j(τ)` is a bijection `Fin (n + 1) × S_n ≃ S_{n+1}`.
* `leftInv_insertLast_castSucc`, `leftInv_insertLast_last`: the left inversion vector of `κ^j(τ)`
  is that of `τ` followed by `n + 1 - j`; hence `R(κ^j(τ)) = (n + 1 - j) R(τ)`
  (`permRealization_insertLast`).
* `lehmerEquiv`, `leftInv_bijOn`: the left inversion vector is a bijection from `S_n` onto
  `[1] × [2] × ⋯ × [n]` (the observation before Lemma 3.4 of arXiv:2107.11212).
* `leftInv_swap_zero_two`: Example 3.2, `l(σ) = (1, 2, 3, 1)` for `σ = [3 2 1 4]`.
-/

@[expose] public section

open Finset Equiv
open scoped Nat

namespace TopComb.MergeTrees

variable {n : ℕ}

/-- The left inversion vector of a permutation ([CDGHKM] Definition 3.1, arXiv:2107.11212):
`l_i(σ) = #{j ≤ i | σ(j) ≥ σ(i)}`. -/
def leftInv (σ : Perm (Fin n)) (i : Fin n) : ℕ := #{j | j ≤ i ∧ σ i ≤ σ j}

lemma one_le_leftInv (σ : Perm (Fin n)) (i : Fin n) : 1 ≤ leftInv σ i :=
  card_pos.2 ⟨i, by simp⟩

lemma leftInv_le (σ : Perm (Fin n)) (i : Fin n) : leftInv σ i ≤ i + 1 :=
  calc leftInv σ i ≤ #(Iic i) := card_le_card fun j hj => by simp only [mem_filter] at hj; simpa
    using hj.2.1
    _ = i + 1 := Fin.card_Iic i

/-- The tree realization number of a permutation, `R(σ) = ∏ l_i(σ)` ([CDGHKM] Lemma 3.4,
arXiv:2107.11212). -/
def permRealization (σ : Perm (Fin n)) : ℕ := ∏ i, leftInv σ i

lemma permRealization_pos (σ : Perm (Fin n)) : 0 < permRealization σ :=
  prod_pos fun i _ => one_le_leftInv σ i

/-- The map `κ^j : S_n → S_{n+1}` of the proof of [CDGHKM] Theorem 4.1 (arXiv:2107.11212): the
last position is sent to `j`, and position `i` to `τ(i)` if `τ(i) < j` and to `τ(i) + 1`
otherwise. -/
def insertLast (j : Fin (n + 1)) (τ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  ((finSuccEquiv' (Fin.last n)).trans (optionCongr τ)).trans (finSuccEquiv' j).symm

@[simp] lemma insertLast_last (j : Fin (n + 1)) (τ : Perm (Fin n)) :
    insertLast j τ (Fin.last n) = j := by
  simp [insertLast, finSuccEquiv'_at]

@[simp] lemma insertLast_castSucc (j : Fin (n + 1)) (τ : Perm (Fin n)) (i : Fin n) :
    insertLast j τ i.castSucc = j.succAbove (τ i) := by
  simp [insertLast, finSuccEquiv'_last_apply_castSucc, finSuccEquiv'_symm_some]

lemma insertLast_injective :
    Function.Injective fun p : Fin (n + 1) × Perm (Fin n) => insertLast p.1 p.2 := by
  rintro ⟨j, τ⟩ ⟨j', τ'⟩ h
  simp only at h
  have hj : j = j' := by simpa using congrArg (fun σ : Perm (Fin (n + 1)) => σ (Fin.last n)) h
  subst hj
  refine Prod.ext rfl (Equiv.ext fun i => ?_)
  simpa [Fin.succAbove_right_inj] using congrArg (fun σ : Perm (Fin (n + 1)) => σ i.castSucc) h

/-- The maps `κ^j` together form a bijection `Fin (n + 1) × S_n ≃ S_{n+1}`. -/
noncomputable def insertLastEquiv : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨insertLast_injective, by simp [Fintype.card_perm, Nat.factorial_succ]⟩)

@[simp] lemma insertLastEquiv_apply (p : Fin (n + 1) × Perm (Fin n)) :
    insertLastEquiv p = insertLast p.1 p.2 := rfl

/-- A sum over `S_{n+1}` as a double sum over `Fin (n + 1)` and `S_n`. -/
lemma sum_perm_succ {M : Type*} [AddCommMonoid M] (f : Perm (Fin (n + 1)) → M) :
    ∑ σ, f σ = ∑ j, ∑ τ, f (insertLast j τ) := by
  rw [← Fintype.sum_prod_type', ← insertLastEquiv.sum_comp]
  rfl

lemma leftInv_insertLast_castSucc (j : Fin (n + 1)) (τ : Perm (Fin n)) (i : Fin n) :
    leftInv (insertLast j τ) i.castSucc = leftInv τ i := by
  unfold leftInv
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp [Fin.succAbove_le_succAbove_iff, (Fin.castSucc_lt_last i).not_ge]

lemma leftInv_insertLast_last (j : Fin (n + 1)) (τ : Perm (Fin n)) :
    leftInv (insertLast j τ) (Fin.last n) = n + 1 - j := by
  unfold leftInv
  simp only [insertLast_last, Fin.le_last, true_and]
  rw [card_filter, Equiv.sum_comp (insertLast j τ) (fun y => if j ≤ y then 1 else 0), ← card_filter,
    ← Fin.card_Ici j]
  congr 1
  ext y
  simp

lemma permRealization_insertLast (j : Fin (n + 1)) (τ : Perm (Fin n)) :
    permRealization (insertLast j τ) = (n + 1 - j) * permRealization τ := by
  unfold permRealization
  rw [Fin.prod_univ_castSucc]
  simp [leftInv_insertLast_castSucc, leftInv_insertLast_last, mul_comm]

/-- A sum over `j : Fin (n + 1)` of a function of `n + 1 - j` is a sum over `{1, …, n + 1}`. -/
lemma sum_fin_sub {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ j : Fin (n + 1), g (n + 1 - j) = ∑ a ∈ range (n + 1), g (a + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => g (n + 1 - j)),
    ← sum_range_reflect (fun a => g (a + 1))]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  congr 1
  omega

/-- The left inversion vector determines the permutation. -/
theorem leftInv_injective : ∀ {n : ℕ}, Function.Injective (leftInv : Perm (Fin n) → Fin n → ℕ)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | n + 1 => by
    intro σ σ' h
    obtain ⟨⟨j, τ⟩, rfl⟩ := insertLastEquiv.surjective σ
    obtain ⟨⟨j', τ'⟩, rfl⟩ := insertLastEquiv.surjective σ'
    simp only [insertLastEquiv_apply] at h ⊢
    have hl := congrFun h (Fin.last n)
    rw [leftInv_insertLast_last, leftInv_insertLast_last] at hl
    have hj : j = j' := Fin.ext (by omega)
    subst hj
    have : τ = τ' := leftInv_injective (funext fun i => by
      simpa [leftInv_insertLast_castSucc] using congrFun h i.castSucc)
    rw [this]

/-- The left inversion vector, shifted to start at `0`, as an element of
`∏ i, Fin (i + 1)`. -/
def lehmerCode (σ : Perm (Fin n)) (i : Fin n) : Fin (i + 1) :=
  ⟨leftInv σ i - 1, by have := leftInv_le σ i; have := one_le_leftInv σ i; omega⟩

lemma lehmerCode_injective : Function.Injective (lehmerCode : Perm (Fin n) → _) :=
  fun σ τ h => leftInv_injective <| funext fun i => by
    have h' := congrArg Fin.val (congrFun h i)
    simp only [lehmerCode] at h'
    have := one_le_leftInv σ i
    have := one_le_leftInv τ i
    omega

lemma card_lehmer : Fintype.card ((i : Fin n) → Fin (i + 1)) = n ! := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), prod_range_add_one_eq_factorial]

/-- The left inversion vector is a bijection `S_n ≃ [1] × ⋯ × [n]` ([CDGHKM], before Lemma 3.4,
arXiv:2107.11212); here the entries are shifted to start at `0`. -/
noncomputable def lehmerEquiv : Perm (Fin n) ≃ ((i : Fin n) → Fin (i + 1)) :=
  Equiv.ofBijective lehmerCode ((Fintype.bijective_iff_injective_and_card _).2
    ⟨lehmerCode_injective, by rw [card_lehmer, Fintype.card_perm, Fintype.card_fin]⟩)

lemma lehmerEquiv_apply_val (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerEquiv σ i : ℕ) + 1 = leftInv σ i := by
  have := one_le_leftInv σ i
  simp only [lehmerEquiv, Equiv.ofBijective_apply, lehmerCode]
  omega

/-- The left inversion vector is a bijection from `S_n` onto `[1] × [2] × ⋯ × [n]`, where
`[k] = {1, …, k}` ([CDGHKM], before Lemma 3.4, arXiv:2107.11212). -/
theorem leftInv_bijOn :
    Set.BijOn (leftInv : Perm (Fin n) → Fin n → ℕ) Set.univ
      {v | ∀ i : Fin n, v i ∈ Set.Icc 1 ((i : ℕ) + 1)} := by
  refine ⟨fun σ _ i => ⟨one_le_leftInv σ i, leftInv_le σ i⟩, leftInv_injective.injOn,
    fun v hv => ?_⟩
  refine ⟨lehmerEquiv.symm fun i => ⟨v i - 1, by have := (hv i).2; omega⟩, trivial,
    funext fun i => ?_⟩
  rw [← lehmerEquiv_apply_val, Equiv.apply_symm_apply]
  have := (hv i).1
  simp only
  omega

/-- [CDGHKM] Example 3.2 (arXiv:2107.11212): the permutation `[3 2 1 4]` (here `0`-indexed, the
transposition of `0` and `2`) has left inversion vector `(1, 2, 3, 1)`. -/
theorem leftInv_swap_zero_two : leftInv (swap (0 : Fin 4) 2) = ![1, 2, 3, 1] := by
  decide

end TopComb.MergeTrees

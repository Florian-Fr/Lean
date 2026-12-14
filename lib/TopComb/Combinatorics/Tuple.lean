module

public import TopComb.Basic.Action
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Combinatorics of the dimension tuple (Blueprint (`papers/2612.02152/docs/blueprint.md`) §2)

For a dimension tuple `dd : Fin r → ℕ` with smallest entry `k₁ = k1 dd` we define the number
`s dd` of entries different from `k₁` and the balanced replacement
`dhat dd i = min (dd i) (k₁ + 1)`. We prove:

* basic facts about `k1`;
* Lemma 2.1 (`sum_dhat`): `∑ᵢ dhat dd i = r k₁ + s`;
* Lemma 2.2 (`lower`, `sum_lower`, `lower_le_dhat`, `lower_le_k1`): lowering `dhat` to a balanced
  nondecreasing tuple with prescribed sum;
* the relation `Fits` ("fitting") with its invariance and monotonicity;
* Lemma 2.3 (`fits_iff_of_balanced`) and Lemma 2.4 (`Fits.card_large_le`).

Indices are `0`-based: the blueprint's index `i ∈ [r]` is `i - 1 : Fin r`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r : ℕ}

/-! ### Permutations mapping one finset into another -/

/-- There is a permutation mapping `B` into `C` iff `#B ≤ #C`. -/
theorem exists_perm_mapsTo_iff {α : Type*} [Fintype α] {B C : Finset α} :
    (∃ π : Equiv.Perm α, ∀ i ∈ B, π i ∈ C) ↔ #B ≤ #C := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    exact card_le_card_of_injOn π (fun i hi => hπ i hi) π.injective.injOn
  · intro h
    obtain ⟨emb⟩ : Nonempty (B ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h)
    let f : α → α := fun i => if hi : i ∈ B then (emb ⟨i, hi⟩ : α) else i
    have hf : ∀ i (hi : i ∈ B), f i = emb ⟨i, hi⟩ := fun i hi => by simp [f, hi]
    obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := (univ : Finset α))
      (s := (B : Set α)) (f := f) (by simp) (fun _ _ => mem_coe.2 (mem_univ _)) (by
        intro i hi j hj hij
        rw [mem_coe] at hi hj
        rw [hf i hi, hf j hj] at hij
        exact congrArg Subtype.val (emb.injective (Subtype.ext hij)))
    refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), fun i hi => ?_⟩
    have := hg i (mem_coe.2 hi)
    simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, this, hf i hi]
    exact (emb ⟨i, hi⟩).2

/-- `#{i : Fin r | m ≤ i} = r - m`. -/
theorem card_filter_le_val (m : ℕ) : #{i : Fin r | m ≤ (i : ℕ)} = r - m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun i : Fin r => (i : ℕ) < m)
  rw [Fin.card_filter_val_lt] at h
  simp only [not_lt, card_univ, Fintype.card_fin] at h
  omega

/-! ### Fitting -/

/-- A size vector `a` *fits* `e` if `a i ≤ e (π i) + 1` for some permutation `π`
(Blueprint §2, Definition (fitting)). -/
def Fits (a e : Fin r → ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin r), ∀ i, a i ≤ e (π i) + 1

/-- Fitting is monotone: decreasing `a` or increasing `e` preserves it (Blueprint §2). -/
theorem Fits.mono {a a' e e' : Fin r → ℕ} (h : Fits a e) (ha : a' ≤ a) (he : e ≤ e') :
    Fits a' e' := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, fun i => (ha i).trans ((hπ i).trans (Nat.add_le_add_right (he (π i)) 1))⟩

theorem Fits.tupAct_left {a e : Fin r → ℕ} (h : Fits a e) (σ : Equiv.Perm (Fin r)) :
    Fits (tupAct σ a) e := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π * σ.symm, fun i => by simpa using hπ (σ.symm i)⟩

theorem Fits.tupAct_right {a e : Fin r → ℕ} (h : Fits a e) (σ : Equiv.Perm (Fin r)) :
    Fits a (tupAct σ e) := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨σ * π, fun i => by simpa using hπ i⟩

/-- Fitting is invariant under permuting the size vector (Blueprint §2). -/
@[simp] theorem fits_tupAct_left_iff {a e : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) :
    Fits (tupAct σ a) e ↔ Fits a e :=
  ⟨fun h => by simpa using h.tupAct_left σ.symm, fun h => h.tupAct_left σ⟩

/-- Fitting is invariant under permuting the target vector (Blueprint §2). -/
@[simp] theorem fits_tupAct_right_iff {a e : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) :
    Fits a (tupAct σ e) ↔ Fits a e :=
  ⟨fun h => by simpa using h.tupAct_right σ.symm, fun h => h.tupAct_right σ⟩

/-- **Lemma 2.3** (fitting a balanced tuple). If every entry of `e` is `k` or `k + 1`, then `a`
fits `e` iff `a i ≤ k + 2` for all `i` and at most `#{i | e i = k + 1}` entries of `a` equal
`k + 2`. -/
theorem fits_iff_of_balanced {a e : Fin r → ℕ} {k : ℕ} (he : ∀ i, e i = k ∨ e i = k + 1) :
    Fits a e ↔ (∀ i, a i ≤ k + 2) ∧ #{i | a i = k + 2} ≤ #{i | e i = k + 1} := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨fun i => ?_, exists_perm_mapsTo_iff.1 ⟨π, fun i hi => ?_⟩⟩
    · have := hπ i
      rcases he (π i) with h | h <;> omega
    · rw [mem_filter] at hi ⊢
      have := hπ i
      exact ⟨mem_univ _, by rcases he (π i) with h | h <;> omega⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨π, hπ⟩ := exists_perm_mapsTo_iff.2 h2
    refine ⟨π, fun i => ?_⟩
    by_cases hi : a i = k + 2
    · have := (mem_filter.1 (hπ i (mem_filter.2 ⟨mem_univ _, hi⟩))).2
      omega
    · have := h1 i
      rcases he (π i) with h | h <;> omega

/-- In Lemma 2.3, if `e` has `t` entries equal to `k`, it has `r - t` entries equal to `k + 1`. -/
theorem card_eq_succ_of_balanced {e : Fin r → ℕ} {k : ℕ} (he : ∀ i, e i = k ∨ e i = k + 1) :
    #{i | e i = k + 1} = r - #{i | e i = k} := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun i => e i = k)
  have : (univ.filter fun i => ¬e i = k) = univ.filter fun i => e i = k + 1 :=
    filter_congr fun i _ => by rcases he i with h | h <;> omega
  rw [this, card_univ, Fintype.card_fin] at h
  omega

/-- **Lemma 2.4** (few large blocks). If `e i ≤ k` for at least `n` indices and `a` fits `e`,
then at most `r - n` entries of `a` are `≥ k + 2`. -/
theorem Fits.card_large_le {a e : Fin r → ℕ} {k n : ℕ} (h : Fits a e)
    (hn : n ≤ #{i | e i ≤ k}) : #{i | k + 2 ≤ a i} ≤ r - n := by
  obtain ⟨π, hπ⟩ := h
  have h1 : #{i | k + 2 ≤ a i} ≤ #{i | ¬e i ≤ k} :=
    exists_perm_mapsTo_iff.1 ⟨π, fun i hi => by
      rw [mem_filter] at hi ⊢
      have := hπ i
      exact ⟨mem_univ _, by omega⟩⟩
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun i => e i ≤ k)
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-! ### The smallest entry `k₁` -/

section K1

variable {dd : Fin r → ℕ}

theorem k1_le (dd : Fin r → ℕ) (i : Fin r) : k1 dd ≤ dd i :=
  ciInf_le' dd i

theorem le_k1_iff (i : Fin r) {m : ℕ} : m ≤ k1 dd ↔ ∀ j, m ≤ dd j := by
  have : Nonempty (Fin r) := ⟨i⟩
  exact le_ciInf_iff'

/-- `dd i = k₁` iff `dd i` is a smallest entry. -/
theorem eq_k1_iff (i : Fin r) : dd i = k1 dd ↔ ∀ j, dd i ≤ dd j := by
  rw [← le_k1_iff i]
  exact ⟨fun h => h.le, fun h => le_antisymm h (k1_le dd i)⟩

theorem exists_eq_k1 (hr : 0 < r) (dd : Fin r → ℕ) : ∃ i, dd i = k1 dd := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact ciInf_mem dd

/-- For a nondecreasing tuple, `k₁ = d₁`. -/
theorem k1_eq_of_monotone (hdd : Monotone dd) (hr : 0 < r) : k1 dd = dd ⟨0, hr⟩ :=
  ((eq_k1_iff _).2 fun _ => hdd (Fin.le_iff_val_le_val.2 (Nat.zero_le _))).symm

end K1

/-! ### `s` and `dhat` (Lemma 2.1) -/

/-- `s = r - n₁`: the number of entries of `dd` different from `k₁` (Blueprint §2). -/
def s (dd : Fin r → ℕ) : ℕ :=
  #{i | dd i ≠ k1 dd}

/-- The balanced replacement `d̂ᵢ = min (dᵢ, d₁ + 1)` (Blueprint §2). -/
def dhat (dd : Fin r → ℕ) (i : Fin r) : ℕ :=
  min (dd i) (k1 dd + 1)

section Dhat

variable {dd : Fin r → ℕ}

/-- `n₁ + s = r`, where `n₁ = #{i | dd i = k₁}`. -/
theorem card_eq_k1_add_s (dd : Fin r → ℕ) : #{i | dd i = k1 dd} + s dd = r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun i => dd i = k1 dd)
  rwa [card_univ, Fintype.card_fin] at h

theorem s_le (dd : Fin r → ℕ) : s dd ≤ r := by
  have := card_eq_k1_add_s dd
  omega

theorem s_lt (hr : 0 < r) (dd : Fin r → ℕ) : s dd < r := by
  obtain ⟨i, hi⟩ := exists_eq_k1 hr dd
  have h1 : 0 < #{i | dd i = k1 dd} := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have := card_eq_k1_add_s dd
  omega

theorem dhat_of_eq {i : Fin r} (h : dd i = k1 dd) : dhat dd i = k1 dd := by
  simp [dhat, h]

theorem dhat_of_ne {i : Fin r} (h : dd i ≠ k1 dd) : dhat dd i = k1 dd + 1 := by
  have := k1_le dd i
  simp only [dhat]
  omega

theorem dhat_eq (dd : Fin r → ℕ) (i : Fin r) :
    dhat dd i = k1 dd + if dd i ≠ k1 dd then 1 else 0 := by
  by_cases h : dd i = k1 dd
  · simp [dhat_of_eq h, h]
  · simp [dhat_of_ne h, h]

theorem k1_le_dhat (dd : Fin r → ℕ) (i : Fin r) : k1 dd ≤ dhat dd i := by
  rw [dhat_eq]
  omega

theorem dhat_le_succ_k1 (dd : Fin r → ℕ) (i : Fin r) : dhat dd i ≤ k1 dd + 1 :=
  min_le_right _ _

theorem dhat_le (dd : Fin r → ℕ) (i : Fin r) : dhat dd i ≤ dd i :=
  min_le_left _ _

/-- **Lemma 2.1** (balanced replacement): `∑ᵢ d̂ᵢ = r k₁ + s`. No monotonicity is needed. -/
theorem sum_dhat (dd : Fin r → ℕ) : ∑ i, dhat dd i = r * k1 dd + s dd := by
  simp only [dhat_eq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_boole, s, Nat.cast_id]

/-- For a nondecreasing tuple, the indices with `dd i = k₁` are exactly the first `n₁ = r - s`
ones (Blueprint Lemma 2.1, `0`-based). -/
theorem eq_k1_iff_lt (hdd : Monotone dd) (i : Fin r) : dd i = k1 dd ↔ (i : ℕ) < r - s dd := by
  have hn := card_eq_k1_add_s dd
  constructor
  · intro h
    have : #{j : Fin r | (j : ℕ) < i + 1} ≤ #{j | dd j = k1 dd} := by
      refine card_le_card fun j hj => ?_
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, le_antisymm ?_ (k1_le dd j)⟩
      exact h ▸ hdd (Fin.le_iff_val_le_val.2 (by omega))
    rw [Fin.card_filter_val_lt] at this
    omega
  · intro hi
    by_contra h
    have : #{j : Fin r | (i : ℕ) ≤ j} ≤ s dd := by
      refine card_le_card fun j hj => ?_
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, fun hj' => h (le_antisymm ?_ (k1_le dd i))⟩
      exact hj' ▸ hdd (Fin.le_iff_val_le_val.2 hj.2)
    rw [card_filter_le_val] at this
    omega

/-- **Lemma 2.1**, pointwise: for nondecreasing `dd`, `d̂ᵢ = k₁` for the first `n₁ = r - s`
indices and `d̂ᵢ = k₁ + 1` for the others (`0`-based). -/
theorem dhat_eq_of_monotone (hdd : Monotone dd) (i : Fin r) :
    dhat dd i = if (i : ℕ) < r - s dd then k1 dd else k1 dd + 1 := by
  by_cases h : dd i = k1 dd
  · simp [dhat_of_eq h, (eq_k1_iff_lt hdd i).1 h]
  · simp [dhat_of_ne h, mt (eq_k1_iff_lt hdd i).2 h]

end Dhat

/-! ### Lowering (Lemma 2.2) -/

/-- The balanced nondecreasing tuple with sum `T` of Blueprint Lemma 2.2, `0`-based: with
`T = r q + ρ`, `0 ≤ ρ < r`, the entry at `i` is `q + 1` if `r - ρ ≤ i` and `q` otherwise. -/
def lower (r T : ℕ) (i : Fin r) : ℕ :=
  T / r + if r - T % r ≤ (i : ℕ) then 1 else 0

section Lower

variable {T : ℕ}

theorem lower_monotone (r T : ℕ) : Monotone (lower r T) := by
  intro i j hij
  have : (i : ℕ) ≤ j := hij
  simp only [lower]
  split_ifs <;> omega

/-- `lower r T` is balanced: every entry is `T / r` or `T / r + 1`. -/
theorem lower_eq_or (r T : ℕ) (i : Fin r) : lower r T i = T / r ∨ lower r T i = T / r + 1 := by
  simp only [lower]
  split_ifs <;> simp

theorem lower_le_lower_add_one (r T : ℕ) (i j : Fin r) : lower r T i ≤ lower r T j + 1 := by
  rcases lower_eq_or r T i with h | h <;> rcases lower_eq_or r T j with h' | h' <;> omega

/-- **Lemma 2.2** (lowering), the sum: `∑ᵢ d'ᵢ = T`. -/
theorem sum_lower (hr : 0 < r) (T : ℕ) : ∑ i, lower r T i = T := by
  simp only [lower, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_boole, Nat.cast_id, card_filter_le_val]
  have h1 := Nat.mod_lt T hr
  have h2 := Nat.div_add_mod T r
  omega

/-- The key inequalities behind Lemma 2.2: `q ≤ k₁`, and if `q = k₁` then `ρ ≤ s`. -/
theorem lower_aux {dd : Fin r → ℕ} (hr : 0 < r) (hT : T ≤ ∑ i, dhat dd i) :
    T / r ≤ k1 dd ∧ (T / r = k1 dd → T % r ≤ s dd) := by
  rw [sum_dhat] at hT
  have h1 := Nat.div_add_mod T r
  have h2 := s_lt hr dd
  have hq : T / r ≤ k1 dd := by
    by_contra h
    have : r * (k1 dd + 1) ≤ r * (T / r) := Nat.mul_le_mul_left r (by omega)
    rw [mul_add, mul_one] at this
    omega
  refine ⟨hq, fun h => ?_⟩
  rw [h] at h1
  omega

/-- **Lemma 2.2** (lowering): `d' ≤ d̂` pointwise, for nondecreasing `dd`. -/
theorem lower_le_dhat {dd : Fin r → ℕ} (hdd : Monotone dd) (hr : 0 < r)
    (hT : T ≤ ∑ i, dhat dd i) (i : Fin r) : lower r T i ≤ dhat dd i := by
  obtain ⟨hq, hρ⟩ := lower_aux hr hT
  have h1 := k1_le_dhat dd i
  rcases Nat.lt_or_eq_of_le hq with hlt | heq
  · rcases lower_eq_or r T i with h | h <;> omega
  · have := hρ heq
    by_cases hi : dd i = k1 dd
    · have := (eq_k1_iff_lt hdd i).1 hi
      simp only [lower]
      split_ifs <;> omega
    · rw [dhat_of_ne hi]
      rcases lower_eq_or r T i with h | h <;> omega

/-- **Lemma 2.2** (lowering), last claim: `d'ᵢ ≤ k₁` whenever `dᵢ = k₁`. -/
theorem lower_le_k1 {dd : Fin r → ℕ} (hdd : Monotone dd) (hr : 0 < r)
    (hT : T ≤ ∑ i, dhat dd i) {i : Fin r} (hi : dd i = k1 dd) : lower r T i ≤ k1 dd := by
  have := lower_le_dhat hdd hr hT i
  rwa [dhat_of_eq hi] at this

end Lower

end TopComb

end

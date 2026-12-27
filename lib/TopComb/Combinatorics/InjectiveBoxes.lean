module

public import TopComb.Combinatorics.DenseBoxes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boxes with distinct entries in sparse sets of tuples

Let `A` be a set of at least `ε n ^ k` of the `k`-tuples of elements of a set with `n` elements. A
`k × t` array spans a box in `A` if each of its transversals belongs to `A`
(`TopComb.boxArrays`). Its rows can have repeated entries. Here the arrays with distinct entries in
each row are counted, for densities `ε` that can tend to `0` as `n` grows.

* `TopComb.pow_div_le_card_injective_boxArrays`: **the supersaturation theorem of Erdős and
  Simonovits** for tuples, with explicit constants. If `ε ^ (t ^ (k - 1)) n` is larger than a
  constant that depends on `k` and `t` only, then at least `c ε ^ (t ^ k) n ^ (k t)` arrays with
  distinct entries in each row span a box in `A`. The constant is `c = 1 / boxConstant k t`.

The range of `ε` is `ε ≥ C n ^ (-1 / t ^ (k - 1))`, as in the theorem of Erdős and Simonovits. The
proof is by induction on `k`. For a row `x` with distinct entries let `B x` be the set of the
`(k - 1)`-tuples `w` such that `(x j, w) ∈ A` for all `j`. By convexity the average density of the
sets `B x` is at least `(ε / 2) ^ t`. The induction hypothesis is applied to those sets `B x` whose
density is at least half of this number.

## References

* P. Erdős, M. Simonovits, *Supersaturated graphs and hypergraphs*, Combinatorica 3 (1983),
  181–192.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.2.2.
-/

@[expose] public section

open Finset

namespace TopComb

/-- The constant `2 ^ ((t + 1) (1 + t + ⋯ + t ^ (k - 1)))` in the lower bound for the number of
boxes. -/
def boxConstant (k t : ℕ) : ℕ := 2 ^ ((t + 1) * ∑ i ∈ range k, t ^ i)

@[simp] theorem boxConstant_zero (t : ℕ) : boxConstant 0 t = 1 := by simp [boxConstant]

theorem boxConstant_succ (k t : ℕ) :
    boxConstant (k + 1) t = boxConstant k t * 2 ^ ((t + 1) * t ^ k) := by
  rw [boxConstant, sum_range_succ, mul_add, pow_add, boxConstant]

theorem boxConstant_pos (k t : ℕ) : 0 < boxConstant k t := by unfold boxConstant; positivity

theorem boxConstant_mono (t : ℕ) : Monotone (boxConstant · t) := by
  intro j k hjk
  exact Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_subset_range.2 hjk)))

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]

/-- The number of arrays with distinct entries in each row that span a box, for tuples indexed by
`Fin k`. -/
private theorem pow_div_le_card_injective_fin {t : ℕ} (ht : 0 < t) (hn : 0 < Fintype.card V) :
    ∀ (k : ℕ) (A : Finset (Fin k → V)) {ε : ℝ}, 0 ≤ ε →
      (∀ j < k, 2 * t * (boxConstant j t : ℝ) ≤ ε ^ t ^ j * Fintype.card V) →
      ε * (Fintype.card V : ℝ) ^ k ≤ #A →
      ε ^ t ^ k / boxConstant k t * (Fintype.card V : ℝ) ^ (k * t) ≤
        #{v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  intro k
  induction k with
  | zero =>
    intro A ε hε _ hA
    refine le_trans (by simpa using hA) (Nat.cast_le.2 ?_)
    refine card_le_card_of_injOn (fun _ i => i.elim0) (fun a ha => ?_)
      fun a _ b _ _ => Subsingleton.elim a b
    exact mem_coe.2 (mem_filter.2 ⟨mem_boxArrays.2 fun g => by convert mem_coe.1 ha,
      fun i => i.elim0⟩)
  | succ k ih =>
    intro A ε hε hlarge hA
    let D : (Fin k → V) → Finset V := fun w => {a | (Fin.cons a w : Fin (k + 1) → V) ∈ A}
    let B : (Fin t → V) → Finset (Fin k → V) := fun x =>
      {w | ∀ j, (Fin.cons (x j) w : Fin (k + 1) → V) ∈ A}
    let S : Finset (Fin t → V) := {x | Function.Injective x}
    -- the sets `D w` partition `A`
    have h1 : ∑ w, #(D w) = #A := by
      rw [← card_sigma]
      refine card_nbij' (fun p => Fin.cons p.2 p.1) (fun v => ⟨Fin.tail v, v 0⟩) ?_ ?_ ?_ ?_
      · rintro ⟨w, a⟩ h
        simpa [D] using h
      · intro v hv
        simpa [D] using hv
      · rintro ⟨w, a⟩ -
        simp
      · intro v _
        simp
    have h2 : ∑ x ∈ S, #(B x) = ∑ w, (#(D w)).descFactorial t := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S)
        (t := (univ : Finset (Fin k → V)))
        fun x w => ∀ j, (Fin.cons (x j) w : Fin (k + 1) → V) ∈ A
      refine this.trans (sum_congr rfl fun w _ => ?_)
      have h : Fintype.card (Fin t ↪ D w) = (#(D w)).descFactorial t := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
      rw [← h, ← card_univ]
      refine card_bij' (fun x hx => ⟨fun j => ⟨x j, ?_⟩, fun i j hij => ?_⟩)
        (fun e _ j => (e j : V)) ?_ ?_ ?_ ?_
      · simpa [D] using (mem_filter.1 hx).2 j
      · exact (mem_filter.1 (mem_filter.1 hx).1).2 (congrArg Subtype.val hij)
      · intro x _
        exact mem_univ _
      · intro e _
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Subtype.val_injective.comp e.injective⟩,
          fun j => ?_⟩
        have := (mem_filter.1 (e j).2).2
        simpa using this
      · intro x _
        rfl
      · intro e _
        rfl
    have h3 : ∑ x ∈ S, #{v ∈ boxArrays (B x) t | ∀ i, Function.Injective (v i)} =
        #{v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} := by
      rw [← card_sigma]
      refine card_nbij' (fun p => Fin.cons p.1 p.2) (fun v => ⟨v 0, Fin.tail v⟩) ?_ ?_ ?_ ?_
      · rintro ⟨x, w⟩ h
        obtain ⟨hx, h⟩ := mem_sigma.1 (mem_coe.1 h)
        obtain ⟨h, hw⟩ := mem_filter.1 h
        have h' : ∀ g : Fin k → Fin t, ∀ j,
            (Fin.cons (x j) (fun i => w i (g i)) : Fin (k + 1) → V) ∈ A := by simpa [B] using h
        refine mem_coe.2 (mem_filter.2 ⟨mem_boxArrays.2 fun g => ?_, fun i => ?_⟩)
        · convert h' (Fin.tail g) (g 0) using 1
          ext i
          refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using (mem_filter.1 hx).2
          · simpa using hw i
      · intro v hv
        obtain ⟨hv, hvi⟩ := mem_filter.1 (mem_coe.1 hv)
        have hv' := mem_boxArrays.1 hv
        refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hvi 0⟩,
          mem_filter.2 ⟨mem_boxArrays.2 fun g => ?_, fun i => hvi i.succ⟩⟩)
        refine mem_filter.2 ⟨mem_univ _, fun j => ?_⟩
        convert hv' (Fin.cons j g) using 1
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
      · rintro ⟨x, w⟩ -
        simp
      · intro v _
        simp
    -- the average density of the sets `B x`
    set θ : ℝ := (ε / 2) ^ t / 2 with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθpow : ∀ j, θ ^ t ^ j = ε ^ t ^ (j + 1) / 2 ^ ((t + 1) * t ^ j) := fun j => by
      rw [hθ, div_pow, div_pow, div_pow, div_div, ← pow_mul, ← pow_mul, ← pow_add, pow_succ' t j,
        add_mul, one_mul]
    have h4 : 2 * θ * (Fintype.card V : ℝ) ^ (k + t) ≤ ∑ x ∈ S, (#(B x) : ℝ) := by
      have h0 := hlarge 0 (Nat.succ_pos k)
      simp only [boxConstant_zero, Nat.cast_one, mul_one, pow_zero, pow_one] at h0
      have h := pow_mul_card_le_sum_pow (univ : Finset (Fin k → V))
        (f := fun w => ((#(D w) - t : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (c := ε / 2 * Fintype.card V) (by positivity) (by
          have h1' : ∑ w, (#(D w) : ℝ) = #A := by exact_mod_cast h1
          have h5 : ∑ w, ((#(D w) : ℝ) - t) ≤ ∑ w, ((#(D w) - t : ℕ) : ℝ) :=
            sum_le_sum fun w _ => by
              rw [sub_le_iff_le_add]
              exact_mod_cast (by omega : #(D w) ≤ #(D w) - t + t)
          refine le_trans ?_ h5
          rw [sum_sub_distrib, h1', sum_const, nsmul_eq_mul]
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast
          have h6 : (t : ℝ) * (Fintype.card V : ℝ) ^ k ≤
              ε * Fintype.card V / 2 * (Fintype.card V : ℝ) ^ k := by
            gcongr
            linarith
          have h7 : ε * (Fintype.card V : ℝ) ^ (k + 1) =
            ε * Fintype.card V * (Fintype.card V : ℝ) ^ k := by ring
          linarith) t
      have h2' : ∑ x ∈ S, (#(B x) : ℝ) = ∑ w, ((#(D w)).descFactorial t : ℝ) := by
        exact_mod_cast h2
      rw [h2']
      refine le_trans (le_of_eq ?_) (h.trans (sum_le_sum fun w _ => ?_))
      · simp only [card_univ, Fintype.card_fun, Fintype.card_fin, hθ]
        push_cast
        ring
      · exact_mod_cast (Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_sub_le_descFactorial (#(D w)) t)
    let δ : (Fin t → V) → ℝ := fun x =>
      if x ∈ S then max (#(B x) / (Fintype.card V : ℝ) ^ k - θ) 0 else 0
    have hδ0 : ∀ x, 0 ≤ δ x := fun x => by
      simp only [δ]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    have h5 := pow_mul_card_le_sum_pow (univ : Finset (Fin t → V)) (f := δ)
      (fun x _ => hδ0 x) (c := θ) hθ0 (by
        have h6 : ∑ x ∈ S, (#(B x) / (Fintype.card V : ℝ) ^ k - θ) ≤ ∑ x, δ x := by
          rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
          refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun x _ => hδ0 x)
          rw [filter_mem_eq_inter, univ_inter]
          refine sum_le_sum fun x hx => ?_
          simp only [δ, hx, ite_true]
          exact le_max_left _ _
        refine le_trans ?_ h6
        rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, le_sub_iff_add_le,
          le_div_iff₀ (by positivity)]
        refine le_trans ?_ h4
        have h7 : (#S : ℝ) ≤ (Fintype.card V : ℝ) ^ t := by
          have := card_le_univ S
          rw [Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
        have h8 : (#(univ : Finset (Fin t → V)) : ℝ) = (Fintype.card V : ℝ) ^ t := by
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast
          rfl
        rw [h8]
        calc _ ≤ (θ * (Fintype.card V : ℝ) ^ t + (Fintype.card V : ℝ) ^ t * θ) *
              (Fintype.card V : ℝ) ^ k := by gcongr
          _ = _ := by ring) (t ^ k)
    have h3' : (#{v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} : ℝ) =
        ∑ x ∈ S, (#{v ∈ boxArrays (B x) t | ∀ i, Function.Injective (v i)} : ℝ) := by
      exact_mod_cast h3.symm
    have h6 : ∀ x ∈ S, δ x ^ t ^ k / boxConstant k t * (Fintype.card V : ℝ) ^ (k * t) ≤
        #{v ∈ boxArrays (B x) t | ∀ i, Function.Injective (v i)} := by
      intro x hx
      by_cases hd : θ ≤ #(B x) / (Fintype.card V : ℝ) ^ k
      · refine le_trans ?_ (ih (B x) (ε := #(B x) / (Fintype.card V : ℝ) ^ k) (by positivity)
          (fun j hj => ?_) (le_of_eq (div_mul_cancel₀ _ (by positivity))))
        · have h7 : δ x ≤ #(B x) / (Fintype.card V : ℝ) ^ k := by
            simp only [δ, hx, ite_true]
            exact max_le (by linarith) (by positivity)
          have := hδ0 x
          gcongr
        · have h7 := hlarge (j + 1) (by omega)
          rw [boxConstant_succ] at h7
          push_cast at h7
          have h8 := hθpow j
          have h9 : 2 * t * (boxConstant j t : ℝ) ≤ θ ^ t ^ j * Fintype.card V := by
            rw [h8, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
          refine h9.trans ?_
          gcongr
      · have h7 : δ x = 0 := by
          simp only [δ, hx, ite_true]
          exact max_eq_right (by linarith)
        rw [h7, zero_pow (pow_pos ht k).ne']
        simp
    have h9 := hθpow k
    have h10 : ∑ x, δ x ^ t ^ k = ∑ x ∈ S, δ x ^ t ^ k := by
      refine (sum_subset (subset_univ S) fun x _ hx => ?_).symm
      simp only [δ, hx, ite_false]
      exact zero_pow (pow_pos ht k).ne'
    rw [h3']
    refine le_trans ?_ (sum_le_sum h6)
    rw [← sum_mul, ← sum_div, ← h10]
    calc ε ^ t ^ (k + 1) / boxConstant (k + 1) t * (Fintype.card V : ℝ) ^ ((k + 1) * t)
        = θ ^ t ^ k * #(univ : Finset (Fin t → V)) / boxConstant k t *
          (Fintype.card V : ℝ) ^ (k * t) := by
          rw [h9, boxConstant_succ]
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast
          have := boxConstant_pos k t
          field_simp
          ring
      _ ≤ _ := by gcongr

/-- **The supersaturation theorem of Erdős and Simonovits** for sets of tuples, with explicit
constants. Let `A` contain at least `ε n ^ k` of the `k`-tuples of elements of a set with `n`
elements, and suppose that `ε ^ (t ^ (k - 1)) n ≥ 2 t boxConstant (k - 1) t`. Then there are at
least `ε ^ (t ^ k) n ^ (k t) / boxConstant k t` arrays with `k` rows of `t` distinct elements all of
whose transversals belong to `A`. -/
theorem pow_div_le_card_injective_boxArrays {t : ℕ} (ht : 0 < t) (A : Finset (ι → V)) {ε : ℝ}
    (hε : 0 ≤ ε) (hA : ε * (Fintype.card V : ℝ) ^ Fintype.card ι ≤ #A)
    (hlarge : 2 * t * (boxConstant (Fintype.card ι - 1) t : ℝ) ≤
      ε ^ t ^ (Fintype.card ι - 1) * Fintype.card V) :
    ε ^ t ^ Fintype.card ι / boxConstant (Fintype.card ι) t *
        (Fintype.card V : ℝ) ^ (Fintype.card ι * t) ≤
      #{v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} := by
  have hc := boxConstant_pos (Fintype.card ι - 1) t
  have hn : 0 < Fintype.card V := by
    by_contra h
    rw [not_lt, Nat.le_zero] at h
    rw [h, Nat.cast_zero, mul_zero] at hlarge
    have : (0 : ℝ) < 2 * t * (boxConstant (Fintype.card ι - 1) t : ℝ) := by positivity
    linarith
  have hε1 : ε ≤ 1 := by
    have h1 : (#A : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card ι := by
      have := card_le_univ A
      rw [Fintype.card_fun] at this
      exact_mod_cast this
    have h2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ Fintype.card ι := by positivity
    exact le_of_mul_le_mul_right (by linarith) h2
  let e := Fintype.equivFin ι
  let A' : Finset (Fin (Fintype.card ι) → V) := {w | w ∘ e ∈ A}
  have h1 : #A ≤ #A' := by
    refine card_le_card_of_injOn (fun v => v ∘ e.symm) (fun v hv => ?_)
      fun v _ w _ h => e.symm.surjective.injective_comp_right h
    simpa [A', Function.comp_assoc] using hv
  refine (pow_div_le_card_injective_fin ht hn _ A' hε (fun j hj => ?_)
    (hA.trans (Nat.cast_le.2 h1))).trans (Nat.cast_le.2 ?_)
  · have hj' : j ≤ Fintype.card ι - 1 := by omega
    calc 2 * t * (boxConstant j t : ℝ) ≤ 2 * t * (boxConstant (Fintype.card ι - 1) t : ℝ) := by
          gcongr
          exact boxConstant_mono t hj'
      _ ≤ _ := hlarge
      _ ≤ _ := by
          gcongr ?_ * _
          exact pow_le_pow_of_le_one hε hε1 (Nat.pow_le_pow_right ht hj')
  · refine card_le_card_of_injOn (fun v => v ∘ e) (fun v hv => ?_)
      fun v _ w _ h => e.surjective.injective_comp_right h
    obtain ⟨hv, hvi⟩ := mem_filter.1 (mem_coe.1 hv)
    have hv' := mem_boxArrays.1 hv
    refine mem_coe.2 (mem_filter.2 ⟨mem_boxArrays.2 fun g => ?_, fun i => hvi (e i)⟩)
    simpa [A', Function.comp_def] using hv' (g ∘ e.symm)

end TopComb

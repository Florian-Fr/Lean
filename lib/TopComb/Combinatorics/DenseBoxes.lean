module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete multipartite boxes in dense sets of tuples

Let `V` be a set with `n` elements, and let `A` be a set of `k`-tuples of elements of `V`, that is,
a `k`-partite `k`-uniform hypergraph with parts of size `n`. A `k × s` array `v` of elements of `V`
spans a *box* in `A` if all `s ^ k` tuples that contain one entry from each row belong to `A`. If
the entries of each row are distinct, then the array is a copy of the complete `k`-partite
hypergraph with parts of size `s`.

* `TopComb.boxArrays`: the arrays that span a box in `A`.
* `TopComb.pow_mul_le_card_boxArrays`: if `A` contains at least `ε n ^ k` tuples, then at least
  `ε ^ (s ^ k) n ^ (k s)` of the arrays span a box in `A`.
* `TopComb.exists_card_injective_boxArrays_ge`: **the supersaturation theorem of Erdős and
  Simonovits** for tuples: if `n` is large, then at least `δ n ^ (k s)` of the arrays span a box in
  `A` and have rows with distinct entries, where `δ > 0` depends only on `ε`, `k` and `s`.
* `TopComb.exists_injective_box`: **the theorem of Erdős** for tuples: if `n` is large, then there
  are sets `U₁, …, U_k ⊆ V` with `s` elements such that `U₁ × ⋯ × U_k ⊆ A`.

The first bound is proved by induction on `k`. For a row `x` let `B x` be the set of `(k-1)`-tuples
`w` such that `(x j, w) ∈ A` for all `j`. By the inequality of power means the sets `B x` contain on
average at least `ε ^ s n ^ (k - 1)` tuples. The induction hypothesis for all sets `B x` and a
second use of the inequality give the bound.

## References

* P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. 2 (1964),
  183–190.
* P. Erdős, M. Simonovits, *Supersaturated graphs and hypergraphs*, Combinatorica 3 (1983),
  181–192.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002, Section 9.2.
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]

/-- The arrays `v` with rows `v i`, `i ∈ ι`, of length `s` such that every tuple that contains one
entry of each row belongs to `A`. -/
def boxArrays (A : Finset (ι → V)) (s : ℕ) : Finset (ι → Fin s → V) :=
  {v | ∀ g : ι → Fin s, (fun i => v i (g i)) ∈ A}

/-- A member of `boxArrays A s` is an array all of whose transversals belong to `A`. -/
@[simp]
theorem mem_boxArrays {A : Finset (ι → V)} {s : ℕ} {v : ι → Fin s → V} :
    v ∈ boxArrays A s ↔ ∀ g : ι → Fin s, (fun i => v i (g i)) ∈ A := by
  simp [boxArrays]

/-- The inequality of power means: if the average of nonnegative numbers is at least `c ≥ 0`, then
the average of their `q`-th powers is at least `c ^ q`. -/
theorem pow_mul_card_le_sum_pow {α : Type*} (S : Finset α) {f : α → ℝ} (hf : ∀ a ∈ S, 0 ≤ f a)
    {c : ℝ} (hc : 0 ≤ c) (h : c * #S ≤ ∑ a ∈ S, f a) (q : ℕ) :
    c ^ q * #S ≤ ∑ a ∈ S, f a ^ q := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hS' : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  rcases q with _ | q
  · simp
  · refine le_trans ?_ (pow_sum_div_card_le_sum_pow hf q)
    rw [le_div_iff₀ (by positivity)]
    calc c ^ (q + 1) * #S * (#S : ℝ) ^ q = (c * #S) ^ (q + 1) := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

/-- The number of arrays that span a box, for tuples indexed by `Fin k`. -/
private theorem pow_mul_le_card_boxArrays_fin [Nonempty V] (s : ℕ) :
    ∀ (k : ℕ) (A : Finset (Fin k → V)) {ε : ℝ}, 0 ≤ ε → ε * (Fintype.card V : ℝ) ^ k ≤ #A →
      ε ^ s ^ k * (Fintype.card V : ℝ) ^ (k * s) ≤ #(boxArrays A s) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  intro k
  induction k with
  | zero =>
    intro A ε hε hA
    refine le_trans (by simpa using hA) (Nat.cast_le.2 ?_)
    refine card_le_card_of_injOn (fun _ i => i.elim0) (fun a ha => ?_)
      fun a _ b _ _ => Subsingleton.elim a b
    exact mem_coe.2 (mem_boxArrays.2 fun g => by convert mem_coe.1 ha)
  | succ k ih =>
    intro A ε hε hA
    let D : (Fin k → V) → Finset V := fun w => {a | (Fin.cons a w : Fin (k + 1) → V) ∈ A}
    let B : (Fin s → V) → Finset (Fin k → V) := fun x =>
      {w | ∀ j, (Fin.cons (x j) w : Fin (k + 1) → V) ∈ A}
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
    have h2 : ∑ x, #(B x) = ∑ w, #(D w) ^ s := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin s → V)))
        (t := (univ : Finset (Fin k → V)))
        fun x w => ∀ j, (Fin.cons (x j) w : Fin (k + 1) → V) ∈ A
      refine this.trans (sum_congr rfl fun w _ => ?_)
      rw [← Fintype.card_piFinset_const]
      congr 1
      ext x
      simp [bipartiteBelow, D, Fintype.mem_piFinset]
    have h3 : ∑ x, #(boxArrays (B x) s) = #(boxArrays A s) := by
      rw [← card_sigma]
      refine card_nbij' (fun p => Fin.cons p.1 p.2) (fun v => ⟨v 0, Fin.tail v⟩) ?_ ?_ ?_ ?_
      · rintro ⟨x, w⟩ h
        have h' : ∀ g : Fin k → Fin s, ∀ j,
            (Fin.cons (x j) (fun i => w i (g i)) : Fin (k + 1) → V) ∈ A := by simpa [B] using h
        refine mem_coe.2 (mem_boxArrays.2 fun g => ?_)
        convert h' (Fin.tail g) (g 0) using 1
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
      · intro v hv
        have hv' := mem_boxArrays.1 (mem_coe.1 hv)
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, mem_boxArrays, B,
          mem_filter]
        intro g j
        convert hv' (Fin.cons j g) using 1
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
      · rintro ⟨x, w⟩ -
        simp
      · intro v _
        simp
    -- the average size of the sets `B x`
    have h4 : ε ^ s * (Fintype.card V : ℝ) ^ (k + s) ≤ ∑ x, (#(B x) : ℝ) := by
      have h := pow_mul_card_le_sum_pow (univ : Finset (Fin k → V))
        (f := fun w => (#(D w) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (c := ε * Fintype.card V) (by positivity) (by
          have h1' : ∑ w, (#(D w) : ℝ) = #A := by exact_mod_cast h1
          rw [h1']
          refine le_trans (le_of_eq ?_) hA
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring) s
      have h2' : ∑ x, (#(B x) : ℝ) = ∑ w, (#(D w) : ℝ) ^ s := by exact_mod_cast h2
      rw [h2']
      refine le_trans (le_of_eq ?_) h
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      ring
    let δ : (Fin s → V) → ℝ := fun x => #(B x) / (Fintype.card V : ℝ) ^ k
    have h5 := pow_mul_card_le_sum_pow (univ : Finset (Fin s → V)) (f := δ)
      (fun _ _ => by positivity) (c := ε ^ s) (by positivity) (by
        rw [← sum_div, le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h4
        simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring) (s ^ k)
    have h3' : (#(boxArrays A s) : ℝ) = ∑ x, (#(boxArrays (B x) s) : ℝ) := by
      exact_mod_cast h3.symm
    calc ε ^ s ^ (k + 1) * (Fintype.card V : ℝ) ^ ((k + 1) * s)
        = (ε ^ s) ^ s ^ k * #(univ : Finset (Fin s → V)) * (Fintype.card V : ℝ) ^ (k * s) := by
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast
          rw [← pow_mul, pow_succ' s k]
          ring
      _ ≤ (∑ x, δ x ^ s ^ k) * (Fintype.card V : ℝ) ^ (k * s) := by gcongr
      _ = ∑ x, δ x ^ s ^ k * (Fintype.card V : ℝ) ^ (k * s) := sum_mul _ _ _
      _ ≤ _ := by
          rw [h3']
          refine sum_le_sum fun x _ => ih (B x) (by positivity) (le_of_eq ?_)
          exact div_mul_cancel₀ _ (by positivity)

/-- **Boxes in dense sets of tuples**: if `A` contains at least `ε n ^ k` of the `k`-tuples of
elements of a set with `n ≥ 1` elements, then at least `ε ^ (s ^ k) n ^ (k s)` of the `k × s` arrays
span a box in `A`, that is, all their transversals belong to `A`. -/
theorem pow_mul_le_card_boxArrays [Nonempty V] (A : Finset (ι → V)) (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ε * (Fintype.card V : ℝ) ^ Fintype.card ι ≤ #A) :
    ε ^ s ^ Fintype.card ι * (Fintype.card V : ℝ) ^ (Fintype.card ι * s) ≤ #(boxArrays A s) := by
  let e := Fintype.equivFin ι
  let A' : Finset (Fin (Fintype.card ι) → V) := {w | w ∘ e ∈ A}
  have h1 : #A ≤ #A' := by
    refine card_le_card_of_injOn (fun v => v ∘ e.symm) (fun v hv => ?_)
      fun v _ w _ h => e.symm.surjective.injective_comp_right h
    simpa [A', Function.comp_assoc] using hv
  refine (pow_mul_le_card_boxArrays_fin s _ A' hε (hA.trans (Nat.cast_le.2 h1))).trans
    (Nat.cast_le.2 ?_)
  refine card_le_card_of_injOn (fun v => v ∘ e) (fun v hv => ?_)
    fun v _ w _ h => e.surjective.injective_comp_right h
  have hv' := mem_boxArrays.1 (mem_coe.1 hv)
  refine mem_coe.2 (mem_boxArrays.2 fun g => ?_)
  simpa [A', Function.comp_def] using hv' (g ∘ e.symm)

/-- The number of arrays whose entries in the positions `e a`, `a ∈ α`, form a member of `W` is at
most `|W| n ^ (k s - |α|)`. -/
theorem card_filter_array_le {α : Type*} [Fintype α] {s : ℕ} (e : α ↪ ι × Fin s)
    (W : Finset (α → V)) :
    #{v : ι → Fin s → V | (fun a => v (e a).1 (e a).2) ∈ W} ≤
      #W * Fintype.card V ^ (Fintype.card ι * s - Fintype.card α) := by
  classical
  have hc : Fintype.card {c // c ∉ Set.range e} = Fintype.card ι * s - Fintype.card α := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
    congr 1
    exact (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm
  rw [← hc, ← Fintype.card_fun, ← card_univ, ← card_product]
  refine card_le_card_of_injOn
    (fun v => (fun a => v (e a).1 (e a).2, fun c => v c.1.1 c.1.2)) (fun v hv => ?_) ?_
  · simpa using hv
  · intro v _ w _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    ext i j
    by_cases hij : (i, j) ∈ Set.range e
    · obtain ⟨a, ha⟩ := hij
      have := congrFun h1 a
      simpa [ha] using this
    · exact congrFun h2 ⟨(i, j), hij⟩

/-- At most `k s² n ^ (k s - 1)` of the arrays have a row with a repeated entry. -/
theorem card_filter_not_injective_mul_le (s : ℕ) :
    #{v : ι → Fin s → V | ¬ ∀ i, Function.Injective (v i)} * Fintype.card V ≤
      Fintype.card ι * s ^ 2 * Fintype.card V ^ (Fintype.card ι * s) := by
  let T : Finset (ι × Fin s × Fin s) := {p | p.2.1 ≠ p.2.2}
  have h1 : ({v : ι → Fin s → V | ¬ ∀ i, Function.Injective (v i)} : Finset _) ⊆
      T.biUnion fun p => {v | v p.1 p.2.1 = v p.1 p.2.2} := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, not_forall, Function.not_injective_iff] at hv
    obtain ⟨i, a, b, hab, hne⟩ := hv
    exact mem_biUnion.2 ⟨(i, a, b), by simpa [T] using hne, by simpa using hab⟩
  have h2 : ∀ p ∈ T, #{v : ι → Fin s → V | v p.1 p.2.1 = v p.1 p.2.2} * Fintype.card V ≤
      Fintype.card V ^ (Fintype.card ι * s) := by
    rintro ⟨i, a, b⟩ hp
    have hab : a ≠ b := by simpa [T] using hp
    let e : Bool ↪ ι × Fin s := ⟨fun c => (i, cond c a b), fun c d hcd => by
      cases c <;> cases d <;> simp_all [eq_comm]⟩
    let W : Finset (Bool → V) := univ.image fun x _ => x
    have hW : #W ≤ Fintype.card V := card_image_le
    have h3 := card_filter_array_le e W
    have h4 : 2 ≤ Fintype.card ι * s := by
      simpa using Fintype.card_le_of_embedding e
    have h5 : ({v : ι → Fin s → V | v i a = v i b} : Finset _) ⊆
        ({v | (fun c => v (e c).1 (e c).2) ∈ W} : Finset (ι → Fin s → V)) := by
      intro v hv
      have hv' : v i a = v i b := by simpa using hv
      refine mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨v i a, mem_univ _, ?_⟩⟩
      ext c
      cases c <;> simp [e, hv']
    calc _ ≤ #W * Fintype.card V ^ (Fintype.card ι * s - Fintype.card Bool) * Fintype.card V :=
          Nat.mul_le_mul_right _ ((card_le_card h5).trans h3)
      _ ≤ Fintype.card V * Fintype.card V ^ (Fintype.card ι * s - 2) * Fintype.card V := by
          rw [Fintype.card_bool]
          gcongr
      _ = Fintype.card V ^ (Fintype.card ι * s - 2 + 2) := by ring
      _ = _ := by rw [Nat.sub_add_cancel h4]
  calc _ ≤ (∑ p ∈ T, #{v : ι → Fin s → V | v p.1 p.2.1 = v p.1 p.2.2}) * Fintype.card V :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ ≤ #T * Fintype.card V ^ (Fintype.card ι * s) := by
        rw [sum_mul]
        exact (sum_le_sum h2).trans_eq (by rw [sum_const, smul_eq_mul])
    _ ≤ _ := by
        gcongr
        refine (card_le_univ T).trans_eq ?_
        simp only [Fintype.card_prod, Fintype.card_fin]
        ring

/-- **The supersaturation theorem of Erdős and Simonovits** for sets of tuples (quoted in Section 2
of arXiv:2412.01445): for all `k`, `s` and `ε > 0` there are `δ > 0` and `n₀` such that the
following holds for every set `V` with `n ≥ n₀` elements. If `A` contains at least `ε n ^ k` of the
`k`-tuples of elements of `V`, then there are at least `δ n ^ (k s)` arrays with `k` rows of `s`
distinct elements all of whose transversals belong to `A`. -/
theorem exists_card_injective_boxArrays_ge (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → ∀ A : Finset (ι → V),
      ε * (Fintype.card V : ℝ) ^ Fintype.card ι ≤ #A →
      δ * (Fintype.card V : ℝ) ^ (Fintype.card ι * s) ≤
        #{v ∈ boxArrays A s | ∀ i, Function.Injective (v i)} := by
  let δ := ε ^ s ^ Fintype.card ι
  have hδ : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * (Fintype.card ι * s ^ 2 : ℝ) / δ)
  refine ⟨δ / 2, by positivity, n₀ + 1, fun {V} _ _ hV A hA => ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := pow_mul_le_card_boxArrays A s hε.le hA
  have h2 : (#{v : ι → Fin s → V | ¬ ∀ i, Function.Injective (v i)} : ℝ) * Fintype.card V ≤
      Fintype.card ι * s ^ 2 * (Fintype.card V : ℝ) ^ (Fintype.card ι * s) := by
    exact_mod_cast card_filter_not_injective_mul_le (ι := ι) (V := V) s
  have h3 : 2 * (Fintype.card ι * s ^ 2 : ℝ) ≤ δ * Fintype.card V := by
    rw [div_le_iff₀ hδ] at hn₀
    refine hn₀.trans ?_
    rw [mul_comm]
    have : (n₀ : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : n₀ ≤ Fintype.card V)
    gcongr
  have h4 : (#{v : ι → Fin s → V | ¬ ∀ i, Function.Injective (v i)} : ℝ) ≤
      δ / 2 * (Fintype.card V : ℝ) ^ (Fintype.card ι * s) := by
    refine le_of_mul_le_mul_right (h2.trans ?_) hn
    calc _ ≤ δ * Fintype.card V / 2 * (Fintype.card V : ℝ) ^ (Fintype.card ι * s) := by
          gcongr
          linarith
      _ = _ := by ring
  have h5 : #(boxArrays A s) ≤ #{v ∈ boxArrays A s | ∀ i, Function.Injective (v i)} +
      #{v : ι → Fin s → V | ¬ ∀ i, Function.Injective (v i)} := by
    rw [← card_filter_add_card_filter_not (s := boxArrays A s)
      (fun v => ∀ i, Function.Injective (v i))]
    gcongr
    exact subset_univ _
  have h6 : (#(boxArrays A s) : ℝ) ≤ #{v ∈ boxArrays A s | ∀ i, Function.Injective (v i)} +
      #{v : ι → Fin s → V | ¬ ∀ i, Function.Injective (v i)} := by exact_mod_cast h5
  change δ * _ ≤ _ at h1
  linarith

/-- **The theorem of Erdős** for sets of tuples: for all `k`, `s` and `ε > 0` there is `n₀` such
that every set `A` of at least `ε n ^ k` of the `k`-tuples of elements of a set `V` with `n ≥ n₀`
elements contains a product `U₁ × ⋯ × U_k` of sets with `s` elements. The sets are given by
injective maps `v i : Fin s ↪ V`. -/
theorem exists_injective_box (ι : Type*) [Fintype ι] (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V], n₀ ≤ Fintype.card V → ∀ A : Finset (ι → V),
      ε * (Fintype.card V : ℝ) ^ Fintype.card ι ≤ #A →
      ∃ v : ι → Fin s ↪ V, ∀ g : ι → Fin s, (fun i => v i (g i)) ∈ A := by
  classical
  obtain ⟨δ, hδ, n₀, h⟩ := exists_card_injective_boxArrays_ge ι s hε
  refine ⟨n₀ + 1, fun {V} _ hV A hA => ?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have h1 := lt_of_lt_of_le (by positivity) (h (by omega) A hA)
  obtain ⟨v, hv⟩ := card_pos.1 (Nat.cast_pos.1 h1)
  obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
  exact ⟨fun i => ⟨v i, hv2 i⟩, mem_boxArrays.1 hv1⟩

end TopComb

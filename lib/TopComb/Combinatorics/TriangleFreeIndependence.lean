module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graphs without triangles and with small independent sets

For every `ε > 0` there is a graph with `n > 0` vertices, without triangles, in which every
independent set has fewer than `ε n` vertices (`TopComb.exists_cliqueFree_three_indepNum_lt`). This
is a theorem of P. Erdős.

The proof uses the graphs of Mycielski. Weights on the vertices of `G` with total weight `c` such
that independent sets have weight at most `1`, together with weights on independent sets with total
weight `c` that cover every vertex with weight `1` (`TopComb.HasFractionalWeights G c`), show that
the fractional chromatic number of `G` is `c`. The graph `TopComb.mycielskian G` then has such
weights with total weight `c + 1 / c`. Since `(c + 1 / c)² ≥ c² + 2`, iteration gives graphs without
triangles for which `c` is large. Replacing every vertex by an independent set with a number of
elements proportional to its weight gives the theorem.

## References

* P. Erdős, *Graph theory and probability. II*, Canadian Journal of Mathematics 13 (1961), 346–352.
* M. Larsen, J. Propp and D. Ullman, *The fractional chromatic number of Mycielski's graphs*,
  Journal of Graph Theory 19 (1995), 411–416.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### The graph of Mycielski -/

/-- The graph of Mycielski over `G`: the vertices of `G`, a copy of every vertex `v` that is
adjacent to the neighbors of `v` in `G`, and one further vertex that is adjacent to all copies. -/
def mycielskian {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option (V ⊕ V)) where
  Adj
    | some (.inl u), some (.inl v) => G.Adj u v
    | some (.inl u), some (.inr v) => G.Adj u v
    | some (.inr u), some (.inl v) => G.Adj u v
    | some (.inr _), none => True
    | none, some (.inr _) => True
    | _, _ => False
  symm := ⟨by
    rintro (_ | u | u) (_ | v | v) h
    all_goals first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (_ | u | u) h
    · exact h
    · exact G.loopless.irrefl _ h
    · exact h⟩

/-- The graph of Mycielski over a graph without triangles has no triangles. -/
theorem cliqueFree_three_mycielskian {V : Type*} {G : SimpleGraph V} (h : G.CliqueFree 3) :
    (mycielskian G).CliqueFree 3 := by
  classical
  have tri {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
    h {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> rcases c with _ | c | c <;>
    first
      | exact hab
      | exact hac
      | exact hbc
      | exact tri hab hac hbc

/-! ### Optimal fractional colorings -/

open scoped Classical in
/-- `G` has nonnegative vertex weights with total weight `c` such that independent sets have weight
at most `1`, and nonnegative weights on a finite family of independent sets with total weight `c`
such that every vertex is covered with weight `1`. By linear programming duality this says that the
fractional chromatic number of `G` is `c`. -/
def HasFractionalWeights {V : Type} [Fintype V] (G : SimpleGraph V) (c : ℝ) : Prop :=
  (∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ ∑ v, f v = c ∧
    ∀ S : Finset V, G.IsIndepSet S → ∑ v ∈ S, f v ≤ 1) ∧
  ∃ (ι : Type) (_ : Fintype ι) (I : ι → Set V) (x : ι → ℝ), (∀ i, G.IsIndepSet (I i)) ∧
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = c ∧ ∀ v, ∑ i, (if v ∈ I i then x i else 0) = 1

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A set `A` that is independent together with every independent subset of `B` satisfies
`f(B) ≤ c (1 - f(A))`. -/
theorem sum_le_mul_of_isIndepSet_union [DecidableEq V] {c : ℝ} {f : V → ℝ}
    (h₁ : ∀ S : Finset V, G.IsIndepSet S → ∑ v ∈ S, f v ≤ 1)
    (h₂ : ∃ (ι : Type) (_ : Fintype ι) (I : ι → Set V) (x : ι → ℝ), (∀ i, G.IsIndepSet (I i)) ∧
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = c ∧
        ∀ v, ∑ i, (open Classical in if v ∈ I i then x i else 0) = 1)
    {A B : Finset V} (hAB : Disjoint A B)
    (h : ∀ S ⊆ B, G.IsIndepSet S → G.IsIndepSet (A ∪ S : Finset V)) :
    ∑ v ∈ B, f v ≤ c * (1 - ∑ v ∈ A, f v) := by
  classical
  obtain ⟨ι, _, I, x, hI, hx, hc, hcov⟩ := h₂
  calc ∑ v ∈ B, f v = ∑ v ∈ B, ∑ i, x i * (if v ∈ I i then f v else 0) := by
        refine sum_congr rfl fun v _ => ?_
        refine (mul_one (f v)).symm.trans ?_
        rw [← hcov v, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_ite, mul_ite, mul_zero, mul_zero, mul_comm]
    _ = ∑ i, x i * ∑ v ∈ B.filter (· ∈ I i), f v := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [sum_filter, mul_sum]
    _ ≤ ∑ i, x i * (1 - ∑ v ∈ A, f v) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i)
        have hind : G.IsIndepSet (B.filter (· ∈ I i) : Finset V) :=
          (hI i).mono fun v hv => (mem_filter.1 (mem_coe.1 hv)).2
        have := h₁ _ (h _ (filter_subset _ _) hind)
        rw [sum_union (hAB.mono_right (filter_subset _ _))] at this
        linarith
    _ = c * (1 - ∑ v ∈ A, f v) := by rw [← sum_mul, hc]

/-- **The fractional chromatic number of the graphs of Mycielski** (M. Larsen, J. Propp and
D. Ullman): if `G` has weights with total weight `c ≥ 1`, then `mycielskian G` has weights with
total weight `c + 1 / c`. -/
theorem HasFractionalWeights.mycielskian {c : ℝ} (h : HasFractionalWeights G c) (hc : 1 ≤ c) :
    HasFractionalWeights (mycielskian G) (c + 1 / c) := by
  classical
  obtain ⟨⟨f, hf, hfc, hfS⟩, h₂⟩ := h
  have h₂' := h₂
  obtain ⟨ι, _, I, x, hI, hx, hxc, hcov⟩ := h₂'
  have hc0 : 0 < c := by linarith
  have hinv : 0 ≤ 1 / c := by positivity
  have hinv' : 0 ≤ 1 - 1 / c := by
    rw [sub_nonneg, div_le_one hc0]
    exact hc
  have hcc : 1 / c * c = 1 := by field_simp
  constructor
  · let g : Option (V ⊕ V) → ℝ := fun
      | some (.inl v) => (1 - 1 / c) * f v
      | some (.inr v) => 1 / c * f v
      | none => 1 / c
    refine ⟨g, ?_, ?_, fun S hS => ?_⟩
    · rintro (_ | v | v)
      · exact hinv
      · exact mul_nonneg hinv' (hf v)
      · exact mul_nonneg hinv (hf v)
    · rw [Fintype.sum_option, Fintype.sum_sum_type]
      change 1 / c + (∑ v, (1 - 1 / c) * f v + ∑ v, 1 / c * f v) = _
      rw [← mul_sum, ← mul_sum, hfc]
      linarith
    · let A : Finset V := univ.filter fun v => some (.inl v) ∈ S
      let B : Finset V := univ.filter fun v => some (.inr v) ∈ S
      have hsum : ∑ m ∈ S, g m = (if none ∈ S then 1 / c else 0) +
          ((1 - 1 / c) * ∑ v ∈ A, f v + 1 / c * ∑ v ∈ B, f v) := by
        have h := sum_ite_mem univ S g
        rw [univ_inter] at h
        rw [← h, Fintype.sum_option, Fintype.sum_sum_type]
        congr 2
        · rw [sum_filter, mul_sum]
          exact sum_congr rfl fun v _ => by rw [mul_ite, mul_zero]
        · rw [sum_filter, mul_sum]
          exact sum_congr rfl fun v _ => by rw [mul_ite, mul_zero]
      have hA : G.IsIndepSet A := fun u hu v hv huv => by
        exact hS (mem_filter.1 (mem_coe.1 hu)).2 (mem_filter.1 (mem_coe.1 hv)).2
          (by simpa using huv)
      have hA1 := hfS A hA
      rw [hsum]
      by_cases hz : none ∈ S
      · have hB : B = ∅ := by
          refine filter_eq_empty_iff.2 fun v _ hv => ?_
          exact hS hz hv (by simp) trivial
        rw [hB, sum_empty, mul_zero, add_zero, ite_eq_left hz]
        nlinarith
      · rw [ite_eq_right hz, zero_add]
        have hBA := sum_le_mul_of_isIndepSet_union hfS h₂ (A := A) (B := B \ A)
          disjoint_sdiff_self_right.symm.symm fun T hT hTi => by
            have key {u v : V} (hu : u ∈ A) (hv : v ∈ T) : ¬ G.Adj u v :=
              hS (mem_filter.1 hu).2 (mem_filter.1 (mem_sdiff.1 (hT hv)).1).2 (by simp)
            intro u hu v hv huv
            rcases mem_union.1 (mem_coe.1 hu) with hu | hu <;>
              rcases mem_union.1 (mem_coe.1 hv) with hv | hv
            · exact hA hu hv huv
            · exact key hu hv
            · exact fun h => key hv hu h.symm
            · exact hTi hu hv huv
        have hB : ∑ v ∈ B, f v ≤ ∑ v ∈ A, f v + ∑ v ∈ B \ A, f v := by
          rw [← sum_union disjoint_sdiff_self_right.symm.symm]
          exact sum_le_sum_of_subset_of_nonneg (by simp) fun v _ _ => hf v
        have h₃ := mul_le_mul_of_nonneg_left (hB.trans (add_le_add_right hBA _)) hinv
        have h₄ : 1 / c * (c * (1 - ∑ v ∈ A, f v)) = 1 - ∑ v ∈ A, f v := by
          rw [← mul_assoc, hcc, one_mul]
        rw [mul_add, h₄] at h₃
        linarith
  · let J : Option (ι ⊕ ι) → Set (Option (V ⊕ V)) := fun
      | some (.inl i) => {m | ∃ v ∈ I i, m = some (.inl v) ∨ m = some (.inr v)}
      | some (.inr i) => {m | m = none ∨ ∃ v ∈ I i, m = some (.inl v)}
      | none => {m | ∃ v, m = some (.inr v)}
    let y : Option (ι ⊕ ι) → ℝ := fun
      | some (.inl i) => (1 - 1 / c) * x i
      | some (.inr i) => 1 / c * x i
      | none => 1 / c
    refine ⟨Option (ι ⊕ ι), inferInstance, J, y, ?_, ?_, ?_, ?_⟩
    · have hI' (i) {u v : V} (hu : u ∈ I i) (hv : v ∈ I i) : ¬ G.Adj u v := fun h =>
        hI i hu hv h.ne h
      rintro (_ | i | i)
      · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _
        exact not_false
      · rintro _ ⟨u, hu, rfl | rfl⟩ _ ⟨v, hv, rfl | rfl⟩ _
        · exact hI' i hu hv
        · exact hI' i hu hv
        · exact hI' i hu hv
        · exact not_false
      · rintro _ (rfl | ⟨u, hu, rfl⟩) _ (rfl | ⟨v, hv, rfl⟩) _
        · exact not_false
        · exact not_false
        · exact not_false
        · exact hI' i hu hv
    · rintro (_ | i | i)
      · exact hinv
      · exact mul_nonneg hinv' (hx i)
      · exact mul_nonneg hinv (hx i)
    · rw [Fintype.sum_option, Fintype.sum_sum_type]
      change 1 / c + (∑ i, (1 - 1 / c) * x i + ∑ i, 1 / c * x i) = _
      rw [← mul_sum, ← mul_sum, hxc]
      linarith
    · have hm (a : ℝ) (v : V) : ∑ i, (if v ∈ I i then a * x i else 0) = a := by
        refine Eq.trans ?_ (mul_one a)
        rw [← hcov v, mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_ite, mul_zero]
      rintro (_ | v | v)
      · rw [Fintype.sum_option, Fintype.sum_sum_type]
        simp only [J, y, Set.mem_ofPred_eq, reduceCtorEq, exists_false, or_self, and_false,
          ite_false, true_or, ite_true, sum_const_zero, zero_add]
        rw [← mul_sum, hxc, hcc]
      · rw [Fintype.sum_option, Fintype.sum_sum_type]
        simp only [J, y, Set.mem_ofPred_eq, reduceCtorEq, exists_false, or_false, false_or,
          Option.some.injEq, Sum.inl.injEq, exists_eq_right', ite_false, zero_add, hm]
        linarith
      · rw [Fintype.sum_option, Fintype.sum_sum_type]
        simp only [J, y, Set.mem_ofPred_eq, reduceCtorEq, exists_false, or_false, false_or,
          Option.some.injEq, Sum.inr.injEq, exists_eq_right', exists_eq', and_false, ite_false,
          ite_true, sum_const_zero, add_zero, hm]
        linarith

/-- There are graphs without triangles whose fractional chromatic number `c` has an arbitrarily
large square. -/
theorem exists_hasFractionalWeights (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℝ), G.CliqueFree 3 ∧ 1 ≤ c ∧ n ≤ c ^ 2 ∧
      HasFractionalWeights G c := by
  classical
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, ⊥, 1, SimpleGraph.cliqueFree_bot (by norm_num), le_rfl, by simp,
      ⟨⟨fun _ => 1, fun _ => zero_le_one, by simp, fun S _ => ?_⟩, Unit, inferInstance,
        fun _ => Set.univ, fun _ => 1, fun _ _ _ _ _ _ => id, fun _ => zero_le_one, by simp,
        by simp⟩⟩
    simpa using card_le_univ S
  | succ n ih =>
    obtain ⟨V, _, G, c, h₃, hc, hn, hG⟩ := ih
    have hc0 : 0 < c := by linarith
    refine ⟨Option (V ⊕ V), inferInstance, mycielskian G, c + 1 / c,
      cliqueFree_three_mycielskian h₃, by linarith [one_div_pos.2 hc0], ?_, hG.mycielskian hc⟩
    have h : (c + 1 / c) ^ 2 = c ^ 2 + 2 + (1 / c) ^ 2 := by
      field_simp
      ring
    push_cast
    rw [h]
    linarith [sq_nonneg (1 / c)]

/-- **Graphs without triangles and with small independence number** (P. Erdős): for every `ε > 0`
there is a graph with `n > 0` vertices, without triangles, whose independence number is less than
`ε n`. -/
theorem exists_cliqueFree_three_indepNum_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), 0 < Fintype.card V ∧ G.CliqueFree 3 ∧
      G.indepNum < ε * Fintype.card V := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / ε) ^ 2)
  obtain ⟨V, _, G, c, h₃, hc, hnc, ⟨f, hf, hfc, hfS⟩, -⟩ := exists_hasFractionalWeights n
  have hc' : 2 / ε < c := lt_of_pow_lt_pow_left₀ 2 (by linarith) (hn.trans_le hnc)
  let N : ℕ := Fintype.card V + 1
  let m (v : V) : ℕ := ⌈N * f v⌉₊
  let B : SimpleGraph (Σ v, Fin (m v)) := G.comap Sigma.fst
  have hcard : N * c ≤ Fintype.card (Σ v, Fin (m v)) := by
    rw [Fintype.card_sigma, ← hfc, mul_sum]
    push_cast
    exact sum_le_sum fun v _ => (Nat.le_ceil _).trans (by simp [m])
  have hN : (0 : ℝ) < N := by positivity
  have hpos : (0 : ℝ) < Fintype.card (Σ v, Fin (m v)) :=
    lt_of_lt_of_le (mul_pos hN (by linarith)) hcard
  refine ⟨_, inferInstance, B, by exact_mod_cast hpos, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    exact h₃ {a.1, b.1, c.1} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  · obtain ⟨S, hS⟩ := B.exists_isNIndepSet_indepNum
    have hT : G.IsIndepSet (S.image Sigma.fst : Finset V) := by
      intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hu)
      obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      exact hS.isIndepSet ha hb fun h => huv (congrArg _ h)
    have h₁ : (B.indepNum : ℝ) ≤ 2 * N := by
      calc (B.indepNum : ℝ) = S.card := by rw [hS.card_eq]
        _ ≤ ((S.image Sigma.fst).sigma fun v => (univ : Finset (Fin (m v)))).card := by
            refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
            exact mem_sigma.2 ⟨mem_image_of_mem _ ha, mem_univ _⟩
        _ = ∑ v ∈ S.image Sigma.fst, (m v : ℝ) := by
            rw [card_sigma]
            push_cast
            simp
        _ ≤ ∑ v ∈ S.image Sigma.fst, (N * f v + 1) :=
            sum_le_sum fun v _ => (Nat.ceil_lt_add_one (mul_nonneg hN.le (hf v))).le
        _ = N * ∑ v ∈ S.image Sigma.fst, f v + (S.image Sigma.fst).card := by
            rw [sum_add_distrib, mul_sum]
            simp
        _ ≤ N * 1 + N := by
            refine add_le_add (mul_le_mul_of_nonneg_left (hfS _ hT) hN.le) ?_
            exact_mod_cast (card_le_univ _).trans (Nat.le_succ _)
        _ = 2 * N := by ring
    refine h₁.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hcard hε.le))
    rw [div_lt_iff₀ hε] at hc'
    nlinarith

end TopComb

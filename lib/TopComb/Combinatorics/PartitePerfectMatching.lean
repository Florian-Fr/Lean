module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Perfect matchings in `r`-partite `r`-graphs

An `r`-partite `r`-graph with sides `V i`, `i ∈ ι`, `|ι| = r`, is a finite set `H`
of tuples `e : ∀ i, V i`: every edge consists of one vertex of each side. For a set `I` of sides
and a tuple `z`, `degree H I z` is the number of edges that agree with `z` on `I`. A legal set of
`r - 1` vertices that avoids the side `V i` is the restriction of a tuple `z` to `{i}ᶜ`, and its
degree is `degree H {i}ᶜ z`.

* `exists_isPerfectMatching`: let all sides have `n` vertices, and let `i ≠ j` be two sides. If the
  legal `(r - 1)`-tuples that avoid `V i` have degree greater than `n / 2` and those that avoid
  `V j` have degree at least `n / 2`, then `H` has a perfect matching.
* `exists_isPerfectMatching_of_lt`: the symmetric form, with two strict inequalities.
* `exists_degree_eq_half`: if `r` is odd, `n` is even and `4` does not divide `n`, then there is
  such an `H` in which all legal `(r - 1)`-tuples have degree `n / 2` and that has no perfect
  matching. The example is due to D. Kühn and D. Osthus.
* `exists_half_le_degree_add_one`: for all `r, n ≥ 1` there is such an `H` without a perfect
  matching in which all legal `(r - 1)`-tuples have degree at least `n / 2 - 1`.

The proof reduces the theorem to three sides, by a matching of all the other sides. For three sides
it is an exchange argument for a matching that leaves one vertex of each side uncovered.

## References

* R. Aharoni, A. Georgakopoulos, P. Sprüssel, *Perfect matchings in r-partite r-graphs*,
  arXiv:0911.4008, European J. Combin. 30 (2009), 39–42.
-/

@[expose] public section

open Finset

namespace TopComb.PartiteHypergraph

/-! ### Definitions -/

section Defs

variable {ι : Type*} {V : ι → Type*}

open scoped Classical in
/-- The *degree* in the `r`-partite `r`-graph `H` of the restriction of the tuple `z` to the set `I`
of sides: the number of edges that contain the vertices `z i`, `i ∈ I`. -/
noncomputable def degree (H : Finset (∀ i, V i)) (I : Finset ι) (z : ∀ i, V i) : ℕ :=
  #{e ∈ H | ∀ i ∈ I, e i = z i}

/-- A *perfect matching* of the `r`-partite `r`-graph `H`: a set of edges such that every vertex of
every side lies in exactly one of them. -/
def IsPerfectMatching (H M : Finset (∀ i, V i)) : Prop :=
  M ⊆ H ∧ ∀ (i : ι) (v : V i), ∃! e, e ∈ M ∧ e i = v

/-- Bijections from a set `T` to all sides give a perfect matching. -/
theorem isPerfectMatching_image {T : Type*} [Fintype T] [DecidableEq (∀ i, V i)]
    {H : Finset (∀ i, V i)} (f : ∀ i, T ≃ V i) (h : ∀ t, (fun i => f i t) ∈ H) :
    IsPerfectMatching H (univ.image fun t i => f i t) := by
  refine ⟨image_subset_iff.2 fun t _ => h t, fun i v => ⟨fun k => f k ((f i).symm v), by simp, ?_⟩⟩
  rintro e ⟨he, rfl⟩
  obtain ⟨t, -, rfl⟩ := mem_image.1 he
  simp

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)]

/-- The degree of a legal `(r - 1)`-tuple that avoids the side `V i` is the number of vertices of
`V i` that complete it to an edge. -/
theorem degree_compl_singleton (H : Finset (∀ i, V i)) (i : ι) (z : ∀ i, V i)
    [DecidablePred fun x => Function.update z i x ∈ H] :
    degree H {i}ᶜ z = #{x | Function.update z i x ∈ H} := by
  rw [degree]
  refine (card_bij (fun x _ => Function.update z i x) (fun x hx => ?_)
    (fun x _ y _ h => Function.update_injective z i h) fun e he => ?_).symm
  · simp only [mem_filter] at hx ⊢
    exact ⟨hx.2, fun k hk => by simp [show k ≠ i by simpa using hk]⟩
  · simp only [mem_filter] at he
    obtain ⟨he, h⟩ := he
    have : Function.update z i (e i) = e := by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [hk, h k (by simpa using hk)]
    exact ⟨e i, by simpa [this] using he, this⟩

end Defs

/-! ### Three sides -/

section Three

variable {T : Type*} [Fintype T] [DecidableEq T]

open Classical in
/-- Three sides, identified by means of a matching that covers all vertices except for one vertex
`o` of each side. The exchange of at most three edges gives a perfect matching. -/
theorem exists_perm_of_forall_ne {R : T → T → T → Prop} {o : T} (hR : ∀ t, t ≠ o → R t t t)
    (h₁ : ∀ t y, Fintype.card T < 2 * #{x | R x t y})
    (h₃ : ∀ x t, Fintype.card T ≤ 2 * #{y | R x t y}) :
    ∃ σ τ : Equiv.Perm T, ∀ t, R (σ t) t (τ t) := by
  by_cases ho : R o o o
  · exact ⟨1, 1, fun t => if h : t = o then h ▸ ho else hR t h⟩
  have hc : #(univ.erase o) + 1 = Fintype.card T := by
    rw [card_erase_add_one (mem_univ o), card_univ]
  have hn : 2 ≤ Fintype.card T := by
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #{x | R x o o} by have := h₁ o o; omega)
    exact Fintype.one_lt_card_iff.2 ⟨x, o, by rintro rfl; exact ho (mem_filter.1 hx).2⟩
  -- a vertex `w` of the first side that is joined to many pairs of the matching
  obtain ⟨w, hw⟩ : ∃ w, Fintype.card T ≤ 2 * #{t ∈ univ.erase o | R w t t} := by
    by_contra! h
    have h1 : ∑ w, (2 * #{t ∈ univ.erase o | R w t t} + 1) ≤ ∑ _w : T, Fintype.card T :=
      sum_le_sum fun w _ => h w
    have h2 : ∑ _t ∈ univ.erase o, (Fintype.card T + 1) ≤ ∑ t ∈ univ.erase o, 2 * #{x | R x t t} :=
      sum_le_sum fun t _ => h₁ t t
    have h3 : ∑ w, #{t ∈ univ.erase o | R w t t} = ∑ t ∈ univ.erase o, #{x | R x t t} := by
      simp only [card_filter]
      exact sum_comm
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one, h3] at h1 h2
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card T = m + 2 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
    rw [hm] at h1 h2 hc
    rw [show #(univ.erase o) = m + 1 by omega] at h2
    nlinarith
  rcases eq_or_ne w o with rfl | hwo
  · -- `w` is the uncovered vertex
    obtain ⟨t, ht⟩ := inter_nonempty_of_card_lt_card_add_card (s := univ.erase w)
      (t := {t ∈ univ.erase w | R w t t}) (u := {x | R x w w}) (filter_subset _ _)
      (fun x hx => mem_erase.2 ⟨by rintro rfl; exact ho (mem_filter.1 hx).2, mem_univ _⟩)
      (by have := h₁ w w; omega)
    simp only [mem_inter, mem_filter, mem_erase, mem_univ, and_true, true_and] at ht
    refine ⟨Equiv.swap w t, 1, fun s => ?_⟩
    rcases eq_or_ne s w with rfl | hs
    · simpa using ht.2
    rcases eq_or_ne s t with rfl | hst
    · simpa using ht.1.2
    simpa [Equiv.swap_apply_of_ne_of_ne hs hst] using hR s hs
  by_cases how : R o o w
  · obtain ⟨t, ht⟩ := inter_nonempty_of_card_lt_card_add_card (s := univ)
      (t := {t ∈ univ.erase o | R w t t}) (u := {x | R x w o}) (subset_univ _) (subset_univ _)
      (by have := h₁ w o; rw [card_univ]; omega)
    simp only [mem_inter, mem_filter, mem_erase, mem_univ, and_true, true_and] at ht
    refine ⟨Equiv.swap w t, Equiv.swap o w, fun s => ?_⟩
    rcases eq_or_ne s o with rfl | hs
    · simpa [Equiv.swap_apply_of_ne_of_ne hwo.symm ht.1.1.symm] using how
    rcases eq_or_ne s w with rfl | hsw
    · simpa using ht.2
    rcases eq_or_ne s t with rfl | hst
    · simpa [Equiv.swap_apply_of_ne_of_ne hs hsw] using ht.1.2
    simpa [Equiv.swap_apply_of_ne_of_ne hs hsw, Equiv.swap_apply_of_ne_of_ne hsw hst]
      using hR s hs
  obtain ⟨v, hv⟩ := inter_nonempty_of_card_lt_card_add_card (s := univ)
    (t := {x | R x w w}) (u := {y | R o o y}) (subset_univ _) (subset_univ _)
    (by have := h₁ w w; have := h₃ o o; rw [card_univ]; omega)
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hv
  have hvw : v ≠ w := by rintro rfl; exact how hv.2
  have hvo : v ≠ o := by rintro rfl; exact ho hv.2
  -- it remains to find an edge of the matching `(v, w, w), (o, o, v), …` for the last exchange
  suffices h : ∃ t, t ≠ o ∧ (t = w ∨ t ≠ v ∧ R w t t) ∧ R (Equiv.swap v w t) v o ∨
      t = v ∧ R w v o by
    obtain ⟨t, ⟨hto, ht, ht'⟩ | ⟨rfl, ht⟩⟩ := h
    · rcases eq_or_ne t w with rfl | htw
      · refine ⟨1, Equiv.swap o v, fun s => ?_⟩
        rcases eq_or_ne s o with rfl | hs
        · simpa using hv.2
        rcases eq_or_ne s v with rfl | hsv
        · simpa using ht'
        simpa [Equiv.swap_apply_of_ne_of_ne hs hsv] using hR s hs
      replace ht := ht.resolve_left htw
      rw [Equiv.swap_apply_of_ne_of_ne ht.1 htw] at ht'
      refine ⟨Equiv.swap w t * Equiv.swap v w, Equiv.swap o v, fun s => ?_⟩
      rw [Equiv.Perm.mul_apply]
      rcases eq_or_ne s o with rfl | hs
      · simpa [Equiv.swap_apply_of_ne_of_ne hvo.symm hwo.symm,
          Equiv.swap_apply_of_ne_of_ne hwo.symm hto.symm] using hv.2
      rcases eq_or_ne s v with rfl | hsv
      · simpa using ht'
      rcases eq_or_ne s w with rfl | hsw
      · simpa [Equiv.swap_apply_of_ne_of_ne hvw ht.1.symm,
          Equiv.swap_apply_of_ne_of_ne hs hsv] using hv.1
      rcases eq_or_ne s t with rfl | hst
      · simpa [Equiv.swap_apply_of_ne_of_ne hs hsv, Equiv.swap_apply_of_ne_of_ne hsv hsw] using ht.2
      simpa [Equiv.swap_apply_of_ne_of_ne hs hsv, Equiv.swap_apply_of_ne_of_ne hsv hsw,
        Equiv.swap_apply_of_ne_of_ne hsw hst] using hR s hs
    · refine ⟨Equiv.swap t w, Equiv.swap o t, fun s => ?_⟩
      rcases eq_or_ne s o with rfl | hs
      · simpa [Equiv.swap_apply_of_ne_of_ne hvo.symm hwo.symm] using hv.2
      rcases eq_or_ne s t with rfl | hst
      · simpa using ht
      rcases eq_or_ne s w with rfl | hsw
      · simpa [Equiv.swap_apply_of_ne_of_ne hs hst] using hv.1
      simpa [Equiv.swap_apply_of_ne_of_ne hs hst, Equiv.swap_apply_of_ne_of_ne hst hsw]
        using hR s hs
  by_cases hwv : R w v o
  · exact ⟨v, Or.inr ⟨rfl, hwv⟩⟩
  have h4 : #{t ∈ univ.erase o | R w t t} ≤ #({t ∈ univ.erase o | R w t t}.erase v) + 1 := by
    have := pred_card_le_card_erase (s := {t ∈ univ.erase o | R w t t}) (a := v)
    omega
  obtain ⟨u, hu⟩ := inter_nonempty_of_card_lt_card_add_card (s := univ.erase w)
    (t := ({t ∈ univ.erase o | R w t t}.erase v).image (Equiv.swap v w)) (u := {x | R x v o})
    (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      refine mem_erase.2 ⟨fun h => (mem_erase.1 ht).1 ?_, mem_univ _⟩
      exact (Equiv.swap v w).injective (h.trans (Equiv.swap_apply_left v w).symm))
    (fun x hx => mem_erase.2 ⟨by rintro rfl; exact hwv (mem_filter.1 hx).2, mem_univ _⟩) (by
      rw [card_image_of_injective _ (Equiv.injective _)]
      have h5 : #(univ.erase w) + 1 = Fintype.card T := by
        rw [card_erase_add_one (mem_univ w), card_univ]
      have := h₁ v o
      omega)
  obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hu1
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and] at ht hu2
  exact ⟨t, Or.inl ⟨ht.2.1, Or.inr ⟨ht.1, ht.2.2⟩, hu2⟩⟩

open Classical in
/-- The case of three sides, each of which is identified with the set `T`. -/
theorem exists_perm {R : T → T → T → Prop}
    (h₁ : ∀ t y, Fintype.card T < 2 * #{x | R x t y})
    (h₃ : ∀ x t, Fintype.card T ≤ 2 * #{y | R x t y}) :
    ∃ σ τ : Equiv.Perm T, ∀ t, R (σ t) t (τ t) := by
  -- edges that contain a vertex of `S` in the second side are added and removed one by one
  suffices h : ∀ S : Finset T, ∃ σ τ : Equiv.Perm T, ∀ t ∈ S, R (σ t) t (τ t) by
    simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, by simp⟩
  | insert o S ho ih =>
    obtain ⟨σ, τ, h⟩ := ih
    obtain ⟨σ', τ', h'⟩ := exists_perm_of_forall_ne (o := o)
      (R := fun x t y => R (σ x) t (τ y) ∨ t ∉ insert o S)
      (fun t ht => by
        by_cases hS : t ∈ S
        · exact Or.inl (h t hS)
        · exact Or.inr (by simp [ht, hS]))
      (fun t y => (h₁ t (τ y)).trans_le <| Nat.mul_le_mul_left 2 <|
        card_le_card_of_injOn σ.symm (fun x hx => by
          simpa using Or.inl (mem_filter.1 hx).2) σ.symm.injective.injOn)
      (fun x t => (h₃ (σ x) t).trans <| Nat.mul_le_mul_left 2 <|
        card_le_card_of_injOn τ.symm (fun y hy => by
          simpa using Or.inl (mem_filter.1 hy).2) τ.symm.injective.injOn)
    exact ⟨σ'.trans σ, τ'.trans τ, fun t ht => (h' t).resolve_right (not_not_intro ht)⟩

end Three

/-! ### The theorem -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] {n : ℕ}

/-- Theorem 2 of arXiv:0911.4008: let `H` be an `r`-partite `r`-graph all of whose sides have `n`
vertices, and let `V i` and `V j` be two different sides. If every legal `(r - 1)`-tuple that avoids
`V i` has degree greater than `n / 2` and every legal `(r - 1)`-tuple that avoids `V j` has degree
at least `n / 2`, then `H` has a perfect matching. The paper has `i = 1` and `j = r`, with `r ≥ 2`
understood. -/
theorem exists_isPerfectMatching (hV : ∀ i, Fintype.card (V i) = n) (H : Finset (∀ i, V i))
    {i j : ι} (hij : i ≠ j) (hi : ∀ z, n < 2 * degree H {i}ᶜ z)
    (hj : ∀ z, n ≤ 2 * degree H {j}ᶜ z) : ∃ M, IsPerfectMatching H M := by
  classical
  let f (k : ι) : Fin n ≃ V k := (Fintype.equivFinOfCardEq (hV k)).symm
  -- the tuple with the vertices `x` and `y` in the sides `i` and `j` and the edge `t` of a matching
  -- of the other sides
  let E (x t y : Fin n) (k : ι) : V k := f k (if k = i then x else if k = j then y else t)
  have hEi (x t y u : Fin n) : Function.update (E x t y) i (f i u) = E u t y := by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp [E]
    · simp [E, hk]
  have hEj (x t y u : Fin n) : Function.update (E x t y) j (f j u) = E x t u := by
    ext k
    rcases eq_or_ne k j with rfl | hk
    · simp [E, hij.symm]
    · simp [E, hk]
  have key (k : ι) (z : ∀ i, V i) :
      degree H {k}ᶜ z = #{u | Function.update z k (f k u) ∈ H} := by
    rw [degree_compl_singleton]
    exact card_equiv (f k).symm (by simp)
  obtain ⟨σ, τ, h⟩ := exists_perm (R := fun x t y => E x t y ∈ H)
    (fun t y => by have := hi (E t t y); simp only [key, hEi] at this; convert this; simp)
    (fun x t => by have := hj (E x t t); simp only [key, hEj] at this; convert this; simp)
  refine ⟨_, isPerfectMatching_image
    (fun k => (if k = i then σ else if k = j then τ else 1 : Equiv.Perm (Fin n)).trans (f k))
    fun t => ?_⟩
  convert h t using 2 with k
  simp only [E, Equiv.trans_apply]
  split_ifs <;> rfl

/-- The theorem in the abstract of arXiv:0911.4008: if there are two sides such that every legal
`(r - 1)`-tuple in the complement of one of them has degree greater than `n / 2`, then `H` has a
perfect matching. -/
theorem exists_isPerfectMatching_of_lt (hV : ∀ i, Fintype.card (V i) = n) (H : Finset (∀ i, V i))
    {i j : ι} (hij : i ≠ j) (hi : ∀ z, n < 2 * degree H {i}ᶜ z)
    (hj : ∀ z, n < 2 * degree H {j}ᶜ z) : ∃ M, IsPerfectMatching H M :=
  exists_isPerfectMatching hV H hij hi fun z => (hj z).le

end Main

/-! ### The example -/

section Parity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]

/-- The legal `r`-tuples that contain an even number of vertices of the union of the sets `A i`. -/
def evenTuples (A : ∀ i, Finset (V i)) : Finset (∀ i, V i) :=
  {e | Even #{i | e i ∈ A i}}

/-- Every matching in `evenTuples A` covers an even number of vertices of the sets `A i`. -/
theorem not_isPerfectMatching_evenTuples {A : ∀ i, Finset (V i)} (hA : Odd (∑ i, #(A i)))
    (M : Finset (∀ i, V i)) : ¬ IsPerfectMatching (evenTuples A) M := by
  rintro ⟨hM, h⟩
  refine Nat.not_even_iff_odd.2 hA ?_
  have key (i : ι) : #(A i) = #{e ∈ M | e i ∈ A i} := by
    refine (card_bij (fun e _ => e i) (by simp) (fun e he e' he' hee => ?_) fun v hv => ?_).symm
    · exact (h i (e' i)).unique ⟨(mem_filter.1 he).1, hee⟩ ⟨(mem_filter.1 he').1, rfl⟩
    · obtain ⟨e, ⟨he, rfl⟩, -⟩ := h i v
      exact ⟨e, by simpa using ⟨he, hv⟩, rfl⟩
  simp only [key, card_filter]
  rw [sum_comm]
  refine even_sum _ fun e he => ?_
  rw [← card_filter]
  exact (mem_filter.1 (hM he)).2

/-- The degree of a legal `(r - 1)`-tuple that avoids `V i` in `evenTuples A` is the number of
vertices in `A i` or in its complement. -/
theorem degree_evenTuples (A : ∀ i, Finset (V i)) (i : ι) (z : ∀ i, V i) :
    degree (evenTuples A) {i}ᶜ z = #(A i) ∨
      degree (evenTuples A) {i}ᶜ z = Fintype.card (V i) - #(A i) := by
  have key (x : V i) : #{k | Function.update z i x k ∈ A k} =
      #{k ∈ univ.erase i | z k ∈ A k} + if x ∈ A i then 1 else 0 := by
    rw [card_filter, ← sum_erase_add _ _ (mem_univ i), card_filter]
    congr 1
    · exact sum_congr rfl fun k hk => by simp [(mem_erase.1 hk).1]
    · simp
  rw [degree_compl_singleton, ← card_compl]
  rcases Nat.even_or_odd #{k ∈ univ.erase i | z k ∈ A k} with h | h
  · right
    congr 1
    ext x
    by_cases hx : x ∈ A i <;> simp [evenTuples, key, hx, h]
  · left
    congr 1
    ext x
    by_cases hx : x ∈ A i <;> simp [evenTuples, key, hx, h]

variable (V) {n : ℕ}

/-- Example 1 of arXiv:0911.4008, due to D. Kühn and D. Osthus: if `r` is odd, `n` is even and `4`
does not divide `n`, then there is an `r`-partite `r`-graph with sides of `n` vertices in which
every legal `(r - 1)`-tuple has degree `n / 2` and that has no perfect matching. -/
theorem exists_degree_eq_half (hι : Odd (Fintype.card ι)) (hn : n % 4 = 2)
    (hV : ∀ i, Fintype.card (V i) = n) :
    ∃ H : Finset (∀ i, V i), (∀ i z, 2 * degree H {i}ᶜ z = n) ∧ ¬ ∃ M, IsPerfectMatching H M := by
  choose A _ hA using fun i => exists_subset_card_eq (s := (univ : Finset (V i))) (n := n / 2)
    (by rw [card_univ, hV]; omega)
  refine ⟨evenTuples A, fun i z => ?_, fun ⟨M, hM⟩ => not_isPerfectMatching_evenTuples ?_ M hM⟩
  · rcases degree_evenTuples A i z with h | h <;> rw [h, hA] <;> have := hV i <;> omega
  · simp only [hA, sum_const, card_univ, smul_eq_mul]
    exact hι.mul (Nat.odd_iff.2 (by omega))

/-- The second part of Example 1 of arXiv:0911.4008: for all `r, n ≥ 1` there is an `r`-partite
`r`-graph with sides of `n` vertices in which every legal `(r - 1)`-tuple has degree at least
`n / 2 - 1` and that has no perfect matching. -/
theorem exists_half_le_degree_add_one [Nonempty ι] (hn : 0 < n)
    (hV : ∀ i, Fintype.card (V i) = n) :
    ∃ H : Finset (∀ i, V i), (∀ i z, n ≤ 2 * (degree H {i}ᶜ z + 1)) ∧
      ¬ ∃ M, IsPerfectMatching H M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- one of two adjacent sizes for the set `A i₀` gives an odd sum
  obtain ⟨a, ha, hodd⟩ : ∃ a, (a = n / 2 ∨ a = n / 2 + 1) ∧
      Odd (∑ i ∈ univ.erase i₀, n / 2 + a) := by
    rcases Nat.even_or_odd (∑ i ∈ univ.erase i₀, n / 2 + n / 2) with h | h
    · exact ⟨_, Or.inr rfl, by rw [← add_assoc]; exact h.add_one⟩
    · exact ⟨_, Or.inl rfl, h⟩
  let c (i : ι) : ℕ := if i = i₀ then a else n / 2
  have hc (i : ι) : c i = n / 2 ∨ c i = n / 2 + 1 := by
    by_cases h : i = i₀ <;> simp [c, h, ha]
  choose A _ hA using fun i => exists_subset_card_eq (s := (univ : Finset (V i))) (n := c i)
    (by rw [card_univ, hV]; have := hc i; omega)
  refine ⟨evenTuples A, fun i z => ?_, fun ⟨M, hM⟩ => not_isPerfectMatching_evenTuples ?_ M hM⟩
  · rcases degree_evenTuples A i z with h | h <;> rw [h, hA] <;> have := hV i <;>
      have := hc i <;> omega
  · rw [← sum_erase_add _ _ (mem_univ i₀)]
    convert hodd using 2
    · exact sum_congr rfl fun i hi => by simp [hA, c, (mem_erase.1 hi).1]
    · simp [hA, c]

end Parity

end TopComb.PartiteHypergraph

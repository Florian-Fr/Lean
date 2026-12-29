module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import TopComb.GraphBraid.PatternHomology

/-!
# Patterns without occupied vertices

If no end of an edge is allowed, then the vertices of a pattern are empty, and the pattern is a
family of words, one for each edge. Different patterns of this kind are not comparable. Hence the
homology of their poset is concentrated in degree zero, where it is free on the families of words
with the given content. The poset is a model for the ordered configurations on a disjoint union of
intervals, one for each edge.

## Main definitions

* `TopComb.Multigraph.emptyPartEquiv`: the patterns as families of words.

## Main results

* `TopComb.Multigraph.card_labelPart_empty`: **for `k` different labels and `m ≥ 1` edges there are
  `k! * (k + m - 1).choose (m - 1)` patterns.**
* `TopComb.Multigraph.finrank_orderHomology_labelPart_empty`: this is the rank of the homology in
  degree zero.
* `TopComb.Multigraph.injective_letterMap_sub`: **the difference of the additions of a letter at the
  ends of two different edges is injective in homology in degree zero.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
-/

@[expose] public section

noncomputable section

open Set Module

universe u v w

namespace TopComb.Multigraph

open VertexState ContentPattern

section Words

variable {V : Type u} {E : Type v} {I : Type w} {Γ : Multigraph V E}

theorem isFreeAt_empty (v : V) : Γ.IsFreeAt ∅ v := fun _ h => h.elim

variable [Fintype V] [Fintype E] {c : Multiset I}

theorem state_eq_none_of_empty (p : Γ.contentPart ∅ c) (v : V) : p.1.state v = none :=
  isAllowed_empty_iff.1 p.2.2 v

/-- Different patterns without occupied vertices are not comparable. -/
theorem eq_of_le_of_empty (p q : Γ.contentPart ∅ c) (h : p ≤ q) : p = q :=
  Subtype.ext (eq_of_le_of_state h (state_eq_none_of_empty q))

theorem pointed_eq_of_le_of_empty (p q : Γ.PointedPart ∅ c) (h : p ≤ q) : p = q := by
  obtain ⟨l, p, q, h⟩ := h
  exact congrArg (Sigma.mk l) (Subtype.ext (eq_of_le_of_state h (isAllowed_empty_iff.1 q.2.2)))

/-- **The patterns without occupied vertices are the families of words** with the given content. -/
def emptyPartEquiv (Γ : Multigraph V E) (c : Multiset I) :
    Γ.contentPart ∅ c ≃ {w : E → List I // ∑ e, (w e : Multiset I) = c} where
  toFun p := ⟨p.1.word, by
    have h := p.2.1
    rwa [content, Finset.sum_eq_zero fun v _ => by rw [state_eq_none_of_empty p, label_none],
      zero_add] at h⟩
  invFun w := ⟨⟨fun _ => none, w.1, nofun⟩, by simpa [content] using w.2,
    isAllowed_empty_iff.2 fun _ => rfl⟩
  left_inv p := Subtype.ext (ContentPattern.ext
    (funext fun v => (state_eq_none_of_empty p v).symm) rfl)
  right_inv _ := rfl

end Words

/-! ### The number of the families of words -/

section Count

variable {E : Type v} [Fintype E]

private theorem sum_ofFn {I : Type w} (n : E → ℕ) (φ : (Σ e, Fin (n e)) → I) :
    ∑ e, (List.ofFn fun i => φ ⟨e, i⟩ : Multiset I) =
      (Finset.univ : Finset (Σ e, Fin (n e))).val.map φ := by
  have key : ∀ {α : Type v} [Fintype α] (g : α → I),
      (Finset.univ : Finset α).val.map g = ∑ a, {g a} := fun g => by
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map g), Multiset.map_map]
    rfl
  have key' : ∀ {m : ℕ} (g : Fin m → I),
      (Finset.univ : Finset (Fin m)).val.map g = ∑ a, {g a} := fun g => by
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map g), Multiset.map_map]
    rfl
  rw [key, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun e _ => by rw [← Fin.univ_val_map, key']

private theorem bijective_of_map_univ {α : Type v} [Fintype α] {k : ℕ} {φ : α → Fin k}
    (h : (Finset.univ : Finset α).val.map φ = (Finset.univ : Finset (Fin k)).val) :
    Function.Bijective φ := by
  constructor
  · have h1 : ((Finset.univ : Finset α).val.map φ).Nodup := h ▸ Finset.nodup _
    exact fun x y hxy => Multiset.inj_on_of_nodup_map h1 x (Finset.mem_univ x) y
      (Finset.mem_univ y) hxy
  · intro j
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 (h ▸ Finset.mem_univ j :
      j ∈ (Finset.univ : Finset α).val.map φ)
    exact ⟨x, hx⟩

open scoped Classical in
/-- The family of words with given lengths and with the letters given by a bijection. -/
private def wordsOf (k : ℕ) (x : Σ n : Finset.piAntidiag (Finset.univ : Finset E) k,
      ((Σ e, Fin (n.1 e)) ≃ Fin k)) :
    {w : E → List (Fin k) // ∑ e, (w e : Multiset (Fin k)) = (Finset.univ : Finset (Fin k)).val} :=
  ⟨fun e => List.ofFn fun i => x.2 ⟨e, i⟩, by
    rw [sum_ofFn]
    exact congrArg Finset.val (Finset.map_univ_equiv x.2)⟩

open scoped Classical in
private theorem bijective_wordsOf (k : ℕ) : Function.Bijective (wordsOf (E := E) k) := by
  constructor
  · rintro ⟨⟨n, hn⟩, φ⟩ ⟨⟨n', hn'⟩, φ'⟩ h
    have h1 : ∀ e, List.ofFn (fun i => φ ⟨e, i⟩) = List.ofFn fun i => φ' ⟨e, i⟩ := fun e =>
      congrFun (congrArg Subtype.val h) e
    obtain rfl : n = n' := funext fun e => by simpa using congrArg List.length (h1 e)
    obtain rfl : φ = φ' := Equiv.ext fun ⟨e, i⟩ => congrFun (List.ofFn_injective (h1 e)) i
    rfl
  · rintro ⟨w, hw⟩
    let φ : (Σ e, Fin (w e).length) → Fin k := fun x => (w x.1).get x.2
    have h1 : ∀ e, (List.ofFn fun i => φ ⟨e, i⟩) = w e := fun e => List.ofFn_get (w e)
    have hφ : Function.Bijective φ := bijective_of_map_univ (by
      rw [← sum_ofFn, ← hw]
      exact Finset.sum_congr rfl fun e _ => by rw [h1])
    refine ⟨⟨⟨fun e => (w e).length, ?_⟩, Equiv.ofBijective φ hφ⟩, Subtype.ext (funext h1)⟩
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun e _ => Finset.mem_univ e⟩
    have := Fintype.card_congr (Equiv.ofBijective φ hφ)
    simpa using this

/-- The number of the families of words in which each of `k` letters is used once. -/
theorem card_words (E : Type v) [Fintype E] (k : ℕ) :
    Nat.card {w : E → List (Fin k) // ∑ e, (w e : Multiset (Fin k)) =
      (Finset.univ : Finset (Fin k)).val} =
        k.factorial * (Fintype.card E + k - 1).choose k := by
  classical
  have h0 : (Finset.piAntidiag (Finset.univ : Finset E) k).card =
      (Finset.finsuppAntidiag (Finset.univ : Finset E) k).card :=
    (Finset.card_equiv Finsupp.equivFunOnFinite fun f => by simp).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_wordsOf (E := E) k)),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_congr rfl fun n _ => by
      have h1 := (Finset.mem_piAntidiag.1 n.2).1
      have h2 : Fintype.card (Σ e, Fin (n.1 e)) = k := by simpa using h1
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq h2), h2], Finset.sum_const, smul_eq_mul,
    mul_comm, Finset.card_univ, Fintype.card_coe, h0, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ]

end Count

/-! ### The homology -/

section Homology

variable {V E : Type u} {I : Type} {Γ : Multigraph V E} [Fintype V] [Fintype E]

/-- **The number of the patterns without occupied vertices** for `k` different labels, on a graph
with at least one edge. -/
theorem card_labelPart_empty [Nonempty E] (Γ : Multigraph V E) (k : ℕ) :
    Nat.card (Γ.labelPart ∅ k) =
      k.factorial * (k + Fintype.card E - 1).choose (Fintype.card E - 1) := by
  rw [Nat.card_congr (emptyPartEquiv Γ _), card_words]
  have hE : 0 < Fintype.card E := Fintype.card_pos
  rw [add_comm (Fintype.card E) k, ← Nat.choose_symm (show k ≤ k + Fintype.card E - 1 by omega),
    show k + Fintype.card E - 1 - k = Fintype.card E - 1 by omega]

variable (R : Type u) [CommRing R] {c : Multiset I} [Finite I]

/-- The homology in degree zero of the poset of the patterns without occupied vertices has the
classes of the patterns as a basis. -/
def emptyPartBasis (Γ : Multigraph V E) (c : Multiset I) :
    Basis (Γ.contentPart ∅ c) R (orderHomology R 0 (Γ.contentPart ∅ c)) :=
  orderPointBasis eq_of_le_of_empty

/-- The corresponding basis for the patterns with a distinguished label. -/
def emptyPointedPartBasis (Γ : Multigraph V E) (c : Multiset I) :
    Basis (Γ.PointedPart ∅ c) R (orderHomology R 0 (Γ.PointedPart ∅ c)) :=
  orderPointBasis pointed_eq_of_le_of_empty

/-- The addition of a letter in terms of the bases. -/
theorem orderHomologyMap_letterMap_basis (h : E × Bool) (y : Γ.PointedPart ∅ c) :
    orderHomologyMap R 0 (letterMap (h := h) (isFreeAt_empty _) c) (emptyPointedPartBasis R Γ c y) =
      emptyPartBasis R Γ c (letterMap (h := h) (isFreeAt_empty _) c y) := by
  rw [emptyPointedPartBasis, emptyPartBasis, orderPointBasis_apply, orderPointBasis_apply,
    orderHomologyMap_orderPointClass]

/-- **The difference of the additions of a letter** at the ends `a` and `b` of two different edges
is injective in degree zero: the addition at `a` raises the length of the word of the edge of `a`,
and the addition at `b` does not change it. -/
theorem injective_letterMap_sub {a b : E × Bool} (hab : a.1 ≠ b.1) (c : Multiset I) :
    Function.Injective (orderHomologyMap R 0 (letterMap (Γ := Γ) (h := a) (isFreeAt_empty _) c) -
      orderHomologyMap R 0 (letterMap (Γ := Γ) (h := b) (isFreeAt_empty _) c)) :=
  injective_orderHomologyMap_sub eq_of_le_of_empty pointed_eq_of_le_of_empty _ _
    (letterMap_injective _) (fun y => (y.2.1.word a.1).length) (fun p => (p.1.word a.1).length)
    (fun y => by rw [coe_letterMap, length_addLetter_word, ite_eq_left rfl])
    fun y => by rw [coe_letterMap, length_addLetter_word, ite_eq_right hab.symm, add_zero]

/-- The homology of the poset of the patterns without occupied vertices vanishes in positive
degrees. -/
theorem subsingleton_orderHomology_empty (Γ : Multigraph V E) (c : Multiset I) {i : ℕ}
    (hi : i ≠ 0) : Subsingleton (orderHomology R i (Γ.contentPart ∅ c)) :=
  subsingleton_orderHomology_of_discrete eq_of_le_of_empty hi

theorem free_orderHomology_empty (Γ : Multigraph V E) (c : Multiset I) (i : ℕ) :
    Module.Free R (orderHomology R i (Γ.contentPart ∅ c)) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact free_orderHomology_zero_of_discrete eq_of_le_of_empty
  · have := subsingleton_orderHomology_empty R Γ c hi
    infer_instance

/-- **The ranks for `k` different labels**, on a graph with at least one edge. In terms of
configuration spaces this is the case of a disjoint union of intervals in Proposition 3.10 of
arXiv:2510.00201. -/
theorem finrank_orderHomology_labelPart_empty [Nontrivial R] [Nonempty E] (Γ : Multigraph V E)
    (i k : ℕ) : finrank R (orderHomology R i (Γ.labelPart ∅ k)) =
      if i = 0 then k.factorial * (k + Fintype.card E - 1).choose (Fintype.card E - 1) else 0 := by
  split_ifs with hi
  · subst hi
    rw [finrank_orderHomology_zero_of_discrete eq_of_le_of_empty, card_labelPart_empty]
  · have := subsingleton_orderHomology_empty R Γ (Finset.univ : Finset (Fin k)).val hi
    exact finrank_zero_of_subsingleton

end Homology

end TopComb.Multigraph

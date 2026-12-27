module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Relation
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Linear extensions of a finite partial order

Orderings of a finite set `X` are regarded as relations `X → X → Prop`.

* `TopComb.PosetSorting.linearExtensions r`: the finite set of the linear orderings of `X` that
  contain `r`. It is not empty if `r` is a partial ordering, and it has one element if and only if
  `r` is linear (`linearExtensions_nonempty`, `card_linearExtensions_eq_one_iff`).
* `TopComb.PosetSorting.addPair r a b`: the ordering `r` together with the information `a ≤ b`. It
  is the reflexive and transitive closure of `r ∪ {(a, b)}` (`transGen_eq_addPair`).
* `card_linearExtensions_addPair_add`: a linear extension of `r` puts `a` before `b` or `b` before
  `a`, and so the numbers of linear extensions of `r + (a, b)` and `r + (b, a)` add up to the number
  for `r`.
* `card_linearExtensions_eq`: there are `n!` linear orderings of a set of `n` elements. They
  correspond to the bijections of `X` with `Fin n` (`exists_eq_ofEquiv`).

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open Finset

open scoped Nat

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s : X → X → Prop} {a b : X}

/-- The set of the linear extensions of an ordering `r` of a finite set `X`: the linear orderings of
`X` that contain `r`. -/
noncomputable def linearExtensions (r : X → X → Prop) : Finset (X → X → Prop) :=
  (Set.toFinite {s | IsLinearOrder X s ∧ ∀ a b, r a b → s a b}).toFinset

@[simp]
theorem mem_linearExtensions :
    s ∈ linearExtensions r ↔ IsLinearOrder X s ∧ ∀ a b, r a b → s a b := by
  simp [linearExtensions]

/-- A partial ordering has a linear extension. -/
theorem linearExtensions_nonempty (r : X → X → Prop) [IsPartialOrder X r] :
    (linearExtensions r).Nonempty := by
  obtain ⟨s, h1, h2⟩ := extend_partialOrder r
  exact ⟨s, mem_linearExtensions.2 ⟨h1, h2⟩⟩

theorem card_linearExtensions_pos (r : X → X → Prop) [IsPartialOrder X r] :
    0 < #(linearExtensions r) :=
  card_pos.2 (linearExtensions_nonempty r)

omit [Fintype X] in
/-- Two linear orderings are equal if one of them contains the other. -/
theorem eq_of_forall_imp [IsLinearOrder X r] [IsPartialOrder X s] (h : ∀ a b, r a b → s a b) :
    s = r := by
  ext a b
  refine ⟨fun hs => ?_, h a b⟩
  rcases total_of r a b with h1 | h1
  · exact h1
  · rw [antisymm_of s hs (h b a h1)]
    exact refl_of r b

/-- A linear ordering is its only linear extension. -/
theorem linearExtensions_eq_singleton [IsLinearOrder X r] : linearExtensions r = {r} := by
  ext s
  rw [mem_linearExtensions, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ => eq_of_forall_imp h2, ?_⟩
  rintro rfl
  exact ⟨inferInstance, fun _ _ h => h⟩

/-! ### The outcome of a comparison -/

/-- The ordering that is obtained from `r` by the information that `a` precedes `b`. -/
def addPair (r : X → X → Prop) (a b : X) : X → X → Prop :=
  fun x y => r x y ∨ r x a ∧ r b y

omit [Fintype X] in
theorem addPair_self [IsPreorder X r] : addPair r a b a b :=
  Or.inr ⟨refl_of r a, refl_of r b⟩

omit [Fintype X] in
/-- `r + (a, b)` is the transitive closure of the relation `r ∪ {(a, b)}`. -/
theorem transGen_eq_addPair [IsPreorder X r] :
    Relation.TransGen (fun x y => r x y ∨ x = a ∧ y = b) = addPair r a b := by
  ext x y
  constructor
  · intro h
    induction h with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact addPair_self
    | tail _ h ih =>
      rcases h with h | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩
        · exact Or.inl (trans_of r h1 h)
        · exact Or.inr ⟨h1, trans_of r h2 h⟩
      · exact Or.inr ⟨ih.elim id And.left, refl_of r _⟩
  · unfold addPair
    rintro (h | ⟨h1, h2⟩)
    · exact .single (Or.inl h)
    · have h3 : Relation.TransGen (fun x y => r x y ∨ x = a ∧ y = b) x a := .single (Or.inl h1)
      exact (h3.tail (c := b) (Or.inr ⟨rfl, rfl⟩)).tail (Or.inl h2)

omit [Fintype X] in
/-- `r + (a, b)` is a partial ordering unless `b < a` in `r`. -/
theorem isPartialOrder_addPair [IsPartialOrder X r] (h : ¬ r b a) :
    IsPartialOrder X (addPair r a b) where
  refl x := Or.inl (refl_of r x)
  trans x y z := by
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact Or.inl (trans_of r h1 h3)
    · exact Or.inr ⟨trans_of r h1 h3, h4⟩
    · exact Or.inr ⟨h1, trans_of r h2 h3⟩
    · exact Or.inr ⟨h1, h4⟩
  antisymm x y := by
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact antisymm_of r h1 h3
    · exact (h (trans_of r h4 (trans_of r h1 h3))).elim
    · exact (h (trans_of r h2 (trans_of r h3 h1))).elim
    · exact (h (trans_of r h2 h3)).elim

open Classical in
/-- The linear extensions of `r + (a, b)` are those of `r` that put `a` before `b`. -/
theorem linearExtensions_addPair [IsPreorder X r] (a b : X) :
    linearExtensions (addPair r a b) = {s ∈ linearExtensions r | s a b} := by
  ext s
  simp only [mem_linearExtensions, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun x y h => h2 x y (Or.inl h)⟩, h2 a b addPair_self⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rintro x y (h | ⟨h4, h5⟩)
    · exact h2 x y h
    · exact trans_of s (trans_of s (h2 _ _ h4) h3) (h2 _ _ h5)

/-- `e(r + (a, b)) + e(r + (b, a)) = e(r)` for the numbers of linear extensions, if `a` and `b` are
different. -/
theorem card_linearExtensions_addPair_add [IsPreorder X r] (h : a ≠ b) :
    #(linearExtensions (addPair r a b)) + #(linearExtensions (addPair r b a)) =
      #(linearExtensions r) := by
  classical
  rw [linearExtensions_addPair, linearExtensions_addPair,
    ← card_filter_add_card_filter_not (s := linearExtensions r) (fun s => s a b)]
  congr 2
  refine filter_congr fun s hs => ?_
  have h1 := (mem_linearExtensions.1 hs).1
  exact ⟨fun h2 h3 => h (antisymm_of s h3 h2), fun h2 => (total_of s a b).resolve_left h2⟩

/-- A partial ordering is linear if and only if it has only one linear extension. -/
theorem card_linearExtensions_eq_one_iff [IsPartialOrder X r] :
    #(linearExtensions r) = 1 ↔ IsLinearOrder X r := by
  refine ⟨fun h => ?_, fun h => by rw [linearExtensions_eq_singleton, card_singleton]⟩
  refine { toTotal := ⟨fun a b => ?_⟩ }
  by_contra! h1
  have h2 := card_linearExtensions_addPair_add (r := r) (a := a) (b := b)
    (fun h3 => h1.1 (h3 ▸ refl_of r a))
  have := isPartialOrder_addPair h1.1
  have := isPartialOrder_addPair h1.2
  have h3 := card_linearExtensions_pos (addPair r a b)
  have h4 := card_linearExtensions_pos (addPair r b a)
  omega

/-! ### Linear orderings and bijections with `Fin n` -/

section OfEquiv

variable {n : ℕ}

omit [Fintype X] in
/-- The linear ordering of `X` in which `a` has the position `e a`. -/
def ofEquiv (e : X ≃ Fin n) : X → X → Prop := fun a b => e a ≤ e b

omit [Fintype X] in
theorem ofEquiv_apply (e : X ≃ Fin n) (a b : X) : ofEquiv e a b ↔ e a ≤ e b := Iff.rfl

omit [Fintype X] in
instance (e : X ≃ Fin n) : IsLinearOrder X (ofEquiv e) where
  refl _ := le_refl _
  trans _ _ _ h1 h2 := le_trans (α := Fin n) h1 h2
  antisymm _ _ h1 h2 := e.injective (le_antisymm (α := Fin n) h1 h2)
  total _ _ := le_total (α := Fin n) _ _

/-- The number of the elements of `X` up to `a` in the ordering given by `e` is `e a + 1`. -/
theorem card_ofEquiv (e : X ≃ Fin n) (a : X) [DecidablePred fun x => ofEquiv e x a] :
    #{x | ofEquiv e x a} = (e a : ℕ) + 1 := by
  rw [← Fin.card_Iic, ← card_map e.toEmbedding]
  congr 1
  ext i
  simp only [mem_map_equiv, mem_filter_univ, mem_Iic, ofEquiv_apply, Equiv.apply_symm_apply]

theorem ofEquiv_injective : Function.Injective (ofEquiv : X ≃ Fin n → X → X → Prop) := by
  classical
  intro e f h
  ext a
  have h1 := card_ofEquiv e a
  have h2 := card_ofEquiv f a
  simp only [h] at h1
  omega

/-- Every linear ordering of a set of `n` elements is given by a bijection with `Fin n`. -/
theorem exists_eq_ofEquiv (hn : Fintype.card X = n) (s : X → X → Prop) [hs : IsLinearOrder X s] :
    ∃ e : X ≃ Fin n, s = ofEquiv e := by
  classical
  let _ : LinearOrder X :=
    { le := s
      le_refl := refl_of s
      le_trans := fun _ _ _ => trans_of s
      le_antisymm := fun _ _ => antisymm_of s
      le_total := total_of s
      toDecidableLE := Classical.decRel _ }
  let f := (Fintype.orderIsoFinOfCardEq X hn).symm
  refine ⟨f.toEquiv, ?_⟩
  ext a b
  exact (f.le_iff_le (x := a) (y := b)).symm

end OfEquiv

/-- There are `n!` linear orderings of a set of `n` elements: this is the number of linear
extensions of the ordering in which no two different elements are comparable. -/
theorem card_linearExtensions_eq :
    #(linearExtensions (Eq : X → X → Prop)) = (Fintype.card X)! := by
  classical
  have h : linearExtensions (Eq : X → X → Prop) =
      univ.image (ofEquiv : X ≃ Fin (Fintype.card X) → X → X → Prop) := by
    ext s
    simp only [mem_linearExtensions, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨e, he⟩ := exists_eq_ofEquiv rfl s
      exact ⟨e, he.symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨inferInstance, fun a b h => h ▸ refl_of (ofEquiv e) a⟩
  rw [h, card_image_of_injective _ ofEquiv_injective, card_univ,
    Fintype.card_equiv (Fintype.equivFin X)]

/-- The number of linear extensions does not change if the elements are renamed. -/
theorem card_linearExtensions_congr {Y : Type*} [Fintype Y] (e : X ≃ Y) {q : Y → Y → Prop}
    (h : ∀ a b, r a b ↔ q (e a) (e b)) : #(linearExtensions r) = #(linearExtensions q) := by
  refine card_bij' (fun s _ => fun a b => s (e.symm a) (e.symm b))
    (fun s _ => fun a b => s (e a) (e b))
    (fun s hs => ?_) (fun s hs => ?_) (fun s _ => ?_) (fun s _ => ?_)
  · obtain ⟨h1, h2⟩ := mem_linearExtensions.1 hs
    exact mem_linearExtensions.2 ⟨e.symm.injective.isLinearOrder_onFun (r := s),
      fun a b hab => h2 _ _ ((h _ _).2 (by simpa using hab))⟩
  · obtain ⟨h1, h2⟩ := mem_linearExtensions.1 hs
    exact mem_linearExtensions.2 ⟨e.injective.isLinearOrder_onFun (r := s),
      fun a b hab => h2 _ _ ((h _ _).1 hab)⟩
  · ext a b
    simp
  · ext a b
    simp

end TopComb.PosetSorting

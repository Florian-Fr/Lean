module

public import TopComb.PosetProducts.BooleanRees
public import TopComb.PosetHomology.InvariantPartitions

/-!
# Euler characteristics of ordinal sums and of fibers

For a finite poset `X` let `χ̃(X)` be the reduced Euler characteristic of the order complex of `X`.
It is the value `μ(⊥, ⊤)` of the Möbius function of the poset `X` with an additional least and an
additional greatest element.

* `TopComb.PosetProducts.reducedEulerChar_eq_sum_Iio`,
  `TopComb.PosetProducts.reducedEulerChar_eq_sum_Ioi`: the recursions
  `χ̃(X) = -(1 + ∑_x χ̃(X_{<x})) = -(1 + ∑_x χ̃(X_{>x}))`.
* `TopComb.PosetProducts.reducedEulerChar_sumLex`: `χ̃(A ⊕ B) = -χ̃(A) χ̃(B)` for ordinal sums.
* `TopComb.PosetProducts.reducedEulerChar_eq_sub_sum_fibers`: for a monotone map `f : P → Q`,
  `χ̃(P) = χ̃(Q) - ∑_q χ̃(f⁻¹(Q_{≤q})) χ̃(Q_{>q})`.
* `TopComb.PosetProducts.reducedEulerChar_eq_add_sum_sumLex`: the same formula with the ordinal sums
  of the fibers and the posets `Q_{>q}`. This is the numerical form of the homotopy type of `P` in
  the fiber theorem of Björner, Wachs and Welker; it holds without a hypothesis on the
  connectivity of the fibers.

## References

* A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005),
  1877–1899.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

universe u v

namespace TopComb.PosetProducts

/-- A function `f` with `1 + ∑_{y ≤ x} f y = 0` for all `x` determines the reduced Euler
characteristic. -/
theorem reducedEulerChar_eq_of_forall_sum_eq_zero {X : Type u} [PartialOrder X] [Fintype X]
    [DecidableLE X] {f : X → ℤ} (hf : ∀ x, 1 + ∑ y, (if y ≤ x then f y else 0) = 0) :
    (orderComplex X).reducedEulerChar = -(1 + ∑ y, f y) := by
  classical
  obtain ⟨f', hf', h⟩ := exists_reducedEulerChar_orderComplex_eq X
  have key (x : X) : f' x = f x := by
    have hwf := Finite.wellFounded_of_trans_of_irrefl ((· < ·) : X → X → Prop)
    induction x using hwf.induction with
    | h x hx =>
      have h₁ := hf x
      have h₂ := hf' x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left le_rfl] at h₁ h₂
      have h₃ : ∑ y ∈ Finset.univ.erase x, (if y ≤ x then f' y else 0) =
          ∑ y ∈ Finset.univ.erase x, (if y ≤ x then f y else 0) :=
        Finset.sum_congr rfl fun y hy => ite_congr rfl
          (fun hyx => hx y (lt_of_le_of_ne hyx (Finset.mem_erase.1 hy).1)) fun _ => rfl
      linarith
  rw [h, Finset.sum_congr rfl fun y _ => key y]

/-- **The recursion for the reduced Euler characteristic**: `χ̃(X) = -(1 + ∑_x χ̃(X_{<x}))`. -/
theorem reducedEulerChar_eq_sum_Iio (X : Type u) [PartialOrder X] [Fintype X] :
    (orderComplex X).reducedEulerChar =
      -(1 + ∑ x : X, (orderComplex (Set.Iio x)).reducedEulerChar) := by
  classical
  obtain ⟨f, hf, hχ⟩ := exists_reducedEulerChar_orderComplex_eq X
  suffices h : ∀ x, f x = (orderComplex (Set.Iio x)).reducedEulerChar by
    rw [hχ, Finset.sum_congr rfl fun x _ => h x]
  intro x
  have hsub (g : X → ℤ) : ∑ y : Set.Iio x, g y.1 = ∑ y, if y < x then g y else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun y => by simp) g).symm
  rw [reducedEulerChar_eq_of_forall_sum_eq_zero (f := fun y : Set.Iio x => f y.1) fun y => ?_]
  · have h := hf x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left le_rfl] at h
    have h₁ : ∑ y ∈ Finset.univ.erase x, (if y ≤ x then f y else 0) = ∑ y : Set.Iio x, f y.1 := by
      refine Eq.trans ?_ ((Finset.sum_erase (a := x) _ (by simp)).trans (hsub f).symm)
      refine Finset.sum_congr rfl fun y hy => ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      exact ⟨fun h => lt_of_le_of_ne h (Finset.mem_erase.1 hy).1, le_of_lt⟩
    rw [← h₁]
    linarith
  · refine Eq.trans (congrArg _ ?_) (hf y.1)
    refine (hsub fun z => if z ≤ y.1 then f z else 0).trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ≤ y.1
    · rw [ite_eq_left (hz.trans_lt y.2)]
    · rw [ite_eq_right hz, ite_self]

/-- Dual posets have the same reduced Euler characteristic. -/
theorem reducedEulerChar_orderComplex_dual {X : Type u} {Y : Type v} [PartialOrder X]
    [PartialOrder Y] (e : X ≃o Yᵒᵈ) :
    (orderComplex X).reducedEulerChar = (orderComplex Y).reducedEulerChar := by
  classical
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_reducedEulerChar,
    ← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_reducedEulerChar,
    ← map_orderComplex_dual e]
  exact (reducedEulerChar_map_of_injective (f := fun x => OrderDual.ofDual (e x))
    (OrderDual.ofDual.injective.comp e.injective)).symm

/-- **The dual recursion for the reduced Euler characteristic**:
`χ̃(X) = -(1 + ∑_x χ̃(X_{>x}))`. -/
theorem reducedEulerChar_eq_sum_Ioi (X : Type u) [PartialOrder X] [Fintype X] :
    (orderComplex X).reducedEulerChar =
      -(1 + ∑ x : X, (orderComplex (Set.Ioi x)).reducedEulerChar) := by
  let _ : Fintype Xᵒᵈ := inferInstanceAs (Fintype X)
  rw [← reducedEulerChar_orderComplex_dual (OrderIso.refl Xᵒᵈ), reducedEulerChar_eq_sum_Iio Xᵒᵈ]
  refine congrArg (fun z => -(1 + z)) (Fintype.sum_equiv OrderDual.ofDual _ _ fun x => ?_)
  refine reducedEulerChar_orderComplex_dual ?_
  exact
    { toFun := fun y => OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
      invFun := fun y => ⟨OrderDual.toDual (OrderDual.ofDual y).1, (OrderDual.ofDual y).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- The recursion for the elements `x` of a poset: `1 + ∑_{y ≤ x} χ̃(X_{<y}) = 0`. -/
theorem one_add_sum_Iio_eq_zero (X : Type u) [PartialOrder X] [Fintype X] [DecidableLE X] (x : X) :
    1 + ∑ y : X, (if y ≤ x then (orderComplex (Set.Iio y)).reducedEulerChar else 0) = 0 := by
  classical
  have h := reducedEulerChar_eq_sum_Iio (Set.Iio x)
  have h₁ : ∑ y : Set.Iio x, (orderComplex (Set.Iio y)).reducedEulerChar =
      ∑ y ∈ Finset.univ.erase x,
        (if y ≤ x then (orderComplex (Set.Iio y)).reducedEulerChar else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun y _ => y.1) (fun y hy => ⟨y, ?_⟩) ?_ ?_ ?_ ?_ ?_
    · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hy
      exact lt_of_le_of_ne h₂ (Finset.mem_erase.1 h₁).1
    · exact fun y _ => Finset.mem_filter.2
        ⟨Finset.mem_erase.2 ⟨ne_of_lt y.2, Finset.mem_univ _⟩, le_of_lt y.2⟩
    · exact fun _ _ => Finset.mem_univ _
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro y _
      refine reducedEulerChar_orderComplex_orderIso ?_
      exact
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, lt_trans z.2 y.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left le_rfl, ← h₁, h]
  ring

/-- The dual recursion for the elements `x` of a poset: `1 + ∑_{y ≥ x} χ̃(X_{>y}) = 0`. -/
theorem one_add_sum_Ioi_eq_zero (X : Type u) [PartialOrder X] [Fintype X] [DecidableLE X] (x : X) :
    1 + ∑ y : X, (if x ≤ y then (orderComplex (Set.Ioi y)).reducedEulerChar else 0) = 0 := by
  let _ : Fintype Xᵒᵈ := inferInstanceAs (Fintype X)
  let _ : DecidableLE Xᵒᵈ := fun a b => inferInstanceAs (Decidable (b.ofDual ≤ a.ofDual))
  refine Eq.trans (congrArg _ ?_) (one_add_sum_Iio_eq_zero Xᵒᵈ (OrderDual.toDual x))
  refine Fintype.sum_equiv OrderDual.toDual _ _ fun y => ?_
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  refine (reducedEulerChar_orderComplex_dual ?_).symm
  exact
    { toFun := fun z => OrderDual.toDual ⟨OrderDual.ofDual z.1, z.2⟩
      invFun := fun z => ⟨OrderDual.toDual (OrderDual.ofDual z).1, (OrderDual.ofDual z).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-! ### Fibers -/

/-- **The Euler characteristics of the fibers of a poset map.** For a monotone map `f : P → Q` of
finite posets, `χ̃(P) = χ̃(Q) - ∑_q χ̃(f⁻¹(Q_{≤q})) χ̃(Q_{>q})`. -/
theorem reducedEulerChar_eq_sub_sum_fibers {P : Type u} {Q : Type v} [PartialOrder P]
    [PartialOrder Q] [Finite P] [Fintype Q] (f : P →o Q) :
    (orderComplex P).reducedEulerChar = (orderComplex Q).reducedEulerChar -
      ∑ q : Q, (orderComplex {p | f p ≤ q}).reducedEulerChar *
        (orderComplex (Set.Ioi q)).reducedEulerChar := by
  classical
  have := Fintype.ofFinite P
  let a (p : P) : ℤ := (orderComplex (Set.Iio p)).reducedEulerChar
  let b (q : Q) : ℤ := (orderComplex (Set.Ioi q)).reducedEulerChar
  have hfib (q : Q) : (orderComplex {p | f p ≤ q}).reducedEulerChar =
      -(1 + ∑ p, if f p ≤ q then a p else 0) := by
    rw [reducedEulerChar_eq_sum_Iio, ← Finset.sum_filter]
    refine congrArg (fun z => -(1 + z)) ?_
    refine Finset.sum_bij' (fun p _ => p.1) (fun p hp => ⟨p, (Finset.mem_filter.1 hp).2⟩)
      (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) fun p _ => ?_
    refine reducedEulerChar_orderComplex_orderIso ?_
    exact
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, (f.monotone (le_of_lt z.2)).trans p.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  have hb (q : Q) : ∑ q', (if q ≤ q' then b q' else 0) = -1 := by
    linarith [one_add_sum_Ioi_eq_zero Q q]
  have h₁ : ∑ q, (∑ p, if f p ≤ q then a p else 0) * b q = -∑ p, a p := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc ∑ q, (if f p ≤ q then a p else 0) * b q = a p * ∑ q, (if f p ≤ q then b q else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [ite_mul, mul_ite, zero_mul, mul_zero]
      _ = -a p := by rw [hb, mul_neg_one]
  have h₂ : ∑ q, (orderComplex {p | f p ≤ q}).reducedEulerChar * b q =
      -∑ q, b q - ∑ q, (∑ p, if f p ≤ q then a p else 0) * b q := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hfib]
    ring
  rw [h₂, h₁, reducedEulerChar_eq_sum_Iio P, reducedEulerChar_eq_sum_Ioi Q]
  ring

/-! ### Ordinal sums -/

/-- The part of an ordinal sum below an element of the second summand. -/
def sumLexIioInrIso {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B] (b : B) :
    Set.Iio (toLex (Sum.inr b) : A ⊕ₗ B) ≃o A ⊕ₗ Set.Iio b where
  toFun x := match x with
    | ⟨.inl a, _⟩ => toLex (.inl a)
    | ⟨.inr b', h⟩ => toLex (.inr ⟨b', Sum.Lex.inr_lt_inr_iff.1 h⟩)
  invFun x := match x with
    | .inl a => ⟨toLex (.inl a), Sum.Lex.inl_lt_inr a b⟩
    | .inr b' => ⟨toLex (.inr b'.1), Sum.Lex.inr_lt_inr_iff.2 b'.2⟩
  left_inv x := by rcases x with ⟨a | b', h⟩ <;> rfl
  right_inv x := by rcases x with a | b' <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a | b₁, h₁⟩ <;> rcases y with ⟨a' | b₂, h₂⟩
    · exact Sum.Lex.inl_le_inl_iff.trans Sum.Lex.inl_le_inl_iff.symm
    · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
    · have h : b₁ ≤ b₂ ↔ (toLex (Sum.inr b₁) : A ⊕ₗ B) ≤ toLex (Sum.inr b₂) :=
        Sum.Lex.inr_le_inr_iff.symm
      exact Sum.Lex.inr_le_inr_iff.trans h

/-- The part of an ordinal sum below an element of the first summand. -/
def sumLexIioInlIso {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B] (a : A) :
    Set.Iio a ≃o Set.Iio (toLex (Sum.inl a) : A ⊕ₗ B) where
  toFun x := ⟨toLex (.inl x.1), Sum.Lex.inl_lt_inl_iff.2 x.2⟩
  invFun x := match x with
    | ⟨.inl a', h⟩ =>
      have h' : (toLex (Sum.inl a') : A ⊕ₗ B) < toLex (Sum.inl a) := h
      ⟨a', Sum.Lex.inl_lt_inl_iff.1 h'⟩
    | ⟨.inr b, h⟩ =>
      have h' : (toLex (Sum.inr b) : A ⊕ₗ B) < toLex (Sum.inl a) := h
      (Sum.Lex.not_inr_lt_inl h').elim
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨a' | b, h⟩
    · rfl
    · exact (Sum.Lex.not_inr_lt_inl h).elim
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

/-- **The Euler characteristic of an ordinal sum**: `χ̃(A ⊕ B) = -χ̃(A) χ̃(B)`. -/
theorem reducedEulerChar_sumLex {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B]
    [Finite A] [Finite B] : (orderComplex (A ⊕ₗ B)).reducedEulerChar =
      -((orderComplex A).reducedEulerChar * (orderComplex B).reducedEulerChar) := by
  classical
  have := Fintype.ofFinite A
  suffices key : ∀ (n : ℕ) (B : Type v) [PartialOrder B] [Fintype B], Fintype.card B = n →
      (orderComplex (A ⊕ₗ B)).reducedEulerChar =
        -((orderComplex A).reducedEulerChar * (orderComplex B).reducedEulerChar) from
    have := Fintype.ofFinite B
    key _ B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B _ _ hB
    let _ : Fintype (A ⊕ₗ B) := inferInstanceAs (Fintype (A ⊕ B))
    have h₁ : ∑ x : A ⊕ₗ B, (orderComplex (Set.Iio x)).reducedEulerChar =
        ∑ a : A, (orderComplex (Set.Iio a)).reducedEulerChar -
          (orderComplex A).reducedEulerChar *
            ∑ b : B, (orderComplex (Set.Iio b)).reducedEulerChar := by
      refine (Fintype.sum_sum_type fun x : A ⊕ B =>
        (orderComplex (Set.Iio (toLex x))).reducedEulerChar).trans ?_
      rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine congrArg₂ _ (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun b _ => ?_)
      · exact (reducedEulerChar_orderComplex_orderIso (sumLexIioInlIso a)).symm
      · rw [reducedEulerChar_orderComplex_orderIso (sumLexIioInrIso b)]
        refine ih _ ?_ (Set.Iio b) rfl
        rw [← hB]
        exact Fintype.card_subtype_lt (x := b) (lt_irrefl b)
    rw [reducedEulerChar_eq_sum_Iio (A ⊕ₗ B), h₁, reducedEulerChar_eq_sum_Iio B]
    have hA := reducedEulerChar_eq_sum_Iio A
    linear_combination -hA

/-- **The Euler characteristics of the fibers of a poset map**, with ordinal sums: for a monotone
map `f : P → Q` of finite posets, `χ̃(P) = χ̃(Q) + ∑_q χ̃(f⁻¹(Q_{≤q}) ⊕ Q_{>q})`. -/
theorem reducedEulerChar_eq_add_sum_sumLex {P : Type u} {Q : Type v} [PartialOrder P]
    [PartialOrder Q] [Finite P] [Fintype Q] (f : P →o Q) :
    (orderComplex P).reducedEulerChar = (orderComplex Q).reducedEulerChar +
      ∑ q : Q, (orderComplex ({p | f p ≤ q} ⊕ₗ Set.Ioi q)).reducedEulerChar := by
  rw [reducedEulerChar_eq_sub_sum_fibers f, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ => reducedEulerChar_sumLex.symm)

end TopComb.PosetProducts

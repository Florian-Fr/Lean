module

public import TopComb.PosetProducts.FacePoset
public import TopComb.PosetProducts.ProductIntervals
public import TopComb.StrictImplications.TwoDimensional

/-!
# The poset of the partial transversals

A partial transversal of `n` disjoint copies of a finite set `A` is a set `C ⊆ Fin n × A` that
contains at most one element of each copy `{i} × A`. The nonempty partial transversals are the
simplices of the join of `n` copies of the discrete set `A`. With the empty set and a greatest
element they form the face poset of the generalized cross polytopes, and with the opposite order
that of the generalized cubes.

* `TopComb.ComplexPolytopes.Transversal`: the partial transversals, ordered by inclusion.
* `TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_level`: the ordinal sum of `n` antichains `A` is
  homotopy Cohen–Macaulay.
* `TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal`: **the poset of the nonempty
  partial transversals is homotopy Cohen–Macaulay**, since it is the poset of the nonempty chains of
  this ordinal sum.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike TopologicalSpace

namespace TopComb.ComplexPolytopes

/-! ### Ordinal sums of antichains -/

/-- The ordinal sum of `n` copies of the antichain `A`: the pairs `(i, a)`, where `(i, a) < (j, b)`
means `i < j`. -/
def Level (n : ℕ) (A : Type*) : Type _ := Fin n × A

namespace Level

variable {n : ℕ} {A : Type*}

instance [DecidableEq A] : DecidableEq (Level n A) := inferInstanceAs (DecidableEq (Fin n × A))

instance [Finite A] : Finite (Level n A) := inferInstanceAs (Finite (Fin n × A))

instance : PartialOrder (Level n A) where
  le p q := p = q ∨ p.1 < q.1
  lt p q := p.1 < q.1
  le_refl p := .inl rfl
  le_trans p q r := by
    rintro (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
  le_antisymm p q := by
    rintro (rfl | h) (h' | h')
    exacts [rfl, rfl, h'.symm, absurd h (lt_asymm h')]
  lt_iff_le_not_ge p q := by
    constructor
    · refine fun h => ⟨.inr h, ?_⟩
      rintro (rfl | h')
      exacts [lt_irrefl _ h, lt_asymm h h']
    · rintro ⟨rfl | h, h'⟩
      exacts [absurd (.inl rfl) h', h]

theorem le_iff {p q : Level n A} : p ≤ q ↔ p = q ∨ p.1 < q.1 := Iff.rfl

theorem lt_iff {p q : Level n A} : p < q ↔ p.1 < q.1 := Iff.rfl

theorem le_or_le_iff {p q : Level n A} : p ≤ q ∨ q ≤ p ↔ (p.1 = q.1 → p = q) := by
  rw [le_iff, le_iff]
  constructor
  · rintro ((rfl | h) | (rfl | h)) h'
    exacts [rfl, absurd h' h.ne, rfl, absurd h' h.ne']
  · intro h
    rcases lt_trichotomy p.1 q.1 with h' | h' | h'
    exacts [.inl (.inr h'), .inl (.inl (h h')), .inr (.inr h')]

/-- The first copy and the others. -/
def succIso (n : ℕ) (A : Type*) : Level 1 A ⊕ₗ Level n A ≃o Level (n + 1) A where
  toFun x := match ofLex x with
    | .inl p => (0, p.2)
    | .inr p => (p.1.succ, p.2)
  invFun p := Fin.cases (toLex (.inl (0, p.2))) (fun i => toLex (.inr (i, p.2))) p.1
  left_inv x := by
    rcases x with ⟨i, a⟩ | ⟨i, a⟩
    · obtain rfl := Subsingleton.elim i 0
      rfl
    · rfl
  right_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  map_rel_iff' := by
    rintro (p | p) (q | q)
    · refine Iff.trans ?_ Sum.Lex.inl_le_inl_iff.symm
      obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      change (((0 : Fin (n + 1)), a) = (0, b) ∨ (0 : Fin (n + 1)) < 0) ↔
        (((0 : Fin 1), a) = (0, b) ∨ (0 : Fin 1) < 0)
      simp
    · exact iff_of_true (.inr (Fin.succ_pos q.1)) (Sum.Lex.inl_le_inr p q)
    · refine iff_of_false ?_ Sum.Lex.not_inr_le_inl
      rintro (h | h)
      · exact Fin.succ_ne_zero p.1 (congrArg Prod.fst h)
      · exact Fin.not_lt_zero _ h
    · refine Iff.trans ?_ Sum.Lex.inr_le_inr_iff.symm
      obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      change ((i.succ, a) = (j.succ, b) ∨ i.succ < j.succ) ↔ ((i, a) = (j, b) ∨ i < j)
      simp

end Level

/-- A complex without edges is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_of_card_le_one {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (h : ∀ σ ∈ K, σ.card ≤ 1) :
    IsHomotopyCohenMacaulay K := by
  intro σ _ τ hτ
  have := StrictImplications.card_add_card_le_of_mem_link h hτ
  rw [show τ.card - 1 = 0 by omega]
  exact ⟨NerveConn.nonempty_poly_of_mem hτ, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **The ordinal sum of `n` finite antichains is homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_level (n : ℕ) (A : Type*) [Finite A] [DecidableEq A] :
    IsHomotopyCohenMacaulay (orderComplex (Level n A)).toPreAbstractSimplicialComplex := by
  have hone {k : ℕ} (hk : k ≤ 1) :
      IsHomotopyCohenMacaulay (orderComplex (Level k A)).toPreAbstractSimplicialComplex := by
    refine isHomotopyCohenMacaulay_of_card_le_one fun σ hσ => card_le_one.2 fun p hp q hq => ?_
    exact Level.le_or_le_iff.1 ((mem_orderComplex_iff'.1 hσ).2 p hp q hq)
      (Fin.ext (by have := p.1.2; have := q.1.2; omega))
  induction n with
  | zero => exact hone zero_le_one
  | succ n ih =>
    exact (isHomotopyCohenMacaulay_orderComplex_congr (Level.succIso n A)).1
      (isHomotopyCohenMacaulay_orderComplex_sumLex (hone le_rfl) ih)

/-! ### Partial transversals -/

/-- The partial transversals: the sets of pairs `(i, a)` that contain at most one pair for each
`i`. -/
abbrev Transversal (n : ℕ) (A : Type*) : Type _ :=
  {C : Finset (Fin n × A) // ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q}

namespace Transversal

variable {n : ℕ} {A : Type*}

instance [Finite A] : Finite (WithTop (Transversal n A)) :=
  inferInstanceAs (Finite (Option (Transversal n A)))

instance [Finite A] : Finite (WithTop (Transversal n A))ᵒᵈ :=
  inferInstanceAs (Finite (WithTop (Transversal n A)))

instance : OrderBot (Transversal n A) where
  bot := ⟨∅, by simp⟩
  bot_le _ := empty_subset _

@[simp] theorem coe_bot : ((⊥ : Transversal n A) : Finset (Fin n × A)) = ∅ := rfl

theorem injOn_fst (C : Transversal n A) : Set.InjOn Prod.fst (C.1 : Set (Fin n × A)) :=
  fun p hp q hq h => C.2 p hp q hq h

theorem card_le (C : Transversal n A) : C.1.card ≤ n := by
  classical
  rw [← card_image_of_injOn C.injOn_fst]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

variable [DecidableEq A]

/-- Add a pair whose first entry does not occur. -/
def insertPair (C : Transversal n A) (p : Fin n × A) (hp : ∀ q ∈ C.1, q.1 ≠ p.1) :
    Transversal n A :=
  ⟨insert p C.1, by
    intro q hq r hr h
    rcases mem_insert.1 hq with rfl | hq' <;> rcases mem_insert.1 hr with rfl | hr'
    exacts [rfl, absurd h.symm (hp r hr'), absurd h (hp q hq'), C.2 q hq' r hr' h]⟩

theorem lt_insertPair (C : Transversal n A) (p : Fin n × A) (hp : ∀ q ∈ C.1, q.1 ≠ p.1) :
    C < C.insertPair p hp :=
  ssubset_insert fun h => hp p h rfl

theorem card_insertPair (C : Transversal n A) (p : Fin n × A) (hp : ∀ q ∈ C.1, q.1 ≠ p.1) :
    (C.insertPair p hp).1.card = C.1.card + 1 :=
  card_insert_of_notMem fun h => hp p h rfl

theorem insertPair_ne (C : Transversal n A) {p q : Fin n × A} (hp : ∀ r ∈ C.1, r.1 ≠ p.1)
    (hq : ∀ r ∈ C.1, r.1 ≠ q.1) (h : p ≠ q) : C.insertPair p hp ≠ C.insertPair q hq := by
  intro h'
  have h₁ : p ∈ (C.insertPair q hq).1 := h' ▸ mem_insert_self p C.1
  exact (mem_insert.1 h₁).elim h fun h => hp p h rfl

/-- The rank function of the transversals with a greatest element. -/
def rank : WithTop (Transversal n A) → ℕ
  | ⊤ => n + 1
  | (C : Transversal n A) => C.1.card

omit [DecidableEq A] in
@[simp] theorem rank_coe (C : Transversal n A) : rank (C : WithTop (Transversal n A)) = C.1.card :=
  rfl

omit [DecidableEq A] in
@[simp] theorem rank_top : rank (⊤ : WithTop (Transversal n A)) = n + 1 := rfl

omit [DecidableEq A] in
theorem rank_strictMono : StrictMono (rank : WithTop (Transversal n A) → ℕ) := by
  intro x y h
  induction x with
  | top => exact absurd h not_top_lt
  | coe C =>
    induction y with
    | top => exact Nat.lt_succ_of_le C.card_le
    | coe D => exact card_lt_card (show C < D from WithTop.coe_lt_coe.1 h)

/-- **Intervals of length at least two** contain at least two transversals with one more element, if
`A` has at least two elements. -/
theorem exists_two [Nontrivial A] {x y : WithTop (Transversal n A)} (h : x < y)
    (hr : rank x + 2 ≤ rank y) : ∃ z w, z ≠ w ∧ (x < z ∧ z < y) ∧ x < w ∧ w < y := by
  induction x with
  | top => exact absurd h not_top_lt
  | coe C =>
    induction y with
    | top =>
      rw [rank_top, rank_coe] at hr
      obtain ⟨i, hi⟩ : ∃ i, ∀ q ∈ C.1, q.1 ≠ i := by
        by_contra! hcon
        have : C.1.image Prod.fst = univ := eq_univ_iff_forall.2 fun i =>
          have ⟨q, hq, h⟩ := hcon i
          mem_image.2 ⟨q, hq, h⟩
        have h₁ := card_image_le (s := C.1) (f := Prod.fst)
        rw [this, card_univ, Fintype.card_fin] at h₁
        omega
      obtain ⟨a, b, hab⟩ := exists_pair_ne A
      exact ⟨C.insertPair (i, a) hi, C.insertPair (i, b) hi,
        fun h => C.insertPair_ne hi hi (by simpa using hab) (WithTop.coe_injective h),
        ⟨WithTop.coe_lt_coe.2 (C.lt_insertPair _ _), WithTop.coe_lt_top _⟩,
        WithTop.coe_lt_coe.2 (C.lt_insertPair _ _), WithTop.coe_lt_top _⟩
    | coe D =>
      rw [rank_coe, rank_coe] at hr
      have hCD : C.1 ⊂ D.1 := (show C < D from WithTop.coe_lt_coe.1 h)
      have hc := card_sdiff_add_card_eq_card hCD.subset
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < (D.1 \ C.1).card by omega)
      rw [mem_sdiff] at hp hq
      have hp' : ∀ r ∈ C.1, r.1 ≠ p.1 := fun r hr h =>
        hp.2 (D.2 r (hCD.subset hr) p hp.1 h ▸ hr)
      have hq' : ∀ r ∈ C.1, r.1 ≠ q.1 := fun r hr h =>
        hq.2 (D.2 r (hCD.subset hr) q hq.1 h ▸ hr)
      have hlt (p : Fin n × A) (hp : p ∈ D.1) (hp' : ∀ r ∈ C.1, r.1 ≠ p.1) :
          C.insertPair p hp' < D := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨insert_subset hp hCD.subset, fun h => ?_⟩
        have h₁ := C.card_insertPair p hp'
        rw [show (C.insertPair p hp').1 = D.1 from h] at h₁
        omega
      exact ⟨C.insertPair p hp', C.insertPair q hq',
        fun h => C.insertPair_ne hp' hq' hpq (WithTop.coe_injective h),
        ⟨WithTop.coe_lt_coe.2 (C.lt_insertPair _ _), WithTop.coe_lt_coe.2 (hlt p hp.1 hp')⟩,
        WithTop.coe_lt_coe.2 (C.lt_insertPair _ _), WithTop.coe_lt_coe.2 (hlt q hq.1 hq')⟩

omit [DecidableEq A] in
/-- The nonempty transversals are the nonempty chains of the ordinal sum of the antichains. -/
def properIso : Face (orderComplex (Level n A)).toPreAbstractSimplicialComplex ≃o
    Set.Ioo (⊥ : WithTop (Transversal n A)) ⊤ where
  toFun σ := ⟨((⟨σ.1, fun p hp q hq =>
      Level.le_or_le_iff.1 ((mem_orderComplex_iff'.1 σ.2).2 p hp q hq)⟩ : Transversal n A) :
        WithTop (Transversal n A)), WithTop.coe_lt_coe.2
          (Finset.empty_ssubset.2 (mem_orderComplex_iff'.1 σ.2).1), WithTop.coe_lt_top _⟩
  invFun x := ⟨(x.1.untop x.2.2.ne).1, mem_orderComplex_iff'.2 ⟨by
      have h := (WithTop.lt_untop_iff x.2.2.ne).2 x.2.1
      exact Finset.empty_ssubset.1 h, fun p hp q hq =>
        Level.le_or_le_iff.2 ((x.1.untop x.2.2.ne).2 p hp q hq)⟩⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (WithTop.coe_untop x.1 x.2.2.ne)
  map_rel_iff' {σ τ} := WithTop.coe_le_coe

end Transversal

open Transversal

/-- **The poset of the nonempty partial transversals is homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_transversal (n : ℕ) (A : Type*) [Finite A] [DecidableEq A] :
    IsHomotopyCohenMacaulay (orderComplex
      (Set.Ioo (⊥ : WithTop (Transversal n A)) ⊤)).toPreAbstractSimplicialComplex := by
  classical
  exact (isHomotopyCohenMacaulay_orderComplex_congr properIso).1
    (PosetProducts.isHomotopyCohenMacaulay_orderComplex_face (isHomotopyCohenMacaulay_level n A))

/-- The poset of the nonempty partial transversals with the opposite order is homotopy
Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_transversal_dual (n : ℕ) (A : Type*) [Finite A]
    [DecidableEq (WithTop (Transversal n A))ᵒᵈ] :
    IsHomotopyCohenMacaulay (orderComplex
      (Set.Ioo (⊥ : (WithTop (Transversal n A))ᵒᵈ) ⊤)).toPreAbstractSimplicialComplex := by
  classical
  let e : Set.Ioo (⊥ : (WithTop (Transversal n A))ᵒᵈ) ⊤ ≃o
      (Set.Ioo (⊥ : WithTop (Transversal n A)) ⊤)ᵒᵈ :=
    { toFun := fun x => OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2.2, x.2.1⟩
      invFun := fun x => ⟨OrderDual.toDual (OrderDual.ofDual x).1,
        (OrderDual.ofDual x).2.2, (OrderDual.ofDual x).2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have h := isHomotopyCohenMacaulay_transversal n A
  rw [← PosetProducts.map_orderComplex_dual e] at h
  exact (isHomotopyCohenMacaulay_map_iff (OrderDual.ofDual.injective.comp e.injective)).1 h

end TopComb.ComplexPolytopes

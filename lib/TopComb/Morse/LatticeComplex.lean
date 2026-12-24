module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.BoundedOrder.Lattice
public import TopComb.Morse.Patchwork
public import TopComb.Morse.Simplicial
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Bounded sets in a lattice

Let `L` be a bounded lattice and let `Q` be the poset of its elements different from `⊥` and `⊤`.

* `boundedComplex L`: the complex `J(L)`, whose faces are the nonempty finite sets `σ ⊆ Q` with
  `⋀ σ ≠ ⊥`. It contains the order complex of `Q` (`orderComplex_le_boundedComplex`).
* `boundedComplexMatching K`: a matching on the face poset of a subcomplex `K` of `J(L)`. For a set
  `σ` that is not a chain let `x` be the meet of all elements of `σ` that are not comparable to some
  element of `σ`. The matching exchanges `σ` and `σ ∪ {x}`.
* `isAcyclic_boundedComplexMatching`: the matching is acyclic, for every `K ≤ J(L)`.
* `mem_critical_boundedComplexMatching`: if `K` contains `σ ∪ {x}` whenever it contains `σ`, the
  critical faces are the chains in `K`.
* `collapsesTo_inf_orderComplex`, `boundedComplex_collapsesTo`: such a `K`, if it is finite,
  collapses to the complex of its chains; for a finite lattice `J(L)` collapses to the order complex
  of `Q`.

The matching is an instance of `PosetMatching.toggleMatching`, where the element that is added or
removed depends on the set.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 11.20 and Theorem
  11.21, pp. 199–200.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.SetLike TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

universe u

/-! ### Matchings by adding an element that depends on the set -/

namespace PosetMatching

section Toggle

variable {α : Type u} [DecidableEq α] (p : Finset α → Prop) (E : Finset α → α → Prop)

/-- Let `E σ x` mean that `x` is the distinguished element of the finite set `σ`; some sets have
none. Suppose that `x` is still the distinguished element of `σ ∪ {x}`. On a set of finite sets,
given by a predicate `p`, this is the matching of `σ` with `σ ∪ {x}` for all `σ` that do not contain
their distinguished element `x`. -/
def toggleMatching (huniq : ∀ σ x y, E σ x → E σ y → x = y)
    (hins : ∀ σ x, E σ x → E (insert x σ) x) : PosetMatching {σ : Finset α // p σ} :=
  ofPairs {q | ∃ x, E q.1.1 x ∧ x ∉ q.1.1 ∧ q.2.1 = insert x q.1.1}
    (by
      rintro ⟨σ, τ⟩ ⟨x, -, hx, h⟩
      have hcov := Finset.covBy_insert hx
      have h : τ.1 = insert x σ.1 := h
      rw [← h] at hcov
      exact ⟨hcov.lt, fun c hc hc' => hcov.2 hc hc'⟩)
    (by
      have hne : ∀ σ x y, E σ x → x ∉ σ → ∀ τ, τ = insert x σ → E τ y → y ∉ τ → False := by
        rintro σ x y hx - _ rfl hy hy'
        exact hy' (huniq _ _ _ hy (hins σ x hx) ▸ mem_insert_self x σ)
      rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ ⟨x, hx, hxσ, h : τ = insert x σ⟩ ⟨⟨σ', hσ'⟩, ⟨τ', hτ'⟩⟩
        ⟨x', hx', hxσ', h' : τ' = insert x' σ'⟩ ρ (rfl | rfl) (h'' | h'')
      · obtain rfl : σ = σ' := congrArg Subtype.val h''
        obtain rfl := huniq _ _ _ hx hx'
        subst h h'
        rfl
      · obtain rfl : σ = τ' := congrArg Subtype.val h''
        exact (hne σ' x' x hx' hxσ' _ h' hx hxσ).elim
      · obtain rfl : τ = σ' := congrArg Subtype.val h''
        exact (hne σ x x' hx hxσ _ h hx' hxσ').elim
      · obtain rfl : τ = τ' := congrArg Subtype.val h''
        have h₁ := hins σ x hx
        have h₂ := hins σ' x' hx'
        rw [← h] at h₁
        rw [← h'] at h₂
        obtain rfl := huniq _ _ _ h₁ h₂
        obtain rfl : σ = σ' := by
          rw [← erase_insert (show x ∉ σ from hxσ), ← h, h', erase_insert (show x ∉ σ' from hxσ')]
        rfl)

variable {p E} {huniq : ∀ σ x y, E σ x → E σ y → x = y}
  {hins : ∀ σ x, E σ x → E (insert x σ) x}

theorem mk_mem_pairs_toggleMatching {σ τ : {σ : Finset α // p σ}} :
    (σ, τ) ∈ (toggleMatching p E huniq hins).pairs ↔
      ∃ x, E σ.1 x ∧ x ∉ σ.1 ∧ τ.1 = insert x σ.1 := by
  rw [toggleMatching, pairs_ofPairs]
  rfl

theorem mem_lower_toggleMatching {σ : {σ : Finset α // p σ}} :
    σ ∈ (toggleMatching p E huniq hins).lower ↔ ∃ x, E σ.1 x ∧ x ∉ σ.1 ∧ p (insert x σ.1) := by
  constructor
  · intro h
    obtain ⟨x, hx, hxσ, h⟩ := mk_mem_pairs_toggleMatching.mp (mk_mem_pairs.mpr ⟨h, rfl⟩)
    exact ⟨x, hx, hxσ, h ▸ Subtype.property _⟩
  · rintro ⟨x, hx, hxσ, h⟩
    exact (mk_mem_pairs_toggleMatching (τ := ⟨_, h⟩).mpr ⟨x, hx, hxσ, rfl⟩).1

/-- The partner of a set without its distinguished element `x`. -/
theorem coe_up_toggleMatching {σ : {σ : Finset α // p σ}} {x : α} (hx : E σ.1 x) (hxσ : x ∉ σ.1)
    (h : p (insert x σ.1)) :
    ((toggleMatching p E huniq hins).up σ : Finset α) = insert x σ.1 :=
  congrArg Subtype.val
    (mk_mem_pairs_toggleMatching (τ := ⟨_, h⟩).mpr ⟨x, hx, hxσ, rfl⟩).2

theorem mem_upper_toggleMatching {σ : {σ : Finset α // p σ}} :
    σ ∈ (toggleMatching p E huniq hins).upper ↔
      ∃ x ∈ σ.1, E (σ.1.erase x) x ∧ p (σ.1.erase x) := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨x, hx, hxτ, h⟩ := mk_mem_pairs_toggleMatching.mp (mk_mem_pairs.mpr ⟨hτ, rfl⟩)
    refine ⟨x, h ▸ mem_insert_self _ _, ?_⟩
    rw [h, erase_insert hxτ]
    exact ⟨hx, τ.2⟩
  · rintro ⟨x, hx, h, hp⟩
    have := (mk_mem_pairs_toggleMatching (huniq := huniq) (hins := hins) (σ := ⟨_, hp⟩)
      (τ := σ)).mpr ⟨x, h, notMem_erase _ _, (insert_erase hx).symm⟩
    exact ⟨_, this⟩

end Toggle

end PosetMatching

/-! ### The complex of bounded sets -/

section Lattice

variable (L : Type u) [Lattice L] [BoundedOrder L]

/-- The complex `J(L)` of a bounded lattice: its vertices are the elements different from `⊥` and
`⊤`, and its faces are the nonempty finite sets with meet different from `⊥`. -/
def boundedComplex : AbstractSimplicialComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤} where
  faces := {σ | σ.Nonempty ∧ σ.inf Subtype.val ≠ ⊥}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, fun h => hσ.2 (bot_unique ((inf_mono hτσ).trans h.le))⟩⟩
  singleton_mem x := ⟨singleton_nonempty x, by rw [inf_singleton]; exact x.2.1⟩

variable {L}

theorem mem_boundedComplex {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} :
    σ ∈ boundedComplex L ↔ σ.Nonempty ∧ σ.inf Subtype.val ≠ ⊥ := Iff.rfl

/-- The faces of `J(L)` are the nonempty sets with a lower bound different from `⊥`. -/
theorem mem_boundedComplex_iff_exists {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} :
    σ ∈ boundedComplex L ↔ σ.Nonempty ∧ ∃ y : L, y ≠ ⊥ ∧ ∀ x ∈ σ, y ≤ x := by
  refine and_congr_right fun _ => ⟨fun h => ⟨_, h, fun x hx => inf_le (f := Subtype.val) hx⟩, ?_⟩
  rintro ⟨y, hy, h⟩ h'
  exact hy (bot_unique (h' ▸ Finset.le_inf h))

variable (L) in
/-- The order complex of the elements different from `⊥` and `⊤` is a subcomplex of `J(L)`. -/
theorem orderComplex_le_boundedComplex :
    (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex ≤
      (boundedComplex L).toPreAbstractSimplicialComplex := by
  intro σ hσ
  obtain ⟨hne, hchain⟩ := mem_orderComplex_iff.mp hσ
  obtain ⟨x, hx, hmin⟩ := σ.exists_minimal hne
  refine mem_boundedComplex_iff_exists.mpr ⟨hne, x, x.2.1, fun y hy => ?_⟩
  rcases hchain.total hx hy with h | h
  exacts [h, hmin hy h]

section Matching

open scoped Classical in
/-- The elements of a finite set that are not comparable to all its elements. -/
def incomparableElements {α : Type*} [LE α] (σ : Finset α) : Finset α :=
  σ.filter fun x => ∃ y ∈ σ, ¬ (x ≤ y ∨ y ≤ x)

theorem mem_incomparableElements {α : Type*} [LE α] {σ : Finset α} {x : α} :
    x ∈ incomparableElements σ ↔ x ∈ σ ∧ ∃ y ∈ σ, ¬ (x ≤ y ∨ y ≤ x) := by
  classical exact mem_filter

theorem incomparableElements_subset {α : Type*} [LE α] (σ : Finset α) :
    incomparableElements σ ⊆ σ := fun _ h => (mem_incomparableElements.mp h).1

theorem incomparableElements_mono {α : Type*} [LE α] {σ τ : Finset α} (h : σ ⊆ τ) :
    incomparableElements σ ⊆ incomparableElements τ := fun x hx => by
  obtain ⟨hxσ, y, hy, hxy⟩ := mem_incomparableElements.mp hx
  exact mem_incomparableElements.mpr ⟨h hxσ, y, h hy, hxy⟩

/-- A finite set is a chain if and only if every element is comparable to all elements. -/
theorem incomparableElements_eq_empty_iff {α : Type*} [Preorder α] {σ : Finset α} :
    incomparableElements σ = ∅ ↔ IsChain (· ≤ ·) (σ : Set α) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy _
    by_contra hxy
    exact h x (mem_incomparableElements.mpr ⟨hx, y, hy, hxy⟩)
  · intro h x hx
    obtain ⟨hxσ, y, hy, hxy⟩ := mem_incomparableElements.mp hx
    exact hxy (h.total hxσ hy)

/-- Adding an element that is comparable to all others does not change the set of the elements that
are not comparable to all others. -/
theorem incomparableElements_insert {α : Type*} [Preorder α] [DecidableEq α] {σ : Finset α} {x : α}
    (hx : ∀ y ∈ σ, x ≤ y ∨ y ≤ x) : incomparableElements (insert x σ) = incomparableElements σ := by
  refine subset_antisymm (fun y hy => ?_) (incomparableElements_mono (subset_insert _ _))
  obtain ⟨h, z, hz, hyz⟩ := mem_incomparableElements.mp hy
  rcases mem_insert.mp h with rfl | h
  · rcases mem_insert.mp hz with rfl | hz
    · exact (hyz (Or.inl le_rfl)).elim
    · exact (hyz (hx z hz)).elim
  · rcases mem_insert.mp hz with e | hz
    · exact (hyz (e ▸ (hx y h).symm)).elim
    · exact mem_incomparableElements.mpr ⟨h, z, hz, hyz⟩

/-- The element `x` that is added to or removed from a set `σ` that is not a chain: the meet of the
elements of `σ` that are not comparable to all elements of `σ`. -/
def IsMeetToggle (σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}) (x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}) : Prop :=
  (incomparableElements σ).Nonempty ∧ x.1 = (incomparableElements σ).inf Subtype.val

theorem IsMeetToggle.unique {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} {x y : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}}
    (hx : IsMeetToggle σ x) (hy : IsMeetToggle σ y) : x = y := Subtype.ext (hx.2.trans hy.2.symm)

/-- The distinguished element is comparable to all elements of the set. -/
theorem IsMeetToggle.comparable {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}}
    (hx : IsMeetToggle σ x) {z : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} (hz : z ∈ σ) : x ≤ z ∨ z ≤ x := by
  by_cases h : ∃ y ∈ incomparableElements σ, y ≤ z
  · obtain ⟨y, hy, hyz⟩ := h
    refine Or.inl (le_trans (b := y) ?_ hyz)
    exact Subtype.coe_le_coe.mp (hx.2 ▸ inf_le (f := Subtype.val) hy)
  · push Not at h
    refine Or.inr (Subtype.coe_le_coe.mp (hx.2 ▸ Finset.le_inf fun y hy => ?_))
    by_contra hzy
    refine h z (mem_incomparableElements.mpr ⟨hz, y, incomparableElements_subset _ hy, ?_⟩) le_rfl
    rintro (h' | h')
    exacts [hzy h', h y hy h']

theorem IsMeetToggle.insert {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}}
    [DecidableEq {x : L | x ≠ ⊥ ∧ x ≠ ⊤}] (hx : IsMeetToggle σ x) :
    IsMeetToggle (insert x σ) x := by
  rw [IsMeetToggle, incomparableElements_insert fun _ => hx.comparable]
  exact hx

/-- Adding the distinguished element does not change the meet of a set. -/
theorem IsMeetToggle.inf_insert {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}}
    [DecidableEq {x : L | x ≠ ⊥ ∧ x ≠ ⊤}] (hx : IsMeetToggle σ x) :
    (Insert.insert x σ).inf Subtype.val = σ.inf Subtype.val := by
  rw [Finset.inf_insert, inf_eq_right, hx.2]
  exact inf_mono (incomparableElements_subset σ)

/-- Every face of `J(L)` that is not a chain has a distinguished element. -/
theorem exists_isMeetToggle {σ : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} (hσ : σ ∈ boundedComplex L)
    (h : ¬ IsChain (· ≤ ·) (σ : Set {x : L | x ≠ ⊥ ∧ x ≠ ⊤})) : ∃ x, IsMeetToggle σ x := by
  rw [← incomparableElements_eq_empty_iff, ← ne_eq, ← nonempty_iff_ne_empty] at h
  obtain ⟨y, hy⟩ := id h
  exact ⟨⟨_, fun e => hσ.2 (bot_unique ((inf_mono (incomparableElements_subset σ)).trans e.le)),
    fun e => y.2.2 (top_unique (e.ge.trans (inf_le (f := Subtype.val) hy)))⟩, h, rfl⟩

variable [DecidableEq {x : L | x ≠ ⊥ ∧ x ≠ ⊤}]
  (K : PreAbstractSimplicialComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤})

/-- **The matching on bounded sets.** For a subcomplex `K` of `J(L)`, a face `σ` of `K` that is not
a chain and does not contain its distinguished element `x` is matched with `σ ∪ {x}`, if this is a
face of `K`. Here `x` is the meet of the elements of `σ` that are not comparable to all elements of
`σ`. -/
def boundedComplexMatching : PosetMatching (Face K) :=
  PosetMatching.toggleMatching (· ∈ K) IsMeetToggle (fun _ _ _ => IsMeetToggle.unique) fun _ _ =>
    IsMeetToggle.insert

variable {K}

theorem mem_lower_boundedComplexMatching {σ : Face K} :
    σ ∈ (boundedComplexMatching K).lower ↔ ∃ x, IsMeetToggle σ.1 x ∧ x ∉ σ.1 ∧ insert x σ.1 ∈ K :=
  PosetMatching.mem_lower_toggleMatching

/-- The partner of a set `σ` is `σ ∪ {x}`. -/
theorem coe_up_boundedComplexMatching {σ : Face K} {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}}
    (hx : IsMeetToggle σ.1 x) (hxσ : x ∉ σ.1) (h : insert x σ.1 ∈ K) :
    ((boundedComplexMatching K).up σ).1 = insert x σ.1 :=
  PosetMatching.coe_up_toggleMatching hx hxσ h

/-- The matching on bounded sets is acyclic: along a cycle the distinguished elements would increase
strictly. -/
theorem isAcyclic_boundedComplexMatching : (boundedComplexMatching K).IsAcyclic := by
  refine PosetMatching.isAcyclic_of_strictMono_step (Q := Lᵒᵈ ×ₗ ℕ)
    (fun σ => toLex (OrderDual.toDual ((incomparableElements σ.1).inf Subtype.val), σ.1.card)) ?_
  rintro σ' σ ⟨hσ', hσ, hne, hlt⟩
  obtain ⟨x, hx, hxσ, hxK⟩ := mem_lower_boundedComplexMatching.mp hσ
  obtain ⟨x', hx', hxσ', -⟩ := mem_lower_boundedComplexMatching.mp hσ'
  have hsub : σ'.1 ⊆ insert x σ.1 := coe_up_boundedComplexMatching hx hxσ hxK ▸ hlt.le
  have hle : x.1 ≤ x'.1 := by
    rw [hx.2, hx'.2, ← incomparableElements_insert fun _ => hx.comparable]
    exact inf_mono (incomparableElements_mono hsub)
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  rw [← hx.2, ← hx'.2, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]
  refine hle.lt_or_eq.imp id fun e => ⟨e.symm, card_lt_card (lt_of_le_of_ne ?_ fun h =>
    hne (Subtype.ext h))⟩
  obtain rfl : x = x' := Subtype.ext e
  exact (subset_insert_iff_of_notMem hxσ').mp hsub

/-- Suppose that the subcomplex `K` of `J(L)` contains `σ ∪ {x}` for every face `σ` that is not a
chain, where `x` is its distinguished element. Then the critical faces of the matching are the
chains in `K`. -/
theorem mem_critical_boundedComplexMatching (hK : ∀ σ ∈ K, σ ∈ boundedComplex L)
    (hins : ∀ σ ∈ K, ∀ x, IsMeetToggle σ x → insert x σ ∈ K) {σ : Face K} :
    σ ∈ (boundedComplexMatching K).critical ↔
      IsChain (· ≤ ·) (σ.1 : Set {x : L | x ≠ ⊥ ∧ x ≠ ⊤}) := by
  constructor
  · intro h
    by_contra hσ
    obtain ⟨x, hx⟩ := exists_isMeetToggle (hK _ σ.2) hσ
    by_cases hxσ : x ∈ σ.1
    · have hx' : IsMeetToggle (σ.1.erase x) x := by
        have := incomparableElements_insert (σ := σ.1.erase x) (x := x) fun y hy =>
          hx.comparable (mem_of_mem_erase hy)
        rw [insert_erase hxσ] at this
        rwa [IsMeetToggle, ← this]
      obtain ⟨y, hy⟩ := hx'.1
      exact h.2 (PosetMatching.mem_upper_toggleMatching.mpr ⟨x, hxσ, hx',
        (K.isRelLowerSet_faces σ.2).2 (erase_subset _ _)
          ⟨y, incomparableElements_subset _ hy⟩⟩)
    · exact h.1 (mem_lower_boundedComplexMatching.mpr ⟨x, hx, hxσ, hins _ σ.2 x hx⟩)
  · intro h
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · obtain ⟨x, hx, -⟩ := mem_lower_boundedComplexMatching.mp hσ
      exact hx.1.ne_empty (incomparableElements_eq_empty_iff.mpr h)
    · obtain ⟨x, -, hx, -⟩ := PosetMatching.mem_upper_toggleMatching.mp hσ
      refine hx.1.ne_empty (incomparableElements_eq_empty_iff.mpr (h.mono ?_))
      exact_mod_cast erase_subset _ _

/-- **Collapses of complexes of bounded sets.** Let `K` be a finite subcomplex of `J(L)` that
contains `σ ∪ {x}` for every face `σ` that is not a chain, where `x` is its distinguished element.
Then `K` collapses to the complex of the chains in `K`. -/
theorem collapsesTo_inf_orderComplex (hfin : K.faces.Finite) (hK : ∀ σ ∈ K, σ ∈ boundedComplex L)
    (hins : ∀ σ ∈ K, ∀ x, IsMeetToggle σ x → insert x σ ∈ K) :
    CollapsesTo K
      (K ⊓ (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex) :=
  PosetMatching.collapsesTo_of_critical_eq isAcyclic_boundedComplexMatching hfin inf_le_left
    fun σ => (mem_critical_boundedComplexMatching hK hins).trans
      ⟨fun h => ⟨σ.2, mem_orderComplex_iff.mpr ⟨(K.isRelLowerSet_faces σ.2).1, h⟩⟩,
        fun h => (mem_orderComplex_iff.mp h.2).2⟩

end Matching

/-- For the whole complex `J(L)` the critical faces of the matching are the chains. -/
theorem mem_critical_boundedComplexMatching_self [DecidableEq {x : L | x ≠ ⊥ ∧ x ≠ ⊤}]
    {σ : Face (boundedComplex L).toPreAbstractSimplicialComplex} :
    σ ∈ (boundedComplexMatching (boundedComplex L).toPreAbstractSimplicialComplex).critical ↔
      IsChain (· ≤ ·) (σ.1 : Set {x : L | x ≠ ⊥ ∧ x ≠ ⊤}) :=
  mem_critical_boundedComplexMatching (fun _ h => h) fun _ hσ _ hx =>
    ⟨insert_nonempty _ _, hx.inf_insert.trans_ne hσ.2⟩

variable (L) in
/-- **The complex of bounded sets collapses to the order complex.** For a finite lattice `L` the
complex `J(L)` collapses to the order complex of the poset of the elements different from `⊥` and
`⊤`. -/
theorem boundedComplex_collapsesTo [Finite L] :
    CollapsesTo (boundedComplex L).toPreAbstractSimplicialComplex
      (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex := by
  classical
  have : Finite {x : L | x ≠ ⊥ ∧ x ≠ ⊤} := Subtype.finite
  exact PosetMatching.collapsesTo_of_critical_eq isAcyclic_boundedComplexMatching (Set.toFinite _)
    (orderComplex_le_boundedComplex L) fun σ => mem_critical_boundedComplexMatching_self.trans
      ⟨fun h => mem_orderComplex_iff.mpr ⟨σ.2.1, h⟩, fun h => (mem_orderComplex_iff.mp h).2⟩

end Lattice

end TopComb

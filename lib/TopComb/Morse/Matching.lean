module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
public import Mathlib.Order.Grade
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Acyclic matchings on posets

The combinatorial part of discrete Morse theory. (The older modules of `TopComb.Morse` are about
smooth functions and are independent of this one.) This module has the notion and criteria for
acyclicity; `TopComb.Morse.SmallFibers` relates acyclic matchings to maps with small fibres and to
linear extensions, `TopComb.Morse.Patchwork` builds them from matchings on fibres, and
`TopComb.Morse.Simplicial` turns them into collapses of simplicial complexes.

## The notion

A `PosetMatching P` is a set `M.lower` of elements together with a map `M.up` that sends each
`a ∈ M.lower` to an element covering `a`, so that the pairs `(a, M.up a)` are disjoint. Outside
`M.lower` the map `M.up` is the identity; hence two matchings with the same pairs are equal
(`PosetMatching.ext_pairs`). Most users need only the following.

* `M.lower`, `M.up`, `M.upper = M.up '' M.lower`, `M.critical` (the unmatched elements) and
  `M.pairs ⊆ P × P`.
* `PosetMatching.ofPairs` makes a matching from a set of pairs, `PosetMatching.ofPairList` from a
  list of pairs (this version is computable), and `M.insertPair` adds a pair of critical elements.
* `M.Step a' a`: `a'` and `a` are distinct lower elements and `a' < M.up a`.
* `M.IsAcyclic`: there is no cycle `a₁, a₂, …, aₙ = a₁` of steps.

The step relation uses the strict order `a' < M.up a`, where the literature often has the condition
that `M.up a` covers `a'`. For graded posets, in particular for face posets, both conditions give
the same acyclic matchings (`PosetMatching.isAcyclic_iff_covBy`). For other posets the theorems on
linear extensions and small fibres need the strict order.

## How to prove that a matching is acyclic

* `PosetMatching.isAcyclic_of_strictMono_step`: a function that strictly increases along steps.
* `PosetMatching.isAcyclic_of_monotone`: a monotone map that is constant on the pairs and strict
  along steps.
* `PosetMatching.isAcyclic_ofSmallFibers`: the matching of a monotone map with small fibres.
* `PosetMatching.isAcyclic_patch`: matchings on the fibres of a monotone map.
* `PosetMatching.IsAcyclic.comap`: restriction along an order embedding, for instance to a subset
  (`PosetMatching.restrict`).
* For finite posets with decidable data `M.IsAcyclic` is decidable, so `decide` proves or refutes it
  in small examples (`PosetMatching.isAcyclic_iff_iterate_peel`).

## Free pairs

`IsAcyclic.exists_freePair` is the step of the induction that removes the pairs one after the other.
A set `K` is `M.IsInvariant` if it contains both or none of the elements of each pair. If `L ⊂ K`
are invariant, `L` is a lower set that contains the critical elements of `K`, and `K \ L` is finite,
then `K \ L` contains a pair `(a, M.up a)` such that `a` lies below no element of `K` other than `a`
and `M.up a`.

Except where it is stated, `P` is an arbitrary partially ordered set.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 11.1, pp. 179–187.
* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
-/

open Relation Set

namespace TopComb

universe u v

/-- A partial matching on a poset `P`: the pairs are `(a, up a)` for `a ∈ lower`, the element `up a`
covers `a`, and every element is in at most one pair. Outside `lower` the map `up` is the identity.
-/
@[ext]
structure PosetMatching (P : Type u) [PartialOrder P] where
  /-- The lower elements of the matched pairs. -/
  lower : Set P
  /-- The partner of a lower element. -/
  up : P → P
  /-- The partner covers the lower element. -/
  covBy_up : ∀ ⦃a⦄, a ∈ lower → a ⋖ up a
  /-- An upper element is not the lower element of another pair. -/
  up_notMem : ∀ ⦃a⦄, a ∈ lower → up a ∉ lower
  /-- Different pairs have different upper elements. -/
  injOn_up : InjOn up lower
  /-- Outside `lower` the map `up` has no information. -/
  up_of_notMem : ∀ ⦃a⦄, a ∉ lower → up a = a

namespace PosetMatching

variable {P : Type u} [PartialOrder P] (M : PosetMatching P)

/-! ### Pairs and critical elements -/

/-- The upper elements of the matched pairs. -/
def upper : Set P := M.up '' M.lower

/-- The critical elements are those that are in no pair. -/
def critical : Set P := {x | x ∉ M.lower ∧ x ∉ M.upper}

/-- The set of matched pairs, as a subset of `P × P`; the first entry is the smaller one. -/
def pairs : Set (P × P) := {p | p.1 ∈ M.lower ∧ M.up p.1 = p.2}

variable {M}

theorem mem_pairs {p : P × P} : p ∈ M.pairs ↔ p.1 ∈ M.lower ∧ M.up p.1 = p.2 := Iff.rfl

theorem mk_mem_pairs {a b : P} : (a, b) ∈ M.pairs ↔ a ∈ M.lower ∧ M.up a = b := Iff.rfl

theorem mem_critical {x : P} : x ∈ M.critical ↔ x ∉ M.lower ∧ x ∉ M.upper := Iff.rfl

theorem mem_upper {x : P} : x ∈ M.upper ↔ ∃ a ∈ M.lower, M.up a = x := Iff.rfl

theorem up_mem_upper {a : P} (ha : a ∈ M.lower) : M.up a ∈ M.upper := mem_image_of_mem _ ha

theorem lt_up {a : P} (ha : a ∈ M.lower) : a < M.up a := (M.covBy_up ha).lt

theorem up_eq_self_iff {a : P} : M.up a = a ↔ a ∉ M.lower :=
  ⟨fun h ha => (lt_up ha).ne h.symm, fun h => M.up_of_notMem h⟩

theorem disjoint_lower_upper : Disjoint M.lower M.upper :=
  Set.disjoint_left.mpr fun _ hx ⟨_, ha, h⟩ => M.up_notMem ha (h ▸ hx)

theorem mem_lower_or_upper_or_critical (x : P) : x ∈ M.lower ∨ x ∈ M.upper ∨ x ∈ M.critical := by
  by_cases h : x ∈ M.lower
  · exact Or.inl h
  · by_cases h' : x ∈ M.upper
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- A matching is determined by its set of pairs. -/
theorem ext_pairs {M N : PosetMatching P} (h : M.pairs = N.pairs) : M = N := by
  have hl : M.lower = N.lower := by
    ext a
    exact ⟨fun ha => ((Set.ext_iff.mp h (a, M.up a)).mp ⟨ha, rfl⟩).1,
      fun ha => ((Set.ext_iff.mp h (a, N.up a)).mpr ⟨ha, rfl⟩).1⟩
  refine PosetMatching.ext hl (funext fun a => ?_)
  by_cases ha : a ∈ M.lower
  · exact ((Set.ext_iff.mp h (a, M.up a)).mp ⟨ha, rfl⟩).2.symm
  · rw [M.up_of_notMem ha, N.up_of_notMem (hl ▸ ha)]

theorem pairs_injective : Function.Injective (pairs : PosetMatching P → Set (P × P)) :=
  fun _ _ => ext_pairs

/-- A set of pairs `(a, b)` such that `b` covers `a` and every element is in at most one pair is a
matching. -/
noncomputable def ofPairs (S : Set (P × P)) (hcov : ∀ p ∈ S, p.1 ⋖ p.2)
    (huniq : ∀ p ∈ S, ∀ q ∈ S, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q) :
    PosetMatching P := by
  classical
  exact
  { lower := {a | ∃ b, (a, b) ∈ S}
    up := fun a => if h : ∃ b, (a, b) ∈ S then h.choose else a
    covBy_up := fun a ha => by
      have ha' : ∃ b, (a, b) ∈ S := ha
      rw [dite_eq_left ha']
      exact hcov _ ha'.choose_spec
    up_notMem := fun a ha ⟨c, hc⟩ => by
      have ha' : ∃ b, (a, b) ∈ S := ha
      rw [dite_eq_left ha'] at hc
      have h := huniq _ ha'.choose_spec _ hc ha'.choose (Or.inr rfl) (Or.inl rfl)
      exact (hcov _ ha'.choose_spec).lt.ne (Prod.ext_iff.mp h).1
    injOn_up := fun a ha b hb hab => by
      have ha' : ∃ b, (a, b) ∈ S := ha
      have hb' : ∃ c, (b, c) ∈ S := hb
      simp only [dite_eq_left ha', dite_eq_left hb'] at hab
      exact (Prod.ext_iff.mp (huniq _ ha'.choose_spec _ hb'.choose_spec ha'.choose (Or.inr rfl)
        (Or.inr hab))).1
    up_of_notMem := fun a ha => dite_eq_right ha }

theorem pairs_ofPairs (S : Set (P × P)) (hcov : ∀ p ∈ S, p.1 ⋖ p.2)
    (huniq : ∀ p ∈ S, ∀ q ∈ S, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q) :
    (ofPairs S hcov huniq).pairs = S := by
  classical
  ext ⟨a, b⟩
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : ∃ b, (a, b) ∈ S := ha
    have hb' : ha'.choose = b := by simpa [ofPairs, dite_eq_left ha'] using hb
    exact hb' ▸ ha'.choose_spec
  · intro h
    have ha' : ∃ b, (a, b) ∈ S := ⟨b, h⟩
    refine ⟨ha', ?_⟩
    have : ha'.choose = b :=
      (Prod.ext_iff.mp (huniq _ ha'.choose_spec _ h a (Or.inl rfl) (Or.inl rfl))).2
    simpa [ofPairs, dite_eq_left ha'] using this

/-- Every element is in at most one pair of a matching. -/
theorem pairs_unique {p q : P × P} (hp : p ∈ M.pairs) (hq : q ∈ M.pairs) {x : P}
    (hxp : x = p.1 ∨ x = p.2) (hxq : x = q.1 ∨ x = q.2) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨ha, hb⟩ := hp
  obtain ⟨hc, hd⟩ := hq
  dsimp only at ha hb hc hd hxp hxq ⊢
  subst hb hd
  have key : a = c := by
    rcases hxp with rfl | rfl <;> rcases hxq with h | h
    · exact h
    · exact absurd (h ▸ ha) (M.up_notMem hc)
    · exact absurd (h ▸ hc) (M.up_notMem ha)
    · exact M.injOn_up ha hc h
  rw [key]

/-- The set of matched pairs is a matching in the graph of the covering relation, and every such set
of pairs comes from a unique `PosetMatching`. -/
theorem existsUnique_pairs_eq_iff {S : Set (P × P)} : (∃! M : PosetMatching P, M.pairs = S) ↔
    (∀ p ∈ S, p.1 ⋖ p.2) ∧
      ∀ x, ∀ p ∈ S, ∀ q ∈ S, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q := by
  constructor
  · rintro ⟨M, rfl, -⟩
    exact ⟨fun p hp => hp.2 ▸ M.covBy_up hp.1, fun x p hp q hq => pairs_unique hp hq⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨ofPairs S h₁ fun p hp q hq x => h₂ x p hp q hq, pairs_ofPairs _ _ _,
      fun N hN => ext_pairs (hN.trans (pairs_ofPairs _ _ _).symm)⟩

/-- The empty matching: all elements are critical. -/
instance : Inhabited (PosetMatching P) :=
  ⟨⟨∅, id, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ _ => rfl⟩⟩

/-! ### Acyclic matchings -/

variable (M) in
/-- `M.Step a' a` if `a'` and `a` are distinct lower elements and `a'` is smaller than the partner
of `a`. In a sequence of collapses that removes the pairs, the pair of `a` has to be removed before
that of `a'`. -/
def Step (a' a : P) : Prop := a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ a' < M.up a

variable (M) in
/-- A matching is acyclic if there is no cycle of steps `a₁ < up a₂`, `a₂ < up a₃`, …, `aₙ < up a₁`
with consecutive `aᵢ` distinct; see `isAcyclic_iff_not_exists_cycle` for the form with a list of
distinct elements. -/
def IsAcyclic : Prop := ∀ a, ¬ TransGen M.Step a a

theorem step_irrefl (a : P) : ¬ M.Step a a := fun h => h.2.2.1 rfl

theorem IsAcyclic.eq_of_reflTransGen (h : M.IsAcyclic) {a b : P} (hab : ReflTransGen M.Step a b)
    (hba : ReflTransGen M.Step b a) : a = b := by
  rcases reflTransGen_iff_eq_or_transGen.mp hab with e | hab
  · exact e.symm
  · exact (h a (hab.trans_left hba)).elim

/-- A matching is acyclic if there is a function to a preorder that strictly increases along steps.
-/
theorem isAcyclic_of_strictMono_step {Q : Type*} [Preorder Q] (f : P → Q)
    (hf : ∀ a' a, M.Step a' a → f a' < f a) : M.IsAcyclic := by
  intro a ha
  have key : ∀ b, TransGen M.Step a b → f a < f b := fun b hb => by
    induction hb with
    | single h => exact hf _ _ h
    | tail _ h ih => exact ih.trans (hf _ _ h)
  exact (key a ha).false

/-- A matching is acyclic if there is a monotone map that is constant on the pairs, such that no
step stays in a fibre. -/
theorem isAcyclic_of_monotone {Q : Type*} [PartialOrder Q] {f : P → Q} (hf : Monotone f)
    (hup : ∀ a ∈ M.lower, f (M.up a) = f a) (hne : ∀ a' a, M.Step a' a → f a' ≠ f a) :
    M.IsAcyclic :=
  isAcyclic_of_strictMono_step f fun a' a h =>
    ((hf h.2.2.2.le).trans_eq (hup a h.2.1)).lt_of_ne (hne a' a h)

omit [PartialOrder P] in
/-- A cycle for a relation can be shortened to a cycle without repetitions. -/
theorem exists_injOn_cycle_of_transGen {r : P → P → Prop} {a : P} (h : TransGen r a a) :
    ∃ n, 1 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ InjOn b (Iio n) ∧ ∀ i < n, r (b i) (b (i + 1)) := by
  classical
  have walk : ∀ c, TransGen r a c →
      ∃ n, 1 ≤ n ∧ ∃ b : ℕ → P, b 0 = a ∧ b n = c ∧ ∀ i < n, r (b i) (b (i + 1)) := by
    intro c hc
    induction hc with
    | @single c h =>
      refine ⟨1, le_rfl, fun i => if i = 0 then a else c, by simp, by simp, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simpa using h
    | @tail c d _ h ih =>
      obtain ⟨n, hn, b, h0, hc, hb⟩ := ih
      refine ⟨n + 1, by omega, fun i => if i ≤ n then b i else d, by simp [h0], by simp,
        fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · simpa [hi.le, Nat.succ_le_iff.mpr hi] using hb i hi
      · simpa [hc] using h
  have ex : ∃ n, 1 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ ∀ i < n, r (b i) (b (i + 1)) := by
    obtain ⟨n, hn, b, h0, hc, hb⟩ := walk a h
    exact ⟨n, hn, b, hc.trans h0.symm, hb⟩
  obtain ⟨hn, b, h0, hb⟩ := Nat.find_spec ex
  refine ⟨_, hn, b, h0, ?_, hb⟩
  have key : ∀ i j, i < j → j < Nat.find ex → b i ≠ b j := by
    intro i j hij hj heq
    refine Nat.find_min ex (m := j - i) (by omega) ⟨by omega, fun k => b (i + k), ?_, ?_⟩
    · simp only [Nat.add_sub_cancel' hij.le, add_zero, heq]
    · exact fun k hk => hb (i + k) (by omega)
  intro i hi j hj heq
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj heq).elim
  · exact h
  · exact (key j i h hi heq.symm).elim

omit [PartialOrder P] in
/-- A closed walk for a relation gives a cycle for its transitive closure. -/
theorem transGen_of_cycle {r : P → P → Prop} {n : ℕ} (hn : 1 ≤ n) {b : ℕ → P} (h0 : b n = b 0)
    (hb : ∀ i < n, r (b i) (b (i + 1))) : TransGen r (b 0) (b 0) := by
  have key : ∀ i, 1 ≤ i → i ≤ n → TransGen r (b 0) (b i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun h => .single (hb 0 h)
    | succ i _ ih => exact fun h => (ih (by omega)).tail (hb i (by omega))
  simpa [h0] using key n hn le_rfl

/-- Cycles as closed walks and cycles as lists of distinct elements, for any relation `s` between
lower elements and upper elements. The cases of interest are `s = (· < ·)` and `s = (· ⋖ ·)`. -/
theorem forall_not_transGen_iff_not_exists_cycle (s : P → P → Prop) :
    (∀ a, ¬ TransGen (fun a' a => a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ s a' (M.up a)) a a) ↔
      ¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ InjOn b (Iio n) ∧
        ∀ i < n, ∃ a, (a, b i) ∈ M.pairs ∧ s a (b (i + 1)) := by
  constructor
  · rintro h ⟨n, hn, b, h0, hinj, hb⟩
    have : Nonempty P := ⟨b 0⟩
    choose! a ha using hb
    have hcyc := transGen_of_cycle
      (r := fun a' a => a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ s a' (M.up a)) (n := n) (by omega)
      (b := fun i => if i = n then a 0 else a i) (by simp) fun i hi => by
        have hne : b i ≠ b (i + 1) := by
          rcases Nat.lt_or_ge (i + 1) n with h' | h'
          · exact fun e => absurd (hinj hi h' e) (by omega)
          · obtain rfl : i + 1 = n := by omega
            rw [h0]
            exact fun e => absurd (hinj hi (show 0 < i + 1 by omega) e) (by omega)
        obtain ⟨j, hj, hbj, haj⟩ : ∃ j < n, b (i + 1) = b j ∧
            (if i + 1 = n then a 0 else a (i + 1)) = a j := by
          rcases Nat.lt_or_ge (i + 1) n with h' | h'
          · exact ⟨i + 1, h', rfl, ite_eq_right h'.ne⟩
          · obtain rfl : i + 1 = n := by omega
            exact ⟨0, by omega, h0, ite_eq_left rfl⟩
        simp only [ite_eq_right hi.ne, haj]
        rw [hbj] at hne
        have h₁ := ha i hi
        have h₂ := ha j hj
        refine ⟨h₁.1.1, h₂.1.1, fun e => hne ?_, ?_⟩
        · exact h₁.1.2.symm.trans ((congrArg M.up e).trans h₂.1.2)
        · have e : M.up (a j) = b j := h₂.1.2
          rw [e, ← hbj]
          exact h₁.2
    exact h _ hcyc
  · intro h a ha
    obtain ⟨n, hn, b, h0, hinj, hb⟩ := exists_injOn_cycle_of_transGen ha
    have hn2 : 2 ≤ n := by
      by_contra h'
      obtain rfl : n = 1 := by omega
      have h₁ := hb 0 one_pos
      rw [h0] at h₁
      exact h₁.2.2.1 rfl
    refine h ⟨n, hn2, fun i => M.up (b i), congrArg M.up h0, fun i hi j hj e => ?_, fun i hi => ?_⟩
    · exact hinj hi hj (M.injOn_up (hb i hi).1 (hb j hj).1 e)
    · exact ⟨b i, ⟨(hb i hi).1, rfl⟩, (hb i hi).2.2.2⟩

/-- A matching is acyclic if and only if there is no cycle
`b₀ > a₀ < b₁ > a₁ < ⋯ < bₙ₋₁ > aₙ₋₁ < b₀` with `n ≥ 2`, matched pairs `(aᵢ, bᵢ)` and distinct `bᵢ`.
The cycle is indexed by the natural numbers up to `n`, with `bₙ = b₀`. -/
theorem isAcyclic_iff_not_exists_cycle : M.IsAcyclic ↔
    ¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ InjOn b (Iio n) ∧
      ∀ i < n, ∃ a, (a, b i) ∈ M.pairs ∧ a < b (i + 1) :=
  forall_not_transGen_iff_not_exists_cycle (· < ·)

/-- **The covering relation suffices for graded posets.** Suppose that `rk` is strictly monotone and
that `rk (M.up a)` covers `rk a` for each matched pair, for instance the rank function of a graded
poset. If there is no cycle `a₁, …, aₙ = a₁` of distinct lower elements in which `M.up aᵢ₊₁`
*covers* `aᵢ`, then `M` is acyclic. -/
theorem isAcyclic_iff_covBy_of_rank {R : Type*} [LinearOrder R] {rk : P → R} (hrk : StrictMono rk)
    (hup : ∀ a ∈ M.lower, rk a ⋖ rk (M.up a)) : M.IsAcyclic ↔
      ∀ a, ¬ TransGen (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) a a := by
  refine ⟨fun h a ha => h a (TransGen.mono (fun _ _ h => h.1) _ _ ha), fun h a ha => ?_⟩
  have le : ∀ a' a, M.Step a' a → rk a' ≤ rk a := fun a' a h =>
    (hup a h.2.1).le_of_lt (hrk h.2.2.2)
  have tle : ∀ b c, ReflTransGen M.Step b c → rk b ≤ rk c := fun b c hbc => by
    induction hbc with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (le _ _ h)
  have key : ∀ b, TransGen M.Step a b → ReflTransGen M.Step b a →
      TransGen (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) a b := by
    have cov : ∀ b c, ReflTransGen M.Step a b → M.Step b c → ReflTransGen M.Step c a →
        b ⋖ M.up c := fun b c hab hbc hca => by
      refine ⟨hbc.2.2.2, fun x hbx hxc => ?_⟩
      have h₁ : rk c ≤ rk b := (tle _ _ hca).trans (tle _ _ hab)
      exact (hup c hbc.2.1).2 (h₁.trans_lt (hrk hbx)) (hrk hxc)
    intro b hb
    induction hb with
    | single h => exact fun h' => .single ⟨h, cov _ _ .refl h h'⟩
    | tail hab h ih =>
      exact fun h' => (ih (.head h h')).tail ⟨h, cov _ _ hab.to_reflTransGen h h'⟩
  exact h a (key a ha .refl)

/-- In a graded poset a matching is acyclic if and only if it is acyclic with the covering relation
in place of the strict order. -/
theorem isAcyclic_iff_covBy (R : Type*) [LinearOrder R] [GradeOrder R P] : M.IsAcyclic ↔
      ∀ a, ¬ TransGen (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) a a :=
  isAcyclic_iff_covBy_of_rank (grade_strictMono (𝕆 := R)) fun _ ha => (M.covBy_up ha).grade R

/-- In a graded poset a matching is acyclic if and only if there is no cycle
`b₀ > a₀ < b₁ > a₁ < ⋯ < bₙ₋₁ > aₙ₋₁ < b₀` in the Hasse diagram, with `n ≥ 2`, matched pairs
`(aᵢ, bᵢ)` and distinct `bᵢ`; every element of the cycle covers its smaller neighbours. -/
theorem isAcyclic_iff_not_exists_cycle_covBy (R : Type*) [LinearOrder R] [GradeOrder R P] :
    M.IsAcyclic ↔ ¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ InjOn b (Iio n) ∧
      ∀ i < n, ∃ a, (a, b i) ∈ M.pairs ∧ a ⋖ b (i + 1) := by
  rw [isAcyclic_iff_covBy R, ← forall_not_transGen_iff_not_exists_cycle (· ⋖ ·)]
  have e : (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) =
      fun a' a => a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ a' ⋖ M.up a := by
    ext a' a
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.lt⟩, h.2.2.2⟩⟩
  rw [e]

/-- A nonempty finite set of elements has an element from which no step leads into the set. -/
theorem IsAcyclic.exists_maximal (h : M.IsAcyclic) {S : Set P} (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, ¬ M.Step a b := by
  have : IsStrictOrder P (Function.swap (TransGen M.Step)) :=
    { irrefl := h, trans := fun _ _ _ hab hbc => TransGen.trans hbc hab }
  obtain ⟨⟨a, ha⟩, -, hmin⟩ := (hfin.wellFoundedOn (r := Function.swap (TransGen M.Step))).has_min
    (univ : Set S) ⟨⟨_, hne.some_mem⟩, mem_univ _⟩
  exact ⟨a, ha, fun b hb hab => hmin ⟨b, hb⟩ (mem_univ _) (.single hab)⟩

/-- A nonempty finite set of elements has an element to which no step leads from the set. -/
theorem IsAcyclic.exists_minimal (h : M.IsAcyclic) {S : Set P} (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, ¬ M.Step b a := by
  have : IsStrictOrder P (TransGen M.Step) :=
    { irrefl := h, trans := fun _ _ _ hab hbc => TransGen.trans hab hbc }
  obtain ⟨⟨a, ha⟩, -, hmin⟩ := (hfin.wellFoundedOn (r := TransGen M.Step)).has_min
    (univ : Set S) ⟨⟨_, hne.some_mem⟩, mem_univ _⟩
  exact ⟨a, ha, fun b hb hab => hmin ⟨b, hb⟩ (mem_univ _) (.single hab)⟩

/-- If there are only finitely many pairs, a matching is acyclic if and only if its step relation is
well-founded. -/
theorem isAcyclic_iff_wellFounded (hfin : M.lower.Finite) : M.IsAcyclic ↔ WellFounded M.Step := by
  constructor
  · intro h
    refine WellFounded.wellFounded_iff_has_min.mpr fun S hS => ?_
    by_cases hne : (S ∩ M.lower).Nonempty
    · obtain ⟨a, ha, hmin⟩ := h.exists_minimal (hfin.subset inter_subset_right) hne
      exact ⟨a, ha.1, fun b hb hba => hmin b ⟨hb, hba.1⟩ hba⟩
    · exact ⟨_, hS.some_mem, fun b hb hba => hne ⟨b, hb, hba.1⟩⟩
  · exact fun h a ha => h.transGen.irrefl.irrefl a ha

/-! ### Matchings given by a list of pairs -/

section PairList

variable [DecidableEq P]

omit [PartialOrder P] in
/-- The first pair of a list with a given first entry is in the list. -/
theorem mk_lookup_getD_mem {l : List (P × P)} {a : P} (ha : a ∈ l.map Prod.fst) :
    (a, (l.lookup a).getD a) ∈ l := by
  obtain ⟨⟨a, b⟩, h, rfl⟩ := List.mem_map.mp ha
  cases e : l.lookup a with
  | none => exact absurd (List.lookup_eq_none_iff.mp e _ h) (by simp)
  | some c =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp e
    simp

omit [PartialOrder P] [DecidableEq P] in
/-- If the entries of the pairs of a list are distinct, every element is in at most one pair. -/
theorem eq_of_nodup_flatMap {l : List (P × P)} (hnodup : (l.flatMap fun p => [p.1, p.2]).Nodup)
    {p q : P × P} (hp : p ∈ l) (hq : q ∈ l) {x : P} (hxp : x = p.1 ∨ x = p.2)
    (hxq : x = q.1 ∨ x = q.2) : p = q := by
  by_contra hpq
  have : Std.Symm (Function.onFun List.Disjoint fun p : P × P => [p.1, p.2]) :=
    ⟨fun _ _ h => h.symm⟩
  have hdis : List.Disjoint [p.1, p.2] [q.1, q.2] :=
    (List.nodup_flatMap.mp hnodup).2.forall hp hq hpq
  exact hdis (a := x) (by simpa using hxp) (by simpa using hxq)

/-- The matching with the pairs of a list `l`. The hypotheses are decidable for a finite poset with
decidable order. -/
def ofPairList (l : List (P × P)) (hcov : ∀ p ∈ l, p.1 ⋖ p.2)
    (hnodup : (l.flatMap fun p => [p.1, p.2]).Nodup) : PosetMatching P :=
  { lower := {a | a ∈ l.map Prod.fst}
    up := fun a => (l.lookup a).getD a
    covBy_up := fun a ha => hcov _ (mk_lookup_getD_mem ha)
    up_notMem := fun a ha hb => by
      have h := eq_of_nodup_flatMap hnodup (mk_lookup_getD_mem ha) (mk_lookup_getD_mem hb)
        (Or.inr rfl) (Or.inl rfl)
      exact (hcov _ (mk_lookup_getD_mem ha)).lt.ne (Prod.ext_iff.mp h).1
    injOn_up := fun a ha b hb e =>
      (Prod.ext_iff.mp (eq_of_nodup_flatMap hnodup (mk_lookup_getD_mem ha) (mk_lookup_getD_mem hb)
        (Or.inr rfl) (Or.inr e))).1
    up_of_notMem := fun a ha => by
      have h : l.lookup a = none := List.lookup_eq_none_iff.mpr fun p hp => by
        simpa using fun e : a = p.1 => ha (List.mem_map.mpr ⟨p, hp, e.symm⟩)
      rw [h]
      rfl }

variable {l : List (P × P)} {hcov : ∀ p ∈ l, p.1 ⋖ p.2}
  {hnodup : (l.flatMap fun p => [p.1, p.2]).Nodup}

instance : DecidablePred (· ∈ (ofPairList l hcov hnodup).lower) := fun a =>
  inferInstanceAs (Decidable (a ∈ l.map Prod.fst))

/-- The pairs of the matching given by a list are the elements of the list. -/
theorem mem_pairs_ofPairList {p : P × P} : p ∈ (ofPairList l hcov hnodup).pairs ↔ p ∈ l := by
  obtain ⟨a, b⟩ := p
  constructor
  · rintro ⟨ha, hb⟩
    have h : (a, (l.lookup a).getD a) ∈ l := mk_lookup_getD_mem ha
    exact (show (l.lookup a).getD a = b from hb) ▸ h
  · intro h
    have ha : a ∈ l.map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
    exact ⟨ha, (Prod.ext_iff.mp (eq_of_nodup_flatMap hnodup (mk_lookup_getD_mem ha) h
      (Or.inl rfl) (Or.inl rfl))).2⟩

end PairList

/-! ### Adding a pair -/

section InsertPair

variable [DecidableEq P]

variable (M) in
/-- The matching obtained by adding a pair `(a, b)` of critical elements such that `b` covers `a`.
-/
def insertPair (a b : P) (h : a ⋖ b) (ha : a ∈ M.critical) (hb : b ∈ M.critical) :
    PosetMatching P where
  lower := insert a M.lower
  up := Function.update M.up a b
  covBy_up x hx := by
    rcases eq_or_ne x a with rfl | hxa
    · simpa using h
    · simpa [hxa] using M.covBy_up (hx.resolve_left hxa)
  up_notMem x hx := by
    rcases eq_or_ne x a with rfl | hxa
    · simpa [h.lt.ne'] using hb.1
    · have hx := hx.resolve_left hxa
      simpa [hxa, M.up_notMem hx] using fun e => ha.2 ⟨x, hx, e⟩
  injOn_up x hx y hy e := by
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxa.trans hya.symm
    · subst hxa
      simp only [Function.update_self, Function.update_of_ne hya] at e
      exact (hb.2 ⟨y, hy.resolve_left hya, e.symm⟩).elim
    · subst hya
      simp only [Function.update_self, Function.update_of_ne hxa] at e
      exact (hb.2 ⟨x, hx.resolve_left hxa, e⟩).elim
    · simp only [Function.update_of_ne hxa, Function.update_of_ne hya] at e
      exact M.injOn_up (hx.resolve_left hxa) (hy.resolve_left hya) e
  up_of_notMem x hx := by
    have hxa : x ≠ a := fun e => hx (Or.inl e)
    rw [Function.update_of_ne hxa]
    exact M.up_of_notMem fun h => hx (Or.inr h)

variable {a b : P} {h : a ⋖ b} {ha : a ∈ M.critical} {hb : b ∈ M.critical}

theorem mem_critical_insertPair {x : P} :
    x ∈ (M.insertPair a b h ha hb).critical ↔ x ∈ M.critical ∧ x ≠ a ∧ x ≠ b := by
  have hup : x ∈ (M.insertPair a b h ha hb).upper ↔ x = b ∨ x ∈ M.upper := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases eq_or_ne y a with rfl | hya
      · exact Or.inl (Function.update_self ..)
      · exact Or.inr ⟨y, hy.resolve_left hya, (Function.update_of_ne hya ..).symm⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨a, Or.inl rfl, Function.update_self ..⟩
      · exact ⟨y, Or.inr hy, Function.update_of_ne (fun e : y = a => ha.1 (e ▸ hy)) ..⟩
  rw [mem_critical, hup, mem_critical]
  change ¬ (x = a ∨ x ∈ M.lower) ∧ _ ↔ _
  tauto

/-- Adding a pair `(a, b)` to an acyclic matching gives an acyclic matching if `a` does not lie
below the upper element of another pair. -/
theorem IsAcyclic.insertPair (hM : M.IsAcyclic) (hab : ∀ c ∈ M.lower, ¬ a < M.up c) :
    (M.insertPair a b h ha hb).IsAcyclic := by
  have step : ∀ x y, (M.insertPair a b h ha hb).Step x y → x ≠ a := by
    rintro _ y hs rfl
    have hy := hs.2.1.resolve_left hs.2.2.1.symm
    have hlt := hs.2.2.2
    rw [show (M.insertPair _ b h ha hb).up y = M.up y from
      Function.update_of_ne hs.2.2.1.symm ..] at hlt
    exact hab y hy hlt
  have step' : ∀ x y, (M.insertPair a b h ha hb).Step x y → y ≠ a → M.Step x y := by
    intro x y hs hy
    have hlt := hs.2.2.2
    rw [show (M.insertPair a b h ha hb).up y = M.up y from Function.update_of_ne hy ..] at hlt
    exact ⟨hs.1.resolve_left (step x y hs), hs.2.1.resolve_left hy, hs.2.2.1, hlt⟩
  intro x hx
  have key : ∀ y, TransGen (M.insertPair a b h ha hb).Step x y → y ≠ a → TransGen M.Step x y := by
    intro y hxy
    induction hxy with
    | single hs => exact fun hy => .single (step' _ _ hs hy)
    | tail _ hs ih => exact fun hy => (ih (step _ _ hs)).tail (step' _ _ hs hy)
  obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hx
  exact hM x (key x hx (step x y hxy))

end InsertPair

/-! ### A decision procedure -/

section Decidable

variable [DecidableEq P] [DecidableLT P] [DecidablePred (· ∈ M.lower)]

instance : DecidableRel M.Step := fun a' a =>
  decidable_of_iff (a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ a' < M.up a) Iff.rfl

variable (M) in
/-- One round of the test for acyclicity: keep the elements of `S` to which some step leads from
`S`. -/
def peel (S : Finset P) : Finset P := {a ∈ S | ∃ b ∈ S, M.Step b a}

theorem peel_subset (S : Finset P) : M.peel S ⊆ S := Finset.filter_subset _ _

/-- A matching on a finite poset is acyclic if and only if the set of all elements becomes empty by
removing repeatedly the elements to which no step leads from the remaining set. -/
theorem isAcyclic_iff_iterate_peel [Fintype P] :
    M.IsAcyclic ↔ M.peel^[Fintype.card P] Finset.univ = ∅ := by
  constructor
  · intro h
    have lt : ∀ S : Finset P, S.Nonempty → (M.peel S).card < S.card := by
      intro S hS
      obtain ⟨a, ha, hmin⟩ := h.exists_minimal S.finite_toSet hS
      refine Finset.card_lt_card ⟨peel_subset S, fun hsub => ?_⟩
      obtain ⟨b, hb, hba⟩ := (Finset.mem_filter.mp (hsub ha)).2
      exact hmin b hb hba
    have key : ∀ n, (M.peel^[n] Finset.univ).card ≤ Fintype.card P - n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases (M.peel^[n] Finset.univ).eq_empty_or_nonempty with e | hne
        · simp [e, peel]
        · have := lt _ hne
          omega
    simpa using key (Fintype.card P)
  · intro h a ha
    have key : ∀ n, a ∈ M.peel^[n] Finset.univ ∧
        ∀ b, TransGen M.Step b a → ReflTransGen M.Step a b → b ∈ M.peel^[n] Finset.univ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have key : ∀ b, TransGen M.Step b a → ReflTransGen M.Step a b →
            b ∈ M.peel (M.peel^[n] Finset.univ) := by
          intro b hba hab
          refine Finset.mem_filter.mpr ⟨ih.2 b hba hab, ?_⟩
          obtain ⟨c, hac, hcb⟩ := TransGen.tail'_iff.mp (TransGen.trans_right hab
            (TransGen.trans_left hba hab))
          exact ⟨c, ih.2 c ((TransGen.single hcb).trans hba) hac, hcb⟩
        exact ⟨key a ha .refl, key⟩
    simpa [h] using (key (Fintype.card P)).1

/-- Acyclicity of a matching on a finite poset with decidable order and decidable set of lower
elements is decidable. -/
instance [Fintype P] : Decidable M.IsAcyclic := decidable_of_iff' _ isAcyclic_iff_iterate_peel

end Decidable

/-! ### Invariant sets and free pairs -/

variable (M) in
/-- A set is invariant under a matching if it contains both or none of the elements of each pair. -/
def IsInvariant (K : Set P) : Prop := ∀ a ∈ M.lower, M.up a ∈ K ↔ a ∈ K

/-- If the critical elements of a lower set `L` are the only critical elements, then `L` is
invariant. -/
theorem isInvariant_critical (h : IsLowerSet M.critical) : M.IsInvariant M.critical := fun _ ha =>
  ⟨fun hc => h (lt_up ha).le hc, fun hc => (hc.1 ha).elim⟩

/-- **Existence of a free pair.** Let `L ⊂ K` be invariant under the acyclic matching `M`, where `L`
is a lower set that contains the critical elements of `K`, and `K \ L` is finite. Then there is a
pair `(a, M.up a)` in `K \ L` such that `a` lies below no other element of `K`. -/
theorem IsAcyclic.exists_freePair (h : M.IsAcyclic) {K L : Set P} (hK : M.IsInvariant K)
    (hL : M.IsInvariant L) (hlow : IsLowerSet L) (hcrit : K ∩ M.critical ⊆ L)
    (hfin : (K \ L).Finite) (hne : (K \ L).Nonempty) :
    ∃ a ∈ M.lower, a ∈ K \ L ∧ M.up a ∈ K \ L ∧ ∀ x ∈ K, a ≤ x → x = a ∨ x = M.up a := by
  have hup : ∀ a ∈ M.lower, M.up a ∈ K \ L ↔ a ∈ K \ L := fun a ha =>
    and_congr (hK a ha) (not_congr (hL a ha))
  have hne' : (M.lower ∩ (K \ L)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rcases mem_lower_or_upper_or_critical (M := M) x with h' | ⟨a, ha, rfl⟩ | h'
    · exact ⟨x, h', hx⟩
    · exact ⟨a, ha, (hup a ha).mp hx⟩
    · exact (hx.2 (hcrit ⟨hx.1, h'⟩)).elim
  obtain ⟨a, ⟨ha, haK⟩, hmax⟩ := h.exists_maximal (hfin.subset inter_subset_right) hne'
  refine ⟨a, ha, haK, (hup a ha).mpr haK, fun x hx hax => ?_⟩
  have hxL : x ∈ K \ L := ⟨hx, fun h' => haK.2 (hlow hax h')⟩
  rcases mem_lower_or_upper_or_critical (M := M) x with h' | ⟨b, hb, rfl⟩ | h'
  · by_contra! hne
    exact hmax x ⟨h', hxL⟩ ⟨ha, h', hne.1.symm, hax.trans_lt (lt_up h')⟩
  · by_cases hab : a = b
    · exact Or.inr (hab ▸ rfl)
    · exact (hmax b ⟨hb, (hup b hb).mp hxL⟩
        ⟨ha, hb, hab, hax.lt_of_ne fun e => M.up_notMem hb (e ▸ ha)⟩).elim
  · exact (hxL.2 (hcrit ⟨hx, h'⟩)).elim

/-! ### Restriction -/

variable {P' : Type v} [PartialOrder P']

variable (M) in
/-- The restriction of a matching along an order embedding `f`: the pairs both of whose elements are
in the range of `f`. -/
noncomputable def comap (f : P' ↪o P) : PosetMatching P' := by
  classical
  exact
  { lower := {x | f x ∈ M.lower ∧ ∃ y, f y = M.up (f x)}
    up := fun x => if h : f x ∈ M.lower ∧ ∃ y, f y = M.up (f x) then h.2.choose else x
    covBy_up := fun x hx => by
      have hx' : f x ∈ M.lower ∧ ∃ y, f y = M.up (f x) := hx
      rw [dite_eq_left hx']
      refine CovBy.of_image f ?_
      rw [hx'.2.choose_spec]
      exact M.covBy_up hx'.1
    up_notMem := fun x hx hy => by
      have hx' : f x ∈ M.lower ∧ ∃ y, f y = M.up (f x) := hx
      rw [dite_eq_left hx'] at hy
      exact M.up_notMem hx'.1 (hx'.2.choose_spec ▸ hy.1)
    injOn_up := fun x hx y hy e => by
      have hx' : f x ∈ M.lower ∧ ∃ y, f y = M.up (f x) := hx
      have hy' : f y ∈ M.lower ∧ ∃ z, f z = M.up (f y) := hy
      simp only [dite_eq_left hx', dite_eq_left hy'] at e
      exact f.injective (M.injOn_up hx'.1 hy'.1
        (hx'.2.choose_spec.symm.trans ((congrArg f e).trans hy'.2.choose_spec)))
    up_of_notMem := fun x hx => dite_eq_right hx }

theorem mem_lower_comap {f : P' ↪o P} {x : P'} :
    x ∈ (M.comap f).lower ↔ f x ∈ M.lower ∧ ∃ y, f y = M.up (f x) := Iff.rfl

theorem apply_up_comap {f : P' ↪o P} {x : P'} (hx : x ∈ (M.comap f).lower) :
    f ((M.comap f).up x) = M.up (f x) := by
  classical
  have hx' : f x ∈ M.lower ∧ ∃ y, f y = M.up (f x) := hx
  have e : (M.comap f).up x = hx'.2.choose := dite_eq_left hx'
  exact e ▸ hx'.2.choose_spec

/-- The pairs of the restriction of a matching. -/
theorem mk_mem_pairs_comap {f : P' ↪o P} {x y : P'} :
    (x, y) ∈ (M.comap f).pairs ↔ (f x, f y) ∈ M.pairs := by
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx.1, (apply_up_comap hx).symm.trans (congrArg f h)⟩
  · rintro ⟨hx, h⟩
    have hx' : x ∈ (M.comap f).lower := ⟨hx, y, h.symm⟩
    exact ⟨hx', f.injective ((apply_up_comap hx').trans h)⟩

/-- The restriction of an acyclic matching is acyclic. -/
theorem IsAcyclic.comap (h : M.IsAcyclic) (f : P' ↪o P) : (M.comap f).IsAcyclic := fun a ha =>
  h (f a) (TransGen.lift f (fun _ _ h => ⟨h.1.1, h.2.1.1, f.injective.ne h.2.2.1,
    apply_up_comap h.2.1 ▸ f.strictMono h.2.2.2⟩) _ _ ha)

variable (M) in
/-- The restriction of a matching to a subset: the pairs both of whose elements are in the subset.
-/
noncomputable abbrev restrict (S : Set P) : PosetMatching S :=
  M.comap (OrderEmbedding.subtype (· ∈ S))

/-- The critical elements of the restriction to an invariant set are the critical elements of the
matching in that set. -/
theorem IsInvariant.mem_critical_restrict {S : Set P} (hS : M.IsInvariant S) {x : S} :
    x ∈ (M.restrict S).critical ↔ (x : P) ∈ M.critical := by
  have hl : ∀ y : S, y ∈ (M.restrict S).lower ↔ (y : P) ∈ M.lower := fun y =>
    ⟨fun h => h.1, fun h => ⟨h, ⟨_, (hS _ h).mpr y.2⟩, rfl⟩⟩
  refine and_congr (not_congr (hl x)) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha.1, (apply_up_comap ha).symm⟩
  · rintro ⟨a, ha, e⟩
    have haS : a ∈ S := (hS a ha).mp (e ▸ x.2)
    exact ⟨⟨a, haS⟩, (hl _).mpr ha, Subtype.ext ((apply_up_comap ((hl ⟨a, haS⟩).mpr ha)).trans e)⟩

end PosetMatching

end TopComb

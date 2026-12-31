module

public import TopComb.Graph.LoopGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Walk powers of graphs and their right adjoints

For a relation `r` on `V` and a number `k` let `walkRel r k` be the relation of the elements that
are joined by a walk with `k` steps. For a graph `G` this is the graph `Γ_k(G)`. For odd `k = 2ℓ +
1` the functor `Γ_k` has a right adjoint `Ω_k`. The vertices of `Ω_{2ℓ+1}(G)` are the sequences
`(A₀, …, A_ℓ)` of finite sets of vertices such that `A₀` has one element and `A_i` is completely
joined to `A_{i+1}`. Two sequences `A` and `B` are adjacent if `A_i ⊆ B_{i+1}` and `B_i ⊆ A_{i+1}`
for all `i < ℓ`, and if `A_ℓ` is completely joined to `B_ℓ`.

* `walkRel`, `OmegaVert`, `omegaRel`: the walk powers and their right adjoints, for relations;
* `omegaGraph G ℓ`: the graph `Ω_{2ℓ+1}(G)` of a simple graph;
* `omegaRel.nonempty_hom_iff`: **the adjunction**: there is a homomorphism `Γ_{2ℓ+1}(r) → s` if and
  only if there is a homomorphism `r → Ω_{2ℓ+1}(s)`;
* `omegaRel.counit`, `omegaRel.unit`, `omegaRel.map`: the homomorphism `Γ_k(Ω_k(r)) → r`, the
  homomorphism of the adjunction, and functoriality;
* `omegaRel.trunc`, `omegaRel.truncLE`: the homomorphisms `Ω_{2ℓ+3}(r) → Ω_{2ℓ+1}(r)`;
* `omegaRel.prodHom`: the homomorphism `Ω_k(r) × Ω_k(s) → Ω_k(r × s)`;
* `lt_length_of_odd_closedWalk`: `Ω_{2ℓ+1}(G)` has no closed walk of odd length at most `2ℓ + 1`,
  hence no odd cycle of such a length.

## References

* C. Tardif, *Multiplicative graphs and semi-lattice endomorphisms in the category of graphs*,
  J. Combin. Theory Ser. B 95 (2005), 338–345.
* M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*,
  J. Combin. Theory Ser. B 139 (2019), arXiv:1712.03196, Section 2.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.GraphPowers

variable {V W : Type*}

/-! ### Walk powers -/

/-- Two elements are related if they are joined by a walk with `k` steps. For the adjacency relation
of a graph `G` this is the graph `Γ_k(G)`. -/
def walkRel (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, walkRel r k u w ∧ r w v

namespace walkRel

variable {r : V → V → Prop} {s : W → W → Prop}

@[simp] theorem zero_iff {u v : V} : walkRel r 0 u v ↔ u = v := Iff.rfl

theorem succ_iff {k : ℕ} {u v : V} : walkRel r (k + 1) u v ↔ ∃ w, walkRel r k u w ∧ r w v := Iff.rfl

theorem one_iff {u v : V} : walkRel r 1 u v ↔ r u v := by simp [succ_iff]

/-- Concatenation of walks. -/
theorem add {j k : ℕ} {u v w : V} (h : walkRel r j u v) (h' : walkRel r k v w) :
    walkRel r (j + k) u w := by
  induction k generalizing w with
  | zero => exact zero_iff.mp h' ▸ h
  | succ k ih =>
    obtain ⟨x, hx, hxw⟩ := h'
    exact ⟨x, ih hx, hxw⟩

/-- A walk with `j + k` steps is the concatenation of walks with `j` and with `k` steps. -/
theorem exists_of_add {j k : ℕ} {u w : V} (h : walkRel r (j + k) u w) :
    ∃ v, walkRel r j u v ∧ walkRel r k v w := by
  induction k generalizing w with
  | zero => exact ⟨w, h, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx, hxw⟩ := h
    obtain ⟨v, h₁, h₂⟩ := ih hx
    exact ⟨v, h₁, x, h₂, hxw⟩

/-- Reversal of walks. -/
theorem symm [Std.Symm r] {k : ℕ} {u v : V} (h : walkRel r k u v) : walkRel r k v u := by
  induction k generalizing v with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨w, hw, hwv⟩ := h
    rw [add_comm]
    exact (one_iff.mpr (Std.Symm.symm _ _ hwv)).add (ih hw)

/-- A walk with at least one step can be made longer by two steps. -/
theorem add_two [Std.Symm r] {k : ℕ} {u v : V} (h : walkRel r (k + 1) u v) :
    walkRel r (k + 1 + 2) u v := by
  obtain ⟨w, hw, hwv⟩ := h
  exact ⟨w, ⟨v, ⟨w, hw, hwv⟩, Std.Symm.symm _ _ hwv⟩, hwv⟩

/-- A walk with at least one step can be made longer by an even number of steps. -/
theorem add_two_mul [Std.Symm r] {k : ℕ} {u v : V} (h : walkRel r (k + 1) u v) (m : ℕ) :
    walkRel r (k + 1 + 2 * m) u v := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [show k + 1 + 2 * (m + 1) = k + 2 * m + 1 + 2 by omega]
    rw [show k + 1 + 2 * m = k + 2 * m + 1 by omega] at ih
    exact ih.add_two

/-- A homomorphism maps walks to walks. -/
theorem map (f : r →r s) {k : ℕ} {u v : V} (h : walkRel r k u v) : walkRel s k (f u) (f v) := by
  induction k generalizing v with
  | zero => exact congrArg f h
  | succ k ih =>
    obtain ⟨w, hw, hwv⟩ := h
    exact ⟨f w, ih hw, f.map_rel hwv⟩

/-- The relation of a walk in a simple graph. -/
theorem of_walk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkRel G.Adj p.length u v := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, add_comm]
    exact (one_iff.mpr h).add ih

instance [Std.Symm r] (k : ℕ) : Std.Symm (walkRel r k) := ⟨fun _ _ h => h.symm⟩

end walkRel

/-! ### The right adjoint -/

/-- The vertices of `Ω_{2ℓ+1}(r)`: the sequences `(A₀, …, A_ℓ)` of finite sets such that `A₀` has
one element and `A_i` is completely joined to `A_{i+1}`. The sequence is continued by the empty
set. -/
structure OmegaVert (r : V → V → Prop) (ℓ : ℕ) where
  /-- The sets `A_i`. -/
  sets : ℕ → Finset V
  /-- The element of `A₀`. -/
  base : V
  /-- The first set has one element. -/
  sets_zero : sets 0 = {base}
  /-- The sequence is continued by the empty set. -/
  sets_eq_empty : ∀ i, ℓ < i → sets i = ∅
  /-- Consecutive sets are completely joined. -/
  joined : ∀ i, ∀ a ∈ sets i, ∀ b ∈ sets (i + 1), r a b

namespace OmegaVert

variable {r : V → V → Prop} {ℓ : ℕ}

theorem base_mem (A : OmegaVert r ℓ) : A.base ∈ A.sets 0 := by simp [A.sets_zero]

@[ext] theorem ext {A B : OmegaVert r ℓ} (h : ∀ i ≤ ℓ, A.sets i = B.sets i) : A = B := by
  have hs : A.sets = B.sets := funext fun i => by
    rcases le_or_gt i ℓ with hi | hi
    · exact h i hi
    · rw [A.sets_eq_empty i hi, B.sets_eq_empty i hi]
  have hb : A.base = B.base :=
    singleton_injective (A.sets_zero.symm.trans ((congrFun hs 0).trans B.sets_zero))
  cases A
  cases B
  cases hs
  cases hb
  rfl

instance [Finite V] : Finite (OmegaVert r ℓ) := by
  have := Fintype.ofFinite V
  exact Finite.of_injective (fun A => fun i : Fin (ℓ + 1) => A.sets i) fun A B h =>
    ext fun i hi => congrFun h ⟨i, Nat.lt_succ_of_le hi⟩

end OmegaVert

/-- The relation of `Ω_{2ℓ+1}(r)`: the sequences `A` and `B` are adjacent if `A_i ⊆ B_{i+1}` and
`B_i ⊆ A_{i+1}` for `i < ℓ`, and `A_ℓ` is completely joined to `B_ℓ`. -/
def omegaRel (r : V → V → Prop) (ℓ : ℕ) (A B : OmegaVert r ℓ) : Prop :=
  (∀ i < ℓ, A.sets i ⊆ B.sets (i + 1) ∧ B.sets i ⊆ A.sets (i + 1)) ∧
    ∀ a ∈ A.sets ℓ, ∀ b ∈ B.sets ℓ, r a b

namespace omegaRel

variable {r : V → V → Prop} {s : W → W → Prop} {ℓ : ℕ}

instance [Std.Symm r] : Std.Symm (omegaRel r ℓ) :=
  ⟨fun _ _ h => ⟨fun i hi => (h.1 i hi).symm, fun a ha b hb => Std.Symm.symm _ _ (h.2 b hb a ha)⟩⟩

/-- Along a walk with `j ≤ ℓ` steps from `A` to `B` the first set of `A` is contained in `B_j`. -/
theorem sets_zero_subset {j : ℕ} {A B : OmegaVert r ℓ} (h : walkRel (omegaRel r ℓ) j A B)
    (hj : j ≤ ℓ) : A.sets 0 ⊆ B.sets j := by
  induction j generalizing B with
  | zero => rw [walkRel.zero_iff.mp h]
  | succ j ih =>
    obtain ⟨C, hC, hCB⟩ := h
    exact (ih hC (by omega)).trans (hCB.1 j (by omega)).1

/-- The first elements of two sequences that are joined by a walk with `2ℓ + 1` steps are related.
-/
theorem base_rel [Std.Symm r] {A B : OmegaVert r ℓ}
    (h : walkRel (omegaRel r ℓ) (2 * ℓ + 1) A B) : r A.base B.base := by
  rw [show 2 * ℓ + 1 = ℓ + 1 + ℓ by omega] at h
  obtain ⟨D, ⟨C, hC, hCD⟩, hD⟩ := h.exists_of_add
  exact hCD.2 _ (sets_zero_subset hC le_rfl A.base_mem) _
    (sets_zero_subset hD.symm le_rfl B.base_mem)

/-- **The homomorphism `Γ_{2ℓ+1}(Ω_{2ℓ+1}(r)) → r`**, `A ↦ A₀`. -/
def counit [Std.Symm r] : walkRel (omegaRel r ℓ) (2 * ℓ + 1) →r r := ⟨OmegaVert.base, base_rel⟩

open Classical in
/-- **The adjunction, first direction**: a homomorphism `f : Γ_{2ℓ+1}(r) → s` gives the
homomorphism `r → Ω_{2ℓ+1}(s)` that sends `v` to the sequence of the images `f(N^i(v))`, where
`N^i(v)` is the set of the ends of the walks with `i` steps from `v`. -/
def unit [Fintype V] [Std.Symm r] (f : walkRel r (2 * ℓ + 1) →r s) : r →r omegaRel s ℓ where
  toFun v :=
    { sets := fun i => if i ≤ ℓ then ({w | walkRel r i v w} : Finset V).image f else ∅
      base := f v
      sets_zero := by simp [filter_eq]
      sets_eq_empty := fun i hi => ite_eq_right (by omega)
      joined := fun i a ha b hb => by
        by_cases hi : i + 1 ≤ ℓ
        · rw [ite_eq_left (by omega)] at ha
          rw [ite_eq_left hi] at hb
          obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
          have h := ((mem_filter.mp hx).2.symm.add (mem_filter.mp hy).2).add_two_mul (k := i + i)
            (ℓ - i)
          rw [show i + i + 1 + 2 * (ℓ - i) = 2 * ℓ + 1 by omega] at h
          exact f.map_rel h
        · rw [ite_eq_right hi] at hb
          exact absurd hb (notMem_empty b) }
  map_rel' {v w} h := by
    have key {v w : V} (h : r v w) (i : ℕ) :
        ({x | walkRel r i v x} : Finset V).image f ⊆
          ({x | walkRel r (i + 1) w x} : Finset V).image f := by
      refine image_subset_image fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [add_comm]
      exact (walkRel.one_iff.mpr (Std.Symm.symm _ _ h)).add (mem_filter.mp hx).2
    refine ⟨fun i hi => ?_, fun a ha b hb => ?_⟩
    · simp only [ite_eq_left (show i ≤ ℓ by omega), ite_eq_left (show i + 1 ≤ ℓ by omega)]
      exact ⟨key h i, key (Std.Symm.symm _ _ h) i⟩
    · simp only [le_refl, ite_true] at ha hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have h' := ((mem_filter.mp hx).2.symm.add (walkRel.one_iff.mpr h)).add (mem_filter.mp hy).2
      rw [show ℓ + 1 + ℓ = 2 * ℓ + 1 by omega] at h'
      exact f.map_rel h'

/-- **The adjunction, second direction**: a homomorphism `r → Ω_{2ℓ+1}(s)` gives a homomorphism
`Γ_{2ℓ+1}(r) → s`. -/
def ofHom [Std.Symm s] (f : r →r omegaRel s ℓ) : walkRel r (2 * ℓ + 1) →r s :=
  ⟨fun v => (f v).base, fun h => base_rel (walkRel.map f h)⟩

/-- **The functors `Γ_{2ℓ+1}` and `Ω_{2ℓ+1}` are adjoint**: for a finite graph `r` and a graph `s`,
possibly with loops, there is a homomorphism `Γ_{2ℓ+1}(r) → s` if and only if there is a
homomorphism `r → Ω_{2ℓ+1}(s)`. This is Lemma 2.3(ii) of arXiv:1712.03196. -/
theorem nonempty_hom_iff [Finite V] [Std.Symm r] [Std.Symm s] :
    Nonempty (walkRel r (2 * ℓ + 1) →r s) ↔ Nonempty (r →r omegaRel s ℓ) := by
  have := Fintype.ofFinite V
  exact ⟨fun ⟨f⟩ => ⟨unit f⟩, fun ⟨f⟩ => ⟨ofHom f⟩⟩

open Classical in
/-- Functoriality: a homomorphism `r → s` induces a homomorphism `Ω_{2ℓ+1}(r) → Ω_{2ℓ+1}(s)`. -/
def map (f : r →r s) : omegaRel r ℓ →r omegaRel s ℓ where
  toFun A :=
    { sets := fun i => (A.sets i).image f
      base := f A.base
      sets_zero := by rw [A.sets_zero, image_singleton]
      sets_eq_empty := fun i hi => by rw [A.sets_eq_empty i hi, image_empty]
      joined := fun i a ha b hb => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        exact f.map_rel (A.joined i x hx y hy) }
  map_rel' h := by
    refine ⟨fun i hi => ⟨image_subset_image (h.1 i hi).1, image_subset_image (h.1 i hi).2⟩, ?_⟩
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact f.map_rel (h.2 x hx y hy)

/-- The sequence without its last set. -/
def truncVert (A : OmegaVert r (ℓ + 1)) : OmegaVert r ℓ where
  sets i := if i ≤ ℓ then A.sets i else ∅
  base := A.base
  sets_zero := by simp [A.sets_zero]
  sets_eq_empty i hi := ite_eq_right (by omega)
  joined i a ha b hb := by
    split_ifs at ha hb with h h'
    · exact A.joined i a ha b hb
    · exact absurd hb (notMem_empty b)
    · exact absurd ha (notMem_empty a)
    · exact absurd ha (notMem_empty a)

theorem truncVert_sets (A : OmegaVert r (ℓ + 1)) {i : ℕ} (hi : i ≤ ℓ) :
    (truncVert A).sets i = A.sets i := ite_eq_left hi

/-- Adjacency in `Ω_{2ℓ+3}(r)` in terms of the truncated sequences and the last sets. -/
theorem succ_iff {A B : OmegaVert r (ℓ + 1)} : omegaRel r (ℓ + 1) A B ↔
    omegaRel r ℓ (truncVert A) (truncVert B) ∧ A.sets ℓ ⊆ B.sets (ℓ + 1) ∧
      B.sets ℓ ⊆ A.sets (ℓ + 1) ∧ ∀ a ∈ A.sets (ℓ + 1), ∀ b ∈ B.sets (ℓ + 1), r a b := by
  constructor
  · intro h
    have hℓ := h.1 ℓ (by omega)
    refine ⟨⟨fun i hi => ?_, fun a ha b hb => ?_⟩, hℓ.1, hℓ.2, h.2⟩
    · rw [truncVert_sets _ (by omega), truncVert_sets _ (by omega), truncVert_sets _ (by omega),
        truncVert_sets _ (by omega)]
      exact h.1 i (by omega)
    · rw [truncVert_sets _ le_rfl] at ha hb
      exact A.joined ℓ a ha b (hℓ.2 hb)
  · rintro ⟨h, h₁, h₂, h₃⟩
    refine ⟨fun i hi => ?_, h₃⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have := h.1 i hi
      rwa [truncVert_sets _ (by omega), truncVert_sets _ (by omega), truncVert_sets _ (by omega),
        truncVert_sets _ (by omega)] at this
    · exact ⟨h₁, h₂⟩

/-- **The homomorphism `Ω_{2ℓ+3}(r) → Ω_{2ℓ+1}(r)`** that forgets the last set. -/
def trunc : omegaRel r (ℓ + 1) →r omegaRel r ℓ := ⟨truncVert, fun h => (succ_iff.mp h).1⟩

/-- There are homomorphisms `Ω_{2m+1}(r) → Ω_{2ℓ+1}(r)` for `ℓ ≤ m`. This is Lemma 2.3(iv) of
arXiv:1712.03196. -/
theorem nonempty_hom_of_le {m : ℕ} (h : ℓ ≤ m) : Nonempty (omegaRel r m →r omegaRel r ℓ) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨RelHom.id _⟩
  | succ m _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨f.comp trunc⟩

/-- **The homomorphism `Ω_{2ℓ+1}(r) × Ω_{2ℓ+1}(s) → Ω_{2ℓ+1}(r × s)`**, `(A, B) ↦ (A_i × B_i)`. -/
def prodHom : prodRel (omegaRel r ℓ) (omegaRel s ℓ) →r omegaRel (prodRel r s) ℓ where
  toFun p :=
    { sets := fun i => p.1.sets i ×ˢ p.2.sets i
      base := (p.1.base, p.2.base)
      sets_zero := by rw [p.1.sets_zero, p.2.sets_zero, singleton_product_singleton]
      sets_eq_empty := fun i hi => by rw [p.1.sets_eq_empty i hi, empty_product]
      joined := fun i a ha b hb =>
        ⟨p.1.joined i _ (mem_product.mp ha).1 _ (mem_product.mp hb).1,
          p.2.joined i _ (mem_product.mp ha).2 _ (mem_product.mp hb).2⟩ }
  map_rel' h :=
    ⟨fun i hi => ⟨product_subset_product (h.1.1 i hi).1 (h.2.1 i hi).1,
        product_subset_product (h.1.1 i hi).2 (h.2.1 i hi).2⟩,
      fun _ ha _ hb => ⟨h.1.2 _ (mem_product.mp ha).1 _ (mem_product.mp hb).1,
        h.2.2 _ (mem_product.mp ha).2 _ (mem_product.mp hb).2⟩⟩

end omegaRel

/-! ### Simple graphs -/

/-- The graph `Ω_{2ℓ+1}(G)` of a simple graph `G`. It has no loops: if a sequence `A` were adjacent
to itself, the element of `A₀` would be adjacent to itself. -/
def omegaGraph (G : SimpleGraph V) (ℓ : ℕ) : SimpleGraph (OmegaVert G.Adj ℓ) where
  Adj := omegaRel G.Adj ℓ
  symm := inferInstance
  loopless := ⟨fun A h => by
    have hw (j : ℕ) : walkRel (omegaRel G.Adj ℓ) j A A := by
      induction j with
      | zero => rfl
      | succ j ih => exact ⟨A, ih, h⟩
    exact G.loopless.irrefl _ (omegaRel.base_rel (hw (2 * ℓ + 1)))⟩

/-- **Every closed walk of odd length in `Ω_{2ℓ+1}(G)` has length more than `2ℓ + 1`.** A closed
walk of smaller odd length could be extended to one of length `2ℓ + 1`, which would give a loop in
`G`. -/
theorem lt_length_of_odd_closedWalk {G : SimpleGraph V} {ℓ : ℕ} {A : OmegaVert G.Adj ℓ}
    (p : (omegaGraph G ℓ).Walk A A) (hp : Odd p.length) : 2 * ℓ + 1 < p.length := by
  by_contra! h
  obtain ⟨m, hm⟩ := hp
  have hw := walkRel.of_walk p
  rw [hm] at hw
  have h' := hw.add_two_mul (ℓ - m)
  rw [show 2 * m + 1 + 2 * (ℓ - m) = 2 * ℓ + 1 by omega] at h'
  exact G.loopless.irrefl _ (omegaRel.base_rel h')

end TopComb.GraphPowers

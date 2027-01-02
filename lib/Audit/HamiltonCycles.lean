import TopComb.Hamiltonicity.MatchingCompletion
import TopComb.Hamiltonicity.AlternatingCycles
import TopComb.Hamiltonicity.Cubes
import TopComb.Shelling.PerfectMatchings
import TopComb.Shelling.HamiltonCycles
import TopComb.Shelling.ReversedRestrictionSets

/-! # Statements and axioms: Hamilton cycles in cover graphs

The statements of the principal results on the completion of perfect matchings to Hamilton cycles,
on perfect matchings and Hamilton cycles in cover graphs of shellable posets, and on restriction
sets of reversed shellings, the definitions in them, and the axioms of each. From the formalization
of arXiv:2609.19938. -/

/--
info: inductive TopComb.Hamiltonicity.IsSplittable.{u_1} : {V : Type u_1} → [DecidableEq V] →
    SimpleGraph V → Finset V → Prop
number of parameters: 3
constructors:
TopComb.Hamiltonicity.IsSplittable.edge : ∀ {V : Type u_1} [inst : DecidableEq V] {G :
    SimpleGraph V} {a b : V},
  G.Adj a b → TopComb.Hamiltonicity.IsSplittable G {a, b}
TopComb.Hamiltonicity.IsSplittable.split : ∀ {V : Type u_1} [inst : DecidableEq V] {G :
    SimpleGraph V} {S : Finset V}
  (L : V → V → Finset V),
  Even S.card →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → L x y ⊆ S) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ L x y) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ L x y) →
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → TopComb.Hamiltonicity.IsSplittable G (L x y)) →
            (∀ x ∈ S, ∀ y ∈ S, x ≠ y → TopComb.Hamiltonicity.IsSplittable G (S \ L x y)) →
              TopComb.Hamiltonicity.IsSplittable G S
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Hamiltonicity.IsSplittable

/--
info: 'TopComb.Hamiltonicity.IsSplittable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.IsSplittable

/--
info: TopComb.Hamiltonicity.IsSplittable.even.{u_1} {V : Type u_1} [DecidableEq V] {G :
    SimpleGraph V} {S : Finset V}
  (h : TopComb.Hamiltonicity.IsSplittable G S) : Even S.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.IsSplittable.even

/--
info: 'TopComb.Hamiltonicity.IsSplittable.even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.IsSplittable.even

/--
info: TopComb.Hamiltonicity.exists_matching_of_blocks.{u_1, u_2} {V : Type u_1} [DecidableEq V]
    {G : SimpleGraph V}
  [Fintype V] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {B : ι → Finset V}
  (hB : ∀ (i : ι), TopComb.Hamiltonicity.IsSplittable G (B i)) (hdisj : Pairwise fun (i j : ι) =>
    Disjoint (B i) (B j))
  (hcover : ∀ (v : V), ∃ (i : ι), v ∈ B i) {σ : V → V} (hσ : Function.Involutive σ) (hne : ∀ (v :
    V), σ v ≠ v)
  (hcon : ∀ (C : Finset V), (∀ v ∈ C, σ v ∈ C) → (∀ (i : ι), B i ⊆ C ∨ Disjoint (B i) C) → C = ∅
    ∨ C = Finset.univ) :
  ∃ (τ : V → V),
    Function.Involutive τ ∧
      (∀ (v : V), G.Adj v (τ v)) ∧
        (∀ (i : ι), ∀ v ∈ B i, τ v ∈ B i) ∧
          ∀ (C : Finset V), (∀ v ∈ C, σ v ∈ C) → (∀ v ∈ C, τ v ∈ C) → C = ∅ ∨ C = Finset.univ
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.exists_matching_of_blocks

/--
info: 'TopComb.Hamiltonicity.exists_matching_of_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.exists_matching_of_blocks

/--
info: structure SimpleGraph.Walk.IsHamiltonianCycle.{u_1} {α : Type u_1} [DecidableEq α] {G :
    SimpleGraph α} {a : α}
  (p : G.Walk a a) : Prop
number of parameters: 5
parents:
  SimpleGraph.Walk.IsHamiltonianCycle.toIsCycle : p.IsCycle
fields:
  SimpleGraph.Walk.IsTrail.edges_nodup : p.edges.Nodup
  SimpleGraph.Walk.IsCircuit.ne_nil : p ≠ SimpleGraph.Walk.nil
  SimpleGraph.Walk.IsCycle.support_nodup : p.support.tail.Nodup
  SimpleGraph.Walk.IsHamiltonianCycle.isHamiltonian_tail : p.tail.IsHamiltonian
constructor:
  SimpleGraph.Walk.IsHamiltonianCycle.mk.{u_1} {α : Type u_1} [DecidableEq α] {G : SimpleGraph α}
    {a : α}
    {p : G.Walk a a} (toIsCycle : p.IsCycle) (isHamiltonian_tail : p.tail.IsHamiltonian) :
    p.IsHamiltonianCycle
field notation resolution order:
  SimpleGraph.Walk.IsHamiltonianCycle, SimpleGraph.Walk.IsCycle, SimpleGraph.Walk.IsCircuit,
    SimpleGraph.Walk.IsTrail
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SimpleGraph.Walk.IsHamiltonianCycle

/--
info: 'SimpleGraph.Walk.IsHamiltonianCycle' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.IsHamiltonianCycle

/--
info: def SimpleGraph.Walk.IsHamiltonian.{u_1} : {α : Type u_1} →
  [DecidableEq α] → {G : SimpleGraph α} → {a b : α} → G.Walk a b → Prop :=
fun {α : Type u_1} [DecidableEq α] {G : SimpleGraph α} {a b : α} (p : G.Walk a b) =>
  ∀ (a_1 : α), List.count a_1 p.support = 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SimpleGraph.Walk.IsHamiltonian

/--
info: 'SimpleGraph.Walk.IsHamiltonian' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.IsHamiltonian

/--
info: TopComb.Hamiltonicity.exists_isHamiltonianCycle.{u_1} {V : Type u_1} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V}
  {σ τ : V → V} (hσ : Function.Involutive σ) (hτ : Function.Involutive τ) (hσH : ∀ (v : V), H.Adj
    v (σ v))
  (hτH : ∀ (v : V), H.Adj v (τ v))
  (hcon : ∀ (C : Finset V), (∀ v ∈ C, σ v ∈ C) → (∀ v ∈ C, τ v ∈ C) → C = ∅ ∨ C = Finset.univ)
  (hcard : 3 ≤ Fintype.card V) (v : V) :
  ∃ (p : H.Walk v v),
    p.IsHamiltonianCycle ∧
      p.snd = σ v ∧ p.penultimate = τ v ∧ ∀ (e : Sym2 V), e ∈ p.edges ↔ ∃ (a : V), e = s(a, σ a)
    ∨ e = s(a, τ a)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.exists_isHamiltonianCycle

/--
info: 'TopComb.Hamiltonicity.exists_isHamiltonianCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.exists_isHamiltonianCycle

/--
info: TopComb.Hamiltonicity.exists_isPath_of_isHamiltonianCycle.{u_2} {V : Type u_2} [DecidableEq
    V] {G : SimpleGraph V}
  {v : V} {p : G.Walk v v} (hp : p.IsHamiltonianCycle) :
  ∃ (q : G.Walk p.snd p.penultimate), q.IsPath ∧ ∀ (w : V), w ∈ q.support ↔ w ≠ v
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.exists_isPath_of_isHamiltonianCycle

/--
info: 'TopComb.Hamiltonicity.exists_isPath_of_isHamiltonianCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.exists_isPath_of_isHamiltonianCycle

/--
info: def SimpleGraph.hasse.{u_1} : (α : Type u_1) → [Preorder α] → SimpleGraph α :=
fun (α : Type u_1) [Preorder α] => { Adj := fun (a b : α) => a ⋖ b ∨ b ⋖ a, symm := ⋯, loopless
    := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SimpleGraph.hasse

/--
info: 'SimpleGraph.hasse' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.hasse

/--
info: TopComb.Hamiltonicity.isSplittable_Icc.{u_1} {α : Type u_1} [DecidableEq α] {R F : Finset
    α} (h : R ⊂ F) :
  TopComb.Hamiltonicity.IsSplittable (SimpleGraph.hasse (Finset α)) (Finset.Icc R F)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.isSplittable_Icc

/--
info: 'TopComb.Hamiltonicity.isSplittable_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.isSplittable_Icc

/--
info: def TopComb.Hamiltonicity.cubesGraph.{u_1} : {ι : Type u_1} →
  (d : ι → ℕ) → SimpleGraph ((i : ι) × (Fin (d i) → Bool)) :=
fun {ι : Type u_1} (d : ι → ℕ) =>
  {
    Adj := fun (x y : (i : ι) × (Fin (d i) → Bool)) =>
      ∃ (i : ι) (a : Fin (d i) → Bool) (b : Fin (d i) → Bool), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧
    hammingDist a b = 1,
    symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Hamiltonicity.cubesGraph

/--
info: 'TopComb.Hamiltonicity.cubesGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.cubesGraph

/--
info: TopComb.Hamiltonicity.isSplittable_cube.{u_1} {ι : Type u_1} [DecidableEq ι] (d : ι → ℕ) {i
    : ι} (hi : 1 ≤ d i) :
  TopComb.Hamiltonicity.IsSplittable (TopComb.Hamiltonicity.cubesGraph d)
    (Finset.map { toFun := Sigma.mk i, inj' := ⋯ } Finset.univ)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.isSplittable_cube

/--
info: 'TopComb.Hamiltonicity.isSplittable_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.isSplittable_cube

/--
info: def SimpleGraph.Subgraph.IsPerfectMatching.{u_1} : {V : Type u_1} → {G : SimpleGraph V} →
    G.Subgraph → Prop :=
fun {V : Type u_1} {G : SimpleGraph V} (M : G.Subgraph) => M.IsMatching ∧ M.IsSpanning
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SimpleGraph.Subgraph.IsPerfectMatching

/--
info: 'SimpleGraph.Subgraph.IsPerfectMatching' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Subgraph.IsPerfectMatching

/--
info: TopComb.Hamiltonicity.exists_isHamiltonianCycle_cubes.{u_1, u_2} {V : Type u_1} {ι : Type
    u_2} [Fintype V]
  [DecidableEq V] [Fintype ι] {d : ι → ℕ} (hd : ∀ (i : ι), 1 ≤ d i) {E : SimpleGraph V}
  (φ : TopComb.Hamiltonicity.cubesGraph d ≃g E) (hcard : 4 ≤ Fintype.card V) {M : ⊤.Subgraph} (hM
    : M.IsPerfectMatching)
  (hcon : (E ⊔ M.spanningCoe).Connected) :
  ∃ (M' : E.Subgraph),
    M'.IsPerfectMatching ∧
      ∃ (v : V) (p : (M.spanningCoe ⊔ M'.spanningCoe).Walk v v),
        p.IsHamiltonianCycle ∧ {e : Sym2 V | e ∈ p.edges} = M.edgeSet ∪ M'.edgeSet
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Hamiltonicity.exists_isHamiltonianCycle_cubes

/--
info: 'TopComb.Hamiltonicity.exists_isHamiltonianCycle_cubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hamiltonicity.exists_isHamiltonianCycle_cubes

/--
info: inductive TopComb.CellShelling.IsShelling.{u} : {P : Type u} → [PartialOrder P] → Set P →
    List P → Prop
number of parameters: 2
constructors:
TopComb.CellShelling.IsShelling.intro : ∀ {P : Type u} [inst : PartialOrder P] {K : Set P} {l :
    List P}
  (next : P → List P),
  l.Nodup →
    (∀ (a : P), a ∈ l ↔ Maximal (fun (x : P) => x ∈ K) a) →
      (∀ (a : P), Maximal (fun (x : P) => x ∈ K) a → TopComb.CellShelling.IsShelling (Set.Iio a)
    (next a)) →
        (∀ (u : List P) (a : P) (v : List P),
            l = u ++ a :: v →
              ∃ (m₁ : List P) (m₂ : List P),
                next a = m₁ ++ m₂ ∧ Set.Iio a ∩ {c : P | ∃ b ∈ u, c ≤ b} = {c : P | ∃ z ∈ m₁, c ≤
    z}) →
          TopComb.CellShelling.IsShelling K l
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.CellShelling.IsShelling

/--
info: 'TopComb.CellShelling.IsShelling' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling

/--
info: def TopComb.CellShelling.signedCard.{u_1} : {P : Type u_1} → (P → ℕ) → Set P → ℤ :=
fun {P : Type u_1} (ρ : P → ℕ) (S : Set P) => ∑ᶠ (w : P) (_ : w ∈ S), (-1) ^ ρ w
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.CellShelling.signedCard

/--
info: 'TopComb.CellShelling.signedCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.signedCard

/--
info: def TopComb.CellShelling.IsEulerianRank.{u_1} : {P : Type u_1} → [PartialOrder P] → (P → ℕ)
    → Prop :=
fun {P : Type u_1} [PartialOrder P] (ρ : P → ℕ) =>
  ∀ ⦃y z : P⦄, y < z → TopComb.CellShelling.signedCard ρ (Set.Icc y z) = 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.CellShelling.IsEulerianRank

/--
info: 'TopComb.CellShelling.IsEulerianRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsEulerianRank

/--
info: def TopComb.CellShelling.IsMatched.{u_1} : {V : Type u_1} → SimpleGraph V → Set V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) (S : Set V) =>
  ∃ (τ : V → V), Function.Involutive τ ∧ (∀ v ∈ S, G.Adj v (τ v) ∧ τ v ∈ S) ∧ ∀ v ∉ S, τ v = v
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.CellShelling.IsMatched

/--
info: 'TopComb.CellShelling.IsMatched' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsMatched

/--
info: TopComb.CellShelling.isMatched_iff.{u_1} {V : Type u_1} {G : SimpleGraph V} {S : Set V} :
  TopComb.CellShelling.IsMatched G S ↔ ∃ (M : (SimpleGraph.induce S G).Subgraph),
    M.IsPerfectMatching
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.isMatched_iff

/--
info: 'TopComb.CellShelling.isMatched_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.isMatched_iff

/--
info: TopComb.CellShelling.IsMatched.exists_isPerfectMatching.{u_1} {V : Type u_1} {G :
    SimpleGraph V}
  (h : TopComb.CellShelling.IsMatched G Set.univ) : ∃ (M : G.Subgraph), M.IsPerfectMatching
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsMatched.exists_isPerfectMatching

/--
info: 'TopComb.CellShelling.IsMatched.exists_isPerfectMatching' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsMatched.exists_isPerfectMatching

/--
info: TopComb.CellShelling.IsShelling.newFaces_last.{u_1} {P : Type u_1} [PartialOrder P] [Finite
    P] {u : List P} {a x : P}
  {ρ : P → ℕ} (hρ : TopComb.CellShelling.IsEulerianRank ρ)
  (h : TopComb.CellShelling.IsShelling (Set.Iio x) (u ++ [a])) : Set.Iic a \ {c : P | ∃ b ∈ u, c
    ≤ b} = {a}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.newFaces_last

/--
info: 'TopComb.CellShelling.IsShelling.newFaces_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.newFaces_last

/--
info: TopComb.CellShelling.IsShelling.exists_covBy_forall_not_le.{u_1} {P : Type u_1}
    [PartialOrder P] [Finite P]
  {l u v : List P} {a x : P} {ρ : P → ℕ} [OrderBot P] (hρ : TopComb.CellShelling.IsEulerianRank ρ)
  (h : TopComb.CellShelling.IsShelling (Set.Iio x) l) (hl : l = u ++ a :: v) (hv : v ≠ []) :
  ∃ (z : P), z ⋖ a ∧ ∀ b ∈ u, ¬z ≤ b
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.exists_covBy_forall_not_le

/--
info: 'TopComb.CellShelling.IsShelling.exists_covBy_forall_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.exists_covBy_forall_not_le

/--
info: TopComb.CellShelling.IsShelling.isMatched_newFaces.{u_1} {P : Type u_1} [PartialOrder P]
    [Finite P] {l u v : List P}
  {a x : P} {ρ : P → ℕ} [OrderBot P] (hρ : TopComb.CellShelling.IsEulerianRank ρ)
  (h : TopComb.CellShelling.IsShelling (Set.Iio x) l) (hl : l = u ++ a :: v) (hv : v ≠ []) :
  TopComb.CellShelling.IsMatched (SimpleGraph.hasse P) (Set.Iic a \ {c : P | ∃ b ∈ u, c ≤ b})
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.isMatched_newFaces

/--
info: 'TopComb.CellShelling.IsShelling.isMatched_newFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.isMatched_newFaces

/--
info: TopComb.CellShelling.IsShelling.isMatched_final.{u_1} {P : Type u_1} [PartialOrder P]
    [Finite P] {u v : List P} {x : P}
  {ρ : P → ℕ} [OrderBot P] (hρ : TopComb.CellShelling.IsEulerianRank ρ)
  (h : TopComb.CellShelling.IsShelling (Set.Iio x) (u ++ v)) (hv : v ≠ []) :
  TopComb.CellShelling.IsMatched (SimpleGraph.hasse P) (Set.Iic x \ {c : P | ∃ b ∈ u, c ≤ b})
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.isMatched_final

/--
info: 'TopComb.CellShelling.IsShelling.isMatched_final' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.isMatched_final

/--
info: TopComb.CellShelling.IsShelling.isMatched_initial.{u_1} {P : Type u_1} [PartialOrder P]
    [Finite P] {u v : List P}
  {x : P} {ρ : P → ℕ} [OrderBot P] (hρ : TopComb.CellShelling.IsEulerianRank ρ)
  (h : TopComb.CellShelling.IsShelling (Set.Iio x) (u ++ v)) (hv : v ≠ []) :
  TopComb.CellShelling.IsMatched (SimpleGraph.hasse P) {c : P | ∃ b ∈ u, c ≤ b}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.isMatched_initial

/--
info: 'TopComb.CellShelling.IsShelling.isMatched_initial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.isMatched_initial

/--
info: def TopComb.Polytopes.IsBooleanPoset.{u_4} : (X : Type u_4) → [PartialOrder X] → Prop :=
fun (X : Type u_4) [PartialOrder X] => ∃ (k : ℕ), Nonempty (X ≃o Set (Fin k))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytopes.IsBooleanPoset

/--
info: 'TopComb.Polytopes.IsBooleanPoset' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsBooleanPoset

/--
info: TopComb.CellShelling.isSplittable_newFaces.{u_1} {P : Type u_1} [PartialOrder P] {a : P}
    [DecidableEq P]
  (ha : TopComb.Polytopes.IsBooleanPoset ↑(Set.Iic a)) {m : Set P} (hm : ∀ z ∈ m, z ⋖ a) {z₀ : P}
    (hz₀ : z₀ ⋖ a)
  (hz₀m : z₀ ∉ m) {S : Finset P} (hS : ∀ (c : P), c ∈ S ↔ c ≤ a ∧ ∀ z ∈ m, ¬c ≤ z) :
  TopComb.Hamiltonicity.IsSplittable (SimpleGraph.hasse P) S
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.isSplittable_newFaces

/--
info: 'TopComb.CellShelling.isSplittable_newFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.isSplittable_newFaces

/--
info: TopComb.CellShelling.IsShelling.exists_firstCell.{u_1} {P : Type u_1} [PartialOrder P]
    [Finite P] {ρ : P → ℕ}
  [OrderTop P] (hρ : TopComb.CellShelling.IsEulerianRank ρ) {w : List P} {d : P}
  (h : TopComb.CellShelling.IsShelling (Set.Iio ⊤) (w ++ [d])) :
  ∃ (f : P → P),
    (∀ (c : P), f c ∈ w ++ [d]) ∧
      (∀ (u : List P) (a : P) (v : List P),
          w ++ [d] = u ++ a :: v → v ≠ [] → ∀ (c : P), f c = a ↔ c ≤ a ∧ ∀ b ∈ u, ¬c ≤ b) ∧
        (∀ (c : P), f c = d ↔ c = d ∨ c = ⊤) ∧ ∀ (u v : List P), w ++ [d] = u ++ v → ∀ b ∈ u, ∀ c
    ≤ b, f c ∈ u
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.exists_firstCell

/--
info: 'TopComb.CellShelling.IsShelling.exists_firstCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.exists_firstCell

/--
info: TopComb.CellShelling.IsShelling.exists_isHamiltonianCycle.{u_1} {P : Type u_1}
    [PartialOrder P] [Finite P] {ρ : P → ℕ}
  [DecidableEq P] [BoundedOrder P] (hρ : TopComb.CellShelling.IsEulerianRank ρ) {m : List P} {F G
    : P}
  (h : TopComb.CellShelling.IsShelling (Set.Iio ⊤) (F :: m ++ [G]))
  (hbool : ∀ a ∈ F :: m, TopComb.Polytopes.IsBooleanPoset ↑(Set.Iic a)) :
  ∃ (p : (SimpleGraph.hasse P).Walk ⊤ ⊤), p.IsHamiltonianCycle ∧ p.snd = F ∧ p.penultimate = G
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.CellShelling.IsShelling.exists_isHamiltonianCycle

/--
info: 'TopComb.CellShelling.IsShelling.exists_isHamiltonianCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.exists_isHamiltonianCycle

/--
info: def PreAbstractSimplicialComplex.IsShellingOrder.{u_1} : {ι : Type u_1} → ℕ → {m : ℕ} →
    (Fin m → Finset ι) → Prop :=
fun {ι : Type u_1} (d : ℕ) {m : ℕ} (F : Fin m → Finset ι) =>
  (∀ (j : Fin m), (F j).card = d + 1) ∧
    ∀ ⦃i j : Fin m⦄,
      i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧ ↑(F i) ∩ ↑(F j) ⊆ ↑(F k) ∩ ↑(F j) ∧ ↑(F k) ∩ ↑(F
    j) = ↑(F j) \ {x}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsShellingOrder

/--
info: 'PreAbstractSimplicialComplex.IsShellingOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsShellingOrder

/--
info: def PreAbstractSimplicialComplex.restrictionSet.{u_1} : {ι : Type u_1} →
  {m : ℕ} → (Fin m → Finset ι) → Fin m → Finset ι :=
fun {ι : Type u_1} {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) => {x ∈ F j | ∃ i < j, ↑(F j) \ {x}
    ⊆ ↑(F i)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.restrictionSet

/--
info: 'PreAbstractSimplicialComplex.restrictionSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.restrictionSet

/--
info: def PreAbstractSimplicialComplex.ofFacets.{u_1} : {ι : Type u_1} →
  {m : ℕ} → (Fin m → Finset ι) → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} {m : ℕ} (F : Fin m → Finset ι) =>
  { faces := {σ : Finset ι | σ.Nonempty ∧ ∃ (j : Fin m), σ ⊆ F j}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.ofFacets

/--
info: 'PreAbstractSimplicialComplex.ofFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.ofFacets

/--
info: def PreAbstractSimplicialComplex.IsPure.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (n : ℕ) =>
  ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = n + 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsPure

/--
info: 'PreAbstractSimplicialComplex.IsPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsPure

/--
info: def PreAbstractSimplicialComplex.IsRidge.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) => ρ ∈ K ∧ ρ.card
    = d
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsRidge

/--
info: 'PreAbstractSimplicialComplex.IsRidge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsRidge

/--
info: def PreAbstractSimplicialComplex.incidentFacets.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Set (Finset ι) :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) =>
  {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ ∧ σ.card = d + 1}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.incidentFacets

/--
info: 'PreAbstractSimplicialComplex.incidentFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.incidentFacets

/--
info: def PreAbstractSimplicialComplex.IsWeakPseudomanifold.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).encard ≤ 2
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsWeakPseudomanifold

/--
info: 'PreAbstractSimplicialComplex.IsWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsWeakPseudomanifold

/--
info: def PreAbstractSimplicialComplex.IsBoundaryRidge.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) =>
  K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsBoundaryRidge

/--
info: 'PreAbstractSimplicialComplex.IsBoundaryRidge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsBoundaryRidge

/--
info: def PreAbstractSimplicialComplex.pseudomanifoldBoundary.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  { faces := {τ : Finset ι | τ.Nonempty ∧ ∃ (ρ : Finset ι), K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ},
    isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.pseudomanifoldBoundary

/--
info: 'PreAbstractSimplicialComplex.pseudomanifoldBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.pseudomanifoldBoundary

/--
info: def PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsWeakPseudomanifold d ∧ K.pseudomanifoldBoundary d = ⊥
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold

/--
info: 'PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold

/--
info: TopComb.Shelling.subset_and_forall_not_subset_iff.{u_1} {ι : Type u_1} {d m : ℕ} {F : Fin m
    → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F) {i : Fin m} {σ : Finset ι} :
  (σ ⊆ F i ∧ ∀ j < i, ¬σ ⊆ F j) ↔ PreAbstractSimplicialComplex.restrictionSet F i ⊆ σ ∧ σ ⊆ F i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.subset_and_forall_not_subset_iff

/--
info: 'TopComb.Shelling.subset_and_forall_not_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.subset_and_forall_not_subset_iff

/--
info: TopComb.Shelling.restrictionSet_rev.{u_1} {ι : Type u_1} {d m : ℕ} {F : Fin m → Finset ι}
    [DecidableEq ι] (hd : 1 ≤ d)
  (hcard : ∀ (i : Fin m), (F i).card = d + 1) (hinj : Function.Injective F)
  (hK : (PreAbstractSimplicialComplex.ofFacets F).IsClosedWeakPseudomanifold d) (i : Fin m) :
  PreAbstractSimplicialComplex.restrictionSet (F ∘ Fin.rev) i.rev =
    F i \ PreAbstractSimplicialComplex.restrictionSet F i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.restrictionSet_rev

/--
info: 'TopComb.Shelling.restrictionSet_rev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.restrictionSet_rev

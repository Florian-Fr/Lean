import HamiltonFaceLattices.Polytopes
import TopComb.Polytopes.PartialShellings
import HamiltonFaceLattices.Spheres
import HamiltonFaceLattices.Cubes
import HamiltonFaceLattices.RestrictionFaces

/-! # Statements and axioms for arXiv:2609.19938

The statement of every formalized result, with a guard on the axioms of each, and the definitions
in the statements. -/

/--
info: def Convex.IsPolytope.{u_1} : {E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → Set
    E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (P : Set E) => ∃ (S : Finset E), (convexHull ℝ)
    ↑S = P
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print Convex.IsPolytope

/--
info: 'Convex.IsPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.IsPolytope

/--
info: def Convex.IsFace.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Set E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P F : Set E) => IsExposed
    ℝ P F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print Convex.IsFace

/--
info: 'Convex.IsFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.IsFace

/--
info: def Convex.affineDim.{u_1} : {E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → Set
    E → ℕ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (P : Set E) => Module.finrank ℝ ↥(vectorSpan ℝ P)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print Convex.affineDim

/--
info: 'Convex.affineDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.affineDim

/--
info: def Convex.IsFacet.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Set E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P Q : Set E) =>
  Convex.IsFace P Q ∧ Q.Nonempty ∧ Q ≠ P ∧ Convex.affineDim Q + 1 = Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print Convex.IsFacet

/--
info: 'Convex.IsFacet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.IsFacet

/--
info: @[reducible] def TopComb.Polytopes.FaceLattice.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Type u_1 :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) => { F : Set E
    // Convex.IsFace P F }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytopes.FaceLattice

/--
info: 'TopComb.Polytopes.FaceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.FaceLattice

/--
info: def TopComb.Polytope.IsSimplicial.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) =>
  ∀ (G : Set E), Convex.IsFace P G → G ≠ P → AffineIndependent ℝ Subtype.val
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytope.IsSimplicial

/--
info: 'TopComb.Polytope.IsSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.IsSimplicial

/-- The vertices of every proper face are affinely independent. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :
    TopComb.Polytope.IsSimplicial P ↔ ∀ G, Convex.IsFace P G → G ≠ P →
      AffineIndependent ℝ ((↑) : ↥(P.extremePoints ℝ ∩ G) → E) := Iff.rfl

/--
info: def TopComb.Polytopes.IsSimplex.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) =>
  Convex.IsPolytope P ∧ AffineIndependent ℝ Subtype.val
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytopes.IsSimplex

/--
info: 'TopComb.Polytopes.IsSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimplex

/-- The vertices are affinely independent. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :
    TopComb.Polytopes.IsSimplex P ↔ Convex.IsPolytope P ∧
      AffineIndependent ℝ ((↑) : P.extremePoints ℝ → E) := Iff.rfl

/--
info: def TopComb.Polytopes.neighbors.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) (v : E) =>
  {w : E | w ∈ Set.extremePoints ℝ P ∧ w ≠ v ∧ Convex.IsFace P (segment ℝ v w)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytopes.neighbors

/--
info: 'TopComb.Polytopes.neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.neighbors

/--
info: def TopComb.Polytopes.IsSimple.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) =>
  ∀ v ∈ Set.extremePoints ℝ P, (TopComb.Polytopes.neighbors P v).ncard = Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytopes.IsSimple

/--
info: 'TopComb.Polytopes.IsSimple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple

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
info: @[reducible] def SimpleGraph.Walk.snd.{u} : {V : Type u} → {G : SimpleGraph V} → {u v : V}
    → G.Walk u v → V :=
fun {V : Type u} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) => p.getVert 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SimpleGraph.Walk.snd

/--
info: 'SimpleGraph.Walk.snd' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.snd

/--
info: @[reducible] def SimpleGraph.Walk.penultimate.{u} : {V : Type u} → {G : SimpleGraph V} → {u
    v : V} → G.Walk u v → V :=
fun {V : Type u} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) => p.getVert (p.length - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print SimpleGraph.Walk.penultimate

/--
info: 'SimpleGraph.Walk.penultimate' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.penultimate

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
info: HamiltonFaceLattices.theorem_1.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [FiniteDimensional ℝ E]
  {P : Set E} (hP : Convex.IsPolytope P) (hs : TopComb.Polytope.IsSimplicial P) {F G :
    TopComb.Polytopes.FaceLattice P}
  (hF : Convex.IsFacet P ↑F) (hG : Convex.IsFacet P ↑G) (hFG : F ≠ G) :
  ∃ (p : (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P)).Walk ⊤ ⊤),
    p.IsHamiltonianCycle ∧ p.snd = F ∧ p.penultimate = G
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.theorem_1

/--
info: 'HamiltonFaceLattices.theorem_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.theorem_1

/--
info: HamiltonFaceLattices.theorem_1_path.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytope.IsSimplicial P)
  {F G : TopComb.Polytopes.FaceLattice P} (hF : Convex.IsFacet P ↑F) (hG : Convex.IsFacet P ↑G)
    (hFG : F ≠ G) :
  ∃ (q : (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P)).Walk F G),
    q.IsPath ∧ ∀ (H : TopComb.Polytopes.FaceLattice P), H ∈ q.support ↔ H ≠ ⊤
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.theorem_1_path

/--
info: 'HamiltonFaceLattices.theorem_1_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.theorem_1_path

/--
info: HamiltonFaceLattices.corollary_2.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [FiniteDimensional ℝ E]
  {P : Set E} (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P) {u v : E} (hu : u ∈
    Set.extremePoints ℝ P)
  (hv : v ∈ Set.extremePoints ℝ P) (huv : u ≠ v) :
  ∃ (p : (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P)).Walk ⊥ ⊥),
    p.IsHamiltonianCycle ∧ ↑p.snd = {u} ∧ ↑p.penultimate = {v}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.corollary_2

/--
info: 'HamiltonFaceLattices.corollary_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.corollary_2

/--
info: HamiltonFaceLattices.theorem_5.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [FiniteDimensional ℝ E]
  {P : Set E} (hP : Convex.IsPolytope P) (hd : 1 ≤ Convex.affineDim P) {l : List
    (TopComb.Polytopes.FaceLattice P)}
  (hl : TopComb.CellShelling.IsShelling (Set.Iio ⊤) l) :
  (∀ (k : ℕ),
      1 ≤ k →
        k < l.length →
          (∃ (M :
              (SimpleGraph.induce {H : TopComb.Polytopes.FaceLattice P | ∃ F ∈ List.take k l, H ≤
    F}
                  (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P))).Subgraph),
              M.IsPerfectMatching) ∧
            ∃ (M :
              (SimpleGraph.induce {H : TopComb.Polytopes.FaceLattice P | ∃ F ∈ List.take k l, H ≤
    F}ᶜ
                  (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P))).Subgraph),
              M.IsPerfectMatching) ∧
    ∃ (M : (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P)).Subgraph), M.IsPerfectMatching
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.theorem_5

/--
info: 'HamiltonFaceLattices.theorem_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.theorem_5

/--
info: HamiltonFaceLattices.corollary_6.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [FiniteDimensional ℝ E]
  {P : Set E} (hP : Convex.IsPolytope P) {F : TopComb.Polytopes.FaceLattice P} (hF :
    Convex.IsFacet P ↑F)
  (hs : ∀ (H : Set E), Convex.IsFacet P H → H ≠ ↑F → TopComb.Polytopes.IsSimplex H) :
  ∃ (p : (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P)).Walk ⊤ ⊤), p.IsHamiltonianCycle ∧
    p.penultimate = F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.corollary_6

/--
info: 'HamiltonFaceLattices.corollary_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.corollary_6

/--
info: HamiltonFaceLattices.corollary_6_prescribed.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {F G :
    TopComb.Polytopes.FaceLattice P}
  (hF : Convex.IsFacet P ↑F) (hs : ∀ (H : Set E), Convex.IsFacet P H → H ≠ ↑F →
    TopComb.Polytopes.IsSimplex H)
  (hG : Convex.IsFacet P ↑G) (hGF : G ≠ F) :
  ∃ (p : (SimpleGraph.hasse (TopComb.Polytopes.FaceLattice P)).Walk ⊤ ⊤),
    p.IsHamiltonianCycle ∧ p.snd = G ∧ p.penultimate = F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.corollary_6_prescribed

/--
info: 'HamiltonFaceLattices.corollary_6_prescribed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.corollary_6_prescribed

/--
info: HamiltonFaceLattices.theorem_7.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [FiniteDimensional ℝ E]
  {P : Set E} (hP : Convex.IsPolytope P) {F G : TopComb.Polytopes.FaceLattice P}
  (hF : Convex.IsFacet P ↑F) (hG : Convex.IsFacet P ↑G) (hFG : F ≠ G) :
  ∃ (l : List (TopComb.Polytopes.FaceLattice P)),
    l.head? = some F ∧
      l.getLast? = some G ∧
        TopComb.CellShelling.IsShelling (Set.Iio ⊤) l ∧ TopComb.CellShelling.IsShelling (Set.Iio
    ⊤) l.reverse
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.theorem_7

/--
info: 'HamiltonFaceLattices.theorem_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.theorem_7

/--
info: TopComb.Polytopes.isShelling_boundary_reverse_iff.{u_1} {E : Type u_1} [NormedAddCommGroup
    E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {l : List
    (TopComb.Polytopes.FaceLattice P)} :
  TopComb.CellShelling.IsShelling (Set.Iio ⊤) l.reverse ↔ TopComb.CellShelling.IsShelling
    (Set.Iio ⊤) l
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Polytopes.isShelling_boundary_reverse_iff

/--
info: 'TopComb.Polytopes.isShelling_boundary_reverse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isShelling_boundary_reverse_iff

/--
info: def TopComb.poly.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → PreAbstractSimplicialComplex ι → Set K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) =>
  {y : K.Realization | (↑y).support ∈ P}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.poly

/--
info: 'TopComb.poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poly

/--
info: @[reducible] def TopComb.Nerve.Poly.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι
    → Type u_1 :=
fun {ι : Type u_1} (P : PreAbstractSimplicialComplex ι) => ↑(TopComb.poly ⊤ P)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Nerve.Poly

/--
info: 'TopComb.Nerve.Poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Poly

/--
info: @[reducible] def TopComb.LexShelling.FaceOrEmpty.{u} : {ι : Type u} →
    PreAbstractSimplicialComplex ι → Type u :=
fun {ι : Type u} (K : PreAbstractSimplicialComplex ι) => { σ : Finset ι // σ = ∅ ∨ σ ∈ K }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.LexShelling.FaceOrEmpty

/--
info: 'TopComb.LexShelling.FaceOrEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LexShelling.FaceOrEmpty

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
info: HamiltonFaceLattices.proposition_3.{u_1} {ι : Type u_1} {K : PreAbstractSimplicialComplex
    ι} {d : ℕ}
  (e : TopComb.Nerve.Poly K ≃ₜ ↑(Metric.sphere 0 1)) {N : ℕ} {F : Fin (N + 1) → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F) (hK :
    PreAbstractSimplicialComplex.ofFacets F = K)
  (hmem : ∀ (i : Fin (N + 1)), F i ∈ K) :
  ∃ (p : (SimpleGraph.hasse (WithTop (TopComb.LexShelling.FaceOrEmpty K))).Walk ⊤ ⊤),
    p.IsHamiltonianCycle ∧ p.snd = ↑⟨F 0, ⋯⟩ ∧ p.penultimate = ↑⟨F (Fin.last N), ⋯⟩
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.proposition_3

/--
info: 'HamiltonFaceLattices.proposition_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.proposition_3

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
info: HamiltonFaceLattices.theorem_8.{u_1, u_2} {V : Type u_1} {ι : Type u_2} [Fintype V]
    [DecidableEq V] [Fintype ι]
  {n : ι → ℕ} (hn : ∀ (i : ι), 1 ≤ n i) {E : SimpleGraph V} (φ : TopComb.Hamiltonicity.cubesGraph
    n ≃g E)
  (hcard : 4 ≤ Fintype.card V) {M : ⊤.Subgraph} (hM : M.IsPerfectMatching) (hcon : (E ⊔
    M.spanningCoe).Connected) :
  ∃ (M' : E.Subgraph),
    M'.IsPerfectMatching ∧
      ∃ (v : V) (p : (M.spanningCoe ⊔ M'.spanningCoe).Walk v v),
        p.IsHamiltonianCycle ∧ {e : Sym2 V | e ∈ p.edges} = M.edgeSet ∪ M'.edgeSet
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.theorem_8

/--
info: 'HamiltonFaceLattices.theorem_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.theorem_8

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
info: def TopComb.Polytope.boundaryComplex.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → PreAbstractSimplicialComplex E :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) =>
  {
    faces :=
      {τ : Finset E | τ.Nonempty ∧ ↑τ ⊆ Set.extremePoints ℝ P ∧ ∃ (G : Set E), Convex.IsFace P G
    ∧ G ≠ P ∧ ↑τ ⊆ G},
    isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Polytope.boundaryComplex

/--
info: 'TopComb.Polytope.boundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.boundaryComplex

/--
info: HamiltonFaceLattices.lemma_9.{u_1} {ι : Type u_1} {d N : ℕ} {F : Fin N → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F) (i : Fin N) :
  {σ : Finset ι | σ ⊆ F i} \ ⋃ (j : Fin N), ⋃ (_ : j < i), {σ : Finset ι | σ ⊆ F j} =
    Set.Icc (PreAbstractSimplicialComplex.restrictionSet F i) (F i)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.lemma_9

/--
info: 'HamiltonFaceLattices.lemma_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.lemma_9

/--
info: HamiltonFaceLattices.lemma_10.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
  [DecidableEq E] {P : Set E} (hP : Convex.IsPolytope P) (hs : TopComb.Polytope.IsSimplicial P)
  (hd : 2 ≤ Convex.affineDim P) {N : ℕ} {F : Fin N → Finset E}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder (Convex.affineDim P - 1) F)
  (hK : PreAbstractSimplicialComplex.ofFacets F = TopComb.Polytope.boundaryComplex P) (i : Fin N)
    :
  PreAbstractSimplicialComplex.restrictionSet (F ∘ Fin.rev) i.rev =
    F i \ PreAbstractSimplicialComplex.restrictionSet F i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.lemma_10

/--
info: 'HamiltonFaceLattices.lemma_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.lemma_10

/--
info: HamiltonFaceLattices.lemma_10_sphere.{u_1} {ι : Type u_1} [DecidableEq ι] {d N : ℕ} (hd : 1
    ≤ d) {F : Fin N → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F)
  (e : TopComb.Nerve.Poly (PreAbstractSimplicialComplex.ofFacets F) ≃ₜ ↑(Metric.sphere 0 1)) (i :
    Fin N) :
  PreAbstractSimplicialComplex.restrictionSet (F ∘ Fin.rev) i.rev =
    F i \ PreAbstractSimplicialComplex.restrictionSet F i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.lemma_10_sphere

/--
info: 'HamiltonFaceLattices.lemma_10_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.lemma_10_sphere

/--
info: HamiltonFaceLattices.isShellingOrder_rev.{u_1} {ι : Type u_1} {d N : ℕ} {F : Fin N → Finset
    ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F)
  (e : TopComb.Nerve.Poly (PreAbstractSimplicialComplex.ofFacets F) ≃ₜ ↑(Metric.sphere 0 1))
    :
  PreAbstractSimplicialComplex.IsShellingOrder d (F ∘ Fin.rev)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.isShellingOrder_rev

/--
info: 'HamiltonFaceLattices.isShellingOrder_rev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.isShellingOrder_rev

/--
info: HamiltonFaceLattices.isShelling_ofFn_iff_isShellingOrder.{u_1} {ι : Type u_1} {K :
    PreAbstractSimplicialComplex ι}
  {d N : ℕ} {F : Fin (N + 1) → Finset ι} (hcard : ∀ (i : Fin (N + 1)), (F i).card = d + 1)
  (hK : PreAbstractSimplicialComplex.ofFacets F = K) (hmem : ∀ (i : Fin (N + 1)), F i ∈ K) :
  TopComb.CellShelling.IsShelling (Set.Iio ⊤) (List.ofFn fun (i : Fin (N + 1)) => ↑⟨F i, ⋯⟩)
    ↔
    PreAbstractSimplicialComplex.IsShellingOrder d F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check HamiltonFaceLattices.isShelling_ofFn_iff_isShellingOrder

/--
info: 'HamiltonFaceLattices.isShelling_ofFn_iff_isShellingOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HamiltonFaceLattices.isShelling_ofFn_iff_isShellingOrder

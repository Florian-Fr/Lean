module

import TopComb.Leray.NonpureVertexDecomposable

/-! Guards vertex decomposability for complexes that need not be pure. -/

open TopComb TopComb.Leray Finset

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsSheddingVertex.{u_1} : {α : Type u_1} → [DecidableEq α] → Set (Finset
    α) → α → Prop :=
fun {α : Type u_1} [DecidableEq α] (S : Set (Finset α)) (v : α) =>
  ∀ σ ∈ link S {v}, ¬Maximal (fun (x : Finset α) => x ∈ vertexDeletion S v) σ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsSheddingVertex

/--
info: 'TopComb.Leray.IsSheddingVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsSheddingVertex

set_option pp.funBinderTypes true in
/--
info: inductive TopComb.Leray.IsVertexDecomposable.{u_1} : {α : Type u_1} → [DecidableEq α] → Set
    (Finset α) → Prop
number of parameters: 2
constructors:
TopComb.Leray.IsVertexDecomposable.simplex : ∀ {α : Type u_1} [inst : DecidableEq α] (ρ : Finset
    α),
  Leray.IsVertexDecomposable {σ : Finset α | σ ⊆ ρ}
TopComb.Leray.IsVertexDecomposable.step : ∀ {α : Type u_1} [inst : DecidableEq α] {S : Set
    (Finset α)} (v : α),
  {v} ∈ S →
    IsSheddingVertex S v →
      Leray.IsVertexDecomposable (link S {v}) →
        Leray.IsVertexDecomposable (vertexDeletion S v) → Leray.IsVertexDecomposable S
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsVertexDecomposable

/--
info: 'TopComb.Leray.IsVertexDecomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsVertexDecomposable

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsPure.{u_1} : {α : Type u_1} → Set (Finset α) → Prop :=
fun {α : Type u_1} (S : Set (Finset α)) =>
  ∀ (σ τ : Finset α), Maximal (fun (x : Finset α) => x ∈ S) σ → Maximal (fun (x : Finset α) => x
    ∈ S) τ → #σ = #τ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsPure

/--
info: 'TopComb.Leray.IsPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsPure

set_option pp.funBinderTypes true in
/--
info: inductive TopComb.IsVertexDecomposable.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → Prop
number of parameters: 1
constructors:
TopComb.IsVertexDecomposable.bot : ∀ {ι : Type u_1}, TopComb.IsVertexDecomposable ⊥
TopComb.IsVertexDecomposable.step : ∀ {ι : Type u_1} {K : PreAbstractSimplicialComplex ι} (v : ι),
  (∃ (d : ℕ), K.IsPure d) →
    {v} ∈ K →
      TopComb.IsVertexDecomposable (K.link {v}) →
        TopComb.IsVertexDecomposable (K.deletion {v}) → TopComb.IsVertexDecomposable K
-/
#guard_msgs (whitespace := lax) in
#print TopComb.IsVertexDecomposable

/--
info: 'TopComb.IsVertexDecomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexDecomposable

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.isVertexDecomposable_iff.{u_1} {α : Type u_1} [DecidableEq α] {S : Set
    (Finset α)} :
  Leray.IsVertexDecomposable S ↔
    (∃ (ρ : Finset α), S = {σ : Finset α | σ ⊆ ρ}) ∨
      ∃ (v : α),
        {v} ∈ S ∧
          IsSheddingVertex S v ∧
            Leray.IsVertexDecomposable (link S {v}) ∧ Leray.IsVertexDecomposable (vertexDeletion
    S v)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.isVertexDecomposable_iff

/--
info: 'TopComb.Leray.isVertexDecomposable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isVertexDecomposable_iff

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsPure.isPure.{u_1} {α : Type u_1} {S : Set (Finset α)} (h : IsPure S) (hfin
    : S.Finite)
  {K : PreAbstractSimplicialComplex α} (hK : ∀ (σ : Finset α), σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) {σ :
    Finset α}
  (hσ : Maximal (fun (x : Finset α) => x ∈ S) σ) (hne : σ.Nonempty) : K.IsPure (#σ - 1)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsPure.isPure

/--
info: 'TopComb.Leray.IsPure.isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsPure.isPure

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsVertexDecomposable.of_isPure.{u_1} {α : Type u_1} [DecidableEq α] {S : Set
    (Finset α)}
  (h : Leray.IsVertexDecomposable S) (hS : IsLowerSet S) (hfin : S.Finite) (hp : IsPure S)
  {K : PreAbstractSimplicialComplex α} (hK : ∀ (σ : Finset α), σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) :
  TopComb.IsVertexDecomposable K
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsVertexDecomposable.of_isPure

/--
info: 'TopComb.Leray.IsVertexDecomposable.of_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsVertexDecomposable.of_isPure

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsVertexDecomposable.isCohenMacaulay.{u_1, u_2} {α : Type u_1} [DecidableEq
    α] {S : Set (Finset α)}
  (h : Leray.IsVertexDecomposable S) (hS : IsLowerSet S) (hfin : S.Finite) (hp : IsPure S)
  {K : PreAbstractSimplicialComplex α} (hK : ∀ (σ : Finset α), σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) (R :
    Type u_2) [CommRing R] :
  IsCohenMacaulay R K
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsVertexDecomposable.isCohenMacaulay

/--
info: 'TopComb.Leray.IsVertexDecomposable.isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsVertexDecomposable.isCohenMacaulay

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.isPure_of_isCohenMacaulay.{u_1, u_2} {α : Type u_1} [DecidableEq α] {S : Set
    (Finset α)}
  {K : PreAbstractSimplicialComplex α} (hK : ∀ (σ : Finset α), σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) {R :
    Type u_2} [CommRing R]
  [Nontrivial R] (h : IsCohenMacaulay R K) : IsPure S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.isPure_of_isCohenMacaulay

/--
info: 'TopComb.Leray.isPure_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isPure_of_isCohenMacaulay

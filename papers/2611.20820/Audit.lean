module

import HypercubeRips.Basic
import HypercubeRips.Invariants
import HypercubeRips.Basic
import HypercubeRips.Matching
import HypercubeRips.Links
import HypercubeRips.SmallScales
import HypercubeRips.CodimensionTwo
import HypercubeRips.PuncturedBalls
import HypercubeRips.Escape
import HypercubeRips.UniformBounds
import HypercubeRips.Homotopy
import HypercubeRips.TopHomology
import HypercubeRips.Facets
import HypercubeRips.Depth
import TopComb.Leray.ThetaNumber
import TopComb.Leray.LewNumber
import TopComb.Leray.CollapsibilityNumber

/-! The statements of the results of arXiv:2611.20820, the definitions in them, and the axioms. -/

open HypercubeRips TopComb TopComb.Leray Finset

set_option pp.funBinderTypes true in
/--
info: def TopComb.inducedMatchingNumber.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ∞ :=
fun {V : Type u_1} (G : SimpleGraph V) => ⨆ (M : G.Subgraph), ⨆ (_ : M.IsMatching ∧ M.IsInduced),
    M.edgeSet.encard
-/
#guard_msgs (whitespace := lax) in
#print TopComb.inducedMatchingNumber

/--
info: 'TopComb.inducedMatchingNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedMatchingNumber

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.faces.{u_1} : {α : Type u_1} → Set (Finset α) → ℕ → Set (Finset α) :=
fun {α : Type u_1} (S : Set (Finset α)) (n : ℕ) => {s : Finset α | s ∈ S ∧ #s = n}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.faces

/--
info: 'TopComb.SetChain.faces' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.faces

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.supp.{u_1, u_2} : {α : Type u_1} →
  (R : Type u_2) → [inst : CommRing R] → Set (Finset α) → ℕ → (Finset α →₀ R) → Prop :=
fun {α : Type u_1} (R : Type u_2) [CommRing R] (S : Set (Finset α)) (n : ℕ) (c : Finset α →₀ R) =>
  c ∈ Finsupp.supported R R (SetChain.faces S n)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.supp

/--
info: 'TopComb.SetChain.supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.supp

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.pos.{u_1} : {α : Type u_1} → [LinearOrder α] → Finset α → α → ℕ :=
fun {α : Type u_1} [LinearOrder α] (s : Finset α) (v : α) => #({x ∈ s | x < v})
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.pos

/--
info: 'TopComb.SetChain.pos' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pos

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.sgn.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Finset α → α → R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (s : Finset α) (v : α) => (-1) ^
    SetChain.pos s v
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.sgn

/--
info: 'TopComb.SetChain.sgn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.sgn

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.bdFace.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → Finset α → Finset α →₀ R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (s : Finset α) =>
  ∑ v ∈ s, SetChain.sgn R s v • Finsupp.single (s.erase v) 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.bdFace

/--
info: 'TopComb.SetChain.bdFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bdFace

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.bd.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → (Finset α →₀ R) →ₗ[R] Finset α →₀ R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] => Finsupp.linearCombination R
    (SetChain.bdFace R)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.bd

/--
info: 'TopComb.SetChain.bd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.HZero.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ → Prop :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (k : ℕ) =>
  ∀ (z : Finset α →₀ R),
    SetChain.supp R S (k + 1) z →
      (SetChain.bd R) z = 0 → ∃ (y : Finset α →₀ R), SetChain.supp R S (k + 2) y ∧ (SetChain.bd
    R) y = z
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.HZero

/--
info: 'TopComb.SetChain.HZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.HZero

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.induced.{u_1} : {α : Type u_1} → Set (Finset α) → Finset α → Set (Finset
    α) :=
fun {α : Type u_1} (S : Set (Finset α)) (W : Finset α) => {s : Finset α | s ∈ S ∧ s ⊆ W}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.induced

/--
info: 'TopComb.Leray.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.induced

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsLeray.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → ℕ → Set (Finset α) → Prop :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (d : ℕ) (S : Set (Finset α)) =>
  ∀ (W : Finset α) (i : ℕ), d ≤ i → SetChain.HZero R (induced S W) i
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsLeray

/--
info: 'TopComb.Leray.IsLeray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.lerayNumber.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ∞ :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) =>
  ⨅ (d : ℕ), ⨅ (_ : IsLeray R d S), ↑d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.lerayNumber

/--
info: 'TopComb.Leray.lerayNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.independentFaces.{u_2} : {V : Type u_2} → SimpleGraph V → Set (Finset V)
    :=
fun {V : Type u_2} (G : SimpleGraph V) => {s : Finset V | G.IsIndepSet ↑s}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.independentFaces

/--
info: 'TopComb.Leray.independentFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.independentFaces

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsElementaryCollapse.{u_1} : {α : Type u_1} → ℕ → Set (Finset α) → Set
    (Finset α) → Prop :=
fun {α : Type u_1} (d : ℕ) (S S' : Set (Finset α)) =>
  ∃ (σ : Finset α) (τ : Finset α),
    σ ⊆ τ ∧ τ ∈ S ∧ #σ ≤ d ∧ (∀ ρ ∈ S, σ ⊆ ρ → ρ ⊆ τ) ∧ S' = {ρ : Finset α | ρ ∈ S ∧ ¬σ ⊆ ρ}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsElementaryCollapse

/--
info: 'TopComb.Leray.IsElementaryCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsElementaryCollapse

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsCollapsible.{u_1} : {α : Type u_1} → ℕ → Set (Finset α) → Prop :=
fun {α : Type u_1} (d : ℕ) (S : Set (Finset α)) => Relation.ReflTransGen (IsElementaryCollapse d)
    S ∅
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsCollapsible

/--
info: 'TopComb.Leray.IsCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.collapsibilityNumber.{u_1} : {α : Type u_1} → Set (Finset α) → ℕ∞ :=
fun {α : Type u_1} (S : Set (Finset α)) => ⨅ (d : ℕ), ⨅ (_ : IsCollapsible d S), ↑d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.collapsibilityNumber

/--
info: 'TopComb.Leray.collapsibilityNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.collapsibilityNumber

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsConePoint.{u_1} : {α : Type u_1} → [DecidableEq α] → Set (Finset α) → α
    → Prop :=
fun {α : Type u_1} [DecidableEq α] (S : Set (Finset α)) (v : α) => ∀ s ∈ S, insert v s ∈ S
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsConePoint

/--
info: 'TopComb.Leray.IsConePoint' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsConePoint

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.vertexDeletion.{u_1} : {α : Type u_1} → Set (Finset α) → α → Set (Finset
    α) :=
fun {α : Type u_1} (S : Set (Finset α)) (v : α) => {s : Finset α | s ∈ S ∧ v ∉ s}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.vertexDeletion

/--
info: 'TopComb.Leray.vertexDeletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.vertexDeletion

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.link.{u_1} : {α : Type u_1} → [DecidableEq α] → Set (Finset α) → Finset α
    → Set (Finset α) :=
fun {α : Type u_1} [DecidableEq α] (S : Set (Finset α)) (σ : Finset α) => {s : Finset α |
    Disjoint s σ ∧ s ∪ σ ∈ S}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.link

/--
info: 'TopComb.Leray.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.link

set_option pp.funBinderTypes true in
/--
info: inductive TopComb.Leray.ThetaLE.{u_1} : {α : Type u_1} → [DecidableEq α] → ℕ → Set (Finset
    α) → Prop
number of parameters: 2
constructors:
TopComb.Leray.ThetaLE.simplex : ∀ {α : Type u_1} [inst : DecidableEq α] (d : ℕ) (τ : Finset α),
  ThetaLE d {ρ : Finset α | ρ ⊆ τ}
TopComb.Leray.ThetaLE.step : ∀ {α : Type u_1} [inst : DecidableEq α] {d : ℕ} {S : Set (Finset α)}
    (v : α),
  {v} ∈ S → ¬IsConePoint S v → ThetaLE (d + 1) (vertexDeletion S v) → ThetaLE d (link S {v}) →
    ThetaLE (d + 1) S
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.ThetaLE

/--
info: 'TopComb.Leray.ThetaLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.thetaNumber.{u_1} : {α : Type u_1} → [DecidableEq α] → Set (Finset α) →
    ℕ∞ :=
fun {α : Type u_1} [DecidableEq α] (S : Set (Finset α)) => ⨅ (d : ℕ), ⨅ (_ : ThetaLE d S), ↑d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.thetaNumber

/--
info: 'TopComb.Leray.thetaNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber

set_option pp.funBinderTypes true in
/--
info: structure TopComb.Leray.IsExclusionSequence.{u_1} {α : Type u_1} (X : Set (Finset α)) {k :
    ℕ} (v : Fin k → α)
  (τ : Fin (k + 1) → Finset α) : Prop
number of parameters: 5
fields:
  TopComb.Leray.IsExclusionSequence.maximal : ∀ (i : Fin (k + 1)), Maximal (fun (x : Finset α) =>
    x ∈ X) (τ i)
  TopComb.Leray.IsExclusionSequence.notMem : ∀ (i : Fin k), v i ∉ τ i.castSucc
  TopComb.Leray.IsExclusionSequence.mem : ∀ (i : Fin k) (j : Fin (k + 1)), i.castSucc < j → v i ∈
    τ j
constructor:
  TopComb.Leray.IsExclusionSequence.mk.{u_1} {α : Type u_1} {X : Set (Finset α)} {k : ℕ} {v : Fin
    k → α}
    {τ : Fin (k + 1) → Finset α} (maximal : ∀ (i : Fin (k + 1)), Maximal (fun (x : Finset α) => x
    ∈ X) (τ i))
    (notMem : ∀ (i : Fin k), v i ∉ τ i.castSucc) (mem : ∀ (i : Fin k) (j : Fin (k + 1)),
    i.castSucc < j → v i ∈ τ j) :
    IsExclusionSequence X v τ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsExclusionSequence

/--
info: 'TopComb.Leray.IsExclusionSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsExclusionSequence

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.lewNumber.{u_1} : {α : Type u_1} → Set (Finset α) → ℕ∞ :=
fun {α : Type u_1} (S : Set (Finset α)) =>
  ⨆ (k : ℕ), ⨆ (_ : ∃ (v : Fin k → α) (τ : Fin (k + 1) → Finset α), IsExclusionSequence S v τ), ↑k
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.lewNumber

/--
info: 'TopComb.Leray.lewNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lewNumber

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.IsChordal.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) => ∀ (n : ℕ), 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g
    G)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.IsChordal

/--
info: 'TopComb.MonomialIdeals.IsChordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.IsChordal

set_option pp.funBinderTypes true in
/--
info: def TopComb.IsCochordal.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) => MonomialIdeals.IsChordal Gᶜ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.IsCochordal

/--
info: 'TopComb.IsCochordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCochordal

set_option pp.funBinderTypes true in
/--
info: structure TopComb.IsCochordalCover.{u_1, u_3} {V : Type u_1} {ι : Type u_3} (G :
    SimpleGraph V)
  (H : ι → SimpleGraph V) : Prop
number of parameters: 4
fields:
  TopComb.IsCochordalCover.le : ∀ (i : ι), H i ≤ G
  TopComb.IsCochordalCover.cochordal : ∀ (i : ι), IsCochordal (H i)
  TopComb.IsCochordalCover.cover : ∀ (x y : V), G.Adj x y → ∃ (i : ι), (H i).Adj x y
constructor:
  TopComb.IsCochordalCover.mk.{u_1, u_3} {V : Type u_1} {ι : Type u_3} {G : SimpleGraph V} {H : ι
    → SimpleGraph V}
    (le : ∀ (i : ι), H i ≤ G) (cochordal : ∀ (i : ι), IsCochordal (H i))
    (cover : ∀ (x y : V), G.Adj x y → ∃ (i : ι), (H i).Adj x y) : IsCochordalCover G H
-/
#guard_msgs (whitespace := lax) in
#print TopComb.IsCochordalCover

/--
info: 'TopComb.IsCochordalCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCochordalCover

set_option pp.funBinderTypes true in
/--
info: def TopComb.cochordalCoverNumber.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ∞ :=
fun {V : Type u_1} (G : SimpleGraph V) => ⨅ (c : ℕ), ⨅ (_ : ∃ (H : Fin c → SimpleGraph V),
    IsCochordalCover G H), ↑c
-/
#guard_msgs (whitespace := lax) in
#print TopComb.cochordalCoverNumber

/--
info: 'TopComb.cochordalCoverNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochordalCoverNumber

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.kappa.{u_1} : {α : Type u_1} → Set (Finset α) → ℕ∞ :=
fun {α : Type u_1} (S : Set (Finset α)) => ⨆ σ ∈ S, ↑(#σ)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.kappa

/--
info: 'HypercubeRips.kappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.kappa

set_option pp.funBinderTypes true in
/--
info: @[reducible] def HypercubeRips.Point : ℕ → Type :=
fun (n : ℕ) => Fin n → Bool
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.Point

/--
info: 'HypercubeRips.Point' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.Point

set_option pp.funBinderTypes true in
/--
info: def TopComb.FaceRing.koszulChains.{u_1, u_2, u_3} : {ι : Type u_1} →
  (A : Type u_2) →
    [inst : CommRing A] →
      (M : Type u_3) → [inst_1 : AddCommGroup M] → [inst_2 : Module A M] → ℕ → Submodule A
    (Finset ι → M) :=
fun {ι : Type u_1} (A : Type u_2) [CommRing A] (M : Type u_3) [AddCommGroup M] [Module A M] (i :
    ℕ) =>
  { carrier := {f : Finset ι → M | ∀ (τ : Finset ι), #τ ≠ i → f τ = 0}, add_mem' := ⋯, zero_mem'
    := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.koszulChains

/--
info: 'TopComb.FaceRing.koszulChains' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulChains

set_option pp.funBinderTypes true in
/--
info: def TopComb.FaceRing.koszulBoundary.{u_1, u_2, u_3} : {ι : Type u_1} →
  {A : Type u_2} →
    [inst : CommRing A] →
      (ι → A) →
        (M : Type u_3) →
          [inst_1 : AddCommGroup M] →
            [inst_2 : Module A M] → [Fintype ι] → [LinearOrder ι] → (Finset ι → M) →ₗ[A] Finset ι
    → M :=
fun {ι : Type u_1} {A : Type u_2} [CommRing A] (x : ι → A) (M : Type u_3) [AddCommGroup M]
    [Module A M] [Fintype ι]
    [LinearOrder ι] =>
  LinearMap.pi fun (τ : Finset ι) => ∑ v ∈ τᶜ, (SetChain.sgn A (insert v τ) v * x v) •
    LinearMap.proj (insert v τ)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.koszulBoundary

/--
info: 'TopComb.FaceRing.koszulBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulBoundary

set_option pp.funBinderTypes true in
/--
info: def TopComb.FaceRing.koszulCycles.{u_1, u_2, u_3} : {ι : Type u_1} →
  {A : Type u_2} →
    [inst : CommRing A] →
      (ι → A) →
        (M : Type u_3) →
          [inst_1 : AddCommGroup M] →
            [inst_2 : Module A M] → [Fintype ι] → [LinearOrder ι] → ℕ → Submodule A (Finset ι →
    M) :=
fun {ι : Type u_1} {A : Type u_2} [CommRing A] (x : ι → A) (M : Type u_3) [AddCommGroup M]
    [Module A M] [Fintype ι]
    [LinearOrder ι] (i : ℕ) =>
  FaceRing.koszulChains A M i ⊓ (FaceRing.koszulBoundary x M).ker
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.koszulCycles

/--
info: 'TopComb.FaceRing.koszulCycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulCycles

set_option pp.funBinderTypes true in
/--
info: def TopComb.FaceRing.koszulBoundaries.{u_1, u_2, u_3} : {ι : Type u_1} →
  {A : Type u_2} →
    [inst : CommRing A] →
      (ι → A) →
        (M : Type u_3) →
          [inst_1 : AddCommGroup M] →
            [inst_2 : Module A M] → [Fintype ι] → [LinearOrder ι] → ℕ → Submodule A (Finset ι →
    M) :=
fun {ι : Type u_1} {A : Type u_2} [CommRing A] (x : ι → A) (M : Type u_3) [AddCommGroup M]
    [Module A M] [Fintype ι]
    [LinearOrder ι] (i : ℕ) =>
  Submodule.map (FaceRing.koszulBoundary x M) (FaceRing.koszulChains A M (i + 1))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.koszulBoundaries

/--
info: 'TopComb.FaceRing.koszulBoundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulBoundaries

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.FaceRing.koszulHomology.{u_1, u_2, u_3} : {ι : Type u_1} →
  {A : Type u_2} →
    [inst : CommRing A] →
      (ι → A) →
        (M : Type u_3) →
          [inst_1 : AddCommGroup M] → [Module A M] → [Fintype ι] → [LinearOrder ι] → ℕ → Type
    (max u_1 u_3) :=
fun {ι : Type u_1} {A : Type u_2} [CommRing A] (x : ι → A) (M : Type u_3) [AddCommGroup M]
    [Module A M] [Fintype ι]
    [LinearOrder ι] (i : ℕ) =>
  ↥(FaceRing.koszulCycles x M i) ⧸ (FaceRing.koszulBoundaries x M i).submoduleOf
    (FaceRing.koszulCycles x M i)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.koszulHomology

/--
info: 'TopComb.FaceRing.koszulHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulHomology

set_option pp.funBinderTypes true in
/--
info: def TopComb.FaceRing.faceExp.{u_1} : {ι : Type u_1} → Finset ι → ι →₀ ℕ :=
fun {ι : Type u_1} (ρ : Finset ι) => Finsupp.indicator ρ fun (x : ι) (x_1 : x ∈ ρ) => 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.faceExp

/--
info: 'TopComb.FaceRing.faceExp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.faceExp

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.degreeChains.{u_1, u_2, u_3} : {ι : Type u_1} →
  {k : Type u_2} →
    [inst : Field k] →
      {M : Type u_3} →
        [inst_1 : AddCommGroup M] →
          [inst_2 : Module k M] → ((ι →₀ ℕ) → Submodule k M) → (ι →₀ ℕ) → Submodule k (Finset ι →
    M) :=
fun {ι : Type u_1} {k : Type u_2} [Field k] {M : Type u_3} [AddCommGroup M] [Module k M] (𝓜 : (ι
    →₀ ℕ) → Submodule k M)
    (a : ι →₀ ℕ) =>
  {
    carrier :=
      {f : Finset ι → M |
        ∀ (τ : Finset ι),
          (FaceRing.faceExp τ ≤ a → f τ ∈ 𝓜 (a - FaceRing.faceExp τ)) ∧ (¬FaceRing.faceExp τ ≤ a
    → f τ = 0)},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.degreeChains

/--
info: 'TopComb.MonomialIdeals.degreeChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.degreeChains

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.koszulClass.{u_1, u_2, u_3} : {ι : Type u_1} →
  (k : Type u_2) →
    [inst : Field k] →
      (M : Type u_3) →
        [inst_1 : AddCommGroup M] →
          [inst_2 : Module (MvPolynomial ι k) M] →
            [inst_3 : Module k M] →
              [inst_4 : Fintype ι] →
                [inst_5 : LinearOrder ι] →
                  [inst_6 : IsScalarTower k (MvPolynomial ι k) M] →
                    (i : ℕ) →
                      ↥(FaceRing.koszulCycles MvPolynomial.X M i) →ₗ[k] FaceRing.koszulHomology
    MvPolynomial.X M i :=
fun {ι : Type u_1} (k : Type u_2) [Field k] (M : Type u_3) [AddCommGroup M] [Module (MvPolynomial
    ι k) M] [Module k M]
    [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] (i : ℕ) =>
  ↑k ((FaceRing.koszulBoundaries MvPolynomial.X M i).submoduleOf (FaceRing.koszulCycles
    MvPolynomial.X M i)).mkQ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.koszulClass

/--
info: 'TopComb.MonomialIdeals.koszulClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.koszulClass

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.torPiece.{u_1, u_2, u_3} : {ι : Type u_1} →
  {k : Type u_2} →
    [inst : Field k] →
      {M : Type u_3} →
        [inst_1 : AddCommGroup M] →
          [inst_2 : Module (MvPolynomial ι k) M] →
            [inst_3 : Module k M] →
              [inst_4 : Fintype ι] →
                [inst_5 : LinearOrder ι] →
                  [inst_6 : IsScalarTower k (MvPolynomial ι k) M] →
                    ((ι →₀ ℕ) → Submodule k M) →
                      (i : ℕ) → (ι →₀ ℕ) → Submodule k (FaceRing.koszulHomology MvPolynomial.X M
    i) :=
fun {ι : Type u_1} {k : Type u_2} [Field k] {M : Type u_3} [AddCommGroup M] [Module (MvPolynomial
    ι k) M] [Module k M]
    [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] (𝓜 : (ι →₀ ℕ) → Submodule
    k M) (i : ℕ)
    (a : ι →₀ ℕ) =>
  {
    carrier :=
      {y : FaceRing.koszulHomology MvPolynomial.X M i |
        ∃ (z : ↥(FaceRing.koszulCycles MvPolynomial.X M i)),
          ↑z ∈ MonomialIdeals.degreeChains 𝓜 a ∧ (MonomialIdeals.koszulClass k M i) z = y},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.torPiece

/--
info: 'TopComb.MonomialIdeals.torPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.torPiece

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.bettiNumber.{u_1, u_2, u_3} : {ι : Type u_1} →
  {k : Type u_2} →
    [inst : Field k] →
      {M : Type u_3} →
        [inst_1 : AddCommGroup M] →
          [inst_2 : Module (MvPolynomial ι k) M] →
            [inst_3 : Module k M] →
              [Fintype ι] →
                [LinearOrder ι] →
                  [IsScalarTower k (MvPolynomial ι k) M] → ((ι →₀ ℕ) → Submodule k M) → ℕ → (ι →₀
    ℕ) → ℕ :=
fun {ι : Type u_1} {k : Type u_2} [Field k] {M : Type u_3} [AddCommGroup M] [Module (MvPolynomial
    ι k) M] [Module k M]
    [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] (𝓜 : (ι →₀ ℕ) → Submodule
    k M) (i : ℕ)
    (a : ι →₀ ℕ) =>
  Module.finrank k ↥(MonomialIdeals.torPiece 𝓜 i a)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.bettiNumber

/--
info: 'TopComb.MonomialIdeals.bettiNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.regularity.{u_1, u_2, u_3} : {ι : Type u_1} →
  {k : Type u_2} →
    [inst : Field k] →
      [Fintype ι] →
        [LinearOrder ι] →
          {M : Type u_3} →
            [inst_3 : AddCommGroup M] →
              [inst_4 : Module (MvPolynomial ι k) M] →
                [inst_5 : Module k M] → [IsScalarTower k (MvPolynomial ι k) M] → ((ι →₀ ℕ) →
    Submodule k M) → ℕ∞ :=
fun {ι : Type u_1} {k : Type u_2} [Field k] [Fintype ι] [LinearOrder ι] {M : Type u_3}
    [AddCommGroup M]
    [Module (MvPolynomial ι k) M] [Module k M] [IsScalarTower k (MvPolynomial ι k) M] (𝓜 : (ι →₀
    ℕ) → Submodule k M) =>
  ⨆ (i : ℕ), ⨆ (a : ι →₀ ℕ), ⨆ (_ : MonomialIdeals.bettiNumber 𝓜 i a ≠ 0), ↑(Finsupp.degree a - i)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.regularity

/--
info: 'TopComb.MonomialIdeals.regularity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.regularity

set_option pp.funBinderTypes true in
/--
info: @[reducible] def HypercubeRips.Point.order : (n : ℕ) → LinearOrder (Point n) :=
fun (n : ℕ) =>
  { le := Point.order._aux_1 n, lt := Point.order._aux_3 n, le_refl := ⋯, le_trans := ⋯,
    lt_iff_le_not_ge := ⋯,
    le_antisymm := ⋯, min := Point.order._aux_9 n, max := Point.order._aux_11 n, compare :=
    Point.order._aux_13 n,
    le_total := ⋯, toDecidableLE := Point.order._aux_16 n, toDecidableEq := Point.order._aux_18 n,
    toDecidableLT := Point.order._aux_20 n, min_def := ⋯, max_def := ⋯,
    compare_eq_compareOfLessAndEq := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.Point.order

/--
info: 'HypercubeRips.Point.order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.Point.order

set_option pp.funBinderTypes true in
/--
info: def MvPolynomial.squarefreeMonomial.{u_1, u_2} : (R : Type u_1) →
  [inst : CommSemiring R] → {ι : Type u_2} → Finset ι → MvPolynomial ι R :=
<not imported>
-/
#guard_msgs (whitespace := lax) in
#print MvPolynomial.squarefreeMonomial

/--
info: 'MvPolynomial.squarefreeMonomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.squarefreeMonomial

set_option pp.funBinderTypes true in
/--
info: def MvPolynomial.stanleyReisnerIdeal.{u_1, u_2} : (R : Type u_1) →
  [inst : CommSemiring R] → {ι : Type u_2} → LowerSet (Set ι) → Ideal (MvPolynomial ι R) :=
<not imported>
-/
#guard_msgs (whitespace := lax) in
#print MvPolynomial.stanleyReisnerIdeal

/--
info: 'MvPolynomial.stanleyReisnerIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.stanleyReisnerIdeal

set_option pp.funBinderTypes true in
/--
info: def PreAbstractSimplicialComplex.faceIdeal.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → LowerSet (Set ι) :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) =>
  { carrier := {S : Set ι | ∀ ⦃σ : Finset ι⦄, σ.Nonempty → ↑σ ⊆ S → σ ∈ K}, lower' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print PreAbstractSimplicialComplex.faceIdeal

/--
info: 'PreAbstractSimplicialComplex.faceIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.faceIdeal

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.toComplex.{u_1} : {α : Type u_1} →
  (S : Set (Finset α)) → IsLowerSet S → PreAbstractSimplicialComplex α :=
fun {α : Type u_1} (S : Set (Finset α)) (hS : IsLowerSet S) =>
  { faces := {σ : Finset α | σ.Nonempty ∧ σ ∈ S}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.toComplex

/--
info: 'HypercubeRips.toComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.toComplex

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.quotPiece.{u_1, u_2, u_3} : {ι : Type u_1} →
  {k : Type u_2} →
    [inst : Field k] →
      {M : Type u_3} →
        [inst_1 : AddCommGroup M] →
          [inst_2 : Module (MvPolynomial ι k) M] →
            [inst_3 : Module k M] →
              [inst_4 : IsScalarTower k (MvPolynomial ι k) M] →
                ((ι →₀ ℕ) → Submodule k M) → (N : Submodule (MvPolynomial ι k) M) → (ι →₀ ℕ) →
    Submodule k (M ⧸ N) :=
fun {ι : Type u_1} {k : Type u_2} [Field k] {M : Type u_3} [AddCommGroup M] [Module (MvPolynomial
    ι k) M] [Module k M]
    [IsScalarTower k (MvPolynomial ι k) M] (𝓜 : (ι →₀ ℕ) → Submodule k M) (N : Submodule
    (MvPolynomial ι k) M)
    (a : ι →₀ ℕ) =>
  Submodule.map (↑k N.mkQ) (𝓜 a)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.quotPiece

/--
info: 'TopComb.MonomialIdeals.quotPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.quotPiece

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.ringPiece.{u_1, u_2} : (ι : Type u_1) →
  (k : Type u_2) → [inst : Field k] → (ι →₀ ℕ) → Submodule k (MvPolynomial ι k) :=
fun (ι : Type u_1) (k : Type u_2) [Field k] (a : ι →₀ ℕ) =>
  { carrier := {p : MvPolynomial ι k | ∀ (m : ι →₀ ℕ), m ≠ a → p.coeff m = 0}, add_mem' := ⋯,
    zero_mem' := ⋯,
    smul_mem' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.ringPiece

/--
info: 'TopComb.MonomialIdeals.ringPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.ringPiece

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.MonomialIdeals.ringQuotPiece.{u_1, u_2} : {ι : Type u_1} →
  {k : Type u_2} → [inst : Field k] → (I : Ideal (MvPolynomial ι k)) → (ι →₀ ℕ) → Submodule k
    (MvPolynomial ι k ⧸ I) :=
fun {ι : Type u_1} {k : Type u_2} [Field k] (I : Ideal (MvPolynomial ι k)) (a : ι →₀ ℕ) =>
  MonomialIdeals.quotPiece (MonomialIdeals.ringPiece ι k) I a
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.ringQuotPiece

/--
info: 'TopComb.MonomialIdeals.ringQuotPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.ringQuotPiece

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.faceRingRegularity.{u_1} : {n : ℕ} →
  (k : Type u_1) → [Field k] → (S : Set (Finset (Point n))) → IsLowerSet S → ℕ∞ :=
fun {n : ℕ} (k : Type u_1) [Field k] (S : Set (Finset (Point n))) (hS : IsLowerSet S) =>
  MonomialIdeals.regularity
    (MonomialIdeals.ringQuotPiece (MvPolynomial.stanleyReisnerIdeal k (toComplex S hS).faceIdeal))
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.faceRingRegularity

/--
info: 'HypercubeRips.faceRingRegularity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.faceRingRegularity

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.rips : {n : ℕ} → Finset (Point n) → ℕ → Set (Finset (Point n)) :=
fun {n : ℕ} (Y : Finset (Point n)) (r : ℕ) => {σ : Finset (Point n) | σ ⊆ Y ∧ ∀ x ∈ σ, ∀ y ∈ σ,
    hammingDist x y ≤ r}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.rips

/--
info: 'HypercubeRips.rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.rips

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.cubeRips : (n : ℕ) → ℕ → Set (Finset (Point n)) :=
fun (n r : ℕ) => rips univ r
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.cubeRips

/--
info: 'HypercubeRips.cubeRips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.cubeRips

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.leray.{u_1} : {n : ℕ} → (k : Type u_1) → [CommRing k] → Set (Finset
    (Point n)) → ℕ∞ :=
fun {n : ℕ} (k : Type u_1) [CommRing k] (S : Set (Finset (Point n))) => lerayNumber k S
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.leray

/--
info: 'HypercubeRips.leray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.leray

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.farGraph : (n : ℕ) → ℕ → SimpleGraph (Point n) :=
fun (n r : ℕ) => { Adj := fun (x y : Point n) => r < hammingDist x y, symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.farGraph

/--
info: 'HypercubeRips.farGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.farGraph

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.subcube : {n : ℕ} → Finset (Fin n) → Point n → Finset (Point n) :=
fun {n : ℕ} (s : Finset (Fin n)) (z : Point n) => {x : Point n | ∀ i ∉ s, x i = z i}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.subcube

/--
info: 'HypercubeRips.subcube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.subcube

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.Point.flip : {n : ℕ} → Finset (Fin n) → Point n → Point n :=
fun {n : ℕ} (s : Finset (Fin n)) (x : Point n) (i : Fin n) => if i ∈ s then !x i else x i
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.Point.flip

/--
info: 'HypercubeRips.Point.flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.Point.flip

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.origin : (n : ℕ) → Point n :=
fun (n : ℕ) (x : Fin n) => false
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.origin

/--
info: 'HypercubeRips.origin' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.origin

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.punctured : (n : ℕ) → ℕ → Finset (Point n) :=
fun (n r : ℕ) => {x : Point n | x ≠ origin n ∧ hammingDist (origin n) x ≤ r}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.punctured

/--
info: 'HypercubeRips.punctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.punctured

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.mu.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ∞ :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  ⨆ (a : V),
    ⨆ (b : V),
      ⨆ (_ : G.Adj a b),
        ⨆ (T : Finset V), ⨆ (_ : T ∈ independentFaces G ∧ ∀ x ∈ T, x ≠ a ∧ x ≠ b ∧ ¬G.Adj x a ∧
    ¬G.Adj x b), ↑(#T)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.mu

/--
info: 'HypercubeRips.mu' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.mu

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.rep : {r : ℕ} → Point r → Point (r + 1) :=
fun {r : ℕ} (t : Point r) => Fin.cons false t
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.rep

/--
info: 'HypercubeRips.rep' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.rep

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.Point.antipode : {n : ℕ} → Point n → Point n :=
fun {n : ℕ} (x : Point n) => Point.flip univ x
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.Point.antipode

/--
info: 'HypercubeRips.Point.antipode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.Point.antipode

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.pairClique : {r : ℕ} → Point r → Set (Point (r + 2)) :=
fun {r : ℕ} (t : Point r) => {Fin.snoc (rep t) false, Fin.snoc (rep t).antipode false}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.pairClique

/--
info: 'HypercubeRips.pairClique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.pairClique

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.pairGraph : {r : ℕ} → Point r → SimpleGraph (Point (r + 2)) :=
fun {r : ℕ} (t : Point r) =>
  {
    Adj := fun (u v : Point (r + 2)) =>
      s(u, v) = s(Fin.snoc (rep t) true, Fin.snoc (rep t).antipode true) ∨
        (farGraph (r + 2) r).Adj u v ∧ (u ∈ pairClique t ∨ v ∈ pairClique t),
    symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.pairGraph

/--
info: 'HypercubeRips.pairGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.pairGraph

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.HypothesisS : ℕ → Prop :=
fun (r : ℕ) =>
  ∀ (n : ℕ),
    r < n →
      ∀ (k : ℕ) (a b : Fin k → Point n),
        (∀ (i : Fin k), r < hammingDist (a i) (b i)) →
          (∀ (i j : Fin k), i < j → hammingDist (a i) (b j) ≤ r) → k ≤ 2 ^ (r + 1)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.HypothesisS

/--
info: 'HypercubeRips.HypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.HypothesisS

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.upperBound : ℕ → ℕ → ℕ∞ :=
fun (n r : ℕ) => min (kappa (cubeRips n r)) ↑(2 ^ (r + 1) - 4)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.upperBound

/--
info: 'HypercubeRips.upperBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.upperBound

set_option pp.funBinderTypes true in
/--
info: def TopComb.poly.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → PreAbstractSimplicialComplex ι → Set K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) =>
  {y : K.Realization | (↑y).support ∈ P}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.poly

/--
info: 'TopComb.poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poly

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.Nerve.Poly.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι
    → Type u_1 :=
fun {ι : Type u_1} (P : PreAbstractSimplicialComplex ι) => ↑(poly ⊤ P)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Nerve.Poly

/--
info: 'TopComb.Nerve.Poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Poly

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.HasHomotopyDimLE.{u} : {α : Type u} → (S : Set (Finset α)) → IsLowerSet S
    → ℕ → Prop :=
fun {α : Type u} (S : Set (Finset α)) (hS : IsLowerSet S) (d : ℕ) =>
  ∃ (W : Type u) (x : TopologicalSpace W) (_ : T2Space W) (x_2 : Topology.CWComplex Set.univ),
    Topology.RelCWComplex.Finite Set.univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Nerve.Poly (toComplex S hS)) W) ∧
        ∀ (m : ℕ), d < m → IsEmpty (Topology.RelCWComplex.cell Set.univ m)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.HasHomotopyDimLE

/--
info: 'HypercubeRips.HasHomotopyDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.HasHomotopyDimLE

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.boundaries.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → Set (Finset α) → ℕ → Submodule R
    (Finset α →₀ R) :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (d : ℕ) =>
  Submodule.map (SetChain.bd R) (Finsupp.supported R R (SetChain.faces S (d + 2)))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.boundaries

/--
info: 'TopComb.SetChain.boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.boundaries

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.cycles.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → Set (Finset α) → ℕ → Submodule R
    (Finset α →₀ R) :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (d : ℕ) =>
  Finsupp.supported R R (SetChain.faces S (d + 1)) ⊓ (SetChain.bd R).ker
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.cycles

/--
info: 'TopComb.SetChain.cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cycles

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.SetChain.RedHom.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ → Type (max u_1 u_2) :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (d : ℕ) =>
  ↥(Submodule.map (SetChain.boundaries R S d).mkQ (SetChain.cycles R S d))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.RedHom

/--
info: 'TopComb.SetChain.RedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.proj : {n : ℕ} → Finset (Fin n) → Point n → Point n → Point n :=
fun {n : ℕ} (s : Finset (Fin n)) (z x : Point n) (i : Fin n) => if i ∈ s then x i else z i
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.proj

/--
info: 'HypercubeRips.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proj

set_option pp.funBinderTypes true in
/--
info: @[reducible] def HypercubeRips.redHomology : {n : ℕ} → Set (Finset (Point n)) → ℕ → Type :=
fun {n : ℕ} (S : Set (Finset (Point n))) (d : ℕ) => SetChain.RedHom ℤ S d
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.redHomology

/--
info: 'HypercubeRips.redHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.redHomology

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.coneFace.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → α → Finset α → Finset α →₀ R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (v : α) (t : Finset α) =>
  if v ∈ t then 0 else SetChain.sgn R (insert v t) v • Finsupp.single (insert v t) 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.coneFace

/--
info: 'TopComb.SetChain.coneFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.coneFace

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.cone.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → α → (Finset α →₀ R) →ₗ[R] Finset α →₀
    R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (v : α) =>
  Finsupp.linearCombination R (SetChain.coneFace R v)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.cone

/--
info: 'TopComb.SetChain.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cone

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.oriented.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → List α → Finset α →₀ R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (x : List α) => List.brecOn x
    (SetChain.oriented._f R)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.oriented

/--
info: 'TopComb.SetChain.oriented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.chainMap.{u_1, u_2, u_3} : {α : Type u_1} →
  [LinearOrder α] →
    (R : Type u_2) →
      [inst : CommRing R] → {β : Type u_3} → [LinearOrder β] → (α → β) → (Finset α →₀ R) →ₗ[R]
    Finset β →₀ R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] {β : Type u_3} [LinearOrder β] (f
    : α → β) =>
  Finsupp.linearCombination R fun (s : Finset α) => SetChain.oriented R (List.map f (s.sort fun
    (x1 x2 : α) => x1 ≤ x2))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.chainMap

/--
info: 'TopComb.SetChain.chainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.chainMap

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.RedHom.map.{u_1, u_2, u_3} : {α : Type u_1} →
  [inst : LinearOrder α] →
    {R : Type u_2} →
      [inst_1 : CommRing R] →
        {S : Set (Finset α)} →
          {β : Type u_3} →
            [inst_2 : LinearOrder β] →
              {T : Set (Finset β)} →
                {f : α → β} →
                  Function.Injective f →
                    (∀ s ∈ S, image f s ∈ T) → (d : ℕ) → SetChain.RedHom R S d →ₗ[R]
    SetChain.RedHom R T d :=
fun {α : Type u_1} [LinearOrder α] {R : Type u_2} [CommRing R] {S : Set (Finset α)} {β : Type
    u_3} [LinearOrder β]
    {T : Set (Finset β)} {f : α → β} (hf : Function.Injective f) (hST : ∀ s ∈ S, image f s ∈ T)
    (d : ℕ) =>
  ((SetChain.boundaries R S d).mapQ (SetChain.boundaries R T d) (SetChain.chainMap R f)
    ⋯).restrict ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.RedHom.map

/--
info: 'TopComb.SetChain.RedHom.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom.map

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.inclusionRedHom.{u_1} : {α : Type u_1} →
  [inst : LinearOrder α] →
    {A B : Set (Finset α)} → A ⊆ B → (d : ℕ) → SetChain.RedHom ℤ A d →ₗ[ℤ] SetChain.RedHom ℤ B d
    :=
fun {α : Type u_1} [LinearOrder α] {A B : Set (Finset α)} (hAB : A ⊆ B) (d : ℕ) =>
    SetChain.RedHom.map ⋯ ⋯ d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.inclusionRedHom

/--
info: 'TopComb.Leray.inclusionRedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.inclusionRedHom

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.redHomologyMap : {n : ℕ} →
  {A B : Set (Finset (Point n))} → A ⊆ B → (d : ℕ) → redHomology A d →ₗ[ℤ] redHomology B d :=
fun {n : ℕ} {A B : Set (Finset (Point n))} (h : A ⊆ B) (d : ℕ) => inclusionRedHom h d
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.redHomologyMap

/--
info: 'HypercubeRips.redHomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.redHomologyMap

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
info: @[reducible] def MvPolynomial.StanleyReisnerRing.{u_1, u_2} : (R : Type u_1) →
  [CommRing R] → {ι : Type u_2} → LowerSet (Set ι) → Type (max u_1 u_2) :=
fun (R : Type u_1) [CommRing R] {ι : Type u_2} (F : LowerSet (Set ι)) =>
  MvPolynomial ι R ⧸ MvPolynomial.stanleyReisnerIdeal R F
-/
#guard_msgs (whitespace := lax) in
#print MvPolynomial.StanleyReisnerRing

/--
info: 'MvPolynomial.StanleyReisnerRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.StanleyReisnerRing

set_option pp.funBinderTypes true in
/--
info: @[reducible] def PreAbstractSimplicialComplex.StanleyReisnerRing.{u_1, u_2} : {ι : Type
    u_1} →
  PreAbstractSimplicialComplex ι → (R : Type u_2) → [CommRing R] → Type (max u_2 u_1) :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (R : Type u_2) [CommRing R] =>
  MvPolynomial.StanleyReisnerRing R K.faceIdeal
-/
#guard_msgs (whitespace := lax) in
#print PreAbstractSimplicialComplex.StanleyReisnerRing

/--
info: 'PreAbstractSimplicialComplex.StanleyReisnerRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.StanleyReisnerRing

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.IsCohenMacaulayOver.{u} : {n : ℕ} →
  (k : Type u) → [Field k] → (S : Set (Finset (Point n))) → IsLowerSet S → Prop :=
fun {n : ℕ} (k : Type u) [Field k] (S : Set (Finset (Point n))) (hS : IsLowerSet S) =>
  TauCeti.Ring.IsCohenMacaulay ((toComplex S hS).StanleyReisnerRing k)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.IsCohenMacaulayOver

/--
info: 'HypercubeRips.IsCohenMacaulayOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.IsCohenMacaulayOver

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
info: def TopComb.FaceRingLocalCohomology.faceDepth.{u, w} : {ι : Type w} →
  (k : Type u) → [Field k] → PreAbstractSimplicialComplex ι → ℕ∞ :=
fun {ι : Type w} (k : Type u) [Field k] (K : PreAbstractSimplicialComplex ι) =>
  (Ideal.span (Set.range MvPolynomial.X)).depth ↧(K.StanleyReisnerRing k)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRingLocalCohomology.faceDepth

/--
info: 'TopComb.FaceRingLocalCohomology.faceDepth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceDepth

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.faceRingDepth.{u} : {n : ℕ} →
  (k : Type u) → [Field k] → (S : Set (Finset (Point n))) → IsLowerSet S → ℕ∞ :=
fun {n : ℕ} (k : Type u) [Field k] (S : Set (Finset (Point n))) (hS : IsLowerSet S) =>
  FaceRingLocalCohomology.faceDepth k (toComplex S hS)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.faceRingDepth

/--
info: 'HypercubeRips.faceRingDepth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.faceRingDepth

set_option pp.funBinderTypes true in
/--
info: def TopComb.MonomialIdeals.projDim.{u_1, u_2, u_3} : {ι : Type u_1} →
  {k : Type u_2} →
    [inst : Field k] →
      [Fintype ι] →
        [LinearOrder ι] →
          {M : Type u_3} →
            [inst_3 : AddCommGroup M] →
              [inst_4 : Module (MvPolynomial ι k) M] →
                [inst_5 : Module k M] → [IsScalarTower k (MvPolynomial ι k) M] → ((ι →₀ ℕ) →
    Submodule k M) → ℕ∞ :=
fun {ι : Type u_1} {k : Type u_2} [Field k] [Fintype ι] [LinearOrder ι] {M : Type u_3}
    [AddCommGroup M]
    [Module (MvPolynomial ι k) M] [Module k M] [IsScalarTower k (MvPolynomial ι k) M] (𝓜 : (ι →₀
    ℕ) → Submodule k M) =>
  ⨆ (i : ℕ), ⨆ (a : ι →₀ ℕ), ⨆ (_ : MonomialIdeals.bettiNumber 𝓜 i a ≠ 0), ↑i
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MonomialIdeals.projDim

/--
info: 'TopComb.MonomialIdeals.projDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.projDim

set_option pp.funBinderTypes true in
/--
info: def HypercubeRips.faceRingProjDim.{u} : {n : ℕ} →
  (k : Type u) → [Field k] → (S : Set (Finset (Point n))) → IsLowerSet S → ℕ∞ :=
fun {n : ℕ} (k : Type u) [Field k] (S : Set (Finset (Point n))) (hS : IsLowerSet S) =>
  MonomialIdeals.projDim (MonomialIdeals.ringQuotPiece (MvPolynomial.stanleyReisnerIdeal k
    (toComplex S hS).faceIdeal))
-/
#guard_msgs (whitespace := lax) in
#print HypercubeRips.faceRingProjDim

/--
info: 'HypercubeRips.faceRingProjDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.faceRingProjDim

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_2.{u_1, u_2} {V : Type u_1} [LinearOrder V] [Finite V] (k : Type
    u_2) [Field k]
  (G : SimpleGraph V) :
  inducedMatchingNumber G ≤ lerayNumber k (independentFaces G) ∧
    lerayNumber k (independentFaces G) ≤ collapsibilityNumber (independentFaces G) ∧
      collapsibilityNumber (independentFaces G) ≤ thetaNumber (independentFaces G) ∧
        thetaNumber (independentFaces G) ≤ min (lewNumber (independentFaces G))
    (cochordalCoverNumber G)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_2

/--
info: 'HypercubeRips.theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_2

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_2_dim.{u_1} {V : Type u_1} (G : SimpleGraph V) :
  lewNumber (independentFaces G) ≤ kappa (independentFaces G)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_2_dim

/--
info: 'HypercubeRips.theorem_1_2_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_2_dim

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_1_chain.{u_1} (k : Type u_1) [Field k] (n r : ℕ) :
  faceRingRegularity k (cubeRips n r) ⋯ = leray k (cubeRips n r) ∧
    leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
        thetaNumber (cubeRips n r) ≤ min (lewNumber (cubeRips n r)) (cochordalCoverNumber
    (farGraph n r))
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_1_chain

/--
info: 'HypercubeRips.proposition_3_1_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_1_chain

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_1_flag (n r : ℕ) : cubeRips n r = independentFaces (farGraph n
    r)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_1_flag

/--
info: 'HypercubeRips.proposition_3_1_flag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_1_flag

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_1_ideal.{u_1} (k : Type u_1) [Field k] (n r : ℕ) :
  MvPolynomial.stanleyReisnerIdeal k (toComplex (cubeRips n r) ⋯).faceIdeal =
    Ideal.span
      {p : MvPolynomial (Point n) k |
        ∃ (x : Point n) (y : Point n), r < hammingDist x y ∧ p = MvPolynomial.X x *
    MvPolynomial.X y}
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_1_ideal

/--
info: 'HypercubeRips.proposition_3_1_ideal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_1_ideal

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.faceRingRegularity_eq.{u_1} {n : ℕ} (k : Type u_1) [Field k] {S : Set (Finset
    (Point n))}
  (hS : IsLowerSet S) (h0 : ∅ ∈ S) : faceRingRegularity k S hS = leray k S
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.faceRingRegularity_eq

/--
info: 'HypercubeRips.faceRingRegularity_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.faceRingRegularity_eq

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lewNumber_le_kappa.{u_1} {α : Type u_1} (S : Set (Finset α)) : lewNumber S ≤
    kappa S
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lewNumber_le_kappa

/--
info: 'HypercubeRips.lewNumber_le_kappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lewNumber_le_kappa

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.Point.order_lt_iff {n : ℕ} {x y : Point n} : x < y ↔ ∃ (i : Fin n), (∀ j < i,
    x j = y j) ∧ x i < y i
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.Point.order_lt_iff

/--
info: 'HypercubeRips.Point.order_lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.Point.order_lt_iff

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_3_2_matching {n r : ℕ} {s : Finset (Fin n)} (hs : #s = r + 1) {z x y
    : Point n}
  (hx : x ∈ subcube s z) (hy : y ∈ subcube s z) : (farGraph n r).Adj x y ↔ y = Point.flip s x
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_3_2_matching

/--
info: 'HypercubeRips.theorem_3_2_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_3_2_matching

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_3_2_complex {n r : ℕ} {s : Finset (Fin n)} (hs : #s = r + 1) {z :
    Point n}
  {σ : Finset (Point n)} : σ ∈ rips (subcube s z) r ↔ σ ⊆ subcube s z ∧ ∀ x ∈ σ, Point.flip s x ∉
    σ
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_3_2_complex

/--
info: 'HypercubeRips.theorem_3_2_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_3_2_complex

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_3_2.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n) :
  2 ^ r ≤ inducedMatchingNumber (farGraph n r) ∧
    2 ^ r ≤ faceRingRegularity k (cubeRips n r) ⋯ ∧
      faceRingRegularity k (cubeRips n r) ⋯ = leray k (cubeRips n r) ∧
        leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
          collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_3_2

/--
info: 'HypercubeRips.theorem_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_3_2

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.two_pow_le_leray_of_subcube.{u_1} {n r : ℕ} (k : Type u_1) [CommRing k]
    [Nontrivial k]
  {Y : Finset (Point n)} {s : Finset (Fin n)} (hs : #s = r + 1) {z : Point n} (hY : subcube s z ⊆
    Y) :
  2 ^ r ≤ leray k (rips Y r)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.two_pow_le_leray_of_subcube

/--
info: 'HypercubeRips.two_pow_le_leray_of_subcube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.two_pow_le_leray_of_subcube

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_3_3.{u_1} {A : Type u_1} [DecidableEq A] {n m t : ℕ} (a b : Fin m →
    Fin n → A)
  (h : ∀ (i : Fin m), t + 1 ≤ hammingDist (a i) (b i)) (h' : ∀ (i j : Fin m), i ≠ j → hammingDist
    (a i) (b j) ≤ t) :
  m ≤ 2 ^ (t + 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_3_3

/--
info: 'HypercubeRips.theorem_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_3_3

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.corollary_3_4 {n r : ℕ} (h : r < n) : inducedMatchingNumber (farGraph n r) =
    2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.corollary_3_4

/--
info: 'HypercubeRips.corollary_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.corollary_3_4

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.corollary_3_5 {n r : ℕ} (V : Fin (2 ^ r + 1) → Set (Point n))
  (hV : ∀ (i : Fin (2 ^ r + 1)), (V i).Nonempty)
  (h :
    ∀ (v : Fin (2 ^ r + 1) → Point n),
      (∀ (i : Fin (2 ^ r + 1)), v i ∈ V i) → ∀ (i j : Fin (2 ^ r + 1)), hammingDist (v i) (v j) ≤
    r) :
  ∃ (i : Fin (2 ^ r + 1)), ∀ x ∈ V i, ∀ y ∈ V i, hammingDist x y ≤ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.corollary_3_5

/--
info: 'HypercubeRips.corollary_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.corollary_3_5

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.corollary_3_5_sharp {n r : ℕ} (h : r < n) :
  ∃ (V : Fin (2 ^ r) → Set (Point n)),
    (∀ (i : Fin (2 ^ r)), (V i).Nonempty) ∧
      Pairwise (Function.onFun Disjoint V) ∧
        (∀ (v : Fin (2 ^ r) → Point n),
            (∀ (i : Fin (2 ^ r)), v i ∈ V i) → ∀ (i j : Fin (2 ^ r)), hammingDist (v i) (v j) ≤
    r) ∧
          ∀ (i : Fin (2 ^ r)), ∃ x ∈ V i, ∃ y ∈ V i, r < hammingDist x y
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.corollary_3_5_sharp

/--
info: 'HypercubeRips.corollary_3_5_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.corollary_3_5_sharp

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_8.{u_1} (k : Type u_1) [CommRing k] (n r : ℕ) :
  inducedMatchingNumber (farGraph n r) ≤ inducedMatchingNumber (farGraph (n + 1) r) ∧
    leray k (cubeRips n r) ≤ leray k (cubeRips (n + 1) r) ∧
      collapsibilityNumber (cubeRips n r) ≤ collapsibilityNumber (cubeRips (n + 1) r) ∧
        thetaNumber (cubeRips n r) ≤ thetaNumber (cubeRips (n + 1) r) ∧
          lewNumber (cubeRips n r) ≤ lewNumber (cubeRips (n + 1) r) ∧
            cochordalCoverNumber (farGraph n r) ≤ cochordalCoverNumber (farGraph (n + 1) r)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_8

/--
info: 'HypercubeRips.proposition_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_8

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_8_consequence.{u_1} {n r : ℕ} (k : Type u_1) [Field k] {N : ℕ}
  (hθ : thetaNumber (cubeRips N r) ≤ 2 ^ r) (h : r < n) (hN : n ≤ N) :
  leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧ thetaNumber
    (cubeRips n r) = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_8_consequence

/--
info: 'HypercubeRips.proposition_3_8_consequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_8_consequence

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.link_cubeRips {n : ℕ} (r : ℕ) (v : Point n) :
  link (cubeRips n r) {v} = rips {x : Point n | x ≠ v ∧ hammingDist v x ≤ r} r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.link_cubeRips

/--
info: 'HypercubeRips.link_cubeRips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.link_cubeRips

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_9.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n) :
  (↑(2 ^ r - 1) ≤ leray k (rips (punctured n r) r) ∧
      leray k (rips (punctured n r) r) ≤ leray k (cubeRips n r) ∧
        leray k (cubeRips n r) ≤ leray k (rips (punctured n r) r) + 1) ∧
    ↑(2 ^ r - 1) ≤ thetaNumber (rips (punctured n r) r) ∧
      thetaNumber (rips (punctured n r) r) ≤ thetaNumber (cubeRips n r) ∧
        thetaNumber (cubeRips n r) ≤ thetaNumber (rips (punctured n r) r) + 1
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_9

/--
info: 'HypercubeRips.proposition_3_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_9

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_9_a.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n)
  (hP : thetaNumber (rips (punctured n r) r) = ↑(2 ^ r - 1)) :
  leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧ thetaNumber
    (cubeRips n r) = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_9_a

/--
info: 'HypercubeRips.proposition_3_9_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_9_a

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_3_9_b {n r : ℕ} (h : r < n) (hΔ : thetaNumber (cubeRips n r) = 2
    ^ r) :
  thetaNumber (rips (punctured n r) r) = ↑(2 ^ r - 1) ∨ thetaNumber (rips (punctured n r) r) = 2
    ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_3_9_b

/--
info: 'HypercubeRips.proposition_3_9_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_3_9_b

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_4_1.{u_1} {V : Type u_1} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    :
  thetaNumber (independentFaces G) ≤ lewNumber (independentFaces G) ∧ lewNumber (independentFaces
    G) ≤ mu G + 1
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_4_1

/--
info: 'HypercubeRips.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_4_1

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_4_1_matching.{u_1} {V : Type u_1} {G : SimpleGraph V} [Finite V]
    [DecidableEq V]
  (hG : ∀ (v : V), ∃! w : V, G.Adj v w) {m : ℕ} (hm : 1 ≤ m) (hcard : G.edgeSet.encard = ↑m) :
  thetaNumber (independentFaces G) = ↑m ∧ lewNumber (independentFaces G) = ↑m ∧ mu G + 1 = ↑m
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_4_1_matching

/--
info: 'HypercubeRips.lemma_4_1_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_4_1_matching

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_4_2.{u_1} {n : ℕ} (k : Type u_1) [Field k] (h : 2 ≤ n) :
  inducedMatchingNumber (farGraph n 1) = 2 ∧
    cochordalCoverNumber (farGraph n 1) = 2 ∧
      leray k (cubeRips n 1) = 2 ∧
        collapsibilityNumber (cubeRips n 1) = 2 ∧ thetaNumber (cubeRips n 1) = 2 ∧ lewNumber
    (cubeRips n 1) = 2
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_4_2

/--
info: 'HypercubeRips.proposition_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_4_2

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_4_3_le {n : ℕ} (Y : Finset (Point n)) : thetaNumber (rips Y 2) ≤ 4
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_4_3_le

/--
info: 'HypercubeRips.theorem_4_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_4_3_le

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_4_3.{u_1} {n : ℕ} (k : Type u_1) [Field k] (h : 3 ≤ n) :
  inducedMatchingNumber (farGraph n 2) = 4 ∧
    faceRingRegularity k (cubeRips n 2) ⋯ = 4 ∧
      leray k (cubeRips n 2) = 4 ∧
        collapsibilityNumber (cubeRips n 2) = 4 ∧ thetaNumber (cubeRips n 2) = 4 ∧ lewNumber
    (cubeRips n 2) = 4
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_4_3

/--
info: 'HypercubeRips.theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_4_3

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.isCochordalCover_pairGraph (r : ℕ) : IsCochordalCover (farGraph (r + 2) r)
    pairGraph
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.isCochordalCover_pairGraph

/--
info: 'HypercubeRips.isCochordalCover_pairGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.isCochordalCover_pairGraph

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_4_6.{u_1} (k : Type u_1) [Field k] (r : ℕ) :
  (inducedMatchingNumber (farGraph (r + 2) r) = 2 ^ r ∧ cochordalCoverNumber (farGraph (r + 2) r)
    = 2 ^ r) ∧
    faceRingRegularity k (cubeRips (r + 2) r) ⋯ = 2 ^ r ∧
      leray k (cubeRips (r + 2) r) = 2 ^ r ∧
        collapsibilityNumber (cubeRips (r + 2) r) = 2 ^ r ∧ thetaNumber (cubeRips (r + 2) r) = 2
    ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_4_6

/--
info: 'HypercubeRips.theorem_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_4_6

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.shukla_codimension_two (r : ℕ) : collapsibilityNumber (cubeRips (r + 2) r) =
    2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.shukla_codimension_two

/--
info: 'HypercubeRips.shukla_codimension_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.shukla_codimension_two

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_4_7.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n)
  (hc : r = 1 ∨ r = 2 ∨ n = r + 1 ∨ n = r + 2) :
  inducedMatchingNumber (SimpleGraph.induce (↑(punctured n r)) (farGraph n r)) = ↑(2 ^ r - 1) ∧
    leray k (rips (punctured n r) r) = ↑(2 ^ r - 1) ∧
      collapsibilityNumber (rips (punctured n r) r) = ↑(2 ^ r - 1) ∧ thetaNumber (rips (punctured
    n r) r) = ↑(2 ^ r - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_4_7

/--
info: 'HypercubeRips.lemma_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_4_7

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_1.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n)
  (hc : r = 1 ∨ r = 2 ∨ n = r + 1 ∨ n = r + 2) :
  faceRingRegularity k (cubeRips n r) ⋯ = 2 ^ r ∧
    leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧ thetaNumber
    (cubeRips n r) = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_1

/--
info: 'HypercubeRips.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_1

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_1_lew {n r : ℕ} (h : r < n) (hc : r = 1 ∨ r = 2 ∨ n = r + 1) :
    lewNumber (cubeRips n r) = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_1_lew

/--
info: 'HypercubeRips.theorem_1_1_lew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_1_lew

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_1_cochord {n r : ℕ} (h : r < n) (hc : r = 1 ∨ n = r + 1 ∨ n = r +
    2) :
  cochordalCoverNumber (farGraph n r) = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_1_cochord

/--
info: 'HypercubeRips.theorem_1_1_cochord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_1_cochord

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_5_4 {n r : ℕ} (h : r < n) {u : Point n} {A : Finset (Point n)} (hu : u
    ∉ A) (hA : #A ≤ 3)
  (hd : ∀ x ∈ insert u A, ∀ y ∈ insert u A, hammingDist x y ≤ r) :
  ∃ (z : Fin n → Bool), r < hammingDist z u ∧ ∀ a ∈ A, hammingDist z a ≤ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_5_4

/--
info: 'HypercubeRips.lemma_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_5_4

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_2.{u_1} {A : Type u_1} [DecidableEq A] {n m t : ℕ} (a b : Fin m →
    Fin n → A)
  (h : ∀ (i : Fin m), t + 1 ≤ hammingDist (a i) (b i)) (h' : ∀ (i j : Fin m), i < j → hammingDist
    (a i) (b j) ≤ t) :
  m ≤ 2 ^ (t + 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_2

/--
info: 'HypercubeRips.theorem_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_2

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_2_sharp.{u_1} {A : Type u_1} [DecidableEq A] [Nontrivial A] {n t :
    ℕ} (h : t < n) :
  ∃ (a : Fin (2 ^ (t + 1)) → Fin n → A) (b : Fin (2 ^ (t + 1)) → Fin n → A),
    (∀ (i : Fin (2 ^ (t + 1))), t + 1 ≤ hammingDist (a i) (b i)) ∧
      ∀ (i j : Fin (2 ^ (t + 1))), i ≠ j → hammingDist (a i) (b j) ≤ t
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_2_sharp

/--
info: 'HypercubeRips.theorem_5_2_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_2_sharp

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.hypothesisS (r : ℕ) : HypothesisS r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.hypothesisS

/--
info: 'HypercubeRips.hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_5_1 {n : ℕ} (Z : Finset (Point n)) (r d : ℕ) :
  lewNumber (rips Z r) ≤ ↑d ↔
    ∀ (k : ℕ) (v w : Fin k → Point n),
      (∀ (i : Fin k), v i ∈ Z ∧ w i ∈ Z) →
        (∀ (i j : Fin k), hammingDist (v i) (v j) ≤ r) →
          (∀ (i : Fin k), r + 1 ≤ hammingDist (w i) (v i)) →
            (∀ (i j : Fin k), j < i → hammingDist (w i) (v j) ≤ r) → k ≤ d
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_5_1

/--
info: 'HypercubeRips.lemma_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_5_1

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.conjecture_5_9_of_small {n r : ℕ} (h : r < n) (hc : r = 1 ∨ r = 2 ∨ n = r +
    1) {k : ℕ}
  (v w : Fin k → Point n) (h1 : ∀ (i j : Fin k), hammingDist (v i) (v j) ≤ r)
  (h2 : ∀ (i : Fin k), r + 1 ≤ hammingDist (w i) (v i)) (h3 : ∀ (i j : Fin k), j < i →
    hammingDist (w i) (v j) ≤ r) :
  k ≤ 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.conjecture_5_9_of_small

/--
info: 'HypercubeRips.conjecture_5_9_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.conjecture_5_9_of_small

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_3_of_hypothesisS.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r <
    n) (hS : HypothesisS r) :
  2 ^ r ≤ leray k (cubeRips n r) ∧
    leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
        thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧ lewNumber (cubeRips n r) ≤ 2 ^ (r
    + 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_3_of_hypothesisS

/--
info: 'HypercubeRips.theorem_5_3_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_3_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_3.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n) :
  2 ^ r ≤ leray k (cubeRips n r) ∧
    leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
        thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧ lewNumber (cubeRips n r) ≤ 2 ^ (r
    + 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_3

/--
info: 'HypercubeRips.theorem_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_3

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_5_5_of_hypothesisS {n r : ℕ} (h : r < n) (hS : HypothesisS r) {s : ℕ}
    (u y x : Fin s → Point n)
  (hσ : image u univ ∈ cubeRips n r)
  (hy : ∀ (l : Fin s), r + 1 ≤ hammingDist (y l) (u l) ∧ ∀ j < l, hammingDist (y l) (u j) ≤ r)
  (hx : ∀ (l : Fin s), r + 1 ≤ hammingDist (x l) (u l) ∧ ∀ j > l, hammingDist (x l) (u j) ≤ r) :
  lewNumber (link (cubeRips n r) (image u univ)) + 2 * ↑s ≤ 2 ^ (r + 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_5_5_of_hypothesisS

/--
info: 'HypercubeRips.lemma_5_5_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_5_5_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_5_5 {n r : ℕ} (h : r < n) {s : ℕ} (u y x : Fin s → Point n) (hσ : image
    u univ ∈ cubeRips n r)
  (hy : ∀ (l : Fin s), r + 1 ≤ hammingDist (y l) (u l) ∧ ∀ j < l, hammingDist (y l) (u j) ≤ r)
  (hx : ∀ (l : Fin s), r + 1 ≤ hammingDist (x l) (u l) ∧ ∀ j > l, hammingDist (x l) (u j) ≤ r) :
  lewNumber (link (cubeRips n r) (image u univ)) + 2 * ↑s ≤ 2 ^ (r + 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_5_5

/--
info: 'HypercubeRips.lemma_5_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_5_5

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_5_5_exists {n r : ℕ} (h : r < n) {s : ℕ} (hs : s ≤ 4) {u : Fin s →
    Point n}
  (hu : Function.Injective u) (hσ : image u univ ∈ cubeRips n r) :
  ∃ (y : Fin s → Point n) (x : Fin s → Point n),
    (∀ (l : Fin s), r + 1 ≤ hammingDist (y l) (u l) ∧ ∀ j < l, hammingDist (y l) (u j) ≤ r) ∧
      ∀ (l : Fin s), r + 1 ≤ hammingDist (x l) (u l) ∧ ∀ j > l, hammingDist (x l) (u j) ≤ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_5_5_exists

/--
info: 'HypercubeRips.lemma_5_5_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_5_5_exists

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_7_of_hypothesisS.{u_1} {n r : ℕ} (k : Type u_1) [CommRing k] (hr :
    2 ≤ r) (h : r < n)
  (hS : HypothesisS r) (Y : Finset (Point n)) :
  leray k (rips Y r) ≤ collapsibilityNumber (rips Y r) ∧
    collapsibilityNumber (rips Y r) ≤ thetaNumber (rips Y r) ∧
      thetaNumber (rips Y r) ≤ thetaNumber (cubeRips n r) ∧ thetaNumber (cubeRips n r) ≤ ↑(2 ^ (r
    + 1) - 4)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_7_of_hypothesisS

/--
info: 'HypercubeRips.theorem_5_7_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_7_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_7.{u_1} {n r : ℕ} (k : Type u_1) [CommRing k] (hr : 2 ≤ r) (h : r <
    n) (Y : Finset (Point n)) :
  leray k (rips Y r) ≤ collapsibilityNumber (rips Y r) ∧
    collapsibilityNumber (rips Y r) ≤ thetaNumber (rips Y r) ∧
      thetaNumber (rips Y r) ≤ thetaNumber (cubeRips n r) ∧ thetaNumber (cubeRips n r) ≤ ↑(2 ^ (r
    + 1) - 4)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_7

/--
info: 'HypercubeRips.theorem_5_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_7

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.corollary_5_8_a (n r : ℕ) :
  collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
    thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧ lewNumber (cubeRips n r) ≤ kappa
    (cubeRips n r)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.corollary_5_8_a

/--
info: 'HypercubeRips.corollary_5_8_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.corollary_5_8_a

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_4_a.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n) :
  2 ^ r = inducedMatchingNumber (farGraph n r) ∧
    inducedMatchingNumber (farGraph n r) ≤ leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
        collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
          thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧ lewNumber (cubeRips n r) ≤
    kappa (cubeRips n r)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_4_a

/--
info: 'HypercubeRips.theorem_1_4_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_4_a

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_4_b_of_hypothesisS {n r : ℕ} (hr : 2 ≤ r) (h : r < n) (hS :
    HypothesisS r) :
  lewNumber (cubeRips n r) ≤ min (kappa (cubeRips n r)) (2 ^ (r + 1)) ∧
    thetaNumber (cubeRips n r) ≤ upperBound n r ∧ upperBound n r ≤ ↑(2 ^ (r + 1) - 4)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_4_b_of_hypothesisS

/--
info: 'HypercubeRips.theorem_1_4_b_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_4_b_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_4_b {n r : ℕ} (hr : 2 ≤ r) (h : r < n) :
  lewNumber (cubeRips n r) ≤ min (kappa (cubeRips n r)) (2 ^ (r + 1)) ∧
    thetaNumber (cubeRips n r) ≤ upperBound n r ∧ upperBound n r ≤ ↑(2 ^ (r + 1) - 4)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_4_b

/--
info: 'HypercubeRips.theorem_1_4_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_4_b

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_2_7.{u} {α : Type u} [DecidableEq α] {S : Set (Finset α)} (hS :
    IsLowerSet S) (h0 : ∅ ∈ S) {d : ℕ}
  (hd : 1 ≤ d) (h : thetaNumber S ≤ ↑d) : HasHomotopyDimLE S hS (d - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_2_7

/--
info: 'HypercubeRips.lemma_2_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_2_7

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_2_homotopy.{u} {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G
    ≠ ⊥) :
  ∃ (d : ℕ),
    1 ≤ d ∧
      ↑d = min (lewNumber (independentFaces G)) (cochordalCoverNumber G) ∧
        HasHomotopyDimLE (independentFaces G) ⋯ (d - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_2_homotopy

/--
info: 'HypercubeRips.theorem_1_2_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_2_homotopy

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_4_3_homotopy {n : ℕ} (Y : Finset (Point n)) : HasHomotopyDimLE (rips
    Y 2) ⋯ 3
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_4_3_homotopy

/--
info: 'HypercubeRips.theorem_4_3_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_4_3_homotopy

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_4_6_homotopy (r : ℕ) : HasHomotopyDimLE (cubeRips (r + 2) r) ⋯ (2 ^ r
    - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_4_6_homotopy

/--
info: 'HypercubeRips.theorem_4_6_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_4_6_homotopy

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_3_i {n r : ℕ} (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) (Y
    : Finset (Point n)) :
  HasHomotopyDimLE (rips Y r) ⋯ (2 ^ r - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_3_i

/--
info: 'HypercubeRips.theorem_1_3_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_3_i

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_3_homotopy_of_hypothesisS {n r : ℕ} (h : r < n) (hS : HypothesisS
    r) (Y : Finset (Point n)) :
  HasHomotopyDimLE (rips Y r) ⋯ (2 ^ (r + 1) - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_3_homotopy_of_hypothesisS

/--
info: 'HypercubeRips.theorem_5_3_homotopy_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_3_homotopy_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_3_homotopy {n r : ℕ} (h : r < n) (Y : Finset (Point n)) :
  HasHomotopyDimLE (rips Y r) ⋯ (2 ^ (r + 1) - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_3_homotopy

/--
info: 'HypercubeRips.theorem_5_3_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_3_homotopy

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_7_homotopy_of_hypothesisS {n r : ℕ} (hr : 2 ≤ r) (h : r < n) (hS :
    HypothesisS r)
  (Y : Finset (Point n)) : HasHomotopyDimLE (rips Y r) ⋯ (2 ^ (r + 1) - 5)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_7_homotopy_of_hypothesisS

/--
info: 'HypercubeRips.theorem_5_7_homotopy_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_7_homotopy_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_5_7_homotopy {n r : ℕ} (hr : 2 ≤ r) (h : r < n) (Y : Finset (Point
    n)) :
  HasHomotopyDimLE (rips Y r) ⋯ (2 ^ (r + 1) - 5)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_5_7_homotopy

/--
info: 'HypercubeRips.theorem_5_7_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_5_7_homotopy

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_2_a_homotopy (n r : ℕ) (Y : Finset (Point n)) :
  ∃ (d : ℕ), 1 ≤ d ∧ ↑d = kappa (cubeRips n r) ∧ HasHomotopyDimLE (rips Y r) ⋯ (d - 1)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_2_a_homotopy

/--
info: 'HypercubeRips.theorem_6_2_a_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_2_a_homotopy

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.lemma_2_7_homology.{u_1} {α : Type u_1} [LinearOrder α] {S : Set (Finset α)}
    (hS : IsLowerSet S) {d : ℕ}
  (hd : 1 ≤ d) (h : thetaNumber S ≤ ↑d) :
  (∀ (i : ℕ), d ≤ i → Subsingleton (SetChain.RedHom ℤ S i)) ∧
    Module.Finite ℤ (SetChain.RedHom ℤ S (d - 1)) ∧ Module.Free ℤ (SetChain.RedHom ℤ S (d - 1))
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.lemma_2_7_homology

/--
info: 'HypercubeRips.lemma_2_7_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.lemma_2_7_homology

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_6_1_retraction {n r : ℕ} (s : Finset (Fin n)) (z : Point n) {Y :
    Finset (Point n)} :
  (∀ σ ∈ rips Y r, image (proj s z) σ ∈ rips (subcube s z) r) ∧ ∀ x ∈ subcube s z, proj s z x = x
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_6_1_retraction

/--
info: 'HypercubeRips.proposition_6_1_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_6_1_retraction

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.proposition_6_1 {n r : ℕ} {s : Finset (Fin n)} (hs : #s = r + 1) {z : Point
    n} {Y : Finset (Point n)}
  (hY : subcube s z ⊆ Y) :
  (∀ (d : ℕ),
      ∃ (p : redHomology (rips Y r) d →ₗ[ℤ] redHomology (rips (subcube s z) r) d),
        p ∘ₗ redHomologyMap ⋯ d = LinearMap.id) ∧
    ∃ (i : ℤ →ₗ[ℤ] redHomology (rips Y r) (2 ^ r - 1)) (p : redHomology (rips Y r) (2 ^ r - 1)
    →ₗ[ℤ] ℤ),
      p ∘ₗ i = LinearMap.id
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.proposition_6_1

/--
info: 'HypercubeRips.proposition_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.proposition_6_1

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_2_a_of_hypothesisS.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r
    < n) (hS : HypothesisS r)
  (Y : Finset (Point n)) {d : ℕ} (hd : kappa (cubeRips n r) ≤ ↑d ∨ 2 ≤ r ∧ 2 ^ (r + 1) - 4 ≤ d) :
  (∀ (i : ℕ), d ≤ i → Subsingleton (redHomology (rips Y r) i)) ∧ faceRingRegularity k (rips Y r)
    ⋯ ≤ ↑d
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_2_a_of_hypothesisS

/--
info: 'HypercubeRips.theorem_6_2_a_of_hypothesisS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_2_a_of_hypothesisS

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_2_a.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (h : r < n) (Y :
    Finset (Point n)) {d : ℕ}
  (hd : kappa (cubeRips n r) ≤ ↑d ∨ 2 ≤ r ∧ 2 ^ (r + 1) - 4 ≤ d) :
  (∀ (i : ℕ), d ≤ i → Subsingleton (redHomology (rips Y r) i)) ∧ faceRingRegularity k (rips Y r)
    ⋯ ≤ ↑d
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_2_a

/--
info: 'HypercubeRips.theorem_6_2_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_2_a

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_2_c_of_collapsibilityNumber.{u_1} {n r : ℕ} (k : Type u_1) [Field
    k] (h : r < n)
  (hc : collapsibilityNumber (cubeRips n r) = 2 ^ r) :
  Nontrivial (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
    Module.Finite ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      Module.Free ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
        (∀ (i : ℕ), 2 ^ r ≤ i → Subsingleton (redHomology (cubeRips n r) i)) ∧
          faceRingRegularity k (cubeRips n r) ⋯ = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_2_c_of_collapsibilityNumber

/--
info: 'HypercubeRips.theorem_6_2_c_of_collapsibilityNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_2_c_of_collapsibilityNumber

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_1_3_ii.{u_1} {n r : ℕ} (k : Type u_1) [Field k] (hr : 1 ≤ r) (h : r <
    n)
  (hc : r ≤ 2 ∨ n ≤ r + 2) :
  Nontrivial (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
    Module.Finite ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      Module.Free ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
        (∀ (i : ℕ), 2 ^ r ≤ i → Subsingleton (redHomology (cubeRips n r) i)) ∧
          faceRingRegularity k (cubeRips n r) ⋯ = 2 ^ r
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_1_3_ii

/--
info: 'HypercubeRips.theorem_1_3_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_1_3_ii

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_2_c_scale_three.{u_1} {n : ℕ} (k : Type u_1) [Field k] (h : 3 < n) :
  Nontrivial (redHomology (cubeRips n 3) 7) ∧
    (∀ (i : ℕ), 12 ≤ i → Subsingleton (redHomology (cubeRips n 3) i)) ∧
      8 ≤ faceRingRegularity k (cubeRips n 3) ⋯ ∧ faceRingRegularity k (cubeRips n 3) ⋯ ≤ 12
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_2_c_scale_three

/--
info: 'HypercubeRips.theorem_6_2_c_scale_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_2_c_scale_three

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_3_a {n r : ℕ} (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) {Y'
    Y : Finset (Point n)}
  (hY : Y' ⊆ Y) :
  (∃ (p : redHomology (rips Y r) (2 ^ r - 1) →ₗ[ℤ] redHomology (rips Y' r) (2 ^ r - 1)),
      p ∘ₗ redHomologyMap ⋯ (2 ^ r - 1) = LinearMap.id) ∧
    Module.Finite ℤ (redHomology (rips Y r) (2 ^ r - 1) ⧸ (redHomologyMap ⋯ (2 ^ r - 1)).range) ∧
      Module.Free ℤ (redHomology (rips Y r) (2 ^ r - 1) ⧸ (redHomologyMap ⋯ (2 ^ r - 1)).range)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_3_a

/--
info: 'HypercubeRips.theorem_6_3_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_3_a

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_3_b {n r : ℕ} (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) {Y'
    Y : Finset (Point n)}
  (hY : Y' ⊆ Y) (hY' : Nontrivial (redHomology (rips Y' r) (2 ^ r - 1))) :
  Nontrivial (redHomology (rips Y r) (2 ^ r - 1)) ∧ ∀ (i : ℕ), 2 ^ r ≤ i → Subsingleton
    (redHomology (rips Y r) i)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_3_b

/--
info: 'HypercubeRips.theorem_6_3_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_3_b

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.not_isSheddingVertex {n r : ℕ} (hr : 2 ≤ r) (hn : r + 2 ≤ n) (v : Point n) :
  ¬IsSheddingVertex (cubeRips n r) v
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.not_isSheddingVertex

/--
info: 'HypercubeRips.not_isSheddingVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.not_isSheddingVertex

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.maximal_subcube {n r : ℕ} {s : Finset (Fin n)} (hs : #s = r) (z : Point n) :
  Maximal (fun (x : Finset (Point n)) => x ∈ cubeRips n r) (subcube s z)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.maximal_subcube

/--
info: 'HypercubeRips.maximal_subcube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.maximal_subcube

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.exists_two_pow_lt_card {n r : ℕ} (hr : 2 ≤ r) (hn : r + 2 ≤ n) : ∃ σ ∈
    cubeRips n r, 2 ^ r < #σ
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.exists_two_pow_lt_card

/--
info: 'HypercubeRips.exists_two_pow_lt_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.exists_two_pow_lt_card

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_4.{u} {n r : ℕ} (hr : 1 ≤ r) (h : r < n) :
  [Leray.IsVertexDecomposable (cubeRips n r), ∀ (k : Type u) [inst : Field k],
    IsCohenMacaulayOver k (cubeRips n r) ⋯,
      ∃ (k : Type u) (x : Field k), IsCohenMacaulayOver k (cubeRips n r) ⋯, IsPure (cubeRips n r),
      r = 1 ∨ n = r + 1].TFAE
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_4

/--
info: 'HypercubeRips.theorem_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_4

set_option pp.funBinderTypes true in
/--
info: HypercubeRips.theorem_6_4_depth.{u} {n r : ℕ} (hr : 1 ≤ r) (h : r < n) (k : Type u) [Field
    k] :
  2 ≤ faceRingDepth k (cubeRips n r) ⋯ ∧
    faceRingDepth k (cubeRips n r) ⋯ ≤ ↑(2 ^ r) ∧
      ↑(2 ^ n - 2 ^ r) ≤ faceRingProjDim k (cubeRips n r) ⋯ ∧
        (r = 1 ∨ n = r + 1 → faceRingDepth k (cubeRips n r) ⋯ = ↑(2 ^ r))
-/
#guard_msgs (whitespace := lax) in
#check HypercubeRips.theorem_6_4_depth

/--
info: 'HypercubeRips.theorem_6_4_depth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeRips.theorem_6_4_depth

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaNumber_le_max.{u_1} {α : Type u_1} {S : Set (Finset α)} [DecidableEq α]
    (hS : IsLowerSet S) {v : α}
  (hv : {v} ∈ S) : thetaNumber S ≤ max (thetaNumber (vertexDeletion S v)) (1 + thetaNumber (link
    S {v}))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_le_max

/--
info: 'TopComb.Leray.thetaNumber_le_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_le_max

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.collapsibilityNumber_le_thetaNumber.{u_1} {α : Type u_1} {S : Set (Finset α)}
    [DecidableEq α]
  (hS : IsLowerSet S) : collapsibilityNumber S ≤ thetaNumber S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.collapsibilityNumber_le_thetaNumber

/--
info: 'TopComb.Leray.collapsibilityNumber_le_thetaNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.collapsibilityNumber_le_thetaNumber

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaNumber_le_lewNumber.{u_1} {α : Type u_1} {S : Set (Finset α)}
    [DecidableEq α] (hS : IsLowerSet S)
  (hfin : S.Finite) (h0 : ∅ ∈ S) : thetaNumber S ≤ lewNumber S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_le_lewNumber

/--
info: 'TopComb.Leray.thetaNumber_le_lewNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_le_lewNumber

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.lerayNumber_le_collapsibilityNumber.{u_1, u_2} {α : Type u_1} [LinearOrder α]
    (R : Type u_2) [CommRing R]
  {S : Set (Finset α)} (hS : IsLowerSet S) : lerayNumber R S ≤ collapsibilityNumber S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.lerayNumber_le_collapsibilityNumber

/--
info: 'TopComb.Leray.lerayNumber_le_collapsibilityNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_le_collapsibilityNumber

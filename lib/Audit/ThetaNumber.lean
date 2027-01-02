module

import TopComb.Leray.ThetaNumber
import TopComb.Leray.ThetaIntersection
import TopComb.Leray.ThetaRelabel
import TopComb.Leray.ThetaIteratedLinks
import TopComb.Leray.LerayVertexLinks
import TopComb.Leray.LewNumber
import TopComb.Leray.CrossPolytope
import TopComb.Combinatorics.CochordalCover
import TopComb.Combinatorics.InducedMatching

/-! Guards the theta-number of Bıyıkoğlu and Civan, Lew's invariant, co-chordal covers and induced
matchings. -/

open TopComb TopComb.Leray Finset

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
info: TopComb.Leray.thetaNumber_simplex.{u_1} {α : Type u_1} [DecidableEq α] (τ : Finset α) :
  thetaNumber {ρ : Finset α | ρ ⊆ τ} = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_simplex

/--
info: 'TopComb.Leray.thetaNumber_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_simplex

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaNumber_empty.{u_1} {α : Type u_1} [DecidableEq α] : thetaNumber ∅ = ⊤
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_empty

/--
info: 'TopComb.Leray.thetaNumber_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_empty

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaNumber_eq_iInf.{u_1} {α : Type u_1} {S : Set (Finset α)} [DecidableEq α]
  (hS : ∀ (τ : Finset α), S ≠ {ρ : Finset α | ρ ⊆ τ}) :
  thetaNumber S =
    ⨅ (v : α), ⨅ (_ : {v} ∈ S ∧ ¬IsConePoint S v), max (thetaNumber (vertexDeletion S v)) (1 +
    thetaNumber (link S {v}))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_eq_iInf

/--
info: 'TopComb.Leray.thetaNumber_eq_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_eq_iInf

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.cone.{u_1} {α : Type u_1} {T : Set (Finset α)} {d : ℕ} [DecidableEq
    α] (h : ThetaLE d T) {v : α}
  (hT : ∀ s ∈ T, v ∉ s) : ThetaLE d {s : Finset α | s.erase v ∈ T}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.cone

/--
info: 'TopComb.Leray.ThetaLE.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.cone

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.of_vertex.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ}
    [DecidableEq α] {k : ℕ}
  (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) (hkd : k + 1 ≤ d) (hdel : ThetaLE d (vertexDeletion
    S v))
  (hlk : ThetaLE k (link S {v})) : ThetaLE d S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.of_vertex

/--
info: 'TopComb.Leray.ThetaLE.of_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.of_vertex

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.induced.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ}
    [DecidableEq α] (hS : IsLowerSet S)
  (h : ThetaLE d S) (W : Finset α) : ThetaLE d (induced S W)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.induced

/--
info: 'TopComb.Leray.ThetaLE.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.induced

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.comap.{u_1, u_2} {α : Type u_1} {S : Set (Finset α)} {d : ℕ}
    [DecidableEq α] {β : Type u_2}
  [DecidableEq β] {f : β → α} (hf : Function.Injective f) (hS : IsLowerSet S) (h : ThetaLE d S) :
  ThetaLE d {s : Finset β | image f s ∈ S}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.comap

/--
info: 'TopComb.Leray.ThetaLE.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.comap

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.link.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ} [DecidableEq
    α] (hS : IsLowerSet S)
  (h : ThetaLE d S) {v : α} (hv : {v} ∈ S) : ThetaLE d (link S {v})
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.link

/--
info: 'TopComb.Leray.ThetaLE.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.link

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.isCollapsible.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ}
    [DecidableEq α]
  (hS : IsLowerSet S) (h : ThetaLE d S) : IsCollapsible d S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.isCollapsible

/--
info: 'TopComb.Leray.ThetaLE.isCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.isCollapsible

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaLE_of_forall_link.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ}
    [DecidableEq α]
  (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S) (h : ∀ (v : α), {v} ∈ S → ThetaLE d (link S
    {v})) :
  ThetaLE (d + 1) S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaLE_of_forall_link

/--
info: 'TopComb.Leray.thetaLE_of_forall_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaLE_of_forall_link

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaLE_of_card_le.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ}
    [DecidableEq α] (hS : IsLowerSet S)
  (hfin : S.Finite) (h0 : ∅ ∈ S) (h : ∀ s ∈ S, #s ≤ d) : ThetaLE d S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaLE_of_card_le

/--
info: 'TopComb.Leray.thetaLE_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaLE_of_card_le

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.inter.{u_1} {α : Type u_1} [DecidableEq α] {S T : Set (Finset α)} {a
    b : ℕ} (hS : IsLowerSet S)
  (hT : IsLowerSet T) (h : ThetaLE a S) (h' : ThetaLE b T) : ThetaLE (a + b) (S ∩ T)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.inter

/--
info: 'TopComb.Leray.ThetaLE.inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.inter

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaNumber_iInter_le_sum.{u_1, u_2} {α : Type u_1} [DecidableEq α] {ι : Type
    u_2} [Fintype ι]
  [Nonempty ι] (S : ι → Set (Finset α)) (hS : ∀ (j : ι), IsLowerSet (S j)) :
  thetaNumber (⋂ (j : ι), S j) ≤ ∑ j : ι, thetaNumber (S j)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_iInter_le_sum

/--
info: 'TopComb.Leray.thetaNumber_iInter_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_iInter_le_sum

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.image.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq α]
    [DecidableEq β]
  {S : Set (Finset α)} {d : ℕ} {f : α → β} (hf : Function.Injective f) (h : ThetaLE d S) :
    ThetaLE d (image f '' S)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.image

/--
info: 'TopComb.Leray.ThetaLE.image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.image

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaNumber_image.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq α]
    [DecidableEq β]
  {S : Set (Finset α)} {f : α → β} (hf : Function.Injective f) (hS : IsLowerSet S) :
  thetaNumber (image f '' S) = thetaNumber S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaNumber_image

/--
info: 'TopComb.Leray.thetaNumber_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaNumber_image

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.of_forall_card_eq.{u_1} {α : Type u_1} [DecidableEq α] {S : Set
    (Finset α)} (hS : IsLowerSet S)
  (hfin : S.Finite) (h0 : ∅ ∈ S) {s d : ℕ}
  (h1 : ∀ τ ∈ S, #τ < s → (∃ (ρ : Finset α), link S τ = {σ : Finset α | σ ⊆ ρ}) → #τ ≤ d)
  (h2 : ∀ σ ∈ S, #σ = s → ∃ (k : ℕ), s + k ≤ d ∧ ThetaLE k (link S σ)) : ThetaLE d S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.of_forall_card_eq

/--
info: 'TopComb.Leray.ThetaLE.of_forall_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.of_forall_card_eq

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.ThetaLE.of_deletionSequence.{u_1} {α : Type u_1} [DecidableEq α] {m d : ℕ} {X
    : ℕ → Set (Finset α)}
  {v : ℕ → α} (hX : IsLowerSet (X 0)) (hv : ∀ i < m, {v i} ∈ X i)
  (hdel : ∀ i < m, X (i + 1) = vertexDeletion (X i) (v i)) (hlk : ∀ i < m, ThetaLE d (link (X i)
    {v i}))
  (hm : ThetaLE (d + 1) (X m)) : ThetaLE (d + 1) (X 0)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.ThetaLE.of_deletionSequence

/--
info: 'TopComb.Leray.ThetaLE.of_deletionSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ThetaLE.of_deletionSequence

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsLeray.of_forall_link.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type
    u_2} [CommRing R]
  {S : Set (Finset α)} {d : ℕ} (hS : IsLowerSet S) (h : ∀ (v : α), {v} ∈ S → IsLeray R d (link S
    {v})) :
  IsLeray R (d + 1) S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsLeray.of_forall_link

/--
info: 'TopComb.Leray.IsLeray.of_forall_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.of_forall_link

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.lerayNumber_le_add_one_of_forall_link.{u_1, u_2} {α : Type u_1} [LinearOrder
    α] {R : Type u_2}
  [CommRing R] {S : Set (Finset α)} (hS : IsLowerSet S) {c : ℕ∞}
  (h : ∀ (v : α), {v} ∈ S → lerayNumber R (link S {v}) ≤ c) : lerayNumber R S ≤ c + 1
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.lerayNumber_le_add_one_of_forall_link

/--
info: 'TopComb.Leray.lerayNumber_le_add_one_of_forall_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_le_add_one_of_forall_link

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
info: TopComb.Leray.lewNumber_le_of_card_le.{u_1} {α : Type u_1} {S : Set (Finset α)} {d : ℕ} (h
    : ∀ s ∈ S, #s ≤ d) :
  lewNumber S ≤ ↑d
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.lewNumber_le_of_card_le

/--
info: 'TopComb.Leray.lewNumber_le_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lewNumber_le_of_card_le

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.collapsibilityNumber_le_lewNumber.{u_1} {α : Type u_1} {S : Set (Finset α)}
    (hS : IsLowerSet S)
  (hfin : S.Finite) : collapsibilityNumber S ≤ lewNumber S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.collapsibilityNumber_le_lewNumber

/--
info: 'TopComb.Leray.collapsibilityNumber_le_lewNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.collapsibilityNumber_le_lewNumber

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.thetaLE_of_isExclusionSequence_le.{u_1} {α : Type u_1} {S : Set (Finset α)}
    {d : ℕ} [DecidableEq α]
  (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S)
  (h : ∀ (k : ℕ) (v : Fin k → α) (τ : Fin (k + 1) → Finset α), IsExclusionSequence S v τ → k ≤ d)
    : ThetaLE d S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.thetaLE_of_isExclusionSequence_le

/--
info: 'TopComb.Leray.thetaLE_of_isExclusionSequence_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.thetaLE_of_isExclusionSequence_le

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.exists_isExclusionSequence_induced_iff.{u_2} {V : Type u_2} (G : SimpleGraph
    V) (Z : Finset V) {k : ℕ} :
  (∃ (v : Fin k → V) (τ : Fin (k + 1) → Finset V), IsExclusionSequence (induced (independentFaces
    G) Z) v τ) ↔
    ∃ (p : Fin k → V) (q : Fin k → V),
      (∀ (i : Fin k), p i ∈ Z ∧ q i ∈ Z) ∧
        Function.Injective p ∧
          (∀ (i j : Fin k), ¬G.Adj (p i) (p j)) ∧
            (∀ (i : Fin k), G.Adj (p i) (q i)) ∧ ∀ (i j : Fin k), j < i → ¬G.Adj (p j) (q i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_isExclusionSequence_induced_iff

/--
info: 'TopComb.Leray.exists_isExclusionSequence_induced_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isExclusionSequence_induced_iff

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.exists_isExclusionSequence_independentFaces_iff.{u_2} {V : Type u_2} (G :
    SimpleGraph V) [Finite V]
  {k : ℕ} :
  (∃ (v : Fin k → V) (τ : Fin (k + 1) → Finset V), IsExclusionSequence (independentFaces G) v τ) ↔
    ∃ (p : Fin k → V) (q : Fin k → V),
      Function.Injective p ∧
        (∀ (i j : Fin k), ¬G.Adj (p i) (p j)) ∧
          (∀ (i : Fin k), G.Adj (p i) (q i)) ∧ ∀ (i j : Fin k), j < i → ¬G.Adj (p j) (q i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_isExclusionSequence_independentFaces_iff

/--
info: 'TopComb.Leray.exists_isExclusionSequence_independentFaces_iff' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isExclusionSequence_independentFaces_iff

set_option pp.funBinderTypes true in
/--
info: structure TopComb.Leray.PairsDisjoint.{u_1} {α : Type u_1} (a b : ℕ → α) (m : ℕ) : Prop
number of parameters: 4
fields:
  TopComb.Leray.PairsDisjoint.ne : ∀ i < m, a i ≠ b i
  TopComb.Leray.PairsDisjoint.left : ∀ i < m, ∀ j < m, i ≠ j → a i ≠ a j
  TopComb.Leray.PairsDisjoint.right : ∀ i < m, ∀ j < m, i ≠ j → b i ≠ b j
  TopComb.Leray.PairsDisjoint.cross : ∀ i < m, ∀ j < m, i ≠ j → a i ≠ b j
constructor:
  TopComb.Leray.PairsDisjoint.mk.{u_1} {α : Type u_1} {a b : ℕ → α} {m : ℕ} (ne : ∀ i < m, a i ≠
    b i)
    (left : ∀ i < m, ∀ j < m, i ≠ j → a i ≠ a j) (right : ∀ i < m, ∀ j < m, i ≠ j → b i ≠ b j)
    (cross : ∀ i < m, ∀ j < m, i ≠ j → a i ≠ b j) : PairsDisjoint a b m
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.PairsDisjoint

/--
info: 'TopComb.Leray.PairsDisjoint' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.PairsDisjoint

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsPartialTransversal.{u_1} : {α : Type u_1} → (ℕ → α) → (ℕ → α) → ℕ →
    Finset α → Prop :=
fun {α : Type u_1} (a b : ℕ → α) (k : ℕ) (s : Finset α) =>
  (∀ x ∈ s, ∃ i < k, x = a i ∨ x = b i) ∧ ∀ i < k, ¬(a i ∈ s ∧ b i ∈ s)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsPartialTransversal

/--
info: 'TopComb.Leray.IsPartialTransversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsPartialTransversal

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.le_lerayNumber_of_crossPolytope.{u_1, u_2} {α : Type u_1} [LinearOrder α] (R
    : Type u_2) [CommRing R]
  {a b : ℕ → α} {m : ℕ} {S : Set (Finset α)} [Nontrivial R] (hS : IsLowerSet S) (h :
    PairsDisjoint a b m)
  (hmem : ∀ (s : Finset α), IsPartialTransversal a b m s → s ∈ S) (hnot : ∀ i < m, {a i, b i} ∉
    S) :
  ↑m ≤ lerayNumber R S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.le_lerayNumber_of_crossPolytope

/--
info: 'TopComb.Leray.le_lerayNumber_of_crossPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.le_lerayNumber_of_crossPolytope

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
info: TopComb.isChordal_iff_forall_exists.{u_1} {V : Type u_1} {G : SimpleGraph V} :
  MonomialIdeals.IsChordal G ↔ ∀ (W : Finset V), W.Nonempty → ∃ z ∈ W, G.IsClique {x : V | x ∈ W
    ∧ G.Adj z x}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.isChordal_iff_forall_exists

/--
info: 'TopComb.isChordal_iff_forall_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isChordal_iff_forall_exists

set_option pp.funBinderTypes true in
/--
info: TopComb.isCochordal_iff.{u_1} {V : Type u_1} {G : SimpleGraph V} :
  IsCochordal G ↔ ∀ (W : Finset V), W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj z x → ¬G.Adj z
    y → ¬G.Adj x y
-/
#guard_msgs (whitespace := lax) in
#check TopComb.isCochordal_iff

/--
info: 'TopComb.isCochordal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCochordal_iff

set_option pp.funBinderTypes true in
/--
info: TopComb.isCochordal_sup_of_isClique.{u_1} {V : Type u_1} {G : SimpleGraph V} {K : Set V}
    (hK : G.IsClique K)
  {F P : SimpleGraph V} (hF : IsCochordal (SimpleGraph.induce Kᶜ F))
  (h : ∀ c ∈ K, ∀ (x y : V), F.Adj x y → G.Adj c x ∨ G.Adj c y)
  (hP : ∀ (x y : V), P.Adj x y ↔ F.Adj x y ∨ G.Adj x y ∧ (x ∈ K ∨ y ∈ K)) : IsCochordal P
-/
#guard_msgs (whitespace := lax) in
#check TopComb.isCochordal_sup_of_isClique

/--
info: 'TopComb.isCochordal_sup_of_isClique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCochordal_sup_of_isClique

set_option pp.funBinderTypes true in
/--
info: TopComb.IsCochordal.thetaLE_one.{u_1} {V : Type u_1} {G : SimpleGraph V} [DecidableEq V]
    [Finite V]
  (h : IsCochordal G) : ThetaLE 1 (independentFaces G)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.IsCochordal.thetaLE_one

/--
info: 'TopComb.IsCochordal.thetaLE_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCochordal.thetaLE_one

set_option pp.funBinderTypes true in
/--
info: TopComb.thetaNumber_le_cochordalCoverNumber.{u_1} {V : Type u_1} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) :
  thetaNumber (independentFaces G) ≤ cochordalCoverNumber G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.thetaNumber_le_cochordalCoverNumber

/--
info: 'TopComb.thetaNumber_le_cochordalCoverNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thetaNumber_le_cochordalCoverNumber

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
info: TopComb.le_inducedMatchingNumber_iff.{u_1} {V : Type u_1} {G : SimpleGraph V} {m : ℕ} :
  ↑m ≤ inducedMatchingNumber G ↔
    ∃ (a : Fin m → V) (b : Fin m → V),
      (∀ (i : Fin m), G.Adj (a i) (b i)) ∧
        ∀ (i j : Fin m), i ≠ j → ¬G.Adj (a i) (a j) ∧ ¬G.Adj (a i) (b j) ∧ ¬G.Adj (b i) (b j)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.le_inducedMatchingNumber_iff

/--
info: 'TopComb.le_inducedMatchingNumber_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_inducedMatchingNumber_iff

set_option pp.funBinderTypes true in
/--
info: TopComb.inducedMatchingNumber_comap_le.{u_1, u_2} {V : Type u_1} {W : Type u_2} (G :
    SimpleGraph V) (f : W → V) :
  inducedMatchingNumber (SimpleGraph.comap f G) ≤ inducedMatchingNumber G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.inducedMatchingNumber_comap_le

/--
info: 'TopComb.inducedMatchingNumber_comap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedMatchingNumber_comap_le

set_option pp.funBinderTypes true in
/--
info: TopComb.le_lerayNumber_of_isInducedMatching.{u_1, u_2} {V : Type u_1} {G : SimpleGraph V}
    [LinearOrder V] (R : Type u_2)
  [CommRing R] [Nontrivial R] {S : Set (Finset V)} (hS : IsLowerSet S) {m : ℕ} {a b : Fin m → V}
  (hab : ∀ (i : Fin m), G.Adj (a i) (b i))
  (h : ∀ (i j : Fin m), i ≠ j → ¬G.Adj (a i) (a j) ∧ ¬G.Adj (a i) (b j) ∧ ¬G.Adj (b i) (b j))
  (hmem : ∀ (s : Finset V), (∀ x ∈ s, ∃ (i : Fin m), x = a i ∨ x = b i) → s ∈ independentFaces G
    → s ∈ S)
  (hnot : ∀ (i : Fin m), {a i, b i} ∉ S) : ↑m ≤ lerayNumber R S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.le_lerayNumber_of_isInducedMatching

/--
info: 'TopComb.le_lerayNumber_of_isInducedMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_lerayNumber_of_isInducedMatching

set_option pp.funBinderTypes true in
/--
info: TopComb.inducedMatchingNumber_le_lerayNumber.{u_1, u_2} {V : Type u_1} [LinearOrder V] (R :
    Type u_2) [CommRing R]
  [Nontrivial R] (G : SimpleGraph V) : inducedMatchingNumber G ≤ lerayNumber R (independentFaces
    G)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.inducedMatchingNumber_le_lerayNumber

/--
info: 'TopComb.inducedMatchingNumber_le_lerayNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedMatchingNumber_le_lerayNumber

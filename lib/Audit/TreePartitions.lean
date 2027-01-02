module

import TopComb.TreePartitions.RootedOrder
import TopComb.TreePartitions.CommonWeights
import TopComb.TreePartitions.RainbowOrder
import TopComb.TreePartitions.TreeOrder
import TopComb.TreePartitions.RainbowPartition
import TopComb.TreePartitions.OrientedTrees
import TopComb.TreePartitions.ConnectedPartitions
import TopComb.TreePartitions.Packing
import TopComb.TreePartitions.ComponentPartition

/-! # Statements and axioms: partitions of trees

The statements of the principal results on inward partitions, rainbow partitions and packings of
trees, the definitions in them, and the axioms of each. From the formalization of
arXiv:2609.38628. -/

/--
info: def TopComb.TreePartitions.IsTreeOrder.{u_2} : (V : Type u_2) → [PartialOrder V] → Prop :=
fun (V : Type u_2) [PartialOrder V] => ∀ ⦃x y z : V⦄, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsTreeOrder

/--
info: 'TopComb.TreePartitions.IsTreeOrder' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder

/--
info: structure TopComb.TreePartitions.IsSubtree.{u_1} {V : Type u_1} [PartialOrder V] (s : V) (U
    : Finset V) : Prop
number of parameters: 4
fields:
  TopComb.TreePartitions.IsSubtree.top_mem : s ∈ U
  TopComb.TreePartitions.IsSubtree.le_top : ∀ x ∈ U, x ≤ s
  TopComb.TreePartitions.IsSubtree.mem_of_le : ∀ x ∈ U, ∀ (y : V), x ≤ y → y ≤ s → y ∈ U
constructor:
  TopComb.TreePartitions.IsSubtree.mk.{u_1} {V : Type u_1} [PartialOrder V] {s : V} {U : Finset
    V} (top_mem : s ∈ U)
    (le_top : ∀ x ∈ U, x ≤ s) (mem_of_le : ∀ x ∈ U, ∀ (y : V), x ≤ y → y ≤ s → y ∈ U) :
    TopComb.TreePartitions.IsSubtree s U
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsSubtree

/--
info: 'TopComb.TreePartitions.IsSubtree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsSubtree

/--
info: def TopComb.TreePartitions.partTop.{u_1} : {V : Type u_1} → [PartialOrder V] → Finset V → V
    → V → V :=
fun {V : Type u_1} [PartialOrder V] (F : Finset V) (t x : V) =>
  if h : ∃ f ∈ F, x ≤ f ∧ ∀ g ∈ F, x ≤ g → f ≤ g then h.choose else t
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.partTop

/--
info: 'TopComb.TreePartitions.partTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.partTop

/--
info: def TopComb.TreePartitions.branches.{u_1} : {V : Type u_1} → [PartialOrder V] → Finset V →
    V → Finset V :=
fun {V : Type u_1} [PartialOrder V] (F : Finset V) (s : V) => {f ∈ F | f < s ∧ ∀ g ∈ F, f < g → s
    ≤ g}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.branches

/--
info: 'TopComb.TreePartitions.branches' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.branches

/--
info: TopComb.TreePartitions.IsTreeOrder.isSubtree_part.{u_1} {V : Type u_1} [PartialOrder V] {F
    : Finset V} {s t : V}
  (hV : TopComb.TreePartitions.IsTreeOrder V) {U : Finset V} (hU :
    TopComb.TreePartitions.IsSubtree t U) (hF : F ⊆ U)
  (hs : s ∈ insert t F) : TopComb.TreePartitions.IsSubtree s ({x ∈ U |
    TopComb.TreePartitions.partTop F t x = s})
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.isSubtree_part

/--
info: 'TopComb.TreePartitions.IsTreeOrder.isSubtree_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.isSubtree_part

/--
info: TopComb.TreePartitions.IsTreeOrder.sum_le_sum_part.{u_1, u_2} {V : Type u_1} [PartialOrder
    V] {F : Finset V} {s t : V}
  {M : Type u_2} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] (hV :
    TopComb.TreePartitions.IsTreeOrder V)
  {U : Finset V} (hU : TopComb.TreePartitions.IsSubtree t U) (hF : F ⊆ U) (hs : s ∈ insert t F)
    (μ : V → M)
  (hμ : ∀ f ∈ TopComb.TreePartitions.branches F s, ∑ x ∈ U with x ≤ f, μ x ≤ 0) :
  ∑ x ∈ U with x ≤ s, μ x ≤ ∑ x ∈ U with TopComb.TreePartitions.partTop F t x = s, μ x
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.sum_le_sum_part

/--
info: 'TopComb.TreePartitions.IsTreeOrder.sum_le_sum_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.sum_le_sum_part

/--
info: def TopComb.TreePartitions.IsLabel.{u_1} : {V : Type u_1} → [PartialOrder V] → Finset V → V
    → V → Prop :=
fun {V : Type u_1} [PartialOrder V] (J : Finset V) (y x : V) =>
  x ∈ J ∧ ((y ≤ x ∧ ∀ f ∈ J, y ≤ f → x ≤ f) ∨ (∀ f ∈ J, ¬y ≤ f) ∧ ∀ f ∈ J, toLinearExtension f ≤
    toLinearExtension x)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsLabel

/--
info: 'TopComb.TreePartitions.IsLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsLabel

/--
info: TopComb.TreePartitions.IsTreeOrder.label_compatible.{u_1} {V : Type u_1} [PartialOrder V]
    {F J : Finset V} {r x y : V}
  (hV : TopComb.TreePartitions.IsTreeOrder V) (hFJ : F ⊆ J) (h : TopComb.TreePartitions.IsLabel J
    y x) :
  x ∉ F ∧ TopComb.TreePartitions.partTop F r x = TopComb.TreePartitions.partTop F r y ∨
    x ∈ F ∧ x = TopComb.TreePartitions.partTop F r y ∨
      TopComb.TreePartitions.partTop F r y = r ∧ x ∈ F ∧ ∀ f ∈ F, toLinearExtension f ≤
    toLinearExtension x
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.label_compatible

/--
info: 'TopComb.TreePartitions.IsTreeOrder.label_compatible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.label_compatible

/--
info: def TopComb.TreePartitions.awayCost.{u_1} : {V : Type u_1} →
  [PartialOrder V] → [Fintype V] → (V → ℝ) → (V → Prop) → V → ℝ :=
fun {V : Type u_1} [PartialOrder V] [Fintype V] (w : V → ℝ) (up : V → Prop) (y : V) =>
  ∑ f : V, if up f ↔ y ≤ f then w f else 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.awayCost

/--
info: 'TopComb.TreePartitions.awayCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.awayCost

/--
info: TopComb.TreePartitions.IsTreeOrder.exists_common_weights.{u_1} {V : Type u_1} [PartialOrder
    V] {r : V} [Fintype V]
  (hV : TopComb.TreePartitions.IsTreeOrder V) (hr : ∀ (x : V), x ≤ r) {L : ℕ} (hL : 1 ≤ L)
  (hcard : Fintype.card V = L + 1) (up : Fin L → V → Prop) :
  ∃ w,
    (∀ (f : V), 0 ≤ w f) ∧
      w r = 0 ∧
        ∑ f, w f = 1 ∧
          ∃ β,
            Function.Injective β ∧
              ∀ (c : Fin L) (z : V),
                TopComb.TreePartitions.awayCost w (up c) (β c) ≤ TopComb.TreePartitions.awayCost
    w (up c) z
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.exists_common_weights

/--
info: 'TopComb.TreePartitions.IsTreeOrder.exists_common_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.exists_common_weights

/--
info: def TopComb.TreePartitions.IsInwardPart.{u_1} : {V : Type u_1} → [PartialOrder V] → (V →
    Prop) → Finset V → V → Prop :=
fun {V : Type u_1} [PartialOrder V] (up : V → Prop) (F : Finset V) (s : V) =>
  (s ∈ F → ¬up s) ∧ ∀ f ∈ TopComb.TreePartitions.branches F s, up f
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsInwardPart

/--
info: 'TopComb.TreePartitions.IsInwardPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsInwardPart

/--
info: TopComb.TreePartitions.IsTreeOrder.exists_inward_parts.{u_1, u_2} {V : Type u_1}
    [PartialOrder V] {r : V} {κ : Type u_2}
  [Fintype V] (hV : TopComb.TreePartitions.IsTreeOrder V) (hr : ∀ (x : V), x ≤ r) [Fintype κ]
  (hκ : Fintype.card κ = Fintype.card V) (h2 : 2 ≤ Fintype.card V) (c₀ : κ) (up : κ → V → Prop) :
  ∃ F,
    F.Nonempty ∧
      r ∉ F ∧
        ∃ γ, ∀ (c : κ), c ≠ c₀ → TopComb.TreePartitions.IsInwardPart (up c) F
    (TopComb.TreePartitions.partTop F r (γ c))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.exists_inward_parts

/--
info: 'TopComb.TreePartitions.IsTreeOrder.exists_inward_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.exists_inward_parts

/--
info: TopComb.TreePartitions.IsTreeOrder.exists_rainbow.{u_1, u_2} {V : Type u_1} [PartialOrder
    V] {κ : Type u_2}
  (hV : TopComb.TreePartitions.IsTreeOrder V) (E : κ → Finset V) (n : ℕ) (C : Finset κ) :
  C.card = n →
    C.Nonempty →
      ∀ (t : V) (U : Finset V),
        TopComb.TreePartitions.IsSubtree t U →
          (∀ c ∈ C, {x ∈ U | x ≠ t ∧ x ∈ E c}.card < C.card) →
            ∃ χ,
              (∀ x ∈ U, χ x ∈ C) ∧
                ∀ c ∈ C,
                  {x ∈ U | χ x = c}.Nonempty →
                    ∃ s, TopComb.TreePartitions.IsSubtree s ({x ∈ U | χ x = c}) ∧ ∀ x ∈ U, χ x =
    c → x ∈ E c → x = s
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.exists_rainbow

/--
info: 'TopComb.TreePartitions.IsTreeOrder.exists_rainbow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.exists_rainbow

/--
info: @[instance_reducible] def TopComb.TreePartitions.treeOrder.{u_1} : {V : Type u_1} →
  {T : SimpleGraph V} → T.IsTree → V → PartialOrder V :=
fun {V : Type u_1} {T : SimpleGraph V} (hT : T.IsTree) (r : V) =>
  { le := fun (x y : V) => TopComb.IsAncestor T r y x, le_refl := ⋯, le_trans := ⋯,
    lt_iff_le_not_ge := ⋯,
    le_antisymm := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.treeOrder

/--
info: 'TopComb.TreePartitions.treeOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.treeOrder

/--
info: def TopComb.TreePartitions.lowerEnds.{u_1} : {V : Type u_1} →
  {T : SimpleGraph V} → [Fintype V] → T.IsTree → V → Finset (Sym2 V) → Finset V :=
fun {V : Type u_1} {T : SimpleGraph V} [Fintype V] (hT : T.IsTree) (r : V) (E : Finset (Sym2 V))
    =>
  {x : V | ∃ (y : V), T.Adj x y ∧ x < y ∧ s(x, y) ∈ E}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.lowerEnds

/--
info: 'TopComb.TreePartitions.lowerEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.lowerEnds

/--
info: TopComb.TreePartitions.isTreeOrder_treeOrder.{u_1} {V : Type u_1} {T : SimpleGraph V} (hT :
    T.IsTree) (r : V) :
  TopComb.TreePartitions.IsTreeOrder V
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.isTreeOrder_treeOrder

/--
info: 'TopComb.TreePartitions.isTreeOrder_treeOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.isTreeOrder_treeOrder

/--
info: TopComb.TreePartitions.connected_induce_iff.{u_1} {V : Type u_1} {T : SimpleGraph V} (hT :
    T.IsTree) (r : V)
  {U : Finset V} : (SimpleGraph.induce (↑U) T).Connected ↔ ∃ s, TopComb.TreePartitions.IsSubtree
    s U
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.connected_induce_iff

/--
info: 'TopComb.TreePartitions.connected_induce_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.connected_induce_iff

/--
info: structure TopComb.TreePartitions.IsAllocation.{u_1, u_2} {V : Type u_1} {κ : Type u_2} (B :
    κ → Finset V) : Prop
number of parameters: 3
fields:
  TopComb.TreePartitions.IsAllocation.disjoint : Pairwise fun (c c' : κ) => Disjoint (B c) (B c')
  TopComb.TreePartitions.IsAllocation.exists_mem : ∀ (x : V), ∃ (c : κ), x ∈ B c
constructor:
  TopComb.TreePartitions.IsAllocation.mk.{u_1, u_2} {V : Type u_1} {κ : Type u_2} {B : κ → Finset
    V}
    (disjoint : Pairwise fun (c c' : κ) => Disjoint (B c) (B c')) (exists_mem : ∀ (x : V), ∃ (c :
    κ), x ∈ B c) :
    TopComb.TreePartitions.IsAllocation B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsAllocation

/--
info: 'TopComb.TreePartitions.IsAllocation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsAllocation

/--
info: TopComb.TreePartitions.exists_rainbow_of_edges.{u_1, u_2} {V : Type u_1} {κ : Type u_2}
    [Fintype V] {T : SimpleGraph V}
  [Fintype κ] [Nonempty κ] (hT : T.IsTree) (E : κ → Finset (Sym2 V)) (hE : ∀ (c : κ), (E c).card
    < Fintype.card κ) :
  ∃ B,
    TopComb.TreePartitions.IsAllocation B ∧
      ∀ (c : κ),
        (B c).Nonempty → (SimpleGraph.induce (↑(B c)) T).Connected ∧ ∀ u ∈ B c, ∀ v ∈ B c, T.Adj
    u v → s(u, v) ∉ E c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_rainbow_of_edges

/--
info: 'TopComb.TreePartitions.exists_rainbow_of_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_rainbow_of_edges

/--
info: TopComb.TreePartitions.exists_rainbow_of_partitions.{u_1, u_2} {V : Type u_1} {κ : Type
    u_2} [Fintype V]
  {T : SimpleGraph V} [Fintype κ] [Nonempty κ] (hT : T.IsTree) (P : κ → Finpartition Finset.univ)
  (hP : ∀ (c : κ), ∀ S ∈ (P c).parts, (SimpleGraph.induce (↑S) T).Connected)
  (hcard : ∀ (c : κ), (P c).parts.card ≤ Fintype.card κ) :
  ∃ B,
    TopComb.TreePartitions.IsAllocation B ∧
      ∀ (c : κ), (B c).Nonempty → (SimpleGraph.induce (↑(B c)) T).Connected ∧ ∃ S ∈ (P c).parts,
    B c ⊆ S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_rainbow_of_partitions

/--
info: 'TopComb.TreePartitions.exists_rainbow_of_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_rainbow_of_partitions

/--
info: TopComb.TreePartitions.exists_rainbow_nonempty.{u_1, u_2} {V : Type u_1} {κ : Type u_2}
    [Fintype V] {T : SimpleGraph V}
  [Fintype κ] (hT : T.IsTree) (hcard : Fintype.card κ ≤ Fintype.card V) (p : κ → Finset V → Prop)
  (hp1 : ∀ (c : κ) (x : V), p c {x}) (hp2 : ∀ (c : κ) (S S' : Finset V), S' ⊆ S → p c S → p c S')
  (h :
    ∃ B,
      TopComb.TreePartitions.IsAllocation B ∧
        ∀ (c : κ), (B c).Nonempty → (SimpleGraph.induce (↑(B c)) T).Connected ∧ p c (B c)) :
  ∃ B,
    TopComb.TreePartitions.IsAllocation B ∧
      ∀ (c : κ), (B c).Nonempty ∧ (SimpleGraph.induce (↑(B c)) T).Connected ∧ p c (B c)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_rainbow_nonempty

/--
info: 'TopComb.TreePartitions.exists_rainbow_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_rainbow_nonempty

/--
info: structure TopComb.TreePartitions.Orientation.{u_1} {V : Type u_1} (G : SimpleGraph V) :
    Type u_1
number of parameters: 2
fields:
  TopComb.TreePartitions.Orientation.dir : V → V → Prop
  TopComb.TreePartitions.Orientation.adj_of_dir : ∀ (u v : V), self.dir u v → G.Adj u v
  TopComb.TreePartitions.Orientation.dir_or_dir : ∀ (u v : V), G.Adj u v → self.dir u v ∨
    self.dir v u
  TopComb.TreePartitions.Orientation.not_dir_of_dir : ∀ (u v : V), self.dir u v → ¬self.dir v u
constructor:
  TopComb.TreePartitions.Orientation.mk.{u_1} {V : Type u_1} {G : SimpleGraph V} (dir : V → V →
    Prop)
    (adj_of_dir : ∀ (u v : V), dir u v → G.Adj u v) (dir_or_dir : ∀ (u v : V), G.Adj u v → dir u
    v ∨ dir v u)
    (not_dir_of_dir : ∀ (u v : V), dir u v → ¬dir v u) : TopComb.TreePartitions.Orientation G
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.Orientation

/--
info: 'TopComb.TreePartitions.Orientation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.Orientation

/--
info: def TopComb.TreePartitions.Orientation.IsInward.{u_1} : {V : Type u_1} →
  {G : SimpleGraph V} → TopComb.TreePartitions.Orientation G → Finset V → Prop :=
fun {V : Type u_1} {G : SimpleGraph V} (ω : TopComb.TreePartitions.Orientation G) (Z : Finset V)
    =>
  ∀ (u v : V), G.Adj u v → u ∉ Z → v ∈ Z → ω.dir u v
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.Orientation.IsInward

/--
info: 'TopComb.TreePartitions.Orientation.IsInward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.Orientation.IsInward

/--
info: def TopComb.TreePartitions.reversalCost.{u_1} : {V : Type u_1} →
  [Fintype V] → (T : SimpleGraph V) → (Sym2 V → ℝ) → TopComb.TreePartitions.Orientation T → V → ℝ
    :=
fun {V : Type u_1} [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) (ω :
    TopComb.TreePartitions.Orientation T)
    (y : V) =>
  ∑ f ∈ T.edgeFinset, if ∃ (u : V) (v : V), ω.dir u v ∧ s(u, v) = f ∧ (T.deleteEdges
    {f}).Reachable u y then w f else 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.reversalCost

/--
info: 'TopComb.TreePartitions.reversalCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.reversalCost

/--
info: structure TopComb.TreePartitions.IsSplitting.{u_1} {V : Type u_1} [Fintype V] (T :
    SimpleGraph V) {L : ℕ}
  (P : Finpartition Finset.univ) (G : Fin (L + 1) → Finset V) : Prop
number of parameters: 6
fields:
  TopComb.TreePartitions.IsSplitting.connected : ∀ Z ∈ P.parts, (SimpleGraph.induce (↑Z)
    T).Connected
  TopComb.TreePartitions.IsSplitting.two_le_card : 2 ≤ P.parts.card
  TopComb.TreePartitions.IsSplitting.mem_parts : ∀ (c : Fin (L + 1)), G c ∈ P.parts
  TopComb.TreePartitions.IsSplitting.card_eq : ∀ Z ∈ P.parts, {c : Fin (L + 1) | G c = Z}.card =
    Z.card
constructor:
  TopComb.TreePartitions.IsSplitting.mk.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {L :
    ℕ}
    {P : Finpartition Finset.univ} {G : Fin (L + 1) → Finset V}
    (connected : ∀ Z ∈ P.parts, (SimpleGraph.induce (↑Z) T).Connected) (two_le_card : 2 ≤
    P.parts.card)
    (mem_parts : ∀ (c : Fin (L + 1)), G c ∈ P.parts)
    (card_eq : ∀ Z ∈ P.parts, {c : Fin (L + 1) | G c = Z}.card = Z.card) :
    TopComb.TreePartitions.IsSplitting T P G
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsSplitting

/--
info: 'TopComb.TreePartitions.IsSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsSplitting

/--
info: TopComb.TreePartitions.exists_common_weights_orientation.{u_1} {V : Type u_1} [Fintype V]
    {T : SimpleGraph V}
  (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) (hcard : Fintype.card V = L + 1)
  (ω : Fin L → TopComb.TreePartitions.Orientation T) :
  ∃ w,
    (∀ (f : Sym2 V), 0 ≤ w f) ∧
      ∑ f ∈ T.edgeFinset, w f = 1 ∧
        ∃ β,
          Function.Injective β ∧
            ∀ (c : Fin L) (z : V),
              TopComb.TreePartitions.reversalCost T w (ω c) (β c) ≤
    TopComb.TreePartitions.reversalCost T w (ω c) z
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_common_weights_orientation

/--
info: 'TopComb.TreePartitions.exists_common_weights_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_common_weights_orientation

/--
info: TopComb.TreePartitions.exists_inward_partition.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V} (hT : T.IsTree)
  {L : ℕ} (hL : 1 ≤ L) (hcard : Fintype.card V = L + 1) (ω : Fin L →
    TopComb.TreePartitions.Orientation T) :
  ∃ P G, TopComb.TreePartitions.IsSplitting T P G ∧ ∀ (c : Fin L), (ω c).IsInward (G c.succ)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_inward_partition

/--
info: 'TopComb.TreePartitions.exists_inward_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_inward_partition

/--
info: TopComb.TreePartitions.exists_balanced_splitting.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V} (hT : T.IsTree)
  {L : ℕ} (hL : 1 ≤ L) (hcard : Fintype.card V = L + 1) (μ : Fin L → V → ℝ) (hμ : ∀ (c : Fin L),
    ∑ x, μ c x = 0) :
  ∃ P G, TopComb.TreePartitions.IsSplitting T P G ∧ ∀ (c : Fin L), 0 ≤ ∑ x ∈ G c.succ, μ c x
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_balanced_splitting

/--
info: 'TopComb.TreePartitions.exists_balanced_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_balanced_splitting

/--
info: TopComb.TreePartitions.exists_connected_refinement.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V} (hT : T.IsTree)
  (P : Finpartition Finset.univ) (hP : ∀ S ∈ P.parts, (SimpleGraph.induce (↑S) T).Connected) {n :
    ℕ}
  (h1 : P.parts.card ≤ n) (h2 : n ≤ Fintype.card V) :
  ∃ P',
    (∀ S ∈ P'.parts, (SimpleGraph.induce (↑S) T).Connected) ∧ P'.parts.card = n ∧ ∀ S ∈ P'.parts,
    ∃ S' ∈ P.parts, S ⊆ S'
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_connected_refinement

/--
info: 'TopComb.TreePartitions.exists_connected_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_connected_refinement

/--
info: TopComb.TreePartitions.exists_additive_cost.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V} (hT : T.IsTree)
  (P : Finpartition Finset.univ) (hP : ∀ S ∈ P.parts, (SimpleGraph.induce (↑S) T).Connected) {k :
    ℕ}
  (hk : P.parts.card = k) :
  ∃ a,
    (∀ (v : V), 0 ≤ a v) ∧
      (∀ S ∈ P.parts, ∑ v ∈ S, a v ≤ 1 - 1 / (4 * ↑k)) ∧
        ∀ (S : Finset V),
          (SimpleGraph.induce (↑S) T).Connected → ∑ v ∈ S, a v ≤ 1 - 1 / (4 * ↑k) → ∃ S' ∈
    P.parts, S ⊆ S'
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_additive_cost

/--
info: 'TopComb.TreePartitions.exists_additive_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_additive_cost

/--
info: TopComb.TreePartitions.IsTreeOrder.exists_packing.{u_1, u_2} {V : Type u_1} {κ : Type u_2}
    [PartialOrder V]
  (hV : TopComb.TreePartitions.IsTreeOrder V) (n : ℕ) (C : Finset κ) :
  C.card = n →
    C.Nonempty →
      ∀ (t : V) (U : Finset V),
        TopComb.TreePartitions.IsSubtree t U →
          ∀ (𝓕 : κ → Finset (Finset V)),
            (∀ c ∈ C, C.card ≤ (𝓕 c).card) →
              (∀ c ∈ C, ∀ X ∈ 𝓕 c, X ⊆ U ∧ ∃ s, TopComb.TreePartitions.IsSubtree s X) →
                (∀ c ∈ C, (↑(𝓕 c)).PairwiseDisjoint id) →
                  ∃ χ,
                    (∀ x ∈ U, χ x ∈ C) ∧
                      ∀ c ∈ C,
                        (∃ s, TopComb.TreePartitions.IsSubtree s ({x ∈ U | χ x = c})) ∧ ∃ X ∈ 𝓕
    c, X ⊆ {x ∈ U | χ x = c}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.IsTreeOrder.exists_packing

/--
info: 'TopComb.TreePartitions.IsTreeOrder.exists_packing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsTreeOrder.exists_packing

/--
info: TopComb.TreePartitions.exists_connected_packing.{u_1, u_2} {V : Type u_1} {κ : Type u_2}
    [Fintype V] {T : SimpleGraph V}
  [Fintype κ] [Nonempty κ] (hT : T.IsTree) (𝓕 : κ → Finset (Finset V)) (hcard : ∀ (c : κ),
    Fintype.card κ ≤ (𝓕 c).card)
  (hconn : ∀ (c : κ), ∀ X ∈ 𝓕 c, (SimpleGraph.induce (↑X) T).Connected)
  (hdisj : ∀ (c : κ), (↑(𝓕 c)).PairwiseDisjoint id) :
  ∃ A, TopComb.TreePartitions.IsAllocation A ∧ ∀ (c : κ), (SimpleGraph.induce (↑(A c))
    T).Connected ∧ ∃ X ∈ 𝓕 c, X ⊆ A c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_connected_packing

/--
info: 'TopComb.TreePartitions.exists_connected_packing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_connected_packing

/--
info: structure TopComb.TreePartitions.IsComponentPartition.{u_1} {V : Type u_1} [Fintype V] (T :
    SimpleGraph V)
  (E : Finset (Sym2 V)) (P : Finpartition Finset.univ) : Prop
number of parameters: 5
fields:
  TopComb.TreePartitions.IsComponentPartition.connected : ∀ S ∈ P.parts, (SimpleGraph.induce (↑S)
    T).Connected
  TopComb.TreePartitions.IsComponentPartition.mem_iff : ∀ (u v : V), T.Adj u v → (s(u, v) ∈ E ↔
    P.part u ≠ P.part v)
  TopComb.TreePartitions.IsComponentPartition.part_eq_iff : ∀ (u v : V),
      P.part u = P.part v ↔ (T.deleteEdges ↑E).Reachable u v
constructor:
  TopComb.TreePartitions.IsComponentPartition.mk.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V}
    {E : Finset (Sym2 V)} {P : Finpartition Finset.univ}
    (connected : ∀ S ∈ P.parts, (SimpleGraph.induce (↑S) T).Connected)
    (mem_iff : ∀ (u v : V), T.Adj u v → (s(u, v) ∈ E ↔ P.part u ≠ P.part v))
    (part_eq_iff : ∀ (u v : V), P.part u = P.part v ↔ (T.deleteEdges ↑E).Reachable u v) :
    TopComb.TreePartitions.IsComponentPartition T E P
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.TreePartitions.IsComponentPartition

/--
info: 'TopComb.TreePartitions.IsComponentPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.IsComponentPartition

/--
info: TopComb.TreePartitions.exists_componentPartition.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V} (hT : T.IsTree)
  {E : Finset (Sym2 V)} (hE : ↑E ⊆ T.edgeSet) :
  ∃ P, TopComb.TreePartitions.IsComponentPartition T E P ∧ P.parts.card = E.card + 1
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_componentPartition

/--
info: 'TopComb.TreePartitions.exists_componentPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_componentPartition

/--
info: TopComb.TreePartitions.exists_edges_of_partition.{u_1} {V : Type u_1} [Fintype V] {T :
    SimpleGraph V} (hT : T.IsTree)
  (P : Finpartition Finset.univ) (hP : ∀ S ∈ P.parts, (SimpleGraph.induce (↑S) T).Connected) :
  ∃ E, ↑E ⊆ T.edgeSet ∧ TopComb.TreePartitions.IsComponentPartition T E P ∧ P.parts.card = E.card
    + 1
-/
#guard_msgs (whitespace := lax) in
#check TopComb.TreePartitions.exists_edges_of_partition

/--
info: 'TopComb.TreePartitions.exists_edges_of_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TreePartitions.exists_edges_of_partition

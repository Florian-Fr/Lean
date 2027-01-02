module

import RainbowTrees.Defs
import RainbowTrees.Rainbow
import RainbowTrees.Inward
import TopComb.TreePartitions.CommonWeights
import RainbowTrees.Chores
import RainbowTrees.Goods
import RainbowTrees.Paths
import RainbowTrees.Sharpness
import RainbowTrees.Words
import RainbowTrees.Cycles
import RainbowTrees.LongCycles
import RainbowTrees.Cacti
import RainbowTrees.Characterization
import RainbowTrees.GoodsAllocations
import TopComb.FairDivision.KKM

/-! # Statements and axioms for arXiv:2609.38628

The statement of every formalized result, with a guard on the axioms of each, and the definitions
in the statements. -/

/--
info: def RainbowTrees.IsConnectedSet.{u_1} : {V : Type u_1} → SimpleGraph V → Finset V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) (S : Finset V) => (SimpleGraph.induce (↑S) G).Connected
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsConnectedSet

/--
info: 'RainbowTrees.IsConnectedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsConnectedSet

/--
info: def RainbowTrees.IsConnectedPartition.{u_1} : {V : Type u_1} →
  [inst : Fintype V] → SimpleGraph V → Finpartition Finset.univ → Prop :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) (P : Finpartition Finset.univ) =>
  ∀ S ∈ P.parts, RainbowTrees.IsConnectedSet G S
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsConnectedPartition

/--
info: 'RainbowTrees.IsConnectedPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsConnectedPartition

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
info: structure RainbowTrees.IsRainbow.{u_1, u_2} {V : Type u_1} {κ : Type u_2} [Fintype V] (G :
    SimpleGraph V)
  (P : κ → Finpartition Finset.univ) (B : κ → Finset V) : Prop
number of parameters: 6
fields:
  RainbowTrees.IsRainbow.allocation : TopComb.TreePartitions.IsAllocation B
  RainbowTrees.IsRainbow.connected : ∀ (c : κ), (B c).Nonempty → RainbowTrees.IsConnectedSet G (B
    c)
  RainbowTrees.IsRainbow.subset : ∀ (c : κ), (B c).Nonempty → ∃ S ∈ (P c).parts, B c ⊆ S
constructor:
  RainbowTrees.IsRainbow.mk.{u_1, u_2} {V : Type u_1} {κ : Type u_2} [Fintype V] {G : SimpleGraph
    V}
    {P : κ → Finpartition Finset.univ} {B : κ → Finset V} (allocation :
    TopComb.TreePartitions.IsAllocation B)
    (connected : ∀ (c : κ), (B c).Nonempty → RainbowTrees.IsConnectedSet G (B c))
    (subset : ∀ (c : κ), (B c).Nonempty → ∃ S ∈ (P c).parts, B c ⊆ S) : RainbowTrees.IsRainbow G
    P B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsRainbow

/--
info: 'RainbowTrees.IsRainbow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsRainbow

/--
info: structure RainbowTrees.IsSolution.{u_1, u_2} {V : Type u_1} {κ : Type u_2} (T : SimpleGraph
    V) (E : κ → Finset (Sym2 V))
  (B : κ → Finset V) : Prop
number of parameters: 5
fields:
  RainbowTrees.IsSolution.allocation : TopComb.TreePartitions.IsAllocation B
  RainbowTrees.IsSolution.connected : ∀ (c : κ), (B c).Nonempty → RainbowTrees.IsConnectedSet T
    (B c)
  RainbowTrees.IsSolution.avoids : ∀ (c : κ), ∀ u ∈ B c, ∀ v ∈ B c, T.Adj u v → s(u, v) ∉ E c
constructor:
  RainbowTrees.IsSolution.mk.{u_1, u_2} {V : Type u_1} {κ : Type u_2} {T : SimpleGraph V} {E : κ
    → Finset (Sym2 V)}
    {B : κ → Finset V} (allocation : TopComb.TreePartitions.IsAllocation B)
    (connected : ∀ (c : κ), (B c).Nonempty → RainbowTrees.IsConnectedSet T (B c))
    (avoids : ∀ (c : κ), ∀ u ∈ B c, ∀ v ∈ B c, T.Adj u v → s(u, v) ∉ E c) :
    RainbowTrees.IsSolution T E B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsSolution

/--
info: 'RainbowTrees.IsSolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsSolution

/--
info: def RainbowTrees.RainbowConclusion.{u_1} : {V : Type u_1} → [Fintype V] → SimpleGraph V → ℕ
    → Prop :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) (k : ℕ) =>
  ∀ (P : Fin k → Finpartition Finset.univ),
    (∀ (i : Fin k), RainbowTrees.IsConnectedPartition G (P i)) →
      (∀ (i : Fin k), (P i).parts.card ≤ k) →
        (∃ (B : Fin k → Finset V), RainbowTrees.IsRainbow G P B) ∧
          (k ≤ Fintype.card V → ∃ (B : Fin k → Finset V), RainbowTrees.IsRainbow G P B ∧ ∀ (i :
    Fin k), (B i).Nonempty)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.RainbowConclusion

/--
info: 'RainbowTrees.RainbowConclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.RainbowConclusion

/--
info: def RainbowTrees.RainbowStatement.{u_1} : {V : Type u_1} → [Fintype V] → SimpleGraph V → ℕ
    → Prop :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) (k : ℕ) =>
  ∀ (P : Fin k → Finpartition Finset.univ),
    (∀ (i : Fin k), RainbowTrees.IsConnectedPartition G (P i)) →
      (∀ (i : Fin k), (P i).parts.card ≤ k) → ∃ (B : Fin k → Finset V), RainbowTrees.IsRainbow G
    P B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.RainbowStatement

/--
info: 'RainbowTrees.RainbowStatement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.RainbowStatement

/--
info: def RainbowTrees.EdgeColorStatement.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ → Prop :=
fun {V : Type u_1} (T : SimpleGraph V) (k : ℕ) =>
  ∀ (E : Fin k → Finset (Sym2 V)),
    (∀ (i : Fin k), ↑(E i) ⊆ T.edgeSet) →
      (∀ (i : Fin k), (E i).card ≤ k - 1) → ∃ (B : Fin k → Finset V), RainbowTrees.IsSolution T E
    B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.EdgeColorStatement

/--
info: 'RainbowTrees.EdgeColorStatement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.EdgeColorStatement

/--
info: def RainbowTrees.CoveringStatement.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ → Prop :=
fun {V : Type u_1} (T : SimpleGraph V) (k : ℕ) =>
  ∀ (E : Fin k → Finset (Sym2 V)),
    (∀ (i : Fin k), ↑(E i) ⊆ T.edgeSet) →
      (∀ (i : Fin k), (E i).card ≤ k - 1) →
        ∃ (K : (i : Fin k) → (T.deleteEdges ↑(E i)).ConnectedComponent), ∀ (v : V), ∃ (i : Fin
    k), v ∈ (K i).supp
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.CoveringStatement

/--
info: 'RainbowTrees.CoveringStatement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.CoveringStatement

/--
info: def RainbowTrees.RainbowPartitionProperty.{u_1} : {V : Type u_1} → [Fintype V] →
    SimpleGraph V → Prop :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) =>
  ∀ (k : ℕ),
    1 ≤ k →
      ∀ (P : Fin k → Finpartition Finset.univ),
        (∀ (i : Fin k), RainbowTrees.IsConnectedPartition G (P i)) →
          (∀ (i : Fin k), (P i).parts.card ≤ k) → ∃ (B : Fin k → Finset V),
    RainbowTrees.IsRainbow G P B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.RainbowPartitionProperty

/--
info: 'RainbowTrees.RainbowPartitionProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.RainbowPartitionProperty

/--
info: def RainbowTrees.PackingProperty.{u_1} : {V : Type u_1} → [Fintype V] → SimpleGraph V →
    Prop :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) =>
  ∀ (k : ℕ),
    1 ≤ k →
      k ≤ Fintype.card V →
        ∀ (P : Fin k → Finpartition Finset.univ),
          (∀ (i : Fin k), RainbowTrees.IsConnectedPartition G (P i)) →
            (∀ (i : Fin k), (P i).parts.card = k) →
              ∃ (A : Fin k → Finset V),
                TopComb.TreePartitions.IsAllocation A ∧
                  ∀ (i : Fin k), RainbowTrees.IsConnectedSet G (A i) ∧ ∃ S ∈ (P i).parts, S ⊆ A i
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.PackingProperty

/--
info: 'RainbowTrees.PackingProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.PackingProperty

/--
info: RainbowTrees.theorem_1_1.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k : ℕ} (hT :
    T.IsTree) (hk : 1 ≤ k)
  (P : Fin k → Finpartition Finset.univ) (hP : ∀ (i : Fin k), RainbowTrees.IsConnectedPartition T
    (P i))
  (hcard : ∀ (i : Fin k), (P i).parts.card ≤ k) :
  (∃ B, RainbowTrees.IsRainbow T P B) ∧
    (k ≤ Fintype.card V → ∃ B, RainbowTrees.IsRainbow T P B ∧ ∀ (i : Fin k), (B i).Nonempty)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_1_1

/--
info: 'RainbowTrees.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_1_1

/--
info: RainbowTrees.theorem_1_2.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k : ℕ} (hT :
    T.IsTree) (hk : 1 ≤ k)
  (E : Fin k → Finset (Sym2 V)) (hE : ∀ (i : Fin k), ↑(E i) ⊆ T.edgeSet) (hcard : ∀ (i : Fin
    k), (E i).card ≤ k - 1) :
  (∃ (B : Fin k → Finset V), RainbowTrees.IsSolution T E B) ∧
    ∃ (K : (i : Fin k) → (T.deleteEdges ↑(E i)).ConnectedComponent), ∀ (v : V), ∃ (i : Fin
    k), v ∈ (K i).supp
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check RainbowTrees.theorem_1_2

/--
info: 'RainbowTrees.theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_1_2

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
info: RainbowTrees.isRainbow_iff_isSolution.{u_1, u_2} {V : Type u_1} {κ : Type u_2} [Fintype V]
    {T : SimpleGraph V}
  {P : κ → Finpartition Finset.univ} {E : κ → Finset (Sym2 V)}
  (h : ∀ (c : κ), TopComb.TreePartitions.IsComponentPartition T (E c) (P c)) (B : κ → Finset V) :
  RainbowTrees.IsRainbow T P B ↔ RainbowTrees.IsSolution T E B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.isRainbow_iff_isSolution

/--
info: 'RainbowTrees.isRainbow_iff_isSolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.isRainbow_iff_isSolution

/--
info: RainbowTrees.proposition_2_2.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : T.IsTree) (hk : 1 ≤ k) :
  RainbowTrees.RainbowStatement T k ↔ RainbowTrees.EdgeColorStatement T k
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_2_2

/--
info: 'RainbowTrees.proposition_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_2_2

/--
info: RainbowTrees.proposition_2_2_covering.{u_1} {V : Type u_1} {T : SimpleGraph V} {k : ℕ} (hT
    : T.IsTree)
  (h : RainbowTrees.EdgeColorStatement T k) : RainbowTrees.CoveringStatement T k
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_2_2_covering

/--
info: 'RainbowTrees.proposition_2_2_covering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_2_2_covering

/--
info: RainbowTrees.proposition_2_4.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : T.IsTree)
  (hV : k ≤ Fintype.card V) (P : Fin k → Finpartition Finset.univ) (h : ∃ B,
    RainbowTrees.IsRainbow T P B) :
  ∃ B, RainbowTrees.IsRainbow T P B ∧ ∀ (i : Fin k), (B i).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_2_4

/--
info: 'RainbowTrees.proposition_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_2_4

/--
info: RainbowTrees.proposition_2_4_edges.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k
    : ℕ} (hT : T.IsTree)
  (hV : k ≤ Fintype.card V) (E : Fin k → Finset (Sym2 V)) (h : ∃ B, RainbowTrees.IsSolution T E
    B) :
  ∃ B, RainbowTrees.IsSolution T E B ∧ ∀ (i : Fin k), (B i).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_2_4_edges

/--
info: 'RainbowTrees.proposition_2_4_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_2_4_edges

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
info: RainbowTrees.theorem_1_4.{u_1} {W : Type u_1} [Fintype W] {Q : SimpleGraph W} {L : ℕ} (hQ :
    Q.IsTree) (hL : 1 ≤ L)
  (hcard : Fintype.card W = L + 1) (ω : Fin L → TopComb.TreePartitions.Orientation Q) :
  ∃ P G, TopComb.TreePartitions.IsSplitting Q P G ∧ ∀ (c : Fin L), (ω c).IsInward (G c.succ)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_1_4

/--
info: 'RainbowTrees.theorem_1_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_1_4

/--
info: RainbowTrees.corollary_3_1.{u_1} {W : Type u_1} [Fintype W] {Q : SimpleGraph W} {L : ℕ} (hQ
    : Q.IsTree) (hL : 1 ≤ L)
  (hcard : Fintype.card W = L + 1) (μ : Fin L → W → ℝ) (hμ : ∀ (c : Fin L), ∑ x, μ c x = 0) :
  ∃ P G, TopComb.TreePartitions.IsSplitting Q P G ∧ ∀ (c : Fin L), 0 ≤ ∑ x ∈ G c.succ, μ c x
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.corollary_3_1

/--
info: 'RainbowTrees.corollary_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.corollary_3_1

/--
info: RainbowTrees.corollary_3_2.{u_1} {W : Type u_1} [Fintype W] {Q : SimpleGraph W} {L : ℕ} (hQ
    : Q.IsTree) (hL : 1 ≤ L)
  (hcard : Fintype.card W = L + 1) (e : Fin L → W → ℕ) (he : ∀ (c : Fin L), ∑ x, e c x = L) :
  ∃ P G, TopComb.TreePartitions.IsSplitting Q P G ∧ ∀ (c : Fin L), ↑(∑ x ∈ G c.succ, e c x) ≤ ↑(G
    c.succ).card - 1
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.corollary_3_2

/--
info: 'RainbowTrees.corollary_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.corollary_3_2

/--
info: RainbowTrees.theorem_4_2.{u_1} {W : Type u_1} [Fintype W] {Q : SimpleGraph W} {L : ℕ} (hQ :
    Q.IsTree) (hL : 1 ≤ L)
  (hcard : Fintype.card W = L + 1) (ω : Fin L → TopComb.TreePartitions.Orientation Q) :
  ∃ w,
    (∀ f ∈ Q.edgeFinset, 0 ≤ w f) ∧
      ∑ f ∈ Q.edgeFinset, w f = 1 ∧
        ∃ β,
          Function.Injective β ∧
            ∀ (c : Fin L) (z : W),
              TopComb.TreePartitions.reversalCost Q w (ω c) (β c) ≤
    TopComb.TreePartitions.reversalCost Q w (ω c) z
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_4_2

/--
info: 'RainbowTrees.theorem_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_4_2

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
info: structure RainbowTrees.IsMonotoneCost.{u_1} {V : Type u_1} (κ : Finset V → ℝ) : Prop
number of parameters: 2
fields:
  RainbowTrees.IsMonotoneCost.empty : κ ∅ = 0
  RainbowTrees.IsMonotoneCost.mono : ∀ (X Y : Finset V), X ⊆ Y → κ X ≤ κ Y
constructor:
  RainbowTrees.IsMonotoneCost.mk.{u_1} {V : Type u_1} {κ : Finset V → ℝ} (empty : κ ∅ = 0)
    (mono : ∀ (X Y : Finset V), X ⊆ Y → κ X ≤ κ Y) : RainbowTrees.IsMonotoneCost κ
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsMonotoneCost

/--
info: 'RainbowTrees.IsMonotoneCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsMonotoneCost

/--
info: def RainbowTrees.additiveCost.{u_1} : {V : Type u_1} → (V → ℝ) → Finset V → ℝ :=
fun {V : Type u_1} (a : V → ℝ) (X : Finset V) => ∑ v ∈ X, a v
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.additiveCost

/--
info: 'RainbowTrees.additiveCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.additiveCost

/--
info: def RainbowTrees.maxCost.{u_1} : {V : Type u_1} → [inst : Fintype V] → (Finset V → ℝ) →
    Finpartition Finset.univ → ℝ :=
fun {V : Type u_1} [Fintype V] (κ : Finset V → ℝ) (P : Finpartition Finset.univ) => ⨆ (S :
    ↥P.parts), κ ↑S
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.maxCost

/--
info: 'RainbowTrees.maxCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.maxCost

/--
info: def RainbowTrees.mms.{u_1} : {V : Type u_1} → [Fintype V] → SimpleGraph V → (Finset V → ℝ)
    → ℕ → ℝ :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) (κ : Finset V → ℝ) (n : ℕ) =>
  ⨅ (P : { P : Finpartition Finset.univ // RainbowTrees.IsConnectedPartition G P ∧ P.parts.card ≤
    n }),
    RainbowTrees.maxCost κ ↑P
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.mms

/--
info: 'RainbowTrees.mms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.mms

/--
info: RainbowTrees.isGreatest_maxCost.{u_1} {V : Type u_1} [Fintype V] [Nonempty V] (κ : Finset V
    → ℝ)
  (P : Finpartition Finset.univ) : IsGreatest (κ '' ↑P.parts) (RainbowTrees.maxCost κ P)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.isGreatest_maxCost

/--
info: 'RainbowTrees.isGreatest_maxCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.isGreatest_maxCost

/--
info: RainbowTrees.isLeast_mms.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} {n : ℕ} (hG :
    G.Connected)
  (κ : Finset V → ℝ) (hn : 1 ≤ n) :
  IsLeast (RainbowTrees.maxCost κ '' {P | RainbowTrees.IsConnectedPartition G P ∧ P.parts.card ≤
    n})
    (RainbowTrees.mms G κ n)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.isLeast_mms

/--
info: 'RainbowTrees.isLeast_mms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.isLeast_mms

/--
info: structure RainbowTrees.IsConnectedAllocation.{u_1, u_2} {V : Type u_1} {ι : Type u_2} (G :
    SimpleGraph V)
  (B : ι → Finset V) : Prop
number of parameters: 4
fields:
  RainbowTrees.IsConnectedAllocation.allocation : TopComb.TreePartitions.IsAllocation B
  RainbowTrees.IsConnectedAllocation.connected : ∀ (i : ι), (B i).Nonempty →
    RainbowTrees.IsConnectedSet G (B i)
constructor:
  RainbowTrees.IsConnectedAllocation.mk.{u_1, u_2} {V : Type u_1} {ι : Type u_2} {G : SimpleGraph
    V} {B : ι → Finset V}
    (allocation : TopComb.TreePartitions.IsAllocation B)
    (connected : ∀ (i : ι), (B i).Nonempty → RainbowTrees.IsConnectedSet G (B i)) :
    RainbowTrees.IsConnectedAllocation G B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsConnectedAllocation

/--
info: 'RainbowTrees.IsConnectedAllocation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsConnectedAllocation

/--
info: structure RainbowTrees.IsMMSAllocation.{u_1} {V : Type u_1} [Fintype V] {n : ℕ} (G :
    SimpleGraph V)
  (κ : Fin n → Finset V → ℝ) (B : Fin n → Finset V) : Prop
number of parameters: 6
fields:
  RainbowTrees.IsMMSAllocation.connected : RainbowTrees.IsConnectedAllocation G B
  RainbowTrees.IsMMSAllocation.cost_le : ∀ (i : Fin n), κ i (B i) ≤ RainbowTrees.mms G (κ i) n
constructor:
  RainbowTrees.IsMMSAllocation.mk.{u_1} {V : Type u_1} [Fintype V] {n : ℕ} {G : SimpleGraph V}
    {κ : Fin n → Finset V → ℝ} {B : Fin n → Finset V} (connected :
    RainbowTrees.IsConnectedAllocation G B)
    (cost_le : ∀ (i : Fin n), κ i (B i) ≤ RainbowTrees.mms G (κ i) n) :
    RainbowTrees.IsMMSAllocation G κ B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsMMSAllocation

/--
info: 'RainbowTrees.IsMMSAllocation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsMMSAllocation

/--
info: RainbowTrees.theorem_1_3_a.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {n : ℕ} (hT
    : T.IsTree) (hn : 1 ≤ n)
  (κ : Fin n → Finset V → ℝ) (hκ : ∀ (i : Fin n), RainbowTrees.IsMonotoneCost (κ i)) :
  (∃ B, RainbowTrees.IsMMSAllocation T κ B) ∧
    (n ≤ Fintype.card V → ∃ B, RainbowTrees.IsMMSAllocation T κ B ∧ ∀ (i : Fin n), (B i).Nonempty)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_1_3_a

/--
info: 'RainbowTrees.theorem_1_3_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_1_3_a

/--
info: RainbowTrees.theorem_1_3_a_strong.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {n :
    ℕ} (hT : T.IsTree)
  (hn : 1 ≤ n) (κ : Fin n → Finset V → ℝ) (hκ : ∀ (i : Fin n), RainbowTrees.IsMonotoneCost (κ i))
  (P : Fin n → Finpartition Finset.univ) (hP : ∀ (i : Fin n), RainbowTrees.IsConnectedPartition T
    (P i))
  (hcard : ∀ (i : Fin n), (P i).parts.card ≤ n)
  (hmms : ∀ (i : Fin n), RainbowTrees.maxCost (κ i) (P i) = RainbowTrees.mms T (κ i) n) :
  (∃ B, RainbowTrees.IsMMSAllocation T κ B ∧ RainbowTrees.IsRainbow T P B) ∧
    (n ≤ Fintype.card V →
      ∃ B, RainbowTrees.IsMMSAllocation T κ B ∧ RainbowTrees.IsRainbow T P B ∧ ∀ (i : Fin n), (B
    i).Nonempty)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_1_3_a_strong

/--
info: 'RainbowTrees.theorem_1_3_a_strong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_1_3_a_strong

/--
info: RainbowTrees.theorem_1_3_b.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {n : ℕ} (hT
    : T.IsTree)
  (h :
    ∀ (a : Fin n → V → ℝ),
      (∀ (i : Fin n) (v : V), 0 ≤ a i v) →
        ∃ B, RainbowTrees.IsMMSAllocation T (fun i => RainbowTrees.additiveCost (a i)) B) :
  RainbowTrees.RainbowConclusion T n
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_1_3_b

/--
info: 'RainbowTrees.theorem_1_3_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_1_3_b

/--
info: RainbowTrees.lemma_6_1.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {n : ℕ} (hT :
    T.IsTree) (hn : 1 ≤ n)
  (hV : n ≤ Fintype.card V) {κ : Finset V → ℝ} (hκ : RainbowTrees.IsMonotoneCost κ) :
  IsLeast (RainbowTrees.maxCost κ '' {P | RainbowTrees.IsConnectedPartition T P ∧ P.parts.card =
    n})
    (RainbowTrees.mms T κ n)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_6_1

/--
info: 'RainbowTrees.lemma_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_6_1

/--
info: RainbowTrees.lemma_6_1_empty.{u_1} {V : Type u_1} [Fintype V] {n : ℕ} (hV : Fintype.card V
    < n)
  (P : Finpartition Finset.univ) : P.parts.card ≠ n
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_6_1_empty

/--
info: 'RainbowTrees.lemma_6_1_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_6_1_empty

/--
info: RainbowTrees.lemma_6_1_allocations.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {n
    : ℕ} (hT : T.IsTree)
  (hn : 1 ≤ n) {κ : Finset V → ℝ} (hκ : RainbowTrees.IsMonotoneCost κ) :
  IsLeast {x | ∃ B, RainbowTrees.IsConnectedAllocation T B ∧ x = ⨆ i, κ (B i)} (RainbowTrees.mms
    T κ n)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_6_1_allocations

/--
info: 'RainbowTrees.lemma_6_1_allocations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_6_1_allocations

/--
info: RainbowTrees.lemma_6_3.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k : ℕ} (hT :
    T.IsTree)
  (P : Finpartition Finset.univ) (hP : RainbowTrees.IsConnectedPartition T P) (hk : P.parts.card
    = k) :
  ∃ a,
    (∀ (v : V), 0 ≤ a v) ∧
      (∀ S ∈ P.parts, RainbowTrees.additiveCost a S ≤ 1 - 1 / (4 * ↑k)) ∧
        ∀ (S : Finset V),
          RainbowTrees.IsConnectedSet T S → RainbowTrees.additiveCost a S ≤ 1 - 1 / (4 * ↑k) → ∃
    S' ∈ P.parts, S ⊆ S'
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_6_3

/--
info: 'RainbowTrees.lemma_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_6_3

/--
info: RainbowTrees.IsRainbow.isMMSAllocation.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hG : G.Connected)
  {κ : Fin n → Finset V → ℝ} (hκ : ∀ (i : Fin n), RainbowTrees.IsMonotoneCost (κ i))
  {P : Fin n → Finpartition Finset.univ}
  (hP : ∀ (i : Fin n), RainbowTrees.maxCost (κ i) (P i) = RainbowTrees.mms G (κ i) n) {B : Fin n
    → Finset V}
  (hB : RainbowTrees.IsRainbow G P B) : RainbowTrees.IsMMSAllocation G κ B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.IsRainbow.isMMSAllocation

/--
info: 'RainbowTrees.IsRainbow.isMMSAllocation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsRainbow.isMMSAllocation

/--
info: RainbowTrees.proposition_6_4.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : T.IsTree) (hk : 1 ≤ k)
  (𝓕 : Fin k → Finset (Finset V)) (hcard : ∀ (i : Fin k), k ≤ (𝓕 i).card)
  (hconn : ∀ (i : Fin k), ∀ X ∈ 𝓕 i, RainbowTrees.IsConnectedSet T X)
  (hdisj : ∀ (i : Fin k), (↑(𝓕 i)).PairwiseDisjoint id) :
  ∃ A, TopComb.TreePartitions.IsAllocation A ∧ ∀ (i : Fin k), RainbowTrees.IsConnectedSet T (A i)
    ∧ ∃ X ∈ 𝓕 i, X ⊆ A i
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_6_4

/--
info: 'RainbowTrees.proposition_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_6_4

/--
info: def RainbowTrees.pathEdge : {n : ℕ} → Fin n → Sym2 (Fin (n + 1)) :=
fun {n : ℕ} (p : Fin n) => s(p.castSucc, p.succ)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.pathEdge

/--
info: 'RainbowTrees.pathEdge' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.pathEdge

/--
info: def RainbowTrees.colorClass.{u_1} : {C : Type u_1} → {n : ℕ} → (Fin n → C) → C → Finset
    (Sym2 (Fin (n + 1))) :=
fun {C : Type u_1} {n : ℕ} (σ : Fin n → C) (c : C) => Finset.image RainbowTrees.pathEdge {p : Fin
    n | σ p = c}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.colorClass

/--
info: 'RainbowTrees.colorClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.colorClass

/--
info: RainbowTrees.proposition_5_1 {k : ℕ} (hk : 1 ≤ k) :
  ∃ n E,
    (∀ (c : Fin k), ↑(E c) ⊆ (SimpleGraph.pathGraph (n + 1)).edgeSet) ∧
      (∀ f ∈ (SimpleGraph.pathGraph (n + 1)).edgeSet, ∃! c, f ∈ E c) ∧
        (E ⟨0, hk⟩).card = k ∧
          (∀ (c : Fin k), ↑c ≠ 0 → (E c).card = k - 1) ∧
            ∀ (K : (c : Fin k) → ((SimpleGraph.pathGraph (n + 1)).deleteEdges ↑(E
    c)).ConnectedComponent),
              ∃ v, ∀ (c : Fin k), v ∉ (K c).supp
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_5_1

/--
info: 'RainbowTrees.proposition_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_5_1

/--
info: RainbowTrees.proposition_5_1_partitions {k : ℕ} (hk : 1 ≤ k) :
  ∃ (n : ℕ) (V : Type) (x : Fintype V) (T : SimpleGraph V) (x_1 : T ≃g SimpleGraph.pathGraph
    (n + 1)) (P :
    Fin k → Finpartition Finset.univ),
    (∀ (c : Fin k), RainbowTrees.IsConnectedPartition T (P c)) ∧
      (P ⟨0, hk⟩).parts.card = k + 1 ∧
        (∀ (c : Fin k), ↑c ≠ 0 → (P c).parts.card = k) ∧
          ∀ (S : Fin k → Finset V), (∀ (c : Fin k), S c ∈ (P c).parts) → ∃ (v : V), ∀ (c :
    Fin k), v ∉ S c
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check RainbowTrees.proposition_5_1_partitions

/--
info: 'RainbowTrees.proposition_5_1_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_5_1_partitions

/--
info: def RainbowTrees.IsOrdering.{u_1} : {C : Type u_1} → List C → Prop :=
fun {C : Type u_1} (l : List C) => l.Nodup ∧ ∀ (c : C), c ∈ l
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsOrdering

/--
info: 'RainbowTrees.IsOrdering' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsOrdering

/--
info: RainbowTrees.proposition_5_2.{u_1} {C : Type u_1} [Fintype C] (w : List C) :
  [∃ (B : C → Finset (Fin (w.length + 1))),
        RainbowTrees.IsSolution (SimpleGraph.pathGraph (w.length + 1))
    (RainbowTrees.colorClass w.get) B,
      ∃ (K :
        (c : C) →
          ((SimpleGraph.pathGraph (w.length + 1)).deleteEdges ↑(RainbowTrees.colorClass
    w.get c)).ConnectedComponent),
        ∀ (v : Fin (w.length + 1)), ∃ (c : C), v ∈ (K c).supp,
      ∃ (l : List C), RainbowTrees.IsOrdering l ∧ ¬l.Sublist w].TFAE
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check RainbowTrees.proposition_5_2

/--
info: 'RainbowTrees.proposition_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_5_2

/--
info: RainbowTrees.corollary_5_3.{u_1} {C : Type u_1} [Fintype C] [Nonempty C] (w : List C)
  (hw : ∀ (c : C), List.count c w ≤ Fintype.card C - 1) : ∃ l, RainbowTrees.IsOrdering l ∧
    ¬l.Sublist w
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.corollary_5_3

/--
info: 'RainbowTrees.corollary_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.corollary_5_3

/--
info: RainbowTrees.proposition_5_5_i.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} {n k :
    ℕ} (hn : 3 ≤ n)
  (e : G ≃g SimpleGraph.cycleGraph n) (hk : 2 ≤ k) (P : Fin k → Finpartition Finset.univ)
  (hP : ∀ (i : Fin k), RainbowTrees.IsConnectedPartition G (P i)) (hcard : ∀ (i : Fin k), (P
    i).parts.card ≤ k - 1) :
  ∃ B, RainbowTrees.IsRainbow G P B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_5_5_i

/--
info: 'RainbowTrees.proposition_5_5_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_5_5_i

/--
info: RainbowTrees.proposition_5_5_ii.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} {n :
    ℕ} (hn : 4 ≤ n)
  (e : G ≃g SimpleGraph.cycleGraph n) :
  ∃ P₁ P₂,
    RainbowTrees.IsConnectedPartition G P₁ ∧
      RainbowTrees.IsConnectedPartition G P₂ ∧
        P₁.parts.card = 2 ∧ P₂.parts.card = 2 ∧ ∀ S₁ ∈ P₁.parts, ∀ S₂ ∈ P₂.parts, S₁ ∪ S₂ ≠
    Finset.univ
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_5_5_ii

/--
info: 'RainbowTrees.proposition_5_5_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_5_5_ii

/--
info: RainbowTrees.proposition_5_5_iii.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} {k :
    ℕ} (hk : 2 ≤ k)
  (e : G ≃g SimpleGraph.cycleGraph (k ^ 2)) :
  ∃ P,
    (∀ (i : Fin k), RainbowTrees.IsConnectedPartition G (P i)) ∧
      (∀ (i : Fin k), (P i).parts.card = k) ∧ ¬∃ B, RainbowTrees.IsRainbow G P B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_5_5_iii

/--
info: 'RainbowTrees.proposition_5_5_iii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_5_5_iii

/--
info: RainbowTrees.exists_refinement_spanning.{u_1} {V : Type u_1} [Fintype V] {G T : SimpleGraph
    V} (hT : T.IsTree)
  (hTG : T ≤ G) (P : Finpartition Finset.univ) (hP : RainbowTrees.IsConnectedPartition G P) :
  ∃ P',
    RainbowTrees.IsConnectedPartition T P' ∧
      P'.parts.card + T.edgeFinset.card ≤ P.parts.card + G.edgeFinset.card ∧ ∀ S ∈ P'.parts, ∃ S'
    ∈ P.parts, S ⊆ S'
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.exists_refinement_spanning

/--
info: 'RainbowTrees.exists_refinement_spanning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.exists_refinement_spanning

/--
info: def RainbowTrees.HasLongCycle.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) => ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 4 ≤ p.length
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.HasLongCycle

/--
info: 'RainbowTrees.HasLongCycle' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.HasLongCycle

/--
info: RainbowTrees.lemma_7_1.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V] (hG :
    G.Connected)
  (h : RainbowTrees.HasLongCycle G) :
  ∃ P,
    (∀ (i : Fin 2), RainbowTrees.IsConnectedPartition G (P i)) ∧
      (∀ (i : Fin 2), (P i).parts.card = 2) ∧
        (¬∃ B, RainbowTrees.IsRainbow G P B) ∧
          ¬∃ A,
              TopComb.TreePartitions.IsAllocation A ∧
                ∀ (i : Fin 2), RainbowTrees.IsConnectedSet G (A i) ∧ ∃ S ∈ (P i).parts, S ⊆ A i
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_7_1

/--
info: 'RainbowTrees.lemma_7_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_7_1

/--
info: RainbowTrees.lemma_7_1_properties.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V] (hG
    : G.Connected)
  (h : RainbowTrees.HasLongCycle G) : ¬RainbowTrees.RainbowPartitionProperty G ∧
    ¬RainbowTrees.PackingProperty G
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_7_1_properties

/--
info: 'RainbowTrees.lemma_7_1_properties' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_7_1_properties

/--
info: def RainbowTrees.IsNonseparable.{u_1} : {V : Type u_1} → SimpleGraph V → Finset V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) (B : Finset V) =>
  RainbowTrees.IsConnectedSet G B ∧ ∀ v ∈ B, (B.erase v).Nonempty → RainbowTrees.IsConnectedSet G
    (B.erase v)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsNonseparable

/--
info: 'RainbowTrees.IsNonseparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsNonseparable

/--
info: def RainbowTrees.IsBlock.{u_1} : {V : Type u_1} → SimpleGraph V → Finset V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) (B : Finset V) => Maximal (RainbowTrees.IsNonseparable G) B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsBlock

/--
info: 'RainbowTrees.IsBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsBlock

/--
info: def RainbowTrees.IsTriangularCactus.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  G.Connected ∧
    ∀ (B : Finset V), RainbowTrees.IsBlock G B → G.IsClique ↑B ∧ (B.card = 2 ∨ B.card = 3 ∨ ↑B =
    Set.univ ∧ B.card = 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsTriangularCactus

/--
info: 'RainbowTrees.IsTriangularCactus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsTriangularCactus

/--
info: RainbowTrees.lemma_7_2.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V] (hG :
    G.Connected) :
  ¬RainbowTrees.HasLongCycle G ↔ RainbowTrees.IsTriangularCactus G
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_7_2

/--
info: 'RainbowTrees.lemma_7_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_7_2

/--
info: RainbowTrees.lemma_7_3_rainbow.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V]
  (hG : RainbowTrees.IsTriangularCactus G) : RainbowTrees.RainbowPartitionProperty G
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_7_3_rainbow

/--
info: 'RainbowTrees.lemma_7_3_rainbow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_7_3_rainbow

/--
info: RainbowTrees.lemma_7_3_packing.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V]
  (hG : RainbowTrees.IsTriangularCactus G) : RainbowTrees.PackingProperty G
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.lemma_7_3_packing

/--
info: 'RainbowTrees.lemma_7_3_packing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.lemma_7_3_packing

/--
info: RainbowTrees.theorem_7_4.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V] (hG :
    G.Connected) :
  [RainbowTrees.IsTriangularCactus G, ¬RainbowTrees.HasLongCycle G,
    RainbowTrees.RainbowPartitionProperty G,
      RainbowTrees.PackingProperty G].TFAE
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_7_4

/--
info: 'RainbowTrees.theorem_7_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_7_4

/--
info: RainbowTrees.theorem_7_4_chores.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V] (hG :
    G.Connected) :
  RainbowTrees.IsTriangularCactus G ↔
    ∀ (n : ℕ),
      1 ≤ n →
        ∀ (κ : Fin n → Finset V → ℝ),
          (∀ (i : Fin n), RainbowTrees.IsMonotoneCost (κ i)) → ∃ B, RainbowTrees.IsMMSAllocation
    G κ B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_7_4_chores

/--
info: 'RainbowTrees.theorem_7_4_chores' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_7_4_chores

/--
info: def RainbowTrees.minValue.{u_1} : {V : Type u_1} → [inst : Fintype V] → (Finset V → ℝ) →
    Finpartition Finset.univ → ℝ :=
fun {V : Type u_1} [Fintype V] (u : Finset V → ℝ) (P : Finpartition Finset.univ) => ⨅ (S :
    ↥P.parts), u ↑S
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.minValue

/--
info: 'RainbowTrees.minValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.minValue

/--
info: def RainbowTrees.goodsMms.{u_1} : {V : Type u_1} → [Fintype V] → SimpleGraph V → (Finset V
    → ℝ) → ℕ → ℝ :=
fun {V : Type u_1} [Fintype V] (G : SimpleGraph V) (u : Finset V → ℝ) (n : ℕ) =>
  ⨆ (P : { P : Finpartition Finset.univ // RainbowTrees.IsConnectedPartition G P ∧ P.parts.card =
    n }),
    RainbowTrees.minValue u ↑P
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.goodsMms

/--
info: 'RainbowTrees.goodsMms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.goodsMms

/--
info: RainbowTrees.isLeast_minValue.{u_1} {V : Type u_1} [Fintype V] [Nonempty V] (u : Finset V →
    ℝ)
  (P : Finpartition Finset.univ) : IsLeast (u '' ↑P.parts) (RainbowTrees.minValue u P)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.isLeast_minValue

/--
info: 'RainbowTrees.isLeast_minValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.isLeast_minValue

/--
info: RainbowTrees.isGreatest_goodsMms.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} {n :
    ℕ} (u : Finset V → ℝ)
  (h : ∃ P, RainbowTrees.IsConnectedPartition G P ∧ P.parts.card = n) :
  IsGreatest (RainbowTrees.minValue u '' {P | RainbowTrees.IsConnectedPartition G P ∧
    P.parts.card = n})
    (RainbowTrees.goodsMms G u n)
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.isGreatest_goodsMms

/--
info: 'RainbowTrees.isGreatest_goodsMms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.isGreatest_goodsMms

/--
info: RainbowTrees.goodsMms_eq_zero_of_card_lt.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph
    V} {n : ℕ} (u : Finset V → ℝ)
  (h : Fintype.card V < n) : RainbowTrees.goodsMms G u n = 0
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.goodsMms_eq_zero_of_card_lt

/--
info: 'RainbowTrees.goodsMms_eq_zero_of_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.goodsMms_eq_zero_of_card_lt

/--
info: structure RainbowTrees.IsGoodsMMSAllocation.{u_1} {V : Type u_1} [Fintype V] {n : ℕ} (G :
    SimpleGraph V)
  (u : Fin n → Finset V → ℝ) (B : Fin n → Finset V) : Prop
number of parameters: 6
fields:
  RainbowTrees.IsGoodsMMSAllocation.connected : RainbowTrees.IsConnectedAllocation G B
  RainbowTrees.IsGoodsMMSAllocation.le_value : ∀ (i : Fin n), RainbowTrees.goodsMms G (u i) n ≤ u
    i (B i)
constructor:
  RainbowTrees.IsGoodsMMSAllocation.mk.{u_1} {V : Type u_1} [Fintype V] {n : ℕ} {G : SimpleGraph
    V}
    {u : Fin n → Finset V → ℝ} {B : Fin n → Finset V} (connected :
    RainbowTrees.IsConnectedAllocation G B)
    (le_value : ∀ (i : Fin n), RainbowTrees.goodsMms G (u i) n ≤ u i (B i)) :
    RainbowTrees.IsGoodsMMSAllocation G u B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print RainbowTrees.IsGoodsMMSAllocation

/--
info: 'RainbowTrees.IsGoodsMMSAllocation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.IsGoodsMMSAllocation

/--
info: RainbowTrees.proposition_6_4_goods.{u_1} {V : Type u_1} [Fintype V] {T : SimpleGraph V} {n
    : ℕ} (hT : T.IsTree)
  (hn : 1 ≤ n) {u : Fin n → Finset V → ℝ} (hu : ∀ (i : Fin n), RainbowTrees.IsMonotoneCost (u i))
    :
  ∃ B, RainbowTrees.IsGoodsMMSAllocation T u B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.proposition_6_4_goods

/--
info: 'RainbowTrees.proposition_6_4_goods' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.proposition_6_4_goods

/--
info: RainbowTrees.theorem_7_4_goods.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} (hG :
    G.Connected) :
  RainbowTrees.IsTriangularCactus G ↔
    ∀ (n : ℕ),
      1 ≤ n →
        ∀ (u : Fin n → Finset V → ℝ),
          (∀ (i : Fin n), RainbowTrees.IsMonotoneCost (u i)) → ∃ B,
    RainbowTrees.IsGoodsMMSAllocation G u B
-/
#guard_msgs (whitespace := lax) in
#check RainbowTrees.theorem_7_4_goods

/--
info: 'RainbowTrees.theorem_7_4_goods' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RainbowTrees.theorem_7_4_goods

/--
info: def TopComb.simplex.{u_3} : (K : Type u_3) → [Fintype K] → Set (K → ℝ) :=
fun (K : Type u_3) [Fintype K] => {p : K → ℝ | (∀ (j : K), 0 ≤ p j) ∧ ∑ j : K, p j = 1}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.simplex

/--
info: 'TopComb.simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplex

/--
info: def TopComb.FairDivision.simplexFace : {d : ℕ} → Finset (Fin (d + 1)) → Set (Fin (d + 1) →
    ℝ) :=
fun {d : ℕ} (I : Finset (Fin (d + 1))) => {x : Fin (d + 1) → ℝ | x ∈ TopComb.simplex (Fin (d +
    1)) ∧ ∀ j ∉ I, x j = 0}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.simplexFace

/--
info: 'TopComb.FairDivision.simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.simplexFace

/--
info: structure TopComb.FairDivision.IsKKMCover {d : ℕ} (C : Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    : Prop
number of parameters: 2
fields:
  TopComb.FairDivision.IsKKMCover.isClosed : ∀ (j : Fin (d + 1)), IsClosed (C j)
  TopComb.FairDivision.IsKKMCover.face_cover : ∀ (I : Finset (Fin (d + 1))),
      ∀ x ∈ TopComb.FairDivision.simplexFace I, ∃ j ∈ I, x ∈ C j
constructor:
  TopComb.FairDivision.IsKKMCover.mk {d : ℕ} {C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)}
    (isClosed : ∀ (j : Fin (d + 1)), IsClosed (C j))
    (face_cover : ∀ (I : Finset (Fin (d + 1))), ∀ x ∈ TopComb.FairDivision.simplexFace I, ∃ j ∈
    I, x ∈ C j) :
    TopComb.FairDivision.IsKKMCover C
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.IsKKMCover

/--
info: 'TopComb.FairDivision.IsKKMCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsKKMCover

/--
info: TopComb.FairDivision.colorful_kkm {d : ℕ} (C : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1)
    → ℝ))
  (hC : ∀ (i : Fin (d + 1)), TopComb.FairDivision.IsKKMCover (C i)) :
  ∃ x ∈ TopComb.simplex (Fin (d + 1)), ∃ τ, ∀ (i : Fin (d + 1)), x ∈ C i (τ i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.FairDivision.colorful_kkm

/--
info: 'TopComb.FairDivision.colorful_kkm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.colorful_kkm

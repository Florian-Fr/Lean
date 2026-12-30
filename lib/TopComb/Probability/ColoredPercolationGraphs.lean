module

public import TopComb.Probability.ColoredPercolationInfinite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.NormNum

/-!
# Applications to percolation on countable graphs

We use the product space of fair four-colorings of the edges of a simple graph.
The connectedness, triangle-freeness, pair connectivity and infinite cluster events
are measurable and monotone in the appropriate direction. In particular,
`infiniteCluster_bounds` gives (9) of Gladkov and Pak, *Positive dependence for
colored percolation*. No local finiteness or transitivity assumption is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory SimpleGraph Filter
open scoped Topology Classical

namespace TopComb.ColoredPercolation.Product

variable {V ι : Type*}

private theorem open_reachable {H : (ι → Bool) → SimpleGraph V}
    (h : ∀ a b, IsOpen {ω | (H ω).Adj a b}) (x y : V) :
    IsOpen {ω | (H ω).Reachable x y} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ω ⟨p⟩
  change ∀ᶠ t in 𝓝 ω, (H t).Reachable x y
  induction p with
  | nil => exact Eventually.of_forall fun _ => .refl _
  | @cons a b c hab _ ih =>
    filter_upwards [(h a b).mem_nhds hab, ih] with t ht ht'
    exact (SimpleGraph.Adj.reachable ht).trans ht'

private theorem open_bit (i : ι) : IsOpen {ω : ι → Bool | ω i = true} :=
  (isOpen_discrete ({true} : Set Bool)).preimage
    (show Continuous (fun x : ι → Bool => x i) from continuous_apply i)

section Bonds

variable (G : SimpleGraph V)

/-- Keep precisely the edges with open bits. The coordinates are the actual
edges of `G`, so absent edges receive no random variables. -/
def bonds (ω : G.edgeSet → Bool) : SimpleGraph V :=
  fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, ω ⟨e, h⟩ = true}

theorem bonds_mono : Monotone (bonds G) := by
  intro ω η h a b hab
  rw [bonds, fromEdgeSet_adj] at hab ⊢
  obtain ⟨⟨he, hω⟩, hne⟩ := hab
  exact ⟨⟨he, Bool.le_iff_imp.mp (h _) hω⟩, hne⟩

private theorem open_adj (a b : V) : IsOpen {ω | (bonds G ω).Adj a b} := by
  apply isOpen_iff_mem_nhds.mpr
  intro ω h
  obtain ⟨⟨he, hω⟩, hne⟩ := (fromEdgeSet_adj _).mp h
  filter_upwards [(open_bit ⟨s(a, b), he⟩).mem_nhds hω] with η hη
  exact (fromEdgeSet_adj _).mpr ⟨⟨he, hη⟩, hne⟩

/-- Ordered endpoints of a bond connectivity query. -/
def connects (x y : V) : Set (G.edgeSet → Bool) := {ω | (bonds G ω).Reachable x y}

theorem connects_upper (x y : V) : IsUpperSet (connects G x y) :=
  fun _ _ h => Reachable.mono (bonds_mono G h)

theorem connects_open (x y : V) : IsOpen (connects G x y) :=
  open_reachable (open_adj G) x y

/-- Membership of `x` in an infinite open cluster. -/
def infiniteCluster (x : V) : Set (G.edgeSet → Bool) :=
  {ω | Set.Infinite {y | (bonds G ω).Reachable x y}}

theorem infiniteCluster_upper (x : V) : IsUpperSet (infiniteCluster G x) :=
  fun _ _ h => Set.Infinite.mono fun _ => Reachable.mono (bonds_mono G h)

/-- The root connects outside every finite set precisely when its cluster is infinite. -/
theorem infiniteCluster_eq (x : V) :
    infiniteCluster G x = ⋂ s : Finset V, ⋃ y ∉ s, connects G x y := by
  ext ω
  constructor
  · intro h
    refine Set.mem_iInter.mpr fun s => ?_
    obtain ⟨y, hy, hys⟩ := Set.Infinite.exists_notMem_finset h s
    exact Set.mem_iUnion₂.mpr ⟨y, hys, hy⟩
  · intro h hf
    obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp h hf.toFinset)
    exact hy (hf.mem_toFinset.mpr hy')

/-- All vertices are in one open connected component. -/
def connected : Set (G.edgeSet → Bool) := {ω | (bonds G ω).Connected}

/-- No three vertices span three open edges. -/
def triangleFree : Set (G.edgeSet → Bool) :=
  {ω | ∀ a b c, ¬ ((bonds G ω).Adj a b ∧ (bonds G ω).Adj b c ∧ (bonds G ω).Adj c a)}

theorem connected_upper : IsUpperSet (connected G) :=
  fun _ _ h => SimpleGraph.Connected.mono (bonds_mono G h)

theorem triangleFree_lower : IsLowerSet (triangleFree G) := by
  intro ω η h hη a b c ht
  have h' := bonds_mono G h
  exact hη a b c ⟨h' ht.1, h' ht.2.1, h' ht.2.2⟩

variable [Countable V]

theorem measurable_infiniteCluster (x : V) : MeasurableSet (infiniteCluster G x) := by
  rw [infiniteCluster_eq]
  exact MeasurableSet.iInter fun _ =>
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => connects_open G _ _).measurableSet

theorem measurable_connected : MeasurableSet (connected G) := by
  have he : connected G = (⋂ a, ⋂ b, connects G a b) ∩ {ω | Nonempty V} := by
    ext ω
    simp only [connected, connects, Set.mem_ofPred_eq, connected_iff, Preconnected, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [he]
  exact (MeasurableSet.iInter fun a =>
    MeasurableSet.iInter fun b => (connects_open G a b).measurableSet).inter
    (MeasurableSet.const _)

theorem measurable_triangleFree : MeasurableSet (triangleFree G) := by
  have he : triangleFree G = ⋂ a, ⋂ b, ⋂ c,
      ({ω | (bonds G ω).Adj a b} ∩
        ({ω | (bonds G ω).Adj b c} ∩ {ω | (bonds G ω).Adj c a}))ᶜ := by
    ext ω
    simp only [triangleFree, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun c =>
    ((open_adj G a b).inter ((open_adj G b c).inter (open_adj G c a))).measurableSet.compl

/-- Three possibly different pairs of vertices in the three percolations. -/
theorem six_vertices (x x' y y' z z' : V) :
    joint false (connects G x x') (connects G y y') (connects G z z') ≤
      (half G.edgeSet).real (connects G x x') * (half G.edgeSet).real (connects G y y') *
        (half G.edgeSet).real (connects G z z') ∧
    (half G.edgeSet).real (connects G x x') * (half G.edgeSet).real (connects G y y') *
        (half G.edgeSet).real (connects G z z') ≤
      joint true (connects G x x') (connects G y y') (connects G z z') :=
  upward (connects_open G _ _).measurableSet (connects_open G _ _).measurableSet
    (connects_open G _ _).measurableSet (connects_upper G _ _) (connects_upper G _ _)
    (connects_upper G _ _)

/-- Both dependence bounds for connected subgraphs. -/
theorem connected_bounds :
    joint false (connected G) (connected G) (connected G) ≤ (half G.edgeSet).real (connected G) ^ 3 ∧
    (half G.edgeSet).real (connected G) ^ 3 ≤ joint true (connected G) (connected G) (connected G) := by
  have h := measurable_connected G
  have h' := connected_upper G
  simpa only [pow_succ, pow_zero, one_mul] using upward h h h h' h' h'

/-- Triangle-free subgraphs satisfy the reversed dependence bounds. -/
theorem triangleFree_bounds :
    (half G.edgeSet).real (triangleFree G) ^ 3 ≤
      joint false (triangleFree G) (triangleFree G) (triangleFree G) ∧
    joint true (triangleFree G) (triangleFree G) (triangleFree G) ≤
      (half G.edgeSet).real (triangleFree G) ^ 3 := by
  have h := measurable_triangleFree G
  have h' := triangleFree_lower G
  simpa only [pow_succ, pow_zero, one_mul] using downward h h h h' h' h'

/-- Infinite clusters at three potentially different roots, without any lattice symmetry. -/
theorem three_infiniteClusters (x y z : V) :
    (half G.edgeSet).real (infiniteCluster G x) * (half G.edgeSet).real (infiniteCluster G y) *
        (half G.edgeSet).real (infiniteCluster G z) ≤
      joint true (infiniteCluster G x) (infiniteCluster G y) (infiniteCluster G z) :=
  (upward (measurable_infiniteCluster G _) (measurable_infiniteCluster G _)
    (measurable_infiniteCluster G _) (infiniteCluster_upper G _) (infiniteCluster_upper G _)
    (infiniteCluster_upper G _)).2

/-- Gladkov and Pak, (8)–(9). The probability of simultaneous connection to infinity
in `ab, ac, ad` lies between the cube and the square of the half-percolation probability. -/
theorem infiniteCluster_bounds (x : V) :
    (half G.edgeSet).real (infiniteCluster G x) ^ 3 ≤
      joint true (infiniteCluster G x) (infiniteCluster G x) (infiniteCluster G x) ∧
    joint true (infiniteCluster G x) (infiniteCluster G x) (infiniteCluster G x) ≤
      (half G.edgeSet).real (infiniteCluster G x) ^ 2 :=
  cube_le_joint_le_square (measurable_infiniteCluster G x) (infiniteCluster_upper G x)

end Bonds

end TopComb.ColoredPercolation.Product

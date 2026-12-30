module

public import TopComb.ThinBands.Sampling
public import TopComb.ZigzagDistance.LevelSets

/-!
# The elementary level-set sweep on metric graphs

An exceptional set for the distance function can be enlarged by
any specified finite set of forbidden cuts. Positive homology vanishes
at all vertices of the resulting level-set zigzag.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

open CategoryTheory.Limits TopComb.ZigzagDistance

variable (G : Network.{u}) (u : G.Space) {S : Set ℝ}

/-- In the graph case the two outer slices are beyond the full radial range. -/
theorem graph_sweep (hS : S.Finite) :
    ∃ n : ℕ, ∃ s : ℕ → ℝ, StrictMono s ∧ s 0 < 0 ∧ G.height < s n ∧
      (∀ i, i ≤ n → s i ∉ G.exceptional u ∪ S) ∧
      ∀ i < n, (G.exceptional u ∩ Icc (s i) (s (i+1))).Subsingleton := by
  obtain ⟨n,s,hm,hl,hr,hh,hb⟩ :=
    strict_sweep ((G.exceptional_finite u).union hS) 0 G.height
  refine ⟨n,s,hm,hl,hr,hh,?_⟩
  intro i hi x hx y hy
  exact hb i hi ⟨.inl hx.1,hx.2⟩ ⟨.inl hy.1,hy.2⟩

variable {n : ℕ} {s : ℕ → ℝ}

/-- Both the singleton levels and the interlevel sets contain at most one
exceptional height in the sweep. -/
theorem sweep_thin
    (h : ∀ i < n, (G.exceptional u ∩ Icc (s i) (s (i+1))).Subsingleton)
    (i : Band n) : (Band.slab s i ∩ G.exceptional u).Subsingleton := by
  have hi := i.bound
  rcases (show i.right = i.left ∨ i.left < n ∧ i.right = i.left + 1 by
    unfold Band.left Band.right
    omega) with he | ⟨hl,he⟩
  · rw [Band.slab,he,Icc_self]
    exact fun _ ha _ hb => (Set.mem_singleton_iff.mp ha.1).trans
      (Set.mem_singleton_iff.mp hb.1).symm
  rw [Band.slab,he,inter_comm]
  exact h i.left hl

theorem sweep_vanish
    (h : ∀ i < n, (G.exceptional u ∩ Icc (s i) (s (i+1))).Subsingleton)
    (hs : Monotone s) (k : Type u) [Field k] {p : ℕ} (hp : 0 < p) (i : Band n) :
    IsZero ((homology k p (sweep (fun x => dist x u) n hs)).obj i) :=
  radial_vanish G u (ModuleCat.of k k) (sweep_thin G u h i) hp

/-- The two endpoints of the sweep are empty. -/
theorem outer_levels (hl : s 0 < 0) (hr : G.height < s n) :
    IsEmpty (Level (fun x => dist x u) (s 0)) ∧
      IsEmpty (Level (fun x => dist x u) (s n)) :=
  ⟨⟨fun x => hl.not_ge (x.property ▸ dist_nonneg)⟩,
    ⟨fun x => hr.not_ge (x.property ▸ G.bound x.val u)⟩⟩

end TopComb.ThinBands

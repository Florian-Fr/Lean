module

public import TopComb.RealPyramid.Separation
public import TopComb.RealPyramid.Fold

/-!
# Elementary bands with a fixed turning height

At the two outer cuts there can be spurious exceptional values
from extended affine edge branches. Intersecting the slab with the
diameter interval leaves its underlying subspace unchanged.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open TopComb.BandDiamonds TopComb.GraphDiagrams TopComb.GraphConstancy

namespace Graph

variable (G : Network.{u}) (v : G.Space)
local notation "diam" => Metric.diam (univ : Set G.Space)

variable (hC : Levels G v C)

include hC in
theorem regular_between (hi : 0 < i) (hn : i < n) :
    Regular (fun x => dist x v) (S.s i) := by
  have low := (S.gap i hn.le ⟨i-1,by omega⟩).1 (by simp; omega)
  have high := (S.gap i hn.le ⟨i,hn⟩).2 le_rfl
  have inside (b : Fin n) := hC.inside (S.exhaust.subset ⟨b,rfl⟩)
  exact hC.regular _ ⟨(inside _).1.trans low.le,high.le.trans (inside _).2⟩
    (S.regular i hn.le)

include hC in
theorem exact_tiles (k : Type u) [Field k] :
    ExactTiles k (fun x => dist x v) S.mono.monotone n := by
  intro i j hij hn
  exact diamond k (continuous_id.dist continuous_const)
    (S.mono (Nat.lt_succ_self i)) (S.mono.monotone hij) (S.mono (Nat.lt_succ_self j))
    (regular_between S G v hC (by omega) (by omega))
    (regular_between S G v hC (by omega) (by omega))

include hC in
theorem one (x : Band n) : (Band.slab S.s x ∩ cuts G v).Subsingleton := by
  have hx := x.bound
  rcases (show x.right = x.left ∨ x.left < n ∧ x.right = x.left+1 by
    unfold Band.left Band.right; omega) with he|⟨hi,he⟩
  · rw [Band.slab,he,Icc_self]
    exact fun _ ha _ hb => (Set.mem_singleton_iff.mp ha.1).trans
      (Set.mem_singleton_iff.mp hb.1).symm
  rw [Band.slab,he]
  exact fun _ ha _ hb => S.one x.left hi ⟨hC.includes ha.2,ha.1⟩ ⟨hC.includes hb.2,hb.1⟩

include hC in
theorem vanish (x : Band n) (k : Type u) [Field k] {p : ℕ} (hp : 0 < p) :
    Limits.IsZero ((homology k p (sweep (fun y => dist y v) n S.mono.monotone)).obj x) := by
  let a := max 0 (S.s x.left)
  let b := min diam (S.s x.right)
  have he : {y : G.Space | dist y v ∈ Band.slab S.s x} =
      {y : G.Space | dist y v ∈ Icc a b} := by
    ext y
    have hy := radial_range G v y
    simp only [a,b,Set.mem_ofPred_eq,Band.slab,mem_Icc,max_le_iff,le_min_iff,hy.1,hy.2,
      true_and]
  have hh : Icc a b ∩ G.exceptional v ⊆ Band.slab S.s x ∩ cuts G v := by
    intro t ht
    obtain ⟨⟨hl,hr⟩,hu⟩ := ht
    exact ⟨⟨(max_le_iff.mp hl).2,(le_min_iff.mp hr).2⟩,hu,(max_le_iff.mp hl).1,
      (le_min_iff.mp hr).1⟩
  change Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) p).obj
    (ModuleCat.of k k)).obj (TopCat.of {y : G.Space | dist y v ∈ Band.slab S.s x}))
  rw [he]
  exact radial_vanish G v (ModuleCat.of k k)
    (fun _ ha _ hb => one S G v hC x (hh ha) (hh hb)) hp

include hC in
theorem zero_degree {k : Type u} [Field k]
    (D : Diagrams k (fun x => dist x v) S.mono.monotone n) (z : Occ D) : z.1 = 0 := by
  obtain ⟨x,hx⟩ := (D z.1).birth z.2
  by_contra hn
  exact occupied (D z.1) z.2 x ⟨hx.ge,hx.le.trans ((D z.1).point z.2).ordered⟩
    (vanish S G v hC x k (Nat.pos_of_ne_zero hn))

end Graph

end TopComb.RealPyramid

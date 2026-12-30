module

public import TopComb.BandDiamonds.Sequence
public import TopComb.GraphDiagrams.Morse

/-!
# Strong diamonds of graph distance functions

Every basepoint determines a finite exceptional set. All pyramid
squares on bands with interior endpoints outside it satisfy the exact
diamond principle, including intersections of width zero.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

open TopComb.GraphDiagrams

/-- A common exceptional set for all cuts in the pyramid. -/
theorem graph_regular (G : Network.{u}) (v : G.Space) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S, Regular (fun x => dist x v) t := by
  obtain ⟨S,hS,h⟩ := G.morse v
  refine ⟨S,hS,fun t ht => ?_⟩
  obtain ⟨l,r,⟨hl,hr⟩,hI⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hS.isClosed.isOpen_compl.mem_nhds ht)
  obtain ⟨Y,Yt,_,_,_,_,e,_,_,_,he,_⟩ :=
    h (Ioo l r) isPreconnected_Ioo (disjoint_left.mpr fun _ hi hs => hI hi hs)
  exact ⟨l,r,hl,hr,⟨⟨Y,e,he⟩⟩⟩

/-- The full family of Mayer–Vietoris diamonds for one metric graph. -/
theorem graph_diamonds (G : Network.{u}) (v : G.Space) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ (k : Type u) [Field k] ⦃a b c d : ℝ⦄
      (ha : a < b) (_ : b ≤ c) (hd : c < d), b ∉ S → c ∉ S →
        Diamond k (fun x => dist x v) ha.le hd.le := by
  obtain ⟨S,hS,h⟩ := graph_regular G v
  exact ⟨S,hS,fun k _ _ _ _ _ ha hbc hd hb hc =>
    diamond k (continuous_id.dist continuous_const) ha hbc hd (h _ hb) (h _ hc)⟩

end TopComb.BandDiamonds

module

public import TopComb.Graph.LoopGraph
public import TopComb.Hom.Forest

/-!
# Chapter 18, Section 5: Hom complexes of trees and forests

D. N. Kozlov, *Combinatorial Algebraic Topology*, Corollary 18.23, p. 324.

`HomSp T.Adj G.Adj` is the space `Hom(T, G)`. The sphere `𝕊^{n-2}` is the unit sphere of `ℝ^{n-1}`;
for `n = 1` it is empty.
-/

@[expose] public section

open TopComb TopComb.HomComplex
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {V : Type} [Finite V]

/-- **Corollary 18.23 (1)** (p. 324). Let `T` be a finite tree and `i : K₂ → T` a homomorphism, that
is, an edge of `T`. The map `Hom(T, K_n) → Hom(K₂, K_n) ≅ Bip(K_n)` induced by `i` is a homotopy
equivalence. -/
theorem corollary_18_23_1 {T : SimpleGraph V} (hT : T.IsTree)
    (i : (LoopGraph.complete 2).Adj →r T.Adj) (n : ℕ) :
    ∃ e : HomSp T.Adj (LoopGraph.complete n).Adj ≃ₕ
        HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete n).Adj,
      e.toFun = HomSp.comap i :=
  HomSp.exists_homotopyEquiv_comap_of_isTree hT i _

/-- **Corollary 18.23 (1)** (p. 324) for an arbitrary graph `H`, possibly with loops, in place of
`K_n`: the map `Hom(T, H) → Hom(K₂, H)` induced by an edge of a finite tree is a homotopy
equivalence. -/
theorem corollary_18_23_1_general {W : Type} [Fintype W] {T : SimpleGraph V} (hT : T.IsTree)
    (i : (LoopGraph.complete 2).Adj →r T.Adj) (H : LoopGraph W) :
    ∃ e : HomSp T.Adj H.Adj ≃ₕ HomSp (LoopGraph.complete 2).Adj H.Adj,
      e.toFun = HomSp.comap i :=
  HomSp.exists_homotopyEquiv_comap_of_isTree hT i _

/-- **Corollary 18.23 (1)** (p. 324), the homotopy type. If `T` is a finite tree with at least one
edge and `n ≥ 1`, then `Hom(T, K_n) ≃ 𝕊^{n-2}`. -/
theorem corollary_18_23_1_sphere {T : SimpleGraph V} (hT : T.IsTree) (hE : ∃ a b, T.Adj a b)
    {n : ℕ} (hn : 1 ≤ n) : Nonempty (HomSp T.Adj (LoopGraph.complete n).Adj ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
  obtain ⟨a, b, hab⟩ := hE
  have : Nontrivial V := ⟨a, b, hab.ne⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact HomSp.nonempty_homotopyEquiv_sphere_of_isTree hT m

/-- **Corollary 18.23 (2)** (p. 324). If `F` is a finite forest and `n ≥ 1`, then `Hom(F, K_n)` is
homotopy equivalent to the product of spheres `𝕊^{n-2}`, one for each connected component of `F`
with at least two vertices. -/
theorem corollary_18_23_2 {F : SimpleGraph V} (hF : F.IsAcyclic) {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (HomSp F.Adj (LoopGraph.complete n).Adj ≃ₕ
      ({T : F.ConnectedComponent // T.supp.Nontrivial} →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact HomSp.nonempty_homotopyEquiv_of_isAcyclic hF m

end CombinatorialAlgebraicTopology

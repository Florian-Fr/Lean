module

public import TopComb.GrunbaumColoring.GenusFour
public import TopComb.GrunbaumColoring.PolyhedralJoins

/-!
# Counterexamples in every genus at least three

* `TopComb.GrunbaumColoring.exists_isStarProduct`: two cubic graphs have a star product at any two
  vertices.
* `TopComb.GrunbaumColoring.exists_not_edgeColorable_of_three_le`: **for every `g ≥ 3` there is a
  cubic graph on `54 + 12 (g - 3)` vertices with a polyhedral embedding in the closed orientable
  surface of genus `g` and without Tait colouring.**

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 5.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

/-- Two cubic graphs have a star product at any two vertices. -/
theorem exists_isStarProduct {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsCubic G) (hH : IsCubic H) (v : V) (w : W) :
    ∃ (U : Type) (D : SimpleGraph U), Finite U ∧ Nat.card U + 2 = Nat.card V + Nat.card W ∧
      IsStarProduct G v H w D := by
  classical
  have := hG.finite_neighborSet v
  obtain ⟨e⟩ : Nonempty (G.neighborSet v ≃ H.neighborSet w) := by
    have h1 : Finite (G.neighborSet v) := hG.finite_neighborSet v
    have h2 : Finite (H.neighborSet w) := hH.finite_neighborSet w
    exact Finite.card_eq.1 (by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hG v, hH w])
  obtain ⟨x, hx⟩ : (G.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos (hG.finite_neighborSet v), hG v]
    decide
  let y := e ⟨x, hx⟩
  have h := isVertexJoin_vertexJoin G v H w
    (p := fun x' => if h : G.Adj v x' then e ⟨x', h⟩ else w)
    (q := fun y' => if h : H.Adj w y' then e.symm ⟨y', h⟩ else v)
    (fun x' hx' => by
      have h1 := (e ⟨x', hx'⟩).2
      rw [SimpleGraph.mem_neighborSet] at h1
      simp [hx', h1])
    (fun y' hy' => by
      have h1 := (e.symm ⟨y', hy'⟩).2
      rw [SimpleGraph.mem_neighborSet] at h1
      simp [hy', h1])
    ⟨x, SimpleGraph.Adj.ne' hx⟩ ⟨y.1, SimpleGraph.Adj.ne' y.2⟩
  exact ⟨_, _, h.finite, h.card_eq, _, _, _, _, h⟩

/-- **Grünbaum's edge-colouring conjecture has counterexamples in every orientable genus at least
three** (title and Section 5 of arXiv:2612.12823). For every `g ≥ 3` there is a cubic graph on
`54 + 12 (g - 3)` vertices that has a polyhedral embedding in the closed orientable surface of
genus `g` and no Tait colouring. -/
theorem exists_not_edgeColorable_of_three_le (g : ℕ) (hg : 3 ≤ g) :
    ∃ G : SimpleGraph (Fin (54 + 12 * (g - 3))), IsCubic G ∧ HasPolyhedralEmbedding G g ∧
      ¬ G.EdgeColorable 3 := by
  induction g, hg using Nat.le_induction with
  | base => exact ⟨genusThreeGraph, isCubic_genusThreeGraph, hasPolyhedralEmbedding_genusThreeGraph,
      not_edgeColorable_genusThreeGraph⟩
  | succ g hg ih =>
    obtain ⟨G, h1, h2, h3⟩ := ih
    obtain ⟨U, D, hU, hcard, hD⟩ := exists_isStarProduct h1 isCubic_heawoodGraph
      ⟨0, by omega⟩ 13
    have h4 := hD.isCubic h1 isCubic_heawoodGraph
    have h5 := hD.hasPolyhedralEmbedding h1 isCubic_heawoodGraph h2
      hasPolyhedralEmbedding_heawoodGraph
    have h6 : Nat.card U = 54 + 12 * (g + 1 - 3) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      omega
    let e := SimpleGraph.Iso.map (Finite.equivFinOfCardEq h6) D
    exact ⟨_, h4.of_iso e, h5.of_iso h4 e, fun h7 => h3
      (hD.edgeColorable_left h1 isCubic_heawoodGraph (edgeColorable_three_of_iso e.symm h7))⟩

end TopComb.GrunbaumColoring

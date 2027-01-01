module

public import TopComb.TverbergGraphs.ComponentConnectivity

/-!
# Tverberg graphs whose blocks are chordal graphs or cycles

Let `r ≥ 2`, `d ≥ 1`, `N = (d + 1)(r - 1)`, and let `H` be a graph on the vertices of `Δ_n` whose
blocks are chordal graphs or cycles and whose degrees are at most `r - 1`. The connectivity of the
complexes of partial proper list colorings of `H` and the `G`-box criterion show that `H` is a
Tverberg graph for affine maps if `n ≥ N + max {ε_r(H), ε_q(H) - 1}` for a prime power `q` that
divides `r`. If `r` is a prime power and `n ≥ N + ε_r(H)`, then `H` is a Tverberg graph for
continuous maps.

* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isPrimePow`: the statement for a prime power
  `q` that divides `r`;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_graphDeficit`: **Theorem 1.2 of
  arXiv:2611.41670**;
* `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_graphDeficit`: the first statement of
  **Corollary 1.6 of arXiv:2611.41670**.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergGraphs

open TverbergCounts

/-- The coloring complex of a graph `H` with `v` vertices whose blocks are chordal graphs or cycles
is homologically `(v - 2 - ε_r(H))`-connected, where `r` is the number of colors. -/
theorem isAcyclicBelow_coloringComplex_of_graphDeficit {V : Type} [Fintype V] {H : SimpleGraph V}
    {r k : ℕ} {R : Type*} [CommRing R] (hr : 1 ≤ r) (hH : IsBlockChordalOrCycle H)
    (hk : k + graphDeficit H r ≤ Fintype.card V) :
    IsAcyclicBelow R (coloringComplex (Fin r) H) k := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact isAcyclicBelow_listColoringComplex_of_graphDeficit (π := fun _ : Fin r => ()) hH
    (by simp) (fun _ => univ_nonempty) (fun _ _ _ _ _ => mem_univ _) hk

variable {n d r : ℕ} {H : SimpleGraph (Fin (n + 1))}

/-- **Theorem 1.2 of arXiv:2611.41670 for a prime power `q` that divides `r`.** Let `r ≥ 2`, `d ≥
1`, `N = (d + 1)(r - 1)`, and let `H` be a graph on the vertices of `Δ_n` whose blocks are chordal
graphs or cycles and whose degrees are at most `r - 1`. If `n ≥ N + max {ε_r(H), ε_q(H) - 1}`, then
`H` is a Tverberg graph for affine maps. -/
theorem isTverbergGraph_affineMaps_of_isPrimePow {q : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hq : IsPrimePow q) (hqr : q ∣ r) (hH : IsBlockChordalOrCycle H)
    (hdeg : ∀ v, (H.neighborSet v).ncard ≤ r - 1)
    (hn : (d + 1) * (r - 1) + max (graphDeficit H r) (graphDeficit H q - 1) ≤ n) :
    IsTverbergGraph r (affineMaps n d) H := by
  obtain ⟨p, α, hp, -, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have : Fact p.Prime := ⟨hp⟩
  have h1 := le_max_left (graphDeficit H r) (graphDeficit H (p ^ α) - 1)
  have h2 := le_max_right (graphDeficit H r) (graphDeficit H (p ^ α) - 1)
  refine isTverbergGraph_affineMaps_of_isAcyclicBelow (p := p) (α := α) hd hr hqr hdeg
    (isAcyclicBelow_coloringComplex_of_graphDeficit (by omega) hH ?_) fun ι _ π hπ L hne hL =>
      isAcyclicBelow_listColoringComplex_of_graphDeficit hH hπ hne hL ?_
  · rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_fin]
    omega

/-- **Theorem 1.2 of arXiv:2611.41670.** Let `r ≥ 2`, `d ≥ 1`, `N = (d + 1)(r - 1)`, and let `H` be
a graph on the vertices of `Δ_n` whose blocks are chordal graphs or cycles and whose degrees are at
most `r - 1`. If `n ≥ N + max {ε_r(H), ε_{b(r)}(H) - 1}`, where `b(r)` is the largest prime power
that divides `r`, then `H` is a Tverberg graph for affine maps `Δ_n → ℝ^d`. (The subtraction of
natural numbers gives the same maximum, since `ε_r(H) ≥ 0`, and the hypothesis contains `n ≥ N`.) -/
theorem isTverbergGraph_affineMaps_of_graphDeficit (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hH : IsBlockChordalOrCycle H) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ r - 1)
    (hn : (d + 1) * (r - 1) +
      max (graphDeficit H r) (graphDeficit H (largestPrimePower r) - 1) ≤ n) :
    IsTverbergGraph r (affineMaps n d) H :=
  isTverbergGraph_affineMaps_of_isPrimePow hr hd (largestPrimePower_spec hr).1
    (largestPrimePower_spec hr).2 hH hdeg hn

/-- **Corollary 1.6 of arXiv:2611.41670, first statement.** Let `q` be a prime power, `d ≥ 1`,
`N = (d + 1)(q - 1)`, and let `H` be a graph on the vertices of `Δ_n` whose blocks are chordal
graphs or cycles and whose degrees are at most `q - 1`. If `n ≥ N + ε_q(H)`, then `H` is a Tverberg
graph for continuous maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_continuousMaps_of_graphDeficit {q : ℕ} (hq : IsPrimePow q) (hd : 1 ≤ d)
    (hH : IsBlockChordalOrCycle H) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ q - 1)
    (hn : (d + 1) * (q - 1) + graphDeficit H q ≤ n) :
    IsTverbergGraph q (continuousMaps n d) H := by
  have hq2 := hq.two_le
  obtain ⟨p, α, hp, -, h⟩ := (isPrimePow_nat_iff q).1 hq
  have : Fact p.Prime := ⟨hp⟩
  refine isTverbergGraph_continuousMaps_of_isAcyclicBelow (p := p) (α := α) hd hq2 h.symm hdeg
    (isAcyclicBelow_coloringComplex_of_graphDeficit (by omega) hH ?_)
  rw [Fintype.card_fin]
  omega

end TopComb.TverbergGraphs

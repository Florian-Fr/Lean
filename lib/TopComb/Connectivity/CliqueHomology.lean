module

public import TopComb.Connectivity.Bridge
public import TopComb.Connectivity.CliqueConn
public import TopComb.Nerve.Polyhedron
public import TopComb.Simplicial.Homology.Bridge
public import TopComb.Simplicial.Homology.FlagVanishing

/-!
# Common neighbours and the homology of clique complexes

If every set of at most `m` vertices of a finite graph has a common neighbour, then the reduced
homology of the clique complex, with coefficients in any commutative ring, vanishes in all degrees
`j` with `2 j + 2 ≤ m` (`TopComb.SetChain.hZero_cliqueFaces_of_commonNbr`,
`TopComb.CliqueConn.isZero_singularHomology_cliqueComplex_of_commonNbr`).

This is the homological form of the theorem of R. Meshulam, *The clique complex and hypergraph
matching*, Combinatorica 21 (2001), 89–94, as quoted in Theorem 3.1 of M. Kahle, *Topology of random
clique complexes*, Discrete Math. 309 (2009). It is deduced from the homotopical form
`TopComb.isConnBelow_cliqueCx_meshulam`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace TopComb

variable {β : Type} [Fintype β]

/-- If every set of at most `m` vertices has a common neighbour, the realization of the clique
complex is `(⌊m/2⌋ − 1)`-connected. -/
theorem CliqueConn.isConnBelow_cliqueComplex_of_commonNbr (G : SimpleGraph β) {m : ℕ}
    (h : ∀ S : Finset β, S.card ≤ m → ∃ x, ∀ v ∈ S, G.Adj x v) :
    IsConnBelow (m / 2) G.cliqueComplex.Realization := by
  classical
  have hK : G.cliqueComplex.toPreAbstractSimplicialComplex =
      cliqueCx G ↑(Finset.univ : Finset β) := by
    refine SetLike.ext fun s => ?_
    rw [mem_cliqueCx]
    simp
  refine (IsConnBelow.homeomorph_iff ((Nerve.realizationHomeomorph _).trans
    (Nerve.congrHomeomorph hK)) _).2 (isConnBelow_cliqueCx_meshulam m Finset.univ fun S _ hS => ?_)
  obtain ⟨x, hx⟩ := h S hS
  exact ⟨x, mem_commonNbhd.2 ⟨Finset.mem_univ x, hx⟩⟩

/-- **Meshulam's theorem on clique complexes, in singular homology.** If every set of at most `m`
vertices of a finite graph has a common neighbour, the homology of the clique complex vanishes in
the degrees `j ≥ 1` with `2 j + 2 ≤ m`, for coefficients in any ring. For the reduced homology in
degree `0` see `TopComb.SetChain.hZero_cliqueFaces_of_commonNbr`.
R. Meshulam, *The clique complex and hypergraph matching*, Combinatorica 21 (2001). -/
theorem CliqueConn.isZero_singularHomology_cliqueComplex_of_commonNbr (R : Type) [Ring R]
    (G : SimpleGraph β) {m j : ℕ} (h : ∀ S : Finset β, S.card ≤ m → ∃ x, ∀ v ∈ S, G.Adj x v)
    (hj : 1 ≤ j) (hjm : 2 * j + 2 ≤ m) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) j).obj
      (ModuleCat.of R R)).obj (TopCat.of G.cliqueComplex.Realization)) :=
  (isConnBelow_succ_iff_isNConnected'.1
    ((isConnBelow_cliqueComplex_of_commonNbr G h).mono (by omega : j + 1 ≤ m / 2)))
      |>.isZero_singularHomology R hj le_rfl

/-- **Meshulam's theorem on clique complexes, in simplicial homology.** If every set of at most `m`
vertices of a finite graph has a common neighbour, the reduced simplicial homology of the clique
complex vanishes in all degrees `j` with `2 j + 2 ≤ m`, for coefficients in any commutative ring.
R. Meshulam, *The clique complex and hypergraph matching*, Combinatorica 21 (2001); quoted in
Theorem 3.1 of M. Kahle, *Topology of random clique complexes*, Discrete Math. 309 (2009). -/
theorem SetChain.hZero_cliqueFaces_of_commonNbr [LinearOrder β] (R : Type) [CommRing R]
    (G : SimpleGraph β) {m j : ℕ} (h : ∀ S : Finset β, S.card ≤ m → ∃ x, ∀ v ∈ S, G.Adj x v)
    (hjm : 2 * j + 2 ≤ m) : HZero R (cliqueFaces G Finset.univ) j := by
  cases j with
  | zero =>
    obtain ⟨r, -⟩ := h ∅ (by simp)
    refine acyc_one_of_reach R (r := r) fun v _ => ?_
    obtain ⟨x, hx⟩ := h {r, v} (Finset.card_le_two.trans hjm)
    have h1 := hx r (by simp)
    have h2 := hx v (by simp)
    refine .tail (.single (b := x) ?_) ?_
    · simpa [cliqueFaces, SimpleGraph.isClique_pair] using fun _ => h1.symm
    · simpa [cliqueFaces, SimpleGraph.isClique_pair] using fun _ => h2
  | succ i =>
    have hc : cxFaces G.cliqueComplex = cliqueFaces G Finset.univ := by
      ext s
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [cxFaces, cliqueFaces]
      · simp [cxFaces, cliqueFaces, hs, hs.ne_empty]
    rw [← hc, ← isZero_singularHomology_iff_hZero]
    exact CliqueConn.isZero_singularHomology_cliqueComplex_of_commonNbr R G h (by omega) hjm

end TopComb

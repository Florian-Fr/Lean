module

public import TopBounds.Attr
public import TopComb.Index.Use
public import TopComb.Index.BoxComplexJoin
public import TopComb.Index.Spaces
public import TopComb.Nerve.NeighborhoodComplex
public import TopComb.Index.SchrijverBoxComplex
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

@[expose] public section

/-!
# Box complexes of graphs

The box complex `B₀(G)` of a finite simple graph `G` is the flag complex on two copies `V ⊔ V` of
the vertex set (`TopComb.BoxComplex.graph G`) whose simplices are the pairs `A ⊔ B` of vertex sets
with every vertex of `A` adjacent to every vertex of `B`; either side may be empty. Its points
(`TopComb.FlagComplex.points (TopComb.BoxComplex.graph G)`, with the topology of the simplex
`Δ^{V ⊔ V}`) carry the free involution `TopComb.BoxComplex.involution G` that exchanges the two
copies, and the statements regard it as a ℤ/2-space through `TopComb.Z2.ofInvolution`.
Matoušek's box complex `B(G)` (`TopComb.Lovasz.boxComplex G`, Definition 5.9.1 of *Using the
Borsuk–Ulam Theorem*) is the simplicial complex on two copies of the non-isolated vertices whose
simplices are the nonempty `A ⊔ B` with every vertex of `A` adjacent to every vertex of `B` and with
a common neighbour of `A` and one of `B`; the exchange of the copies acts freely on its
realization.

* `box-complex.z2.chain`: `ω(G) - 1 ≤ coind B₀(G) ≤ ind B₀(G) ≤ χ(G) - 1`. A coloring with `d + 1`
  colors gives an odd map to `S^d`, and a clique on `d + 1` vertices spans the boundary of the
  `(d + 1)`-dimensional cross-polytope inside `B₀(G)`.
* `box-complex.complete.z2`: `B₀(K_{d+1})` is the boundary of the `(d + 1)`-dimensional
  cross-polytope, and `ind = coind = d`, from the chain with `ω(K_{d+1}) = χ(K_{d+1}) = d + 1`.
* `box-complex.kneser.z2`: for the Kneser graph `KG(n, k)` (`SimpleGraph.kneserGraph (Fin n) k`),
  `ind B₀(KG(n, k)) = coind B₀(KG(n, k)) = n - 2k + 1` and `χ(KG(n, k)) = n - 2k + 2` (Lovász). The
  upper bound is the greedy coloring. The lower bound goes through the neighbourhood complex
  (`neighbourhood.conn`): `N(KG(n, k))` is `(n - 2k - 1)`-connected, so `B₀(KG(n, k))` is
  `(n - 2k)`-connected and its coindex is at least `n - 2k + 1`. A second proof of the lower bound
  goes through Gale's lemma: the odd map `S^{n-2k+1} → B₀(SG(n, k))` of `schrijver.z2.ind`,
  followed by the embedding `SG(n, k) → KG(n, k)`. The same embedding gives
  `ind B(KG(n, k)) = coind B(KG(n, k)) = ht B(KG(n, k)) = n - 2k`.
* `schrijver.z2.ind` (partial): for the Schrijver graph `SG(n, k)`
  (`SimpleGraph.schrijverGraph n k`), Gale's lemma gives an odd map `S^{n-2k+1} → B₀(SG(n, k))`
  through the lifted points `(wᵢ, 1)` and an equivariant map `S^{n-2k} → |B(SG(n, k))|`. With the
  coloring by `n - 2k + 2` colors, `ind B₀(SG(n, k)) = coind B₀(SG(n, k)) = n - 2k + 1`,
  `ind B(SG(n, k)) = coind B(SG(n, k)) = ht B(SG(n, k)) = n - 2k` and `χ(SG(n, k)) = n - 2k + 2`
  (Schrijver). The homotopy equivalence `Hom(K₂, SG(n, k)) ≃ S^{n-2k}` is not formalized.
* `box-complex.join` (partial): for the join `G * H` of graphs (`SimpleGraph.completeJoin`),
  `B₀(G * H)` is the join `B₀(G) * B₀(H)` (`TopComb.BoxComplex.joinPoint` is a quotient map with
  the join relation as fibers), so `ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1` and
  `coind B₀(G * H) ≥ coind B₀(G) + coind B₀(H) + 1`. The height equality and the statement on
  `B(G)` are not formalized.
-/

namespace TopBounds.BoxComplex

open TopComb TopComb.BoxComplex

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- **The index of the box complex is less than the chromatic number**: if `G` is
`(d + 1)`-colorable, then `ind B₀(G) ≤ d`; so `ind B₀(G) ≤ χ(G) - 1`. Theorem 1 (the Hierarchy
Theorem) of J. Matoušek, G. M. Ziegler, *Topological lower bounds for the chromatic number: a
hierarchy*, arXiv:math/0208072. -/
@[topbounds "box-complex.z2.chain"]
theorem ind_le {d : ℕ} (hc : G.Colorable (d + 1)) :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    Z2.ind (FlagComplex.points (graph G)) ≤ d :=
  letI := Z2.ofInvolution (involution G) (involution_involutive G)
  Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (involution_involutive G)).mpr
    (coloring_index G hc.some))

/-- **The coindex of the box complex is at least the clique number minus one**: a clique on
`d + 1` vertices gives `coind B₀(G) ≥ d`. -/
@[topbounds "box-complex.z2.chain"]
theorem le_coind_of_clique {d : ℕ} (c : Fin (d + 1) → V)
    (hc : ∀ i j, i ≠ j → G.Adj (c i) (c j)) :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    (d : WithBot ℕ∞) ≤ Z2.coind (FlagComplex.points (graph G)) :=
  letI := Z2.ofInvolution (involution G) (involution_involutive G)
  ((Z2.coindexGE_ofInvolution_iff (involution_involutive G)).mpr (clique_coindex G c hc)).le_coind

/-- **The coindex of the box complex is at least the clique number minus one**:
`ω(G) - 1 ≤ coind B₀(G)` for a graph with at least one vertex. -/
@[topbounds "box-complex.z2.chain"]
theorem le_coind [Nonempty V] :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    ((G.cliqueNum - 1 : ℕ) : WithBot ℕ∞) ≤ Z2.coind (FlagComplex.points (graph G)) :=
  letI := Z2.ofInvolution (involution G) (involution_involutive G)
  ((Z2.coindexGE_ofInvolution_iff (involution_involutive G)).mpr (cliqueNum_coindex G)).le_coind

/-- **A coloring with `d + 1` colors gives an odd map `B₀(G) → S^d`**, for the involution of the
box complex (`TopComb.IndexLE`). -/
@[topbounds "box-complex.z2.chain"]
theorem indexLE {d : ℕ} (c : G.Coloring (Fin (d + 1))) : IndexLE (involution G) d :=
  coloring_index G c

/-- **A clique on `d + 1` vertices gives an odd map `S^d → B₀(G)`**, for the involution of the box
complex (`TopComb.CoindexGE`). -/
@[topbounds "box-complex.z2.chain"]
theorem coindexGE {d : ℕ} (c : Fin (d + 1) → V) (hc : ∀ i j, i ≠ j → G.Adj (c i) (c j)) :
    CoindexGE (involution G) d :=
  clique_coindex G c hc

/-- **`χ(G) ≥ ind B₀(G) + 1`**, for the real-valued index of the involution of the box complex:
a `t`-colorable graph with a vertex has `index B₀(G) ≤ t - 1`. -/
@[topbounds "box-complex.z2.chain"]
theorem index_le [Nonempty V] {t : ℕ} (h : G.Colorable t) :
    index (involution G) ≤ ↑((t : ℝ) - 1) :=
  index_le_colors G h

/-! ### Complete graphs -/

/-- **The box complex of the complete graph `K_{d+1}` has index `d`**: a coloring with `d + 1`
colors gives `ind ≤ d`, the clique on all vertices gives `coind ≥ d`. -/
@[topbounds "box-complex.complete.z2"]
theorem ind_complete (d : ℕ) :
    letI := Z2.ofInvolution (involution (⊤ : SimpleGraph (Fin (d + 1))))
      (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (⊤ : SimpleGraph (Fin (d + 1))))) = d := by
  let _ := Z2.ofInvolution (involution (⊤ : SimpleGraph (Fin (d + 1)))) (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (⊤ : SimpleGraph (Fin (d + 1)))) (continuous_involution _)
  have hcol : (⊤ : SimpleGraph (Fin (d + 1))).Colorable (d + 1) := by
    simpa using (⊤ : SimpleGraph (Fin (d + 1))).colorable_of_fintype
  refine Z2.ind_eq_of_indexLE_of_coindexGE (Z2.ind_le_iff.mp (ind_le _ hcol)) ?_
  exact (Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mpr
    (coindexGE _ id fun i j hij => by simpa using hij)

/-- **The box complex of the complete graph `K_{d+1}` has coindex `d`.** -/
@[topbounds "box-complex.complete.z2"]
theorem coind_complete (d : ℕ) :
    letI := Z2.ofInvolution (involution (⊤ : SimpleGraph (Fin (d + 1))))
      (involution_involutive _)
    Z2.coind (FlagComplex.points (graph (⊤ : SimpleGraph (Fin (d + 1))))) = d := by
  let _ := Z2.ofInvolution (involution (⊤ : SimpleGraph (Fin (d + 1)))) (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (⊤ : SimpleGraph (Fin (d + 1)))) (continuous_involution _)
  have hcol : (⊤ : SimpleGraph (Fin (d + 1))).Colorable (d + 1) := by
    simpa using (⊤ : SimpleGraph (Fin (d + 1))).colorable_of_fintype
  refine Z2.coind_eq_of_indexLE_of_coindexGE (Z2.ind_le_iff.mp (ind_le _ hcol)) ?_
  exact (Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mpr
    (coindexGE _ id fun i j hij => by simpa using hij)

/-! ### Kneser graphs -/

/-- **The box complex of the Kneser graph `KG(n, k)` has index at most `n - 2k + 1`**: the greedy
coloring with `n - 2k + 2` colors. With the lower bound `le_coind_kneser`, both are equalities
(`ind_eq_kneser`, `coind_eq_kneser`). -/
@[topbounds "box-complex.kneser.z2"]
theorem ind_le_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
      (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (SimpleGraph.kneserGraph (Fin n) k))) ≤
      ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) :=
  ind_le _ (SimpleGraph.colorable_kneserGraph_fin hk hn)

/-- The ℤ/2-coindex of `B₀(KG(n, k))` is at least `n - 2k + 1`: `N(KG(n, k))` is
`(n - 2k - 1)`-connected, so `B₀(KG(n, k))` is `(n - 2k)`-connected. -/
private theorem coindexGE_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
      (involution_involutive _)
    Z2.CoindexGE (FlagComplex.points (graph (SimpleGraph.kneserGraph (Fin n) k)))
      (n - 2 * k + 1) := by
  let _ := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
    (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (SimpleGraph.kneserGraph (Fin n) k)) (continuous_involution _)
  have hN : ConnGE (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)))
      (((n - 2 * k : ℕ) : ℤ) - 1) := by
    have h2 : ((n - 2 * k : ℕ) : ℤ) - 1 = (n : ℤ) - 2 * k - 1 := by omega
    rw [h2]
    exact NeighborhoodComplex.connGE_kneser hk
  exact ConnGE.coindexGE (by simpa using NeighborhoodComplex.connGE_points _ hN)

/-- **The box complex of the Kneser graph `KG(n, k)` has coindex at least `n - 2k + 1`**, for
`1 ≤ k` and `2k ≤ n`. Lovász's route: the neighbourhood complex `N(KG(n, k))` is
`(n - 2k - 1)`-connected (`TopComb.NeighborhoodComplex.connGE_kneser`), so `B₀(KG(n, k))` is
`(n - 2k)`-connected (`TopComb.NeighborhoodComplex.connGE_points`); Bárány's proof gives an odd map
from `S^{n-2k+1}` through Gale's lemma instead. -/
@[topbounds "box-complex.kneser.z2"]
theorem le_coind_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
      (involution_involutive _)
    ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) ≤
      Z2.coind (FlagComplex.points (graph (SimpleGraph.kneserGraph (Fin n) k))) :=
  letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
    (involution_involutive _)
  (coindexGE_kneser hk hn).le_coind

/-- **The box complex of the Kneser graph `KG(n, k)` has index `n - 2k + 1`**, for `1 ≤ k` and
`2k ≤ n`. -/
@[topbounds "box-complex.kneser.z2"]
theorem ind_eq_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
      (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (SimpleGraph.kneserGraph (Fin n) k))) =
      ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) := by
  let _ := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
    (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (SimpleGraph.kneserGraph (Fin n) k)) (continuous_involution _)
  exact Z2.ind_eq_of_indexLE_of_coindexGE (Z2.ind_le_iff.mp (ind_le_kneser hk hn))
    (coindexGE_kneser hk hn)

/-- **The box complex of the Kneser graph `KG(n, k)` has coindex `n - 2k + 1`**, for `1 ≤ k` and
`2k ≤ n`. -/
@[topbounds "box-complex.kneser.z2"]
theorem coind_eq_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
      (involution_involutive _)
    Z2.coind (FlagComplex.points (graph (SimpleGraph.kneserGraph (Fin n) k))) =
      ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) := by
  let _ := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
    (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (SimpleGraph.kneserGraph (Fin n) k)) (continuous_involution _)
  exact Z2.coind_eq_of_indexLE_of_coindexGE (Z2.ind_le_iff.mp (ind_le_kneser hk hn))
    (coindexGE_kneser hk hn)

/-- **Lovász's theorem**: `χ(KG(n, k)) = n - 2k + 2` for `1 ≤ k` and `2k ≤ n` (L. Lovász, J.
Combin. Theory Ser. A 25, 1978), proved through Schrijver's theorem by Gale's lemma and the
octahedral Tucker lemma (vendored from google-deepmind/formal-papers). Lovász's own lower bound,
through the neighbourhood complex, is `TopBounds.Neighbourhood.chromaticNumber_kneser_ge`. -/
@[topbounds "box-complex.kneser.z2"]
theorem chromaticNumber_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber = (n - 2 * k + 2 : ℕ) :=
  SimpleGraph.chromaticNumber_kneserGraph_fin hk hn

/-- **The coindex of `B₀(KG(n, k))` is at least `n - 2k + 1`**, for `1 ≤ k` and `2k ≤ n`, through
Gale's lemma: the odd map `S^{n-2k+1} → B₀(SG(n, k))` of Gale's lemma with the lifted points
(`TopComb.BoxComplex.coindexGE_schrijverGraph`), followed by the embedding `SG(n, k) → KG(n, k)`
(`TopComb.BoxComplex.coindexGE_of_hom`). -/
@[topbounds "box-complex.kneser.z2"]
theorem le_coind_kneser_gale {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin n) k))
      (involution_involutive _)
    ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) ≤
      Z2.coind (FlagComplex.points (graph (SimpleGraph.kneserGraph (Fin n) k))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let _ := Z2.ofInvolution (involution (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k))
    (involution_involutive _)
  rw [Nat.add_sub_cancel]
  exact ((Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mpr
    (coindexGE_kneserGraph_gale hk)).le_coind

/-- **Matoušek's box complex of the Kneser graph has index `n - 2k`**: `ind B(KG(n, k)) = n - 2k`
for `1 ≤ k` and `2k ≤ n`, for the box complex `B(G)` of Definition 5.9.1 of *Using the Borsuk–Ulam
Theorem* (`TopComb.Lovasz.boxComplex`). -/
@[topbounds "box-complex.kneser.z2"]
theorem ind_boxB_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Z2.ind (Lovasz.boxComplex (SimpleGraph.kneserGraph (Fin n) k)).Realization =
      ((n - 2 * k : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.ind_boxComplex_kneserGraph hk

/-- **`coind B(KG(n, k)) = n - 2k`** for `1 ≤ k` and `2k ≤ n`. -/
@[topbounds "box-complex.kneser.z2"]
theorem coind_boxB_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Z2.coind (Lovasz.boxComplex (SimpleGraph.kneserGraph (Fin n) k)).Realization =
      ((n - 2 * k : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.coind_boxComplex_kneserGraph hk

/-- **`ht B(KG(n, k)) = n - 2k`** for `1 ≤ k` and `2k ≤ n`: the action on `|B(G)|` is free
(`TopComb.Lovasz.boxComplex_neg_one_smul_ne`). -/
@[topbounds "box-complex.kneser.z2"]
theorem ht_boxB_kneser {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Z2.ht (Lovasz.boxComplex (SimpleGraph.kneserGraph (Fin n) k)).Realization =
      ((n - 2 * k : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.ht_boxComplex_kneserGraph hk

/-! ### Schrijver graphs -/

/-- **The box complex of the Schrijver graph `SG(n, k)` has index at most `n - 2k + 1`**, for
`1 ≤ k` and `2k ≤ n`: the coloring with `n - 2k + 2` colors. -/
@[topbounds "schrijver.z2.ind"]
theorem ind_le_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
      (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (SimpleGraph.schrijverGraph n k))) ≤
      ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) :=
  ind_le _ (SimpleGraph.colorable_schrijverGraph hk hn)

/-- The odd map `S^{n-2k+1} → B₀(SG(n, k))` through the lifted Gale points, as a ℤ/2-space. -/
private theorem coindexGE_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
      (involution_involutive _)
    Z2.CoindexGE (FlagComplex.points (graph (SimpleGraph.schrijverGraph n k)))
      (n - 2 * k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact (Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mpr
    (coindexGE_schrijverGraph hk)

/-- **The box complex of the Schrijver graph `SG(n, k)` has coindex at least `n - 2k + 1`**, for
`1 ≤ k` and `2k ≤ n`: an odd map `S^{n-2k+1} → B₀(SG(n, k))` from Gale's lemma with the lifted
points `(wᵢ, 1)` (`TopComb.BoxComplex.coindexGE_schrijverGraph`). -/
@[topbounds "schrijver.z2.ind"]
theorem le_coind_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
      (involution_involutive _)
    ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) ≤
      Z2.coind (FlagComplex.points (graph (SimpleGraph.schrijverGraph n k))) :=
  letI := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
    (involution_involutive _)
  (coindexGE_schrijver hk hn).le_coind

/-- **`ind B₀(SG(n, k)) = n - 2k + 1`** for `1 ≤ k` and `2k ≤ n`. -/
@[topbounds "schrijver.z2.ind"]
theorem ind_eq_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
      (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (SimpleGraph.schrijverGraph n k))) =
      ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) := by
  let _ := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
    (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (SimpleGraph.schrijverGraph n k)) (continuous_involution _)
  exact Z2.ind_eq_of_indexLE_of_coindexGE (Z2.ind_le_iff.mp (ind_le_schrijver hk hn))
    (coindexGE_schrijver hk hn)

/-- **`coind B₀(SG(n, k)) = n - 2k + 1`** for `1 ≤ k` and `2k ≤ n`. -/
@[topbounds "schrijver.z2.ind"]
theorem coind_eq_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    letI := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
      (involution_involutive _)
    Z2.coind (FlagComplex.points (graph (SimpleGraph.schrijverGraph n k))) =
      ((n - 2 * k + 1 : ℕ) : WithBot ℕ∞) := by
  let _ := Z2.ofInvolution (involution (SimpleGraph.schrijverGraph n k))
    (involution_involutive _)
  have := Z2.continuousConstSMul_ofInvolution
    (involution_involutive (SimpleGraph.schrijverGraph n k)) (continuous_involution _)
  exact Z2.coind_eq_of_indexLE_of_coindexGE (Z2.ind_le_iff.mp (ind_le_schrijver hk hn))
    (coindexGE_schrijver hk hn)

/-- **Matoušek's box complex of the Schrijver graph has index `n - 2k`**:
`ind B(SG(n, k)) = n - 2k` for `1 ≤ k` and `2k ≤ n`, with an equivariant map
`S^{n-2k} → |B(SG(n, k))|` from Gale's lemma (`TopComb.Lovasz.coindexGE_boxComplex_schrijverGraph`)
and the coloring with `n - 2k + 2` colors. -/
@[topbounds "schrijver.z2.ind"]
theorem ind_boxB_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Z2.ind (Lovasz.boxComplex (SimpleGraph.schrijverGraph n k)).Realization =
      ((n - 2 * k : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.ind_boxComplex_schrijverGraph hk

/-- **`coind B(SG(n, k)) = n - 2k`** for `1 ≤ k` and `2k ≤ n`. -/
@[topbounds "schrijver.z2.ind"]
theorem coind_boxB_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Z2.coind (Lovasz.boxComplex (SimpleGraph.schrijverGraph n k)).Realization =
      ((n - 2 * k : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.coind_boxComplex_schrijverGraph hk

/-- **`ht B(SG(n, k)) = n - 2k`** for `1 ≤ k` and `2k ≤ n`. -/
@[topbounds "schrijver.z2.ind"]
theorem ht_boxB_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Z2.ht (Lovasz.boxComplex (SimpleGraph.schrijverGraph n k)).Realization =
      ((n - 2 * k : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.ht_boxComplex_schrijverGraph hk

/-- **Schrijver's theorem through the box complex**: `χ(SG(n, k)) ≥ n - 2k + 2` for `1 ≤ k` and
`2k ≤ n`, from `coind B(SG(n, k)) ≥ n - 2k` and `χ(G) ≥ coind B(G) + 2`
(`TopComb.Lovasz.le_chromaticNumber_of_coindexGE`). -/
@[topbounds "schrijver.z2.ind"]
theorem chromaticNumber_schrijver_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.schrijverGraph n k).chromaticNumber := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Lovasz.le_chromaticNumber_schrijverGraph hk

/-- **Schrijver's theorem**: `χ(SG(n, k)) = n - 2k + 2` for `1 ≤ k` and `2k ≤ n` (A. Schrijver,
Nieuw Arch. Wisk. 26, 1978), with the coloring of the Kneser graph restricted. -/
@[topbounds "schrijver.z2.ind"]
theorem chromaticNumber_schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (SimpleGraph.schrijverGraph n k).chromaticNumber = (n - 2 * k + 2 : ℕ) :=
  le_antisymm (SimpleGraph.chromaticNumber_schrijverGraph_le hk hn)
    (chromaticNumber_schrijver_ge hk hn)

/-! ### Joins of graphs -/

section Join

variable {W : Type*} [Fintype W] (H : SimpleGraph W)

/-- **Box complexes of joins of graphs: the join.** For nonempty finite vertex sets,
`B₀(G * H)` is the quotient of `B₀(G) × B₀(H) × [0, 1]` by the join relation: the interpolation
map `(x, y, t) ↦ (1 - t) x + t y` is a quotient map, and two parameters have the same image exactly
when they agree up to the identifications of the join. Proposition 7.3 of F. Daneshpajouh,
F. Meunier, arXiv:2307.00299. -/
@[topbounds "box-complex.join"]
theorem isQuotientMap_joinPoint [Nonempty V] [Nonempty W] :
    Topology.IsQuotientMap (joinPoint G H) ∧ ∀ z z', joinPoint G H z = joinPoint G H z' ↔
      ((z.2.2 : ℝ) = z'.2.2 ∧ ((z.2.2 : ℝ) < 1 → z.1 = z'.1) ∧
        (0 < (z.2.2 : ℝ) → z.2.1 = z'.2.1)) :=
  ⟨TopComb.BoxComplex.isQuotientMap_joinPoint G H, joinPoint_eq_iff G H⟩

/-- **Box complexes of joins of graphs: index.** For the join `G * H` (`SimpleGraph.completeJoin`:
all edges between `V(G)` and `V(H)` added) of graphs on nonempty vertex sets, odd maps
`B₀(G) → S^d` and `B₀(H) → S^e` give an odd map `B₀(G * H) → S^{d+e+1}` (J. Matoušek, *Using the
Borsuk–Ulam Theorem*, Prop. 5.3.2(iii), through Proposition 7.3 of arXiv:2307.00299). -/
@[topbounds "box-complex.join"]
theorem indexLE_join [Nonempty V] [Nonempty W] {d e : ℕ}
    (hG : IndexLE (involution G) d) (hH : IndexLE (involution H) e) :
    IndexLE (involution (G.completeJoin H)) (d + e + 1) :=
  indexLE_completeJoin G H hG hH

/-- **Box complexes of joins of graphs: coindex.** Odd maps `S^d → B₀(G)` and `S^e → B₀(H)` give
an odd map `S^{d+e+1} → B₀(G * H)`. -/
@[topbounds "box-complex.join"]
theorem coindexGE_join {d e : ℕ}
    (hG : CoindexGE (involution G) d) (hH : CoindexGE (involution H) e) :
    CoindexGE (involution (G.completeJoin H)) (d + e + 1) :=
  coindexGE_completeJoin G H hG hH

/-- **`ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1`** for graphs on nonempty vertex sets. -/
@[topbounds "box-complex.join"]
theorem ind_join_le [Nonempty V] [Nonempty W] :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    letI := Z2.ofInvolution (involution H) (involution_involutive H)
    letI := Z2.ofInvolution (involution (G.completeJoin H)) (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (G.completeJoin H))) ≤
      Z2.ind (FlagComplex.points (graph G)) + Z2.ind (FlagComplex.points (graph H)) + 1 :=
  ind_completeJoin_le G H

/-- **`coind B₀(G) + coind B₀(H) + 1 ≤ coind B₀(G * H)`** for graphs on nonempty vertex sets. -/
@[topbounds "box-complex.join"]
theorem le_coind_join [Nonempty V] [Nonempty W] :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    letI := Z2.ofInvolution (involution H) (involution_involutive H)
    letI := Z2.ofInvolution (involution (G.completeJoin H)) (involution_involutive _)
    Z2.coind (FlagComplex.points (graph G)) + Z2.coind (FlagComplex.points (graph H)) + 1 ≤
      Z2.coind (FlagComplex.points (graph (G.completeJoin H))) :=
  le_coind_completeJoin G H

end Join

end TopBounds.BoxComplex

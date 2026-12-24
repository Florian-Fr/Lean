module

public import TopBounds.Attr
public import TopComb.Index.HomComplex
public import TopComb.Index.HomComplexConn
public import TopComb.Index.HomOddCycle

@[expose] public section

/-!
# Hom complexes of graphs

The Hom complex `Hom(H, G)` of finite graphs (E. Babson, D. N. Kozlov, *Complexes of graph
homomorphisms*, Israel J. Math. 152 (2006), arXiv:math/0310056, Definition 1.2) is realized inside
the product `∏_{v ∈ V(H)} Δ^{V(G)}` of simplices (`TopComb.HomComplex.homSet H G`; D. N. Kozlov,
*Combinatorial Algebraic Topology*, Definition 9.23): the tuples of probability vectors on `V(G)`
whose supports at the ends of every edge of `H` are completely joined in `G`.
`TopComb.HomComplex.HomK m G` is `Hom(K_{m+2}, G)` with the free involution that exchanges the
vertices `0` and `1` of `K_{m+2}`; a graph homomorphism `G → G'` induces an equivariant map
`Hom(K_{m+2}, G) → Hom(K_{m+2}, G')`.

* `hom-complex.complete.z2`: `ind = coind = ht = n - m` for `Hom(K_m, K_n)`, `n ≥ m ≥ 2` (with the
  dimension `n - m`, also a consequence of Proposition 4.5 of arXiv:math/0310056; Kozlov,
  Theorem 19.10). An odd map to `S^{n-m}` comes from the moment map of `x₀ - x₁`, which has at
  most `n - m + 2` nonzero coordinates and sums to zero; an odd map from `S^{n-m}` puts the
  positive and negative parts of `(z₀, …, z_{n-m}, -∑ zᵢ)` on the vertices `0` and `1`.
* `hom-complex.chromatic`: Babson–Kozlov's bound for complete graphs (Theorem 1.7 of
  arXiv:math/0310056; Kozlov, Theorem 19.12), `w₁^k(Hom(K_m, G)) ≠ 0 ⇒ χ(G) ≥ k + m`; a colouring
  with `n` colours maps `Hom(K_m, G)` equivariantly to `Hom(K_m, K_n)`, whose index is `n - m`.
  For odd cycles (the Lovász conjecture; Kozlov, Theorem 19.15), the map
  `Hom(C_{2r+1}, G) → Hom(K₂, G)` given by the edge that the reflection flips is homotopic to a map
  that is invariant under the reflection, so `ht Hom(C_{2r+1}, G) + 1 ≤ ht Hom(K₂, G) ≤ χ(G) - 2`.
* `hom-complex.conn` (partial): `conn Hom(K_m, K_n) ≥ n - m - 1` for `n ≥ m ≥ 1`, with equality
  for `n ≥ m ≥ 2` (Proposition 4.5 of arXiv:math/0310056; Kozlov, Theorem 19.10).
  `Hom(K_m, K_n)` is the deleted product `(Δ_{n-1})^{×m}_Δ` (Remark 4.4 of arXiv:math/0310056;
  Kozlov, Definition 19.9), which is `(n - m - 1)`-connected (Bárány, Shlosman and Szűcs;
  Theorem 3.4 of arXiv:1605.07321); it is not `(n - m)`-connected since its index is `n - m`.
  `Hom(K₂, K_n)` is homeomorphic to `S^{n-2}`, with the exchange of the two vertices as the
  antipodal map (Proposition 4.3 of arXiv:math/0310056; Kozlov, Proposition 19.8). The homotopy
  equivalence with a wedge of `(n - m)`-spheres for `m ≥ 3` is not formalized.
-/

namespace TopBounds.HomComplex

open TopComb TopComb.HomComplex

/-- **`ind Hom(K_{m+2}, K_{m+d+2}) = d`** (Babson–Kozlov, Proposition 4.5 with the dimension
`n - m`; Kozlov, Theorem 19.10). -/
@[topbounds "hom-complex.complete.z2"]
theorem ind_complete (m d : ℕ) :
    Z2.ind (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) = d :=
  HomK.ind_complete m d

/-- **`coind Hom(K_{m+2}, K_{m+d+2}) = d`** (Babson–Kozlov, Proposition 4.5 with the dimension
`n - m`; Kozlov, Theorem 19.10). -/
@[topbounds "hom-complex.complete.z2"]
theorem coind_complete (m d : ℕ) :
    Z2.coind (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) = d :=
  HomK.coind_complete m d

/-- **`ht Hom(K_{m+2}, K_{m+d+2}) = d`** (Babson–Kozlov, Proposition 4.5 with the dimension
`n - m`; Kozlov, Theorem 19.10). -/
@[topbounds "hom-complex.complete.z2"]
theorem ht_complete (m d : ℕ) :
    Z2.ht (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) = d :=
  HomK.ht_complete m d

/-- **`Hom(K_{m+2}, K_n)` is empty for `n < m + 2`**: the vertices of `K_{m+2}` have pairwise
disjoint nonempty supports. -/
@[topbounds "hom-complex.complete.z2"]
theorem le_card {m n : ℕ} (x : HomK m (SimpleGraph.completeGraph (Fin n))) : m + 2 ≤ n :=
  HomK.le_card x

/-- **The involution of `Hom(K_{m+2}, G)` is free** (the action of arXiv:math/0310056 before
Theorem 1.7; Kozlov, Proposition 18.12). -/
@[topbounds "hom-complex.complete.z2"]
theorem neg_one_smul_ne {W : Type} [Fintype W] {G : SimpleGraph W} {m : ℕ}
    (x : HomK m G) : (-1 : ℤˣ) • x ≠ x :=
  HomK.neg_one_smul_ne x

/-- **A colouring with `m + d + 2` colours bounds `ind Hom(K_{m+2}, G)` by `d`** (the proof of
Theorem 1.7 of arXiv:math/0310056). -/
@[topbounds "hom-complex.chromatic"]
theorem indexLE_of_colorable {W : Type} [Fintype W] {G : SimpleGraph W} {m d : ℕ}
    (h : G.Colorable (m + d + 2)) : Z2.IndexLE (HomK m G) d :=
  HomK.indexLE_of_colorable h

/-- **Babson–Kozlov's bound for complete graphs** (Theorem 1.7 of arXiv:math/0310056; Kozlov,
Theorem 19.12): if `w₁^k(Hom(K_{m+2}, G)) ≠ 0`, then `χ(G) ≥ k + m + 2`. -/
@[topbounds "hom-complex.chromatic"]
theorem le_chromaticNumber_of_heightGE {W : Type} [Fintype W] {G : SimpleGraph W} {m k : ℕ}
    (h : Z2.HeightGE (HomK m G) k) : ((k + m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  HomK.le_chromaticNumber_of_heightGE h

/-- **`χ(G) ≥ ht Hom(K_{m+2}, G) + m + 2`** (Theorem 1.7 of arXiv:math/0310056). -/
@[topbounds "hom-complex.chromatic"]
theorem le_chromaticNumber_of_le_ht {W : Type} [Fintype W] {G : SimpleGraph W} {m k : ℕ}
    (h : (k : WithBot ℕ∞) ≤ Z2.ht (HomK m G)) : ((k + m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  HomK.le_chromaticNumber_of_le_ht h

/-- **`χ(G) ≥ coind Hom(K_{m+2}, G) + m + 2`**, through `coind ≤ ht` (Theorem 1.7 of
arXiv:math/0310056). -/
@[topbounds "hom-complex.chromatic"]
theorem le_chromaticNumber_of_coindexGE {W : Type} [Fintype W] {G : SimpleGraph W} {m k : ℕ}
    (h : Z2.CoindexGE (HomK m G) k) : ((k + m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  HomK.le_chromaticNumber_of_coindexGE h

/-- **The Lovász conjecture for odd cycles** (Babson–Kozlov, Theorem 1.3 of arXiv:math/0402395;
Kozlov, Theorem 19.15): if `Hom(C_{2r+1}, G)` is `k`-connected, `r ≥ 1` and `k ≥ -1`, then
`χ(G) ≥ k + 4`. -/
@[topbounds "hom-complex.chromatic"]
theorem oddCycle_le_chromaticNumber {W : Type} [Fintype W] {G : SimpleGraph W} {r : ℕ}
    (hr : 1 ≤ r) {k : ℤ} (hk : -1 ≤ k)
    (h : ConnGE (HomSp (SimpleGraph.cycleGraph (2 * r + 1)).Adj G.Adj) k) :
    (((k + 4).toNat : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  have : NeZero r := ⟨by omega⟩
  oddCycle_add_four_le_chromaticNumber r hk h

/-- **`χ(G) ≥ ht Hom(C_{2r+1}, G) + 3`** for `r ≥ 1` and the reflection of the cycle (Babson–Kozlov;
Kozlov, Theorem 19.13 and Corollary 19.4). -/
@[topbounds "hom-complex.chromatic"]
theorem oddCycle_ht_add_three_le {W : Type} [Fintype W] (G : SimpleGraph W) {r : ℕ} (hr : 1 ≤ r) :
    Z2.ht (HomInv (oddCycleInvolution r) G.Adj) + 3 ≤ (G.chromaticNumber : WithBot ℕ∞) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨hχ, hT⟩ := isStiefelWhitneyTestGraph_oddCycle r
  have h := hT.ht_add_le_chromaticNumber G
  rw [hχ] at h
  exact_mod_cast h

/-- **`Hom(K_m, K_n)` is the deleted product of the simplex**: tuples of probability vectors on
`V` indexed by `C` with pairwise disjoint supports (Remark 4.4 of arXiv:math/0310056; Kozlov,
Definition 19.9 and the remark after it). -/
@[topbounds "hom-complex.conn"]
theorem homSet_top_completeGraph {V C : Type} [Fintype V] :
    homSet (⊤ : SimpleGraph C) (SimpleGraph.completeGraph V) = TopComb.DeletedProduct.DP V C :=
  TopComb.HomComplex.homSet_top_completeGraph

/-- **`Hom(K_m, K_n)` is `(n - m - 1)`-connected** for `m ≤ n`, including `m = 1`, where it is
the simplex `Δ_{n-1}` (Proposition 4.5 of arXiv:math/0310056; Kozlov, Theorem 19.10). -/
@[topbounds "hom-complex.conn"]
theorem connGE_homSet {m n : ℕ} (h : m ≤ n) :
    ConnGE ↥(homSet (⊤ : SimpleGraph (Fin m)) (SimpleGraph.completeGraph (Fin n)))
      ((n : ℤ) - m - 1) := by
  rw [homSet_top_completeGraph]
  simpa using DeletedProduct.connGE_DP (V := Fin n) (C := Fin m) (by simpa using h)

/-- **`Hom(K_{m+2}, K_{m+d+2})` is `(d - 1)`-connected** (Proposition 4.5 of arXiv:math/0310056;
Kozlov, Theorem 19.10). -/
@[topbounds "hom-complex.conn"]
theorem connGE_complete (m d : ℕ) :
    ConnGE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) ((d : ℤ) - 1) :=
  HomK.connGE_complete m d

/-- **`Hom(K_{m+2}, K_{m+d+2})` is not `d`-connected**: its index is `d`. -/
@[topbounds "hom-complex.conn"]
theorem not_connGE_complete (m d : ℕ) :
    ¬ ConnGE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) d :=
  HomK.not_connGE_complete m d

/-- **`conn Hom(K_{m+2}, K_{m+d+2}) = d - 1`**: the connectivity of Proposition 4.5 of
arXiv:math/0310056 is sharp. -/
@[topbounds "hom-complex.conn"]
theorem conn_complete (m d : ℕ) :
    conn (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) =
      (((d : ℤ) - 1 : ℤ) : WithTop ℤ) :=
  HomK.conn_complete m d

/-- **`Hom(K₂, K_{d+2}) ≅ S^d`**, the exchange of the two vertices going to the antipodal map
(Proposition 4.3 of arXiv:math/0310056; Kozlov, Proposition 19.8). -/
@[topbounds "hom-complex.conn"]
theorem exists_homeomorph_sphere (d : ℕ) :
    ∃ e : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2))) ≃ₜ Examples.Sphere d,
      ∀ x, e ((-1 : ℤˣ) • x) = -e x :=
  ⟨HomK.sphereHomeomorph d, HomK.sphereHomeomorph_neg_one_smul⟩

end TopBounds.HomComplex

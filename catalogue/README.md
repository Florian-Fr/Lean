# Catalogue of Topological Bounds

The Catalogue of Topological Bounds collects bounds for the spaces that topological
combinatorics uses as configuration spaces and test spaces: spheres and representation spheres,
products of spheres, Grassmannians and Stiefel manifolds, deleted joins and chessboard
complexes, configuration spaces, box complexes of graphs, Vietoris–Rips complexes, skeleta of
polytopes. The invariants are the ℤ/2-index and coindex, the Stiefel–Whitney height,
connectivity, the genus, Dold's `G`-index, Schwarz's `G`-genus, Volovikov's index and the
Fadell–Husseini index, and the existence of equivariant maps. Each entry records the bound with
its conventions, sources and status, and, where it has one, a Lean statement checked against the
library [`TopComb`](../lib/README.md).

* Lake package `topBounds` (this directory), library and namespace `TopBounds`; it requires
  `topcomb` (`../lib`), which pins Lean `v4.36.0`, Mathlib `fc4f59e5` and TauCeti `d91980bd`;
* no `sorry`, no `axiom`: every Lean statement of an entry of status `formalized` or `partial`
  depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](Audit.lean)
  checks them, `scripts/verify.sh` replays every module through Lean's kernel).

## Entries

An entry is a file `data/entries/<label>.yaml`. Its label `<space>.<action>.<invariant>` (lower
case, words joined by hyphens, the action left out when there is none) is permanent and can be
cited: "Catalogue of Topological Bounds, entry `sphere.z2.ind`". A withdrawn entry keeps its file
with `status: withdrawn` and the label of its replacement.

| Status | Meaning |
| --- | --- |
| `formalized` | the whole statement has a Lean proof |
| `partial` | a stated range or special case has a Lean proof (the `covers` field says which) |
| `stated` | a Lean statement as a definition of a proposition, without proof |
| `literature` | recorded from the literature, with a checked theorem number; no Lean statement |
| `withdrawn` | replaced by another entry |

| Entry | Bound | Lean | File |
| --- | --- | --- | --- |
| `sphere.z2.ind` | `ind Sⁿ = coind Sⁿ = n` | `TopBounds.Sphere.ind_eq`, `coind_eq`, `index_eq`, `le_of_indexLE`, `indexLE`, `coindexGE` | [`Sphere.lean`](TopBounds/Sphere.lean) |
| `sphere.z2.ht` | `ht Sⁿ = n` | `TopBounds.Sphere.ht_eq`, `heightGE`, `heightLE`, `power_ne_zero_iff` | [`Sphere.lean`](TopBounds/Sphere.lean) |
| `sphere.conn` | `conn Sⁿ = n - 1` | `TopBounds.Sphere.conn_eq`, `connGE`, `not_connGE` | [`Sphere.lean`](TopBounds/Sphere.lean) |
| `sphere.z2.genus` | `g(Sⁿ) = n + 1` | `TopBounds.Sphere.genus_eq`, `genusLE`, `not_genusLE` | [`Sphere.lean`](TopBounds/Sphere.lean) |
| `sphere-cyclic.zp.gindex` | `ind_{ℤ/p} S(ℂⁿ) = 2n - 1` (partial: diagonal actions `(e^{2πi a_j k/p} z_j)` with units `a_j`) | `TopBounds.CyclicSphere.gIndex_eq`, `gIndex_eq_scalar` | [`CyclicSphere.lean`](TopBounds/CyclicSphere.lean) |
| `cs-polytope.z2.ind` | `ind ∂P = coind ∂P = ht ∂P = d` for a centrally symmetric convex body `P ⊆ ℝ^{d+1}` | `TopBounds.Sphere.ind_symmFrontier`, `coind_symmFrontier`, `ht_symmFrontier`, `equivariantMaps_symmFrontier` | [`Sphere.lean`](TopBounds/Sphere.lean) |
| `crosspolytope-skeleton.z2.ind` | `ind = coind = ht = k` for the `k`-skeleton of `∂◇^{n+1}`, `k ≤ n` | `TopBounds.Sphere.ind_crossSkeleton`, `coind_crossSkeleton`, `ht_crossSkeleton`, `indexLE_crossSkeleton` | [`Sphere.lean`](TopBounds/Sphere.lean) |
| `rep-sphere.sym.volovikov` | no `𝔖_r`-map from a `((r-1)D-1)`-connected space to `S(W_r^{⊕D})`, `r` a prime power | `TopBounds.RepSphere.not_connGE`, `not_isNConnected`, `exists_zero` | [`RepSphere.lean`](TopBounds/RepSphere.lean) |
| `rep-sphere.zpk.characters` | common zeros of nontrivial characters of `(ℤ/p)^k` on `(\|ι\| n - 1)`-connected spaces | `TopBounds.RepSphere.exists_common_zero`, `exists_common_zero_of_isNConnected` | [`RepSphere.lean`](TopBounds/RepSphere.lean) |
| `rep-sphere.sym.aks` | a free `𝔖_r`-complex maps to `S(W_r^{⊕2})`, `r` not a prime power | `TopBounds.RepSphere.exists_srMap` | [`RepSphere.lean`](TopBounds/RepSphere.lean) |
| `rep-sphere.free.dold` | Dold: a `G`-map from an `n`-connected space to a free representation of dimension at most `n + 1` has a zero | `TopBounds.RepSphere.exists_zero_of_free` | [`RepSphere.lean`](TopBounds/RepSphere.lean) |
| `products.z2k.criterion` | zeros of `(ℤ/2)^k`-maps `∏ S^{nᵢ} → ⊕ V_χ` when the count of choice functions is odd | `TopBounds.SphereProduct.exists_zero`, `exists_zero_le`, `exists_zero_of_heights` | [`SphereProduct.lean`](TopBounds/SphereProduct.lean) |
| `products.z2k.hopf` | Hopf's theorem, Ramos's mixed lemma | `TopBounds.SphereProduct.hopf`, `hopf3`, `hopf_multi`, `hopf_heights`, `ramos_mixed`, `hopf_conf₂` | [`SphereProduct.lean`](TopBounds/SphereProduct.lean) |
| `products.z2.diagonal` | `ind = coind = ht = min(m, n)` for `S^m × S^n`, diagonal action | `TopBounds.SphereProduct.ind_prod`, `coind_prod`, `ht_prod` | [`SphereProduct.lean`](TopBounds/SphereProduct.lean) |
| `products.z2k.fh` | `Index(∏ S^{nᵢ}) = ⟨xᵢ^{nᵢ+1}⟩`; the Fadell–Husseini criterion in ideal form, also for `U_k^{⊕j}` (partial: `Index(S(U_k^{⊕j})) = ⟨P_k^j⟩` is not formalized) | `TopBounds.SphereProduct.index_spheres`, `exists_zero_of_not_mem_span`, `exists_zero_regular`, `exists_zero_regular_of_admissibleOdd` | [`SphereProduct.lean`](TopBounds/SphereProduct.lean) |
| `oriented-grassmannian.z2.coind` | `coind G̃r_k(ℝⁿ) ≥ n - k` | `TopBounds.Grassmannian.le_coind`, `coindexGE` | [`Grassmannian.lean`](TopBounds/Grassmannian.lean) |
| `grassmannian.ht` | `ht G̃r_k(ℝⁿ) ≥ max(k, n - k)` for `0 < k < n`; exact for lines, hyperplanes, full rank, `Gr₂(ℝ⁴)`, `Gr₂(ℝ⁸)` and `Gr₆(ℝ⁸)` | `TopBounds.Grassmannian.le_ht`, `power_ne_zero_max`, `ht_lines`, `ht_hyperplanes`, `ht_fullRank`, `ht_two_four`, `ht_two_eight`, `ht_six_eight` | [`Grassmannian.lean`](TopBounds/Grassmannian.lean) |
| `spin.z2.coind` | `coind Spin(n) ≥ n - 1`, `ht Spin(n) ≥ 2^{⌈log₂ n⌉} - 1` | `TopBounds.Spin.le_coind`, `coindexGE`, `le_ht`, `heightGE`, `power_ne_zero` | [`Spin.lean`](TopBounds/Spin.lean) |
| `stiefel.z2` | `n - k ≤ coind V_k(ℝⁿ) ≤ ind V_k(ℝⁿ) ≤ n - 1` | `TopBounds.Stiefel.coindexGE`, `le_coind`, `connGE`, `indexLE`, `ind_le` | [`Stiefel.lean`](TopBounds/Stiefel.lean) |
| `stiefel.z2k` | zeros of `(ℤ/2)^k`-maps `V_k(ℝⁿ) → ℝ^{n-1} ⊕ ⋯ ⊕ ℝ^{n-k}` (Chan–Chen–Frick–Hull) and `V_k(ℝⁿ) → (V_{ε₁} ⊕ ⋯ ⊕ V_{ε_k})^{⊕(n-k)}` (Fadell–Husseini) | `TopBounds.Stiefel.exists_zero`, `exists_zero_fadellHusseini`, `exists_zero_le`, `exists_zero_of_not_mem_span` | [`Stiefel.lean`](TopBounds/Stiefel.lean) |
| `deleted-join-simplex.sym.conn` | `conn (Δ_N)^{*r}_Δ ≥ N - 1` | `TopBounds.DeletedJoin.connGE`, `le_conn`, `isConnBelow` | [`DeletedJoin.lean`](TopBounds/DeletedJoin.lean) |
| `deleted-join-simplex.z2.ind` | `ind = coind = ht = N` for `(Δ_N)^{*2}_Δ` | `TopBounds.DeletedJoin.ind_eq`, `coind_eq`, `ht_eq` | [`DeletedJoin.lean`](TopBounds/DeletedJoin.lean) |
| `deleted-product.sym.conn` | `conn (Δ_N)^{×r}_Δ ≥ N - r` for `N ≥ r - 1`, with equality for `2 ≤ r ≤ N + 1`; the free `𝔖_r`-action; `(Δ_N)^{×2}_Δ ≅ S^{N-1}` (partial: the dimension is not formalized) | `TopBounds.DeletedProduct.connGE`, `le_conn`, `connGE_DP`, `conn_eq`, `conn_DP`, `isFreeAction`, `exists_homeomorph_sphere` | [`DeletedProduct.lean`](TopBounds/DeletedProduct.lean) |
| `bier-sphere.z2.ind` | `ind = coind = ht = 2n + 1` for `(Δ_{2n+2}^{(n)})^{*2}_Δ` | `TopBounds.DeletedJoin.ind_skeleton`, `coind_skeleton`, `ht_skeleton`, `indexLE_skeleton`, `ind_skeleton_le`, `coindexGE_skeleton` | [`DeletedJoin.lean`](TopBounds/DeletedJoin.lean) |
| `tverberg-test.sym.ozaydin` | no `𝔖_r`-map `(Δ_{(r-1)(D+1)})^{*r}_Δ → S(W_r^{⊕(D+1)})`, `r` a prime power | `TopBounds.DeletedJoin.not_exists_srMap`, `exists_cyclic_map` | [`DeletedJoin.lean`](TopBounds/DeletedJoin.lean) |
| `vkf.sym` | the generalized van Kampen–Flores theorem | `TopBounds.DeletedJoin.exists_disjFaces`, `exists_disjFaces_mul` | [`DeletedJoin.lean`](TopBounds/DeletedJoin.lean) |
| `chessboard.sym.bmz` | no `𝔖_r`-map from the rainbow deleted product to `S(W_r^{⊕d})`, `r` prime | `TopBounds.Chessboard.not_exists_srMap`, `optimal_colored_tverberg` | [`Chessboard.lean`](TopBounds/Chessboard.lean) |
| `chessboard.conn` | `conn Δ_{m,n} ≥ min(m, n, ⌊(m+n+1)/3⌋) - 2`; shellable for `n ≥ 2m - 1` | `TopBounds.Chessboard.connGE_general`, `le_conn_general`, `connGE`, `isShellable` | [`Chessboard.lean`](TopBounds/Chessboard.lean) |
| `multiple-chessboard.conn` | `conn Δ^{k;1}_{m,n} ≥ ∑ kᵢ - 2` for `m ≥ ∑ kᵢ + n - 1` | `TopBounds.Chessboard.connGE_multi`, `isShellable_multi` | [`Chessboard.lean`](TopBounds/Chessboard.lean) |
| `conf2.z2.ind` | `ind = coind = ht = d - 1` for `Conf₂(ℝ^d)` | `TopBounds.Conf.ind_eq`, `coind_eq`, `ht_eq` | [`Conf.lean`](TopBounds/Conf.lean) |
| `conf.sym.conn` | `conn Conf_n(ℝ^d) = d - 2` for `n ≥ 2`, `d ≥ 1` | `TopBounds.Conf.conn_eq`, `connGE`, `not_connGE` | [`Conf.lean`](TopBounds/Conf.lean) |
| `conf.sym.bz` | an `𝔖_n`-map `Conf_n(ℝ^d) → S(W_n^{⊕(d-1)})` exists iff `n` is not a prime power, `n, d ≥ 2`; none for a Sylow `p`-subgroup, `n = p^k` | `TopBounds.Conf.exists_srMap_iff`, `not_exists_sylow_map` | [`Conf.lean`](TopBounds/Conf.lean) |
| `conf.zn.blz` | a `ℤ/n`-map `Conf_n(ℝ^d) → S(W_n^{⊕(d-1)})` exists iff `n` is not a prime, `n, d ≥ 2` | `TopBounds.Conf.exists_cyclic_map_iff` | [`Conf.lean`](TopBounds/Conf.lean) |
| `sarkaria.sym` | Sarkaria's inequality | `TopBounds.Kneser.le_familyChromatic`, `exists_tverberg_of_kgColorable`, `sarkaria` | [`Kneser.lean`](TopBounds/Kneser.lean) |
| `kneser-hypergraph.sym` | `χ(KG^r(N+1, n)) = ⌈(N+1-r(n-1))/(r-1)⌉`, `r` a prime power; `≥ ⌊N/(r-1)⌋ - d` through Sarkaria's inequality | `TopBounds.Kneser.familyChromatic_kneser`, `le_familyChromatic_kneser`, `not_familyColorable_kneser` | [`Kneser.lean`](TopBounds/Kneser.lean) |
| `box-complex.z2.chain` | `ω(G) - 1 ≤ coind B₀(G) ≤ ind B₀(G) ≤ χ(G) - 1` | `TopBounds.BoxComplex.ind_le`, `le_coind`, `le_coind_of_clique`, `indexLE`, `coindexGE`, `index_le` | [`BoxComplex.lean`](TopBounds/BoxComplex.lean) |
| `box-complex.complete.z2` | `ind B₀(K_n) = coind B₀(K_n) = n - 1` | `TopBounds.BoxComplex.ind_complete`, `coind_complete` | [`BoxComplex.lean`](TopBounds/BoxComplex.lean) |
| `box-complex.kneser.z2` | `ind B₀(KG(n,k)) = coind B₀(KG(n,k)) = n - 2k + 1`, `χ(KG(n,k)) = n - 2k + 2` (the coindex through `N(KG(n,k))`, see `neighbourhood.conn`, and through Gale's lemma); `ind = coind = ht = n - 2k` for `B(KG(n,k))` | `TopBounds.BoxComplex.ind_le_kneser`, `le_coind_kneser`, `ind_eq_kneser`, `coind_eq_kneser`, `chromaticNumber_kneser`, `le_coind_kneser_gale`, `ind_boxB_kneser`, `coind_boxB_kneser`, `ht_boxB_kneser` | [`BoxComplex.lean`](TopBounds/BoxComplex.lean) |
| `schrijver.z2.ind` | `ind = coind = n - 2k + 1` for `B₀(SG(n,k))`, `ind = coind = ht = n - 2k` for `B(SG(n,k))`, `χ(SG(n,k)) = n - 2k + 2` (partial: `Hom(K₂, SG(n,k)) ≃ S^{n-2k}` is not formalized) | `TopBounds.BoxComplex.ind_eq_schrijver`, `coind_eq_schrijver`, `ind_le_schrijver`, `le_coind_schrijver`, `ind_boxB_schrijver`, `coind_boxB_schrijver`, `ht_boxB_schrijver`, `chromaticNumber_schrijver_ge`, `chromaticNumber_schrijver` | [`BoxComplex.lean`](TopBounds/BoxComplex.lean) |
| `box-complex.join` | `ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1`, `coind B₀(G * H) ≥ coind B₀(G) + coind B₀(H) + 1`, `B₀(G * H) = B₀(G) * B₀(H)` (partial: the height equality and `B(G)` are not formalized) | `TopBounds.BoxComplex.isQuotientMap_joinPoint`, `indexLE_join`, `coindexGE_join`, `ind_join_le`, `le_coind_join` | [`BoxComplex.lean`](TopBounds/BoxComplex.lean) |
| `hom-complex.complete.z2` | `ind Hom(K_m, K_n) = coind Hom(K_m, K_n) = ht Hom(K_m, K_n) = n - m` for the exchange of two vertices of `K_m`, `m ≥ 2` | `TopBounds.HomComplex.ind_complete`, `coind_complete`, `ht_complete`, `le_card`, `neg_one_smul_ne` | [`HomComplex.lean`](TopBounds/HomComplex.lean) |
| `hom-complex.chromatic` | `χ(G) ≥ k + m` when `ht Hom(K_m, G) ≥ k`, `m ≥ 2`; `χ(G) ≥ k + 4` when `Hom(C_{2r+1}, G)` is `k`-connected, `r ≥ 1`, `k ≥ -1` (the Lovász conjecture) | `TopBounds.HomComplex.oddCycle_le_chromaticNumber`, `oddCycle_ht_add_three_le`, `le_chromaticNumber_of_heightGE`, `le_chromaticNumber_of_le_ht`, `le_chromaticNumber_of_coindexGE`, `indexLE_of_colorable` | [`HomComplex.lean`](TopBounds/HomComplex.lean) |
| `hom-complex.conn` | `conn Hom(K_m, K_n) ≥ n - m - 1` for `n ≥ m ≥ 1`, with equality for `n ≥ m ≥ 2`; `Hom(K_2, K_n) ≅ S^{n-2}` (partial: the wedge of spheres for `m ≥ 3` is not formalized) | `TopBounds.HomComplex.connGE_homSet`, `homSet_top_completeGraph`, `connGE_complete`, `not_connGE_complete`, `conn_complete`, `exists_homeomorph_sphere` | [`HomComplex.lean`](TopBounds/HomComplex.lean) |
| `neighbourhood.conn` | `conn N(KG(n,k)) ≥ n - 2k - 1`, `χ(G) ≥ conn N(G) + 3`, `χ(KG(n,k)) ≥ n - 2k + 2` | `TopBounds.Neighbourhood.le_chromaticNumber`, `connGE_boxComplex`, `connGE_kneser`, `le_conn_kneser`, `chromaticNumber_kneser_ge` | [`Neighbourhood.lean`](TopBounds/Neighbourhood.lean) |
| `rips-sphere.z2.sandwich` | `P_d(π-r) - 1 ≤ coind VR(S^d; r) ≤ ind VR(S^d; r) ≤ C_d((π-r)/2) - 1` | `TopBounds.RipsSphere.le_coind`, `ind_le`, `coindexGE`, `index_sandwich` | [`RipsSphere.lean`](TopBounds/RipsSphere.lean) |
| `rips-sphere.z2.odd-upper` | `ind VR(S^d; r) ≤ n` from odd test functions | `TopBounds.RipsSphere.indexLE`, `ind_le_of_positive` | [`RipsSphere.lean`](TopBounds/RipsSphere.lean) |
| `rips-sphere.z2.simplex` | `coind VR(Sⁿ; r) = n` below and `≥ n + 2` above `arccos(-1/(n+1))` | `TopBounds.RipsSphere.coindexGE_simplex`, `not_coindexGE_simplex`, `coind_eq_simplex`, `cnk_eq_simplexAngle` | [`RipsSphere.lean`](TopBounds/RipsSphere.lean) |
| `rips-circle.z2.coind` | `coind VR(S¹; r) = 2l + 1` for `2πl/(2l+1) < r < 2π(l+1)/(2l+3)` | `TopBounds.RipsCircle.coind_eq`, `coindexGE`, `not_coindexGE` | [`RipsCircle.lean`](TopBounds/RipsCircle.lean) |
| `rips-circle.z2.ind` | `ind VR(S¹; r) = 2l + 1` for `2πl/(2l+1) < r < 2π(l+1)/(2l+3)`; `≤ 2l + 1` below | `TopBounds.RipsCircle.ind_eq`, `ind_le`, `indexLE` | [`RipsCircle.lean`](TopBounds/RipsCircle.lean) |
| `rips-circle.conn` | `conn VR(S¹; r) ≤ 2l` for `r < 2π(l+1)/(2l+3)` (partial: the homotopy type is not formalized) | `TopBounds.RipsCircle.not_connGE`, `conn_lt` | [`RipsCircle.lean`](TopBounds/RipsCircle.lean) |
| `rips-sphere.conn` | `VR(Sⁿ; π-δ)` is `k`-connected if no `2k+2` closed `δ`-balls cover `Sⁿ`; `conn ≤ C_n(δ/2) - 2`; the homotopy type changes infinitely often as `r → π` (partial: open balls in the upper bound) | `TopBounds.RipsSphere.connGE`, `le_conn`, `isConnBelow`, `not_connGE`, `conn_lt`, `exists_conn_lt_conn` | [`RipsSphere.lean`](TopBounds/RipsSphere.lean) |
| `thickening-sphere.z2` | `P_d(π-r) - 1 ≤ coind ≤ ind ≤ C_d((π-r)/2) - 1` for the metric thickening of `S^d` | `TopBounds.Thickening.coindexGE`, `indexLE`, `oddSphereMap_of_positive`, `coind_le_ind_le` | [`Thickening.lean`](TopBounds/Thickening.lean) |
| `thickening-circle.z2` | `ind = coind = 2l + 1` for the metric thickening of `S¹` at `2πl/(2l+1) < δ < 2π(l+1)/(2l+3)` | `TopBounds.Thickening.ind_eq_circle`, `indexLE_circle`, `coindexGE_circle` | [`Thickening.lean`](TopBounds/Thickening.lean) |
| `thickening-circle.conn` | `conn ≤ 2l` for the metric thickening of `S¹` at `δ < 2π(l+1)/(2l+3)` (partial: the homotopy type is not formalized) | `TopBounds.Thickening.not_connGE_circle`, `conn_lt_circle` | [`Thickening.lean`](TopBounds/Thickening.lean) |
| `nerve-circular.conn` | `conn N(n,k) = 2l` for `l/(l+1) < k/n < (l+1)/(l+2)` | `TopBounds.Nerve.conn_nerveComplex`, `homotopyEquiv_nerveComplex` | [`Nerve.lean`](TopBounds/Nerve.lean) |
| `clique-circular.conn` | `conn N̄(n,k) = 2l` for `l/(2l+1) < k/n < (l+1)/(2l+3)` | `TopBounds.Nerve.conn_cliqueComplex`, `homotopyEquiv_cliqueComplex` | [`Nerve.lean`](TopBounds/Nerve.lean) |
| `polytope-skeleton.conn` | the `(k+1)`-skeleton of a polytope is `k`-connected | `TopBounds.PolytopeSkeleton.connGE`, `isNConnected` | [`PolytopeSkeleton.lean`](TopBounds/PolytopeSkeleton.lean) |

The relations between the invariants (`data/relations/`) and the lemmas of `TopComb` that turn
bounds into statements about maps, zeros and covers (listed with the invariant `maps`, and with
the space `box-complex` for chromatic numbers) are not entries: they are the library's own results,
named in the data and checked against the library by `scripts/check.py`.

Relation [`R9`](data/relations/R9.yaml) (the index and coindex of joins) is `partial`: its Lean
results cover finite simplicial complexes.

### Formulas

Formulas in the data are TeX. Prose fields (titles, statements, definitions, parameters, sharpness,
notes, the `covers` of Lean declarations and the `note` of Lean references) write them between
dollar signs, as in `$\operatorname{coind} S^n \ge n$`; `bound` is a TeX formula for the relations
`eq`, `le` and `ge` (the derived bounds compute with it) and a sentence with `$…$` formulas
otherwise; `bound_tex` is the whole bound as one displayed formula; `bounds`, where an entry has it,
gives one TeX bound per invariant and direction (for entries whose invariants have different bounds,
or that bound an invariant from both sides), and the derived bounds and the look-up use it; spaces
have their notation in `symbol_tex`, invariants in `symbol_tex`, actions their group in `group_tex`.
`scripts/check.py` checks that the dollar signs come in pairs.

## Layout

```
TopBounds/Attr.lean        the attribute @[topbounds "label"]
TopBounds/<Family>.lean    the Lean statements of the entries of a space family
TopBounds.lean             the root module: imports every module of entries
TopBoundsExport.lean       lake exe topbounds-export: the tagged declarations as JSON
Audit.lean                 axiom guards, generated from the data
data/entries/              one YAML file per entry
data/spaces/               the spaces, by family, with their Lean definitions
data/invariants/           definitions and conventions of the invariants
data/actions/              the group actions
data/relations/            relations between the invariants (R1, R2, …), as implications
data/applications/         application areas
data/references.bib        the sources
schema/                    JSON Schemas of the six kinds of data files
scripts/check.py           the checks of the data, alone and against the Lean export
scripts/site.py            the static website
scripts/verify.sh          build, audit, kernel replay and the checks
scripts/catalogue-ci.yml   the continuous-integration workflow (checks, website build)
site-assets/               the style and scripts of the website, and the bundled KaTeX
```

## Lean statements

A Lean statement of an entry lives in `TopBounds.<Family>` and carries the entry's label:

```lean
/-- **The antipodal `n`-sphere has ℤ/2-coindex at least `n`**: … -/
@[topbounds "sphere.z2.ind"]
theorem coindexGE (n : ℕ) : CoindexGE (antipode n) n := …
```

The attribute accepts theorems and definitions of propositions; one label can tag several
declarations, a declaration carries one label. Proofs of substance, the definitions of the spaces
and the invariants live in `TopComb`; a module of the catalogue restates and combines them.
`lake exe topbounds-export` loads the compiled catalogue and writes every tagged declaration with
its label, module, source lines, kind, type, docstring and axioms as JSON (by default
`build/entries.json`); with `--refs FILE` it also reports on the declarations named by the spaces,
invariants, actions and relations of the data.

## Checks

With [elan](https://lean-lang.org/install/) and Python 3 with PyYAML and jsonschema
(`pip install pyyaml jsonschema`), from this directory:

```bash
../scripts/fetch-cache.sh                         # once: prebuilt Mathlib and TauCeti oleans
scripts/verify.sh                                 # build, audit, kernel replay, data checks
python3 scripts/check.py                          # the data alone (fast)
python3 scripts/site.py --export build/entries.json --check-links   # the website, in _site/
```

`scripts/check.py` validates every data file against its schema; checks that labels and
identifiers equal the file names, and that every space, action, invariant, relation,
application, BibTeX key and related entry it names exists; checks that `Audit.lean` is the file
generated from the data (`--write-audit` regenerates it); and, given the export
(`--export build/entries.json`), compares the data with Lean in both directions: every
declaration an entry names is tagged with the entry's label, every tagged declaration is named by
its entry, theorems depend only on the three standard axioms, `stated` entries name definitions
of propositions, and every Lean declaration named elsewhere in the data exists. A Lean reference
marked `planned: true` names a declaration that the library is to contain: the check lists it and
does not fail when it is absent, and warns once it exists. Source locations not marked
`checked: true` are listed as warnings; `--strict` turns warnings into errors.

## Website

`scripts/site.py` writes a static website (`_site/`):

* a landing page: what the catalogue is, headline numbers computed from the data and the Lean
  export, a search box over entries, spaces, invariants, relations and Lean names, featured
  entries, and pointers to the use of a bound, the look-up and the relations;
* the entries, as cards with their typeset bounds, with search and filters (space family,
  invariant, status, application, sharpness) kept in the address, so that a filtered list can be
  linked;
* a page per entry: the bound, status, conventions and parameters, the Lean declarations with
  their docstrings, types, axioms and links to the source lines, a button that copies the Lean
  statement, derived bounds, references with BibTeX, and a citation of the entry (text or BibTeX)
  to copy;
* a page per space family (the table of its bounds), per invariant (definition, conventions, the
  diagram of the relations around it, entries) and per relation (statement, implications, Lean,
  the entries whose derived bounds use it);
* the diagram of the relations between the invariants (plain SVG and JavaScript): the invariants
  as nodes, the relations R1–R18 as edges (from the invariant that gives a bound to the one that
  receives it; the `edges` of a relation, or else its implications), properties of a single
  invariant inside its node; every node and edge opens its page;
* a look-up of a space: every bound known for it, from the entries and derived through the
  relations, each linked to its entry and its Lean statement, evaluated for parameter values
  where the bound is an explicit formula (client-side, from `catalogue.json`);
* how to use a bound: the lemmas U1–U7 of `TopComb.Index.Use` and `TopComb.Index.EmbeddingTest` (the Lean references of the data
  whose note starts with `U1`, `U2`, …) and worked examples;
* the downloads `catalogue.json`, `search.json`, `references.bib` and `catalogue-data.zip`.

Derived bounds follow from an entry by the implications of the relations, each with the relations
used. The site has no server: it is static HTML with a little JavaScript, light and dark following
the system setting. Formulas are typeset by [KaTeX](https://katex.org) 0.16.11 in the browser,
bundled in `site-assets/katex/` (MIT License, see [`NOTICE`](NOTICE)), so the site needs no
content delivery network; the site's own style and scripts are `site-assets/site.css` and
`site-assets/*.js`, copied to `assets/`. `--site-url` sets the address used in citations and
canonical links (default `https://florian-fr.github.io/Lean/catalogue/`). The website is published
as the section `catalogue/` of the project's website (`https://florian-fr.github.io/Lean/`), which
builds it from the release with this script; the workflow `scripts/catalogue-ci.yml` builds it on
every push as a check.

## Contributing

Corrections and new entries are welcome as issues or pull requests. An entry can come at three
levels: a literature entry (a YAML file and BibTeX, with the theorem number as printed), a
stated entry (with a Lean statement as a definition of a proposition), or a formalized entry
(with a proof; general results go into `TopComb`). The mathematics of every entry, its statement,
conventions and theorem numbers, is reviewed before it is merged, and `scripts/check.py` must
pass.

## License and citation

The code (the Lean files and the scripts) is licensed under the Apache License 2.0
([`LICENSE`](LICENSE)); the data (`data/`, `schema/`) and the text of the website under the
Creative Commons Attribution 4.0 International License ([`LICENSE-DATA`](LICENSE-DATA)). The
website bundles KaTeX, under the MIT License ([`NOTICE`](NOTICE),
[`site-assets/katex/LICENSE`](site-assets/katex/LICENSE)).
[`CITATION.cff`](CITATION.cff) says how to cite the catalogue.

## How it was made

The Lean code was written by AI coding agents under the direction of Florian Frick.

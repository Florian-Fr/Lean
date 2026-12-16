module

public import TopBounds.Attr
public import TopComb.Index.Conn
public import TopComb.Tverberg.Tverberg
public import TopComb.Tverberg.VanKampenFlores
public import TopComb.Cyclic.Map
public import TopComb.Index.BierSphere

@[expose] public section

/-!
# Deleted joins of simplices

The `r`-fold deleted join `(Δ_N)^{*r}_Δ` of the `N`-simplex is the join `[r]^{*(N+1)}` of `N + 1`
copies of the discrete set `[r] = {0, …, r - 1}` (`TopComb.joinCx r N`, an indexed join; the
symmetric group `𝔖_r` acts on the labels). In coordinates it is `TopComb.J r N`, the
`r`-tuples `z` of nonnegative vectors in `ℝ^{N+1}` with total sum `1` and pairwise disjoint
supports; `𝔖_r` permutes the tuples (`TopComb.tupAct`).

* `deleted-join-simplex.sym.conn`: `(Δ_N)^{*r}_Δ` is `(N - 1)`-connected; it has dimension `N`.
* `tverberg-test.sym.ozaydin`: for `r` a prime power there is no `𝔖_r`-map from
  `(Δ_{(r-1)(D+1)})^{*r}_Δ` to the sphere `S(W_r^{⊕(D+1)})` (Özaydın, Volovikov), which proves the
  topological Tverberg theorem for prime powers; for composite `r ≥ 4` and `D + 1 ≥ 3` there is a
  `ℤ/r`-map, so the cyclic subgroup alone does not give the obstruction.
* `deleted-join-simplex.z2.ind`: for `r = 2`, with the exchange of the two factors,
  `(Δ_N)^{*2}_Δ` (`TopComb.Z2.SimplexDeletedJoin N`) is the boundary of the cross-polytope
  `◇^{N+1}`, and `ind = coind = ht = N`.
* `bier-sphere.z2.ind`: the deleted join `(Δ_{2n+2}^{(n)})^{*2}_Δ` of the `n`-skeleton
  (`TopComb.Z2.skeletonDeletedJoin`, a Bier sphere) has `ind = coind = ht = 2n + 1`.
* `vkf.sym`: the generalized van Kampen–Flores theorem for prime powers `r`: every continuous map
  `Δ_{(r-1)(d+2)} → ℝ^d` identifies points of `r` pairwise disjoint faces of dimension at most `k`
  when `(r - 1) d ≤ r k`.

Faces of `Δ_N` are finite sets of vertices `Finset (Fin (N + 1))`; `TopComb.DisjFaces dd σ` says
that `σ₁, …, σ_r` are pairwise disjoint nonempty faces with `dim σᵢ ≤ ddᵢ`, and
`TopComb.ImagesMeet f σ` that `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`.
-/

namespace TopBounds.DeletedJoin

open TopComb

/-! ### Connectivity -/

/-- **The deleted join of a simplex is highly connected**: `(Δ_N)^{*r}_Δ = [r]^{*(N+1)}` is
`(N - 1)`-connected for `r ≥ 1`, as a join of `N + 1` nonempty spaces. J. Matoušek, *Using the
Borsuk–Ulam Theorem*, Corollary 6.4.4. -/
@[topbounds "deleted-join-simplex.sym.conn"]
theorem connGE {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    ConnGE (joinCx r N).Realization ((N : ℤ) - 1) :=
  connGE_sub_one_iff.mpr (isConnBelow_joinCx hr)

/-- **The deleted join of a simplex is highly connected**, for the numerical connectivity:
`conn (Δ_N)^{*r}_Δ ≥ N - 1` for `r ≥ 1`. -/
@[topbounds "deleted-join-simplex.sym.conn"]
theorem le_conn {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    (((N : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ conn (joinCx r N).Realization :=
  le_conn_iff.mpr (connGE hr N)

/-- **The deleted join of a simplex is highly connected**, for the predicate
`TopologicalSpace.IsConnBelow N` of PaperLib (`π_j = 0` for `j < N`). -/
@[topbounds "deleted-join-simplex.sym.conn"]
theorem isConnBelow {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    TopologicalSpace.IsConnBelow N (joinCx r N).Realization :=
  isConnBelow_joinCx hr

/-! ### The test map of the topological Tverberg theorem -/

/-- **Özaydın's theorem**: for `r` a prime power there is no `𝔖_r`-map
`(Δ_{(r-1)(D+1)})^{*r}_Δ → S(W_r^{⊕(D+1)})`. M. Özaydın, *Equivariant maps for the symmetric
group*, preprint (1987); A. Yu. Volovikov, Math. Notes 59 (1996). -/
@[topbounds "tverberg-test.sym.ozaydin"]
theorem not_exists_srMap {r D : ℕ} (hr : IsPrimePow r) :
    ¬ ∃ f : (Fin r → Fin ((r - 1) * (D + 1) + 1) → ℝ) → (Fin r → Fin (D + 1) → ℝ),
      IsSrMap tupAct tupAct (J r ((r - 1) * (D + 1))) (SW r (D + 1)) f :=
  not_exists_srMap_of_isPrimePow r D hr

/-- **Cyclic maps for composite `r`**: for `r ≥ 4` not a prime, `d ≥ 3` and `n ≤ (r - 1) d`, there
is a `ℤ/r`-map `(Δ_n)^{*r}_Δ → S(W_r^{⊕d})` (equivariant for the rotation `finRotate r`). So the
obstruction of `not_exists_srMap` does not come from the cyclic subgroup for these `r`. -/
@[topbounds "tverberg-test.sym.ozaydin"]
theorem exists_cyclic_map {r d : ℕ} (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 3 ≤ d) (n : ℕ)
    (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) :=
  exists_cyclic_equivariant_map_of_not_prime r d hr hnp hd n hn

/-! ### The van Kampen–Flores theorem -/

/-- **The generalized van Kampen–Flores theorem.** For `r` a prime power and `(r - 1) d ≤ r k`,
every continuous map `Δ_{(r-1)(d+2)} → ℝ^d` maps `r` pairwise disjoint faces of dimension at most
`k` to sets with a common point. Theorem 3.2 of P. V. M. Blagojević, F. Frick, G. M. Ziegler,
*Barycenters of polytope skeleta and counterexamples to the topological Tverberg conjecture, via
constraints*, arXiv:1510.07984. For `d = k r` it is due to K. S. Sarkaria and A. Yu. Volovikov
(see Theorem 6.2 of arXiv:1401.0690). -/
@[topbounds "vkf.sym"]
theorem exists_disjFaces {r d k : ℕ} (hpp : IsPrimePow r) (hk : (r - 1) * d ≤ r * k)
    (f : (Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((r - 1) * (d + 2)))) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 2) + 1)),
      DisjFaces (fun _ => k) σ ∧ ImagesMeet f σ :=
  van_kampen_flores_general hpp hk f hf

/-- **The `r`-fold van Kampen–Flores theorem** (Sarkaria, Volovikov): for `r` a prime power, every
continuous map `Δ_{(kr+2)(r-1)} → ℝ^{kr}` maps `r` pairwise disjoint faces of dimension at most
`k (r - 1)` to sets with a common point. -/
@[topbounds "vkf.sym"]
theorem exists_disjFaces_mul {r : ℕ} (hpp : IsPrimePow r) {k : ℕ}
    (f : (Fin ((k * r + 2) * (r - 1) + 1) → ℝ) → Fin (k * r) → ℝ)
    (hf : ContinuousOn f (Simplex ((k * r + 2) * (r - 1)))) :
    ∃ σ : Fin r → Finset (Fin ((k * r + 2) * (r - 1) + 1)),
      DisjFaces (fun _ => k * (r - 1)) σ ∧ ImagesMeet f σ :=
  van_kampen_flores hpp f hf

/-! ### The two-fold deleted join -/

/-- **The two-fold deleted join of the `N`-simplex has index `N`**: `t x ⊕ (1 - t) y ↦
t x - (1 - t) y` is an odd map to `ℝ^{N+1} ∖ 0`, and the positive and negative parts of
`z / ∑ |zᵢ|` give an odd map from `S^N`. J. Matoušek, *Using the Borsuk–Ulam Theorem*,
Corollary 5.5.3. -/
@[topbounds "deleted-join-simplex.z2.ind"]
theorem ind_eq (N : ℕ) : Z2.ind (Z2.SimplexDeletedJoin N) = N :=
  Z2.ind_simplexDeletedJoin N

/-- **The two-fold deleted join of the `N`-simplex has coindex `N`.** -/
@[topbounds "deleted-join-simplex.z2.ind"]
theorem coind_eq (N : ℕ) : Z2.coind (Z2.SimplexDeletedJoin N) = N :=
  Z2.coind_simplexDeletedJoin N

/-- **The two-fold deleted join of the `N`-simplex has Stiefel–Whitney height `N`.** -/
@[topbounds "deleted-join-simplex.z2.ind"]
theorem ht_eq (N : ℕ) : Z2.ht (Z2.SimplexDeletedJoin N) = N :=
  Z2.ht_simplexDeletedJoin N

/-! ### The deleted join of a skeleton -/

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has index at most `2n + 1`**: for a point
`t x ⊕ (1 - t) y`, the vector `t x - (1 - t) y` has at most `2n + 2` nonzero coordinates, so the
moment map `z ↦ (∑ᵢ zᵢ iʲ)_{j ≤ 2n+1}` sends it to `ℝ^{2n+2} ∖ 0`. -/
@[topbounds "bier-sphere.z2.ind"]
theorem indexLE_skeleton (n : ℕ) :
    Z2.IndexLE (Z2.skeletonDeletedJoin (2 * n + 2) n) (2 * n + 1) :=
  Z2.indexLE_skeletonDeletedJoin n

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has index at most `2n + 1`**, numerical
form. -/
@[topbounds "bier-sphere.z2.ind"]
theorem ind_skeleton_le (n : ℕ) :
    Z2.ind (Z2.skeletonDeletedJoin (2 * n + 2) n) ≤ (2 * n + 1 : ℕ) :=
  Z2.ind_le_iff.mpr (indexLE_skeleton n)

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has coindex at least `2n + 1`**: for
`u ∈ S^{2n+1}` the vector `y - (med y) 𝟙`, where `y = (u, 0) ∈ ℝ^{2n+3}` and `med y` is its median,
has at most `n + 1` positive and at most `n + 1` negative coordinates, is nonzero and odd in `u`;
its positive and negative parts, normalized, give an odd map `S^{2n+1} → (Δ_{2n+2}^{(n)})^{*2}_Δ`.
The space is the Bier sphere of the self-dual complex `Δ_{2n+2}^{(n)}` (A. Björner, A. Paffenholz,
J. Sjöstrand, G. M. Ziegler, *Bier spheres and posets*, arXiv:math/0311356, Theorem 4.1;
J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 5.6). -/
@[topbounds "bier-sphere.z2.ind"]
theorem coindexGE_skeleton (n : ℕ) :
    Z2.CoindexGE (Z2.skeletonDeletedJoin (2 * n + 2) n) (2 * n + 1) :=
  Z2.coindexGE_skeletonDeletedJoin n

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has coindex `2n + 1`.** -/
@[topbounds "bier-sphere.z2.ind"]
theorem coind_skeleton (n : ℕ) :
    Z2.coind (Z2.skeletonDeletedJoin (2 * n + 2) n) = (2 * n + 1 : ℕ) :=
  Z2.coind_skeletonDeletedJoin n

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has index `2n + 1`.** -/
@[topbounds "bier-sphere.z2.ind"]
theorem ind_skeleton (n : ℕ) :
    Z2.ind (Z2.skeletonDeletedJoin (2 * n + 2) n) = (2 * n + 1 : ℕ) :=
  Z2.ind_skeletonDeletedJoin n

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has Stiefel–Whitney height `2n + 1`.** -/
@[topbounds "bier-sphere.z2.ind"]
theorem ht_skeleton (n : ℕ) :
    Z2.ht (Z2.skeletonDeletedJoin (2 * n + 2) n) = (2 * n + 1 : ℕ) :=
  Z2.ht_skeletonDeletedJoin n

end TopBounds.DeletedJoin

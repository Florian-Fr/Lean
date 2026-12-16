module

public import TopBounds.Attr
public import TopComb.Index.Relations
public import TopComb.Index.Sphere
public import TopComb.Index.Connectivity
public import TopComb.Index.Genus
public import TopComb.Index.Spaces

@[expose] public section

/-!
# Spheres

* `sphere.z2.ind`: the ℤ/2-index and coindex of the antipodal sphere `S^n`. There is an odd map
  `S^n → S^n`, the identity, and no odd map `S^n → S^d` for `d < n` (the Borsuk–Ulam theorem), so
  `ind S^n = coind S^n = n`.
* `sphere.z2.ht`: the Stiefel–Whitney height of the antipodal sphere is `n`: the class
  `w₁ ∈ H¹(ℝP^n; 𝔽₂)` of the double cover `S^n → ℝP^n` has `w₁^n ≠ 0 = w₁^{n+1}`.
* `sphere.conn`: `S^n` is `(n - 1)`-connected and not `n`-connected, so `conn S^n = n - 1`.
* `sphere.z2.genus`: the genus of Krasnosel'skii and Schwarz of the antipodal sphere is `n + 1`
  (`TopComb.Z2.genus`, relation R11: the genus is the index plus one).
* `cs-polytope.z2.ind`: the boundary `∂K` of a centrally symmetric convex body `K ⊆ ℝ^{d+1}` with
  `0` in its interior (for example a centrally symmetric polytope) has
  `ind ∂K = coind ∂K = ht ∂K = d`: the radial map is an odd homeomorphism `∂K → S^d`
  (`TopComb.Z2.symmFrontier K hK`, the boundary with `x ↦ -x`).
* `crosspolytope-skeleton.z2.ind`: the `k`-skeleton of the boundary of the cross-polytope
  `◇^{N+1}` has `ind = coind = ht = k` for `k ≤ N` (`TopComb.Z2.crossSkeleton N k`).

The statements use the forms of the library `TopComb`: the numerical invariants
`TopComb.Z2.ind` and `TopComb.Z2.coind` of the sphere `TopComb.Examples.Sphere n` (the unit sphere
of `ℝ^{n+1}`) with the action `x ↦ -x` of `ℤˣ`, and, for the antipodal map
`TopComb.Examples.antipode n`, the involution forms `TopComb.IndexLE τ d` (an odd map to the
`d`-sphere), `TopComb.CoindexGE τ d` (an odd map from the `d`-sphere) and the numerical index
`TopComb.index τ : WithTop ℝ`. The height is `TopComb.Z2.ht`, with the predicates
`TopComb.Z2.HeightGE` and `TopComb.Z2.HeightLE`; connectivity is `TopComb.conn : WithTop ℤ`, with
the predicate `TopComb.ConnGE X k` (`X` is `k`-connected).
-/

namespace TopBounds.Sphere

open TopComb TopComb.Examples

/-- **The ℤ/2-index of the antipodal `n`-sphere is `n`** (Borsuk–Ulam): `ind S^n = n`, for the
numerical index `TopComb.Z2.ind : WithBot ℕ∞`. Theorem 2.1.1 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*. -/
@[topbounds "sphere.z2.ind"]
theorem ind_eq (n : ℕ) : Z2.ind (Sphere n) = n :=
  Z2.ind_sphere n

/-- **The ℤ/2-coindex of the antipodal `n`-sphere is `n`**: `coind S^n = n`, for the numerical
coindex `TopComb.Z2.coind : WithBot ℕ∞`. -/
@[topbounds "sphere.z2.ind"]
theorem coind_eq (n : ℕ) : Z2.coind (Sphere n) = n :=
  Z2.coind_sphere n

/-- **The ℤ/2-index of the antipodal `n`-sphere is `n`** (Borsuk–Ulam), for the real-valued
index `TopComb.index` of the involution `x ↦ -x`. The
Borsuk–Ulam theorem is due to K. Borsuk (Fund. Math. 20, 1933); see Theorem 2.1.1 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*. -/
@[topbounds "sphere.z2.ind"]
theorem index_eq (n : ℕ) : index (antipode n) = ((n : ℝ) : WithTop ℝ) :=
  index_sphere n

/-- **No odd map from `S^n` to a lower-dimensional sphere** (Borsuk–Ulam): if the antipodal
`n`-sphere has an odd map to `S^d`, then `n ≤ d`. Theorem 2.1.1 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*. -/
@[topbounds "sphere.z2.ind"]
theorem le_of_indexLE {n d : ℕ} (h : IndexLE (antipode n) d) : n ≤ d :=
  sphere_obstruction h

/-- **The antipodal `n`-sphere has ℤ/2-index at most `n`**: the identity is an odd map to
`S^n`. -/
@[topbounds "sphere.z2.ind"]
theorem indexLE (n : ℕ) : IndexLE (antipode n) n :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun x => by simp, fun _ => rfl⟩

/-- **The antipodal `n`-sphere has ℤ/2-coindex at least `n`**: the identity is an odd map from
`S^n`. -/
@[topbounds "sphere.z2.ind"]
theorem coindexGE (n : ℕ) : CoindexGE (antipode n) n :=
  ⟨ContinuousMap.id _, fun _ => rfl⟩

/-! ### The Stiefel–Whitney height -/

/-- **The Stiefel–Whitney height of the antipodal `n`-sphere is `n`**: `ht S^n = n`. The
cohomology ring `H^*(ℝP^n; 𝔽₂)` is `𝔽₂[w₁]/(w₁^{n+1})` (A. Hatcher, *Algebraic Topology*,
Theorem 3.12). -/
@[topbounds "sphere.z2.ht"]
theorem ht_eq (n : ℕ) : Z2.ht (Sphere n) = n :=
  Z2.ht_sphere n

/-- **The antipodal `n`-sphere has height at least `n`**: `w₁^n ≠ 0` for the double cover
`S^n → ℝP^n`. -/
@[topbounds "sphere.z2.ht"]
theorem heightGE (n : ℕ) : Z2.HeightGE (Sphere n) n :=
  Z2.le_ht_iff.mp (ht_eq n).ge

/-- **The antipodal `n`-sphere has height at most `n`**: `w₁^{n+1} = 0` for the double cover
`S^n → ℝP^n`. -/
@[topbounds "sphere.z2.ht"]
theorem heightLE (n : ℕ) : Z2.HeightLE (Sphere n) n :=
  Z2.ht_le_iff.mp (ht_eq n).le

/-- **The cup powers of `w₁` on `ℝP^n`**: for the characteristic class `w₁` of the antipodal double
cover `S^n → ℝP^n`, `w₁^{j+1} ≠ 0` exactly when `j < n` (`Height.power w j` is `w^{j+1}`). -/
@[topbounds "sphere.z2.ht"]
theorem power_ne_zero_iff (n j : ℕ) :
    Height.power (Geometry.antipodalClass n) j ≠ 0 ↔ j < n :=
  Geometry.antipodal_power_iff n j

/-! ### Connectivity -/

/-- **The `n`-sphere is `(n - 1)`-connected**: `S^0` is nonempty, and `π_j(S^n) = 0` for
`j < n` (A. Hatcher, *Algebraic Topology*, Corollary 4.9). -/
@[topbounds "sphere.conn"]
theorem connGE (n : ℕ) : ConnGE (Sphere n) ((n : ℤ) - 1) := by
  rcases n with _ | m
  · exact (connGE_neg_one_iff.mpr (sphere_nonempty 0)).mono (by omega)
  · exact (ConnectedCover.sphere_connectivity m).connGE

/-- **The `n`-sphere is not `n`-connected.** Otherwise it would have ℤ/2-coindex at least `n + 1`
(`TopComb.ConnGE.coindexGE`), contradicting the Borsuk–Ulam theorem. -/
@[topbounds "sphere.conn"]
theorem not_connGE (n : ℕ) : ¬ ConnGE (Sphere n) n := fun h => by
  have hc : Z2.CoindexGE (Sphere n) (n + 1) := ConnGE.coindexGE (by simpa using h)
  have := hc.le_of_indexLE (Z2.indexLE_sphere n)
  omega

/-- **The connectivity of the `n`-sphere is `n - 1`**: `conn S^n = n - 1`. -/
@[topbounds "sphere.conn"]
theorem conn_eq (n : ℕ) : conn (Sphere n) = (((n : ℤ) - 1 : ℤ) : WithTop ℤ) :=
  conn_eq_iff.mpr ⟨connGE n, by simpa using not_connGE n⟩

/-! ### The genus -/

/-- **The genus of the antipodal `n`-sphere is `n + 1`**: `S^n` is covered by the `n + 1` open sets
`{xᵢ > 0}` and their antipodes, and by no `n` such sets (the Lyusternik–Shnirelman form of the
Borsuk–Ulam theorem), for the genus `TopComb.Z2.genus` of M. A. Krasnosel'skii and A. S. Schwarz.
It is `ind S^n + 1` (relation R11, `TopComb.Z2.genus_eq_succ_iff`). -/
@[topbounds "sphere.z2.genus"]
theorem genus_eq (n : ℕ) : Z2.genus (Sphere n) = (n + 1 : ℕ) :=
  Z2.genus_eq_succ_iff.mpr (Z2.ind_sphere n)

/-- **The antipodal `n`-sphere has genus at most `n + 1`**: the sets `{xᵢ > 0}`, `i ≤ n`. -/
@[topbounds "sphere.z2.genus"]
theorem genusLE (n : ℕ) : Z2.GenusLE (Sphere n) (n + 1) :=
  (Z2.indexLE_sphere n).genusLE

/-- **The antipodal `n`-sphere has genus more than `n`**: it is not covered by `n` open sets
disjoint from their antipodes together with their antipodes. -/
@[topbounds "sphere.z2.genus"]
theorem not_genusLE (n : ℕ) : ¬ Z2.GenusLE (Sphere n) n := fun h => by
  rcases n with _ | m
  · exact (Z2.genusLE_zero_iff.mp h).false (sphere_nonempty 0).some
  · have := Z2.le_of_indexLE_sphere h.indexLE
    omega

/-! ### Boundaries of centrally symmetric convex bodies -/

section ConvexBody

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hc : Convex ℝ K)
  (hb : Bornology.IsBounded K) (hK : ∀ x ∈ K, -x ∈ K)
  (h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ interior K)

include hc hb h0

/-- **The boundary of a centrally symmetric convex body has index `d`**: for a bounded convex set
`K ⊆ ℝ^{d+1}` with `-K = K` and `0` in its interior, for example a centrally symmetric
`(d + 1)`-polytope, `ind ∂K = d`. The radial map `x ↦ (gauge K x / ‖x‖) • x` is an odd
homeomorphism `∂K → S^d`. -/
@[topbounds "cs-polytope.z2.ind"]
theorem ind_symmFrontier : Z2.ind (Z2.symmFrontier K hK) = d :=
  Z2.ind_eq_of_indexLE_of_coindexGE (Z2.indexLE_symmFrontier hc hb hK h0)
    (Z2.coindexGE_symmFrontier hc hb hK h0)

/-- **The boundary of a centrally symmetric convex body has coindex `d`.** -/
@[topbounds "cs-polytope.z2.ind"]
theorem coind_symmFrontier : Z2.coind (Z2.symmFrontier K hK) = d :=
  Z2.coind_eq_of_indexLE_of_coindexGE (Z2.indexLE_symmFrontier hc hb hK h0)
    (Z2.coindexGE_symmFrontier hc hb hK h0)

/-- **The boundary of a centrally symmetric convex body has Stiefel–Whitney height `d`.** -/
@[topbounds "cs-polytope.z2.ind"]
theorem ht_symmFrontier : Z2.ht (Z2.symmFrontier K hK) = d :=
  letI := Z2.isCancelSMul_symmFrontier hK h0
  Z2.ht_eq_of_indexLE_of_coindexGE (Z2.indexLE_symmFrontier hc hb hK h0)
    (Z2.coindexGE_symmFrontier hc hb hK h0)

/-- **The boundary of a centrally symmetric convex body is an antipodal sphere**: there are
equivariant maps `∂K → S^d` and `S^d → ∂K`. -/
@[topbounds "cs-polytope.z2.ind"]
theorem equivariantMaps_symmFrontier :
    Nonempty (EquivariantMap ℤˣ (Z2.symmFrontier K hK) (Sphere d)) ∧
      Nonempty (EquivariantMap ℤˣ (Sphere d) (Z2.symmFrontier K hK)) :=
  Z2.exists_equivariantMaps_symmFrontier hc hb hK h0

end ConvexBody

/-! ### Skeleta of the cross-polytope -/

/-- **The `k`-skeleton of the cross-polytope has index `k`**: for `k ≤ N`, the `k`-skeleton of the
boundary of `◇^{N+1} = conv {±e₀, …, ±e_N}` has `ind = k`. The moment map
`x ↦ (∑ᵢ xᵢ iʲ)_{j ≤ k}` is an odd map to `ℝ^{k+1} ∖ 0`, since any `k + 1` of its columns are
linearly independent. -/
@[topbounds "crosspolytope-skeleton.z2.ind"]
theorem ind_crossSkeleton {N k : ℕ} (hk : k ≤ N) : Z2.ind (Z2.crossSkeleton N k) = k :=
  Z2.ind_crossSkeleton hk

/-- **The `k`-skeleton of the cross-polytope has coindex `k`**, for `k ≤ N`: it contains the
boundary of the cross-polytope in `k + 1` coordinates, a `k`-sphere. -/
@[topbounds "crosspolytope-skeleton.z2.ind"]
theorem coind_crossSkeleton {N k : ℕ} (hk : k ≤ N) : Z2.coind (Z2.crossSkeleton N k) = k :=
  Z2.coind_crossSkeleton hk

/-- **The `k`-skeleton of the cross-polytope has Stiefel–Whitney height `k`**, for `k ≤ N`. -/
@[topbounds "crosspolytope-skeleton.z2.ind"]
theorem ht_crossSkeleton {N k : ℕ} (hk : k ≤ N) : Z2.ht (Z2.crossSkeleton N k) = k :=
  Z2.ht_crossSkeleton hk

/-- **An odd map from the `k`-skeleton of the cross-polytope to `S^k`**, for all `k` and `N`. -/
@[topbounds "crosspolytope-skeleton.z2.ind"]
theorem indexLE_crossSkeleton (N k : ℕ) : Z2.IndexLE (Z2.crossSkeleton N k) k :=
  Z2.indexLE_crossSkeleton N k

end TopBounds.Sphere

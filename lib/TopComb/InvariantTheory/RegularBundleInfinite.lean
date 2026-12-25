module

public import TopComb.InvariantTheory.ProjectivePolynomialRing
public import TopComb.InvariantTheory.RegularBundle

@[expose] public section

/-!
# The Stiefel–Whitney classes of the regular representation of `(ℤ/2)^m` over `(ℝP^∞)^m`

A real line bundle over a space `X` that is given by a double cover `A → X` and an odd map from `A`
to the unit sphere of some `ℝⁿ` (`LineCover`) has the classifying map `X → ℝP^∞` that is induced by
`A → S^{n-1} ⊆ S^∞` (`LineCover.classifyingMap`). Hence `m` line bundles give a map
`X → (ℝP^∞)^m`. Let `y_1, …, y_m` be the generators of `H*((ℝP^∞)^m; 𝔽₂) = 𝔽₂[y_1, …, y_m]`, the
cohomology ring of the group `(ℤ/2)^m`.

* `regularClass m = 1 + ∑_{i < m} d_{m,i}(y)`, with the Dickson invariants `d_{m,i}`;
* `pullRing_regularClass`: for every space `X` and all line bundles `L_1, …, L_m` over `X`, the
  total Stiefel–Whitney class of the bundle of the regular representation of `(ℤ/2)^m` is the image
  of `regularClass m` under the classifying map `X → (ℝP^∞)^m`; the components of degree
  `2^m - 2^i` are the images of the classes `d_{m,i}(y)` (`pullRing_aeval_dicksonInvariant`);
* `eq_regularClass`: the class `regularClass m` is the only class of `(ℝP^∞)^m` with this property,
  already for the spaces `X = (ℝP^k)^m`, `k ≥ 0`, with the canonical line bundles of the factors.

This is Theorem 7.15 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2*, arXiv:2004.12350: `regularClass m` is the
total class of the universal bundle over the classifying space `(ℝP^∞)^m` of `(ℤ/2)^m`,
characterized by its images over the spaces that carry bundles with finite dimensional ambient
spaces.
-/

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry
open TopComb.Postnikov (pull)

namespace TopComb

/-! ### The inclusions `ℝⁿ → ℝ^∞` -/

namespace InfiniteEuclidean

/-- The inclusion `ℝⁿ → ℝ^∞`, `(v_0, …, v_{n-1}) ↦ (v_0, …, v_{n-1}, 0, 0, …)`. -/
def ofEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] InfiniteEuclidean :=
  ∑ i : Fin n, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap.smulRight
    (unitVector i)

theorem coord_ofEuclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coord i (ofEuclidean n v) = v i := by
  rw [ofEuclidean, LinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
  · change coord i (v i • unitVector i) = _
    rw [map_smul, coord_unitVector_self, smul_eq_mul, mul_one]
  · intro j _ hj
    change coord i (v j • unitVector j) = _
    rw [map_smul, coord_unitVector_of_ne fun h ↦ hj (Fin.ext h.symm), smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

theorem ofEuclidean_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ofEuclidean n v ≠ 0 := fun h ↦ hv <| by
  ext i
  rw [← coord_ofEuclidean, h, map_zero]
  rfl

theorem continuous_ofEuclidean (n : ℕ) : Continuous (ofEuclidean n) :=
  (ofEuclidean n).continuous_of_finiteDimensional

end InfiniteEuclidean

namespace InvariantTheory

open InfiniteEuclidean InfiniteSphere

variable {X : Type} [TopologicalSpace X]

namespace LineCover

variable (L : LineCover X)

theorem ofEuclidean_g_ne_zero (a : L.A) : ofEuclidean L.n (L.g a) ≠ 0 :=
  ofEuclidean_ne_zero fun h ↦ by
    have := L.norm_g a
    rw [h, _root_.norm_zero] at this
    exact zero_ne_one this

/-- The odd map from the double cover to `S^∞`. -/
def toInfiniteSphere : C(L.A, InfiniteSphere) :=
  InfiniteSphere.normalize
    ⟨fun a ↦ ofEuclidean L.n (L.g a), (continuous_ofEuclidean _).comp L.g.continuous⟩
    (ofEuclidean_g_ne_zero L)

theorem toInfiniteSphere_neg_one_smul (a : L.A) :
    L.toInfiniteSphere ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • L.toInfiniteSphere a := by
  rw [InfiniteSphere.neg_one_smul]
  refine val_injective ?_
  change (eucNorm (ofEuclidean L.n (L.g _)))⁻¹ • ofEuclidean L.n (L.g _) =
    -((eucNorm (ofEuclidean L.n (L.g a)))⁻¹ • ofEuclidean L.n (L.g a))
  rw [L.odd_g, map_neg, eucNorm_neg, smul_neg]

theorem factorsThrough_projection :
    Function.FactorsThrough (InfiniteSphere.projection.comp L.toInfiniteSphere) L.p := by
  intro a b h
  obtain ⟨g, rfl⟩ := L.isCover.apply_eq_iff_mem_orbit.mp h
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact congrArg _ (one_smul ℤˣ b)
  · refine (congrArg InfiniteSphere.projection (L.toInfiniteSphere_neg_one_smul b)).trans ?_
    exact isQuotientCoveringMap_projection.apply_eq_iff_mem_orbit.mpr ⟨-1, rfl⟩

/-- **The classifying map** `X → ℝP^∞` of a line bundle. -/
def classifyingMap : C(X, InfiniteProjective) :=
  L.isCover.toIsQuotientMap.lift (InfiniteSphere.projection.comp L.toInfiniteSphere)
    L.factorsThrough_projection

theorem classifyingMap_apply (a : L.A) :
    L.classifyingMap (L.p a) = InfiniteSphere.projection (L.toInfiniteSphere a) :=
  DFunLike.congr_fun (L.isCover.toIsQuotientMap.lift_comp _ L.factorsThrough_projection) a

/-- The classifying map pulls back the class of the double cover `S^∞ → ℝP^∞` to `w₁(L)`. -/
theorem pullRing_classifyingMap :
    pullRing L.classifyingMap (cls 1 (w₁ isQuotientCoveringMap_projection)) = L.cl := by
  rw [cl, pullRing_cls]
  exact congrArg (cls 1) (w₁_natural L.isCover isQuotientCoveringMap_projection
    L.toInfiniteSphere L.classifyingMap (fun a ↦ (L.classifyingMap_apply a).symm)
    L.toInfiniteSphere_neg_one_smul)

end LineCover

/-- The map `X → (ℝP^∞)^m` that classifies `m` line bundles. -/
def classifyingMapPi {m : ℕ} (L : Fin m → LineCover X) : C(X, Fin m → InfiniteProjective) :=
  .pi fun j ↦ (L j).classifyingMap

theorem pullRing_classifyingMapPi {m : ℕ} (L : Fin m → LineCover X) (j : Fin m) :
    pullRing (classifyingMapPi L) (infiniteProjectiveClass j) = (L j).cl := by
  rw [infiniteProjectiveClass, ← pullRing_comp, ← (L j).pullRing_classifyingMap]
  rfl

theorem pullRing_classifyingMapPi_aeval {m : ℕ} (L : Fin m → LineCover X)
    (p : MvPolynomial (Fin m) (ZMod 2)) :
    pullRing (classifyingMapPi L) (MvPolynomial.aeval infiniteProjectiveClass p) =
      MvPolynomial.aeval (fun j ↦ (L j).cl) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      map_smul (MvPolynomial.aeval _), map_smul (MvPolynomial.aeval _), ZMod.map_smul,
      map_one (MvPolynomial.aeval _), map_one (MvPolynomial.aeval _), map_one]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      pullRing_classifyingMapPi]

/-- The class `1 + d_{m,m-1}(y) + ⋯ + d_{m,0}(y)` of `(ℝP^∞)^m`: the total Stiefel–Whitney class of
the regular representation of `(ℤ/2)^m`. -/
def regularClass (m : ℕ) : HRing (Fin m → InfiniteProjective) :=
  1 + ∑ i ∈ Finset.range m, MvPolynomial.aeval infiniteProjectiveClass
    (dicksonInvariant (Fin m) (ZMod 2) i)

/-- **The total Stiefel–Whitney class of the regular representation of `(ℤ/2)^m`** is the class
`1 + d_{m,m-1}(y) + ⋯ + d_{m,0}(y)` of `(ℝP^∞)^m` (Theorem 7.15 of arXiv:2004.12350): the total
class of the bundle of the regular representation for `m` line bundles over a space `X` is its image
under the classifying map. -/
theorem pullRing_regularClass {m : ℕ} (L : Fin m → LineCover X) :
    pullRing (classifyingMapPi L) (regularClass m) = (regularBundle L).hasRank.totalSW := by
  rw [totalSW_regularBundle, regularClass, map_add, map_one, map_sum]
  simp only [pullRing_classifyingMapPi_aeval]

/-- The class of degree `2^m - 2^i` of the regular representation is the image of the class
`d_{m,i}(y)` of `(ℝP^∞)^m`. -/
theorem pullRing_aeval_dicksonInvariant {m : ℕ} (L : Fin m → LineCover X) {i : ℕ} (hi : i ≤ m) :
    pullRing (classifyingMapPi L) (MvPolynomial.aeval infiniteProjectiveClass
      (dicksonInvariant (Fin m) (ZMod 2) i)) =
      cls (2 ^ m - 2 ^ i) ((regularBundle L).hasRank.sw (2 ^ m - 2 ^ i)) := by
  rw [pullRing_classifyingMapPi_aeval, sw_regularBundle L hi]

/-- The canonical line bundles of the factors of `(ℝP^k)^m`. -/
def canonicalLineCovers (m k : ℕ) (j : Fin m) : LineCover (Fin m → RP k) :=
  (LineCover.canonical k).pullback (.eval j : C(Fin m → RP k, RP k))

/-- A class of `(ℝP^∞)^m` is determined by its images in the cohomology of the spaces `(ℝP^k)^m`. -/
theorem eq_of_pullRing_canonicalLineCovers {m : ℕ} {w w' : HRing (Fin m → InfiniteProjective)}
    (h : ∀ k, pullRing (classifyingMapPi (canonicalLineCovers m k)) w =
      pullRing (classifyingMapPi (canonicalLineCovers m k)) w') : w = w' := by
  refine sub_eq_zero.mp (eq_zero_of_pullRing_projective
    (fun k ↦ classifyingMapPi (canonicalLineCovers m k)) (fun k j ↦ ?_) fun k ↦ ?_)
  · rw [pullRing_classifyingMapPi, canonicalLineCovers, LineCover.cl_pullback,
      LineCover.cl_canonical]
  · rw [map_sub, h, sub_self]

/-- **Uniqueness**: `regularClass m` is the only class of `(ℝP^∞)^m` whose image over `(ℝP^k)^m` is
the total Stiefel–Whitney class of the bundle of the regular representation, for all `k`. -/
theorem eq_regularClass {m : ℕ} {w : HRing (Fin m → InfiniteProjective)}
    (h : ∀ k, pullRing (classifyingMapPi (canonicalLineCovers m k)) w =
      (regularBundle (canonicalLineCovers m k)).hasRank.totalSW) : w = regularClass m :=
  eq_of_pullRing_canonicalLineCovers fun k ↦ (h k).trans (pullRing_regularClass _).symm

end InvariantTheory

end TopComb

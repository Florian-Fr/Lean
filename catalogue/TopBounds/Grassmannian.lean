module

public import TopBounds.Attr
public import TopComb.Index.Relations
public import TopComb.Cohomology.Grassmann.TwoInFour
public import TopComb.Cohomology.Grassmann.TwoInEight
public import TopComb.Cohomology.Grassmann.Stong

@[expose] public section

/-!
# Grassmannians

The oriented Grassmannian `G̃r_k(ℝ^n)` of oriented `k`-planes in `ℝ^n` (TauCeti's
`finiteOrientedGrassmannian k n`) with the free involution that reverses the orientation
(`VectorBundleOrientationCover.deck`), as a ℤ/2-space by the action
`TopComb.Geometry.grassmannOrientationSigns k n`. Its orbit space is the Grassmannian `Gr_k(ℝ^n)`
(`TopComb.Geometry.grassmann_orientation_principal`), and the characteristic class of the double
cover `G̃r_k(ℝ^n) → Gr_k(ℝ^n)` is the first Stiefel–Whitney class `w₁(γ_k)` of the tautological
bundle (`TopComb.Geometry.grassmannOrientationClass`).

* `oriented-grassmannian.z2.coind`: `coind G̃r_k(ℝ^n) ≥ n - k` for `k ≥ 1`, by an odd map from
  `S^{n-k}` that rotates the last vector of a frame.
* `grassmannian.ht`: `ht G̃r_k(ℝ^n) ≥ n - k`, that is, `w₁(γ_k)^{n-k} ≠ 0` in
  `H^{n-k}(Gr_k(ℝ^n); 𝔽₂)`; and some class in `H¹(Gr_k(ℝ^n); 𝔽₂)` has nonzero powers up to the
  larger of `k` and `n - k`. Orthogonal complementation preserves the class, which therefore
  has these same nonvanishing powers. The exact heights for lines, hyperplanes and the
  full-rank case are computed below, along with the heights of `Gr₂(ℝ⁴)` and `Gr₂(ℝ⁸)`.

The statements fix the rank `k = a + 1` and the dimension `n = a + (d + 1)`, so that `n - k = d`.
-/

namespace TopBounds.Grassmannian

open TopComb TopComb.Geometry TauCeti

/-! ### The coindex of the oriented Grassmannian -/

/-- **The oriented Grassmannian has ℤ/2-coindex at least its corank**: there is an equivariant
map from `S^d` to `G̃r_{a+1}(ℝ^{a+d+1})` with orientation reversal, so
`coind G̃r_k(ℝ^n) ≥ n - k`. -/
@[topbounds "oriented-grassmannian.z2.coind"]
theorem le_coind (a d : ℕ) :
    letI := grassmannOrientationSigns ⟨a + 1, a.succ_pos⟩ (a + (d + 1))
    (d : WithBot ℕ∞) ≤ Z2.coind (finiteOrientedGrassmannian ⟨a + 1, a.succ_pos⟩ (a + (d + 1))) :=
  letI := grassmannOrientationSigns ⟨a + 1, a.succ_pos⟩ (a + (d + 1))
  ((Z2.coindexGE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr
    (grassmann_orientation_coindex a d)).le_coind

/-- **The oriented Grassmannian has ℤ/2-coindex at least its corank**, for the orientation-reversing
involution (`TopComb.CoindexGE`, an odd map from `S^d`). -/
@[topbounds "oriented-grassmannian.z2.coind"]
theorem coindexGE (a d : ℕ) :
    CoindexGE (VectorBundleOrientationCover.deck :
      finiteOrientedGrassmannian ⟨a + 1, a.succ_pos⟩ (a + (d + 1)) ≃ₜ _) d :=
  grassmann_orientation_coindex a d

/-! ### The height of the tautological bundle -/

/-- **The orientation cover of the Grassmannian has height at least its corank**:
`ht G̃r_k(ℝ^n) ≥ n - k`, that is, `w₁(γ_k)^{n-k} ≠ 0` in `H^{n-k}(Gr_k(ℝ^n); 𝔽₂)`. -/
@[topbounds "grassmannian.ht"]
theorem heightGE (a d : ℕ) :
    letI := grassmannOrientationSigns ⟨a + 1, a.succ_pos⟩ (a + (d + 1))
    Z2.HeightGE (finiteOrientedGrassmannian ⟨a + 1, a.succ_pos⟩ (a + (d + 1))) d :=
  letI := grassmannOrientationSigns ⟨a + 1, a.succ_pos⟩ (a + (d + 1))
  Z2.CoindexGE.heightGE_of_cover (grassmann_orientation_principal _ _)
    ((Z2.coindexGE_ofInvolution_iff VectorBundleOrientationCover.deck_deck).mpr
      (grassmann_orientation_coindex a d))

/-- **The orientation cover of the Grassmannian has height at least its corank**, for the
numerical height: `ht G̃r_k(ℝ^n) ≥ n - k`. -/
@[topbounds "grassmannian.ht"]
theorem le_ht (a d : ℕ) :
    letI := grassmannOrientationSigns ⟨a + 1, a.succ_pos⟩ (a + (d + 1))
    (d : WithBot ℕ∞) ≤ Z2.ht (finiteOrientedGrassmannian ⟨a + 1, a.succ_pos⟩ (a + (d + 1))) :=
  letI := grassmannOrientationSigns ⟨a + 1, a.succ_pos⟩ (a + (d + 1))
  (heightGE a d).le_ht

/-- **Powers of `w₁(γ_k)`**: on `Gr_k(ℝ^n)`, `k ≥ 1`, the class `w₁(γ_k)` of the tautological
bundle has `w₁^{j+1} ≠ 0` for `j < n - k` (`Height.power w j` is `w^{j+1}`). -/
@[topbounds "grassmannian.ht"]
theorem power_ne_zero (r : ℕ+) (n j : ℕ) (hj : j < n - r.val) :
    Height.power (grassmannOrientationClass r n) j ≠ 0 :=
  grassmann_orientation_powers r n j hj

/-- **A degree-one class of large height**: for `0 < k < n` some class `w ∈ H¹(Gr_k(ℝ^n); 𝔽₂)`
has `w^{j+1} ≠ 0` for all `j < max k (n - k)` (the class `w₁(γ_k)`, or its image under the
duality `Gr_k(ℝ^n) ≅ Gr_{n-k}(ℝ^n)`). -/
@[topbounds "grassmannian.ht"]
theorem exists_power_ne_zero (k n : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ w : Height.H (RGr k n) 1, ∀ j, j < max k (n - k) → Height.power w j ≠ 0 :=
  real_grassmannian_degree_one_powers k n hk hn

/-- The tautological orientation class itself has nonzero powers through the larger of
the rank and corank. -/
@[topbounds "grassmannian.ht"]
theorem power_ne_zero_max {r : ℕ+} {n j : ℕ} (hr : r.val < n)
    (hj : j < max r.val (n - r.val)) :
    Height.power (grassmannOrientationClass r n) j ≠ 0 :=
  grassmann_orientation_powers_max hr hj

/-- The height of the tautological line class in ambient dimension `d + 1` is `d`. -/
@[topbounds "grassmannian.ht"]
theorem ht_lines (d : ℕ) :
    letI := grassmannOrientationSigns 1 (d + 1)
    Z2.ht (finiteOrientedGrassmannian 1 (d + 1)) = (d : WithBot ℕ∞) :=
  grassmann_orientation_ht_lines d

/-- The height of the tautological hyperplane class in ambient dimension `r + 1` is `r`. -/
@[topbounds "grassmannian.ht"]
theorem ht_hyperplanes (r : ℕ+) :
    letI := grassmannOrientationSigns r (r.val + 1)
    Z2.ht (finiteOrientedGrassmannian r (r.val + 1)) = (r.val : WithBot ℕ∞) :=
  grassmann_orientation_ht_hyperplanes r

/-- In full rank the orientation class has height zero. -/
@[topbounds "grassmannian.ht"]
theorem ht_fullRank (r : ℕ+) :
    letI := grassmannOrientationSigns r r
    Z2.ht (finiteOrientedGrassmannian r r) = 0 :=
  grassmann_orientation_ht_fullRank r

/-- The height of the tautological two-plane class in ambient dimension four is two. -/
@[topbounds "grassmannian.ht"]
theorem ht_two_four :
    letI := grassmannOrientationSigns 2 4
    Z2.ht (finiteOrientedGrassmannian 2 4) = (2 : WithBot ℕ∞) :=
  grassmann_orientation_ht_two_four

/-- The height of the tautological two-plane class in ambient dimension eight is six. -/
@[topbounds "grassmannian.ht"]
theorem ht_two_eight :
    letI := grassmannOrientationSigns 2 8
    Z2.ht (finiteOrientedGrassmannian 2 8) = (6 : WithBot ℕ∞) :=
  grassmann_orientation_ht_two_eight

/-- The height of the tautological six-plane class in ambient dimension eight is six. -/
@[topbounds "grassmannian.ht"]
theorem ht_six_eight :
    letI := grassmannOrientationSigns 6 8
    Z2.ht (finiteOrientedGrassmannian 6 8) = (6 : WithBot ℕ∞) :=
  (grassmann_orientation_ht_dual (r := 6) (s := 2) (n := 8) rfl).trans
    grassmann_orientation_ht_two_eight

/-- Stong's exact height in every rank `1 ≤ k ≤ n` (`stongHeight`): `0` in full rank, `n - 1`
for lines and hyperplanes, and otherwise, with `2^s < n ≤ 2^(s+1)` and `m = min(k, n - k)`,
`2^(s+1) - 2` if `m = 2` or `m = 3` and `n = 2^s + 1`, and `2^(s+1) - 1` else. -/
@[topbounds "grassmannian.ht"]
theorem ht_eq_stongHeight {k : ℕ+} {n : ℕ} (hk : k.val ≤ n) :
    letI := grassmannOrientationSigns k n
    Z2.ht (finiteOrientedGrassmannian k n) = (stongHeight k.val n : WithBot ℕ∞) :=
  grassmann_orientation_ht_eq hk

end TopBounds.Grassmannian

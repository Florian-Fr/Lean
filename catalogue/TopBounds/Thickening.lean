module

public import TopBounds.Attr
public import TopComb.Index.Relations
public import TopComb.Rips.Coindex
public import TopComb.Rips.Critical.CircleUpper
public import TopComb.MetricThickening.Realization
public import TopComb.MetricThickening.SphereCover
public import TopComb.MetricThickening.Positive
public import TopComb.MetricThickening.SphereCircle

@[expose] public section

/-!
# Vietoris–Rips metric thickenings of spheres

The Vietoris–Rips metric thickening `S^d_δ` (`TopComb.MetricThickening (GeoSphere d) δ`): the
finitely supported probability measures on the sphere `S^d` with the geodesic metric whose
supports have diameter at most `δ`, with the 1-Wasserstein metric and the involution `μ ↦ (−1)_*μ`
(`TopComb.MetricThickening.sphereInv d δ`).

* `thickening-sphere.z2`: `P_d(π − δ) − 1 ≤ coind S^d_δ ≤ ind S^d_δ ≤ C_d((π − δ)/2) − 1` for
  `0 < δ < π`, with `P_d` and `C_d` the packing and covering numbers of `ℝP^d` of
  `TopBounds.RipsSphere`; and the index bound from odd test functions. Theorems 2, 3 and 4 of
  H. Adams, J. Bush, F. Frick, *The topology of projective codes and the distribution of zeros of
  odd maps*, arXiv:2106.14677.
* `thickening-circle.z2`: `ind S¹_δ = coind S¹_δ = 2l + 1` for
  `2πl/(2l+1) < δ < 2π(l+1)/(2l+3)`: the upper bound is Lemma 2.2 of arXiv:2106.14677, the lower
  bound comes from the Vietoris–Rips complex (Theorem 5.1 of arXiv:2301.00246) through the
  continuous comparison map `VR(S¹; δ) → S¹_δ`.
* `thickening-circle.conn` (partial): `conn S¹_δ ≤ 2l` for `δ < 2π(l+1)/(2l+3)`, from the index
  and relation R4.
-/

namespace TopBounds.Thickening

open TopComb TopComb.Rips TopComb.Examples TopComb.MetricThickening Real

/-! ### Spheres -/

/-- **The packing lower bound for the coindex of the thickening**: an odd map
`S^{P_d(π−δ)−1} → S^d_δ` for `0 ≤ δ < π`. Theorem 2 of arXiv:2106.14677. -/
@[topbounds "thickening-sphere.z2"]
theorem coindexGE (d : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ < π) :
    CoindexGE (sphereInv d δ) (packing d (π - δ) - 1) :=
  coindexGE_thickening d hδ h0 (packing_coindex d hδ h0)

/-- **The covering upper bound for the index of the thickening**: an odd map
`S^d_δ → S^{C_d((π−δ)/2)−1}` for `δ < π`. Theorem 3 of arXiv:2106.14677. -/
@[topbounds "thickening-sphere.z2"]
theorem indexLE (d : ℕ) {δ : ℝ} (hδ : δ < π) :
    IndexLE (sphereInv d δ) (covering d ((π - δ) / 2) - 1) := by
  classical
  have hε : 0 < (π - δ) / 2 := by linarith
  obtain ⟨T, hT, hcard⟩ := covering_attained d hε
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨y, hy, _⟩ := hT (projection d x)
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨y, hy⟩
  let e := T.equivFin
  have hmap := thickening_oddSphereMap_of_cover hε (fun j => (e.symm j).1) fun z => by
    obtain ⟨w, hw, hzw⟩ := hT z
    exact ⟨e ⟨w, hw⟩, by simpa using hzw⟩
  have hδ' : π - 2 * ((π - δ) / 2) = δ := by ring
  rw [hδ'] at hmap
  obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by omega⟩
  rw [hk] at hmap
  rw [← hcard, hk, Nat.add_sub_cancel]
  exact hmap

/-- **An index bound from odd test functions**: if an `n`-dimensional space of continuous odd
functions on `S^d` has, for every set of diameter at most `δ`, a function positive on that set,
there is an odd map from `S^d_δ` to the unit sphere of `ℝⁿ`. Theorem 4 of arXiv:2106.14677. -/
@[topbounds "thickening-sphere.z2"]
theorem oddSphereMap_of_positive (d : ℕ) {n : ℕ} {δ : ℝ}
    (V : Submodule ℝ C(GeoSphere d, ℝ)) [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n) (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x)
    (hpos : ∀ A : Set (GeoSphere d), (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    OddSphereMap (sphereInv d δ) n :=
  MetricThickening.oddSphereMap_of_positiveSubmodule GeoSphere.isometry_neg V hdim hodd hpos

/-- **The sandwich for the thickening**: `P_d(π − δ) − 1 ≤ coind S^d_δ ≤ ind S^d_δ ≤
C_d((π − δ)/2) − 1` for `0 < δ < π`. Theorems 2 and 3 of arXiv:2106.14677. -/
@[topbounds "thickening-sphere.z2"]
theorem coind_le_ind_le (d : ℕ) {δ : ℝ} (h0 : 0 < δ) (hδ : δ < π) :
    letI := Z2.ofInvolution (sphereInv d δ) (sphereInv_involutive d δ)
    ((packing d (π - δ) - 1 : ℕ) : WithBot ℕ∞) ≤ Z2.coind (MetricThickening (GeoSphere d) δ) ∧
      Z2.coind (MetricThickening (GeoSphere d) δ) ≤ Z2.ind (MetricThickening (GeoSphere d) δ) ∧
      Z2.ind (MetricThickening (GeoSphere d) δ) ≤ ((covering d ((π - δ) / 2) - 1 : ℕ)) := by
  let _ := Z2.ofInvolution (sphereInv d δ) (sphereInv_involutive d δ)
  have : ContinuousConstSMul ℤˣ (MetricThickening (GeoSphere d) δ) :=
    Z2.continuousConstSMul_ofInvolution (sphereInv_involutive d δ) (continuous_sphereInv d δ)
  exact ⟨((Z2.coindexGE_ofInvolution_iff (sphereInv_involutive d δ)).mpr
      (coindexGE d h0.le hδ)).le_coind, Z2.coind_le_ind,
    Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (sphereInv_involutive d δ)).mpr
      (indexLE d hδ))⟩

/-! ### The circle -/

/-- **An odd map from the thickening of the circle to `S^{2l+1}`** for
`δ < 2π(l+1)/(2l+3)`: the linear extension of the symmetric trigonometric moment curve
`SM_{2l+2}`. Lemma 2.2 of arXiv:2106.14677 (`TopComb.MetricThickening.oddSphereMap_circle`). -/
@[topbounds "thickening-circle.z2"]
theorem indexLE_circle (l : ℕ) {δ : ℝ} (hδ : δ < 2 * π * (l + 1) / (2 * l + 3)) :
    IndexLE (sphereInv 1 δ) (2 * l + 1) := by
  have hk : δ < 2 * π * ((l + 1 : ℕ) : ℝ) / (2 * ((l + 1 : ℕ) : ℝ) + 1) := by
    rw [show (2 : ℝ) * ((l + 1 : ℕ) : ℝ) + 1 = 2 * l + 3 by push_cast; ring]
    push_cast
    exact hδ
  have h := oddSphereMap_circle hk
  rwa [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, oddSphereMap_succ_iff] at h

/-- **An odd map from `S^{2l+1}` into the thickening of the circle** for
`2πl/(2l+1) < δ < π`, from the Vietoris–Rips complex (Theorem 5.1 of arXiv:2301.00246). -/
@[topbounds "thickening-circle.z2"]
theorem coindexGE_circle (l : ℕ) {δ : ℝ} (hl : 2 * π * l / (2 * l + 1) < δ) (hδ : δ < π) :
    CoindexGE (sphereInv 1 δ) (2 * l + 1) :=
  MetricThickening.coindexGE_circle hl hδ

/-- **Index and coindex of the thickening of the circle**: `ind S¹_δ = coind S¹_δ = 2l + 1` for
`2πl/(2l+1) < δ < 2π(l+1)/(2l+3)`. -/
@[topbounds "thickening-circle.z2"]
theorem ind_eq_circle (l : ℕ) {δ : ℝ} (hl : 2 * π * l / (2 * l + 1) < δ)
    (hl' : δ < 2 * π * (l + 1) / (2 * l + 3)) :
    letI := Z2.ofInvolution (sphereInv 1 δ) (sphereInv_involutive 1 δ)
    Z2.ind (MetricThickening (GeoSphere 1) δ) = (2 * l + 1 : ℕ) ∧
      Z2.coind (MetricThickening (GeoSphere 1) δ) = (2 * l + 1 : ℕ) := by
  let _ := Z2.ofInvolution (sphereInv 1 δ) (sphereInv_involutive 1 δ)
  have : ContinuousConstSMul ℤˣ (MetricThickening (GeoSphere 1) δ) :=
    Z2.continuousConstSMul_ofInvolution (sphereInv_involutive 1 δ) (continuous_sphereInv 1 δ)
  have hπ : δ < π := by
    refine hl'.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hup : Z2.ind (MetricThickening (GeoSphere 1) δ) ≤ (2 * l + 1 : ℕ) :=
    Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (sphereInv_involutive 1 δ)).mpr
      (indexLE_circle l hl'))
  have hlow : ((2 * l + 1 : ℕ) : WithBot ℕ∞) ≤ Z2.coind (MetricThickening (GeoSphere 1) δ) :=
    ((Z2.coindexGE_ofInvolution_iff (sphereInv_involutive 1 δ)).mpr
      (coindexGE_circle l hl hπ)).le_coind
  have hci := Z2.coind_le_ind (X := MetricThickening (GeoSphere 1) δ)
  exact ⟨le_antisymm hup (hlow.trans hci), le_antisymm (hci.trans hup) hlow⟩

/-- **The thickening of the circle is not `(2l+1)`-connected** for `δ < 2π(l+1)/(2l+3)`:
connectivity `2l + 1` would give coindex `2l + 2` (relation R4), above the index `2l + 1`. With
Moy's homotopy equivalence `S¹_δ ≃ S^{2l+1}` (arXiv:2206.03539, Theorem 2) this is sharp. -/
@[topbounds "thickening-circle.conn"]
theorem not_connGE_circle (l : ℕ) {δ : ℝ} (hδ : δ < 2 * π * (l + 1) / (2 * l + 3)) :
    ¬ ConnGE (MetricThickening (GeoSphere 1) δ) (2 * l + 1 : ℕ) := by
  intro hc
  let _ := Z2.ofInvolution (sphereInv 1 δ) (sphereInv_involutive 1 δ)
  have : ContinuousConstSMul ℤˣ (MetricThickening (GeoSphere 1) δ) :=
    Z2.continuousConstSMul_ofInvolution (sphereInv_involutive 1 δ) (continuous_sphereInv 1 δ)
  have h1 := (ConnGE.coindexGE (d := 2 * l + 2) (hc.mono (by push_cast; omega))).le_coind
  have hup : Z2.ind (MetricThickening (GeoSphere 1) δ) ≤ (2 * l + 1 : ℕ) :=
    Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (sphereInv_involutive 1 δ)).mpr
      (indexLE_circle l hδ))
  have h3 := (h1.trans Z2.coind_le_ind).trans hup
  have h4 : 2 * l + 2 ≤ 2 * l + 1 := by exact_mod_cast h3
  omega

/-- **The connectivity of the thickening of the circle is at most `2l`** for
`δ < 2π(l+1)/(2l+3)`. -/
@[topbounds "thickening-circle.conn"]
theorem conn_lt_circle (l : ℕ) {δ : ℝ} (hδ : δ < 2 * π * (l + 1) / (2 * l + 3)) :
    conn (MetricThickening (GeoSphere 1) δ) < (((2 * l + 1 : ℕ) : ℤ) : WithTop ℤ) :=
  conn_lt_iff.mpr (not_connGE_circle l hδ)

end TopBounds.Thickening

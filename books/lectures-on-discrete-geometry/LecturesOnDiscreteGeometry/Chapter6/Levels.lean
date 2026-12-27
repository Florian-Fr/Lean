module

public import TopComb.Arrangement.FaceCounts.FaceComponents
public import TopComb.Arrangement.Levels.LastCoordinate
public import TopComb.Arrangement.Levels.LevelSurface

/-!
# Chapter 6: Vertices and faces of level at most `k`

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.3, pp. 140–145.

The dimension is `d + 1`, and the last coordinate is the height. An arrangement is given either by a
finite set `H` of nonvertical hyperplanes, or by finitely many affine forms `f_i` whose zero sets
are nonvertical hyperplanes, that is, the linear part of `f_i` is not zero at the last unit vector
`Vertical.up d`. The set `faces f` consists of the sign vectors of the faces, `faceSet f σ` is the
face with the sign vector `σ`, and `faceDim f σ` is its dimension. `level f (Vertical.up d) x` is
the level of the point `x`, and `faceLevel f (Vertical.up d) σ` is the level of a face.
-/

public section

open Finset Module TopComb TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n d : ℕ}

private theorem ceil_half (d : ℕ) : d + 1 - (d + 1) / 2 = (d + 2) / 2 := by omega

/-- **Definition of the level** (p. 141). The level of a point `x` in an arrangement of nonvertical
hyperplanes `f_i = 0` is the number of the hyperplanes that contain a point strictly below `x` on
the vertical line through `x`. All points of a face have the same level. A point of the closure of a
face has at most the level of the face. -/
theorem page_141_level (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : ∀ i, (f i).linear (Vertical.up d) ≠ 0) :
    (∀ x, level f (Vertical.up d) x =
      {i | ∃ t > (0 : ℝ), f i (x - t • Vertical.up d) = 0}.ncard) ∧
    (∀ σ, ∀ x ∈ faceSet f σ, level f (Vertical.up d) x = faceLevel f (Vertical.up d) σ) ∧
    ∀ σ ∈ faces f, ∀ x ∈ closure (faceSet f σ),
      level f (Vertical.up d) x ≤ faceLevel f (Vertical.up d) σ := by
  refine ⟨fun x => ?_, fun σ x hx => level_eq_of_mem_faceSet hx, fun σ hσ x hx => ?_⟩
  · rw [level, ← Set.ncard_coe_finset]
    congr 1
    ext i
    exact mem_below_iff_exists (hf i)
  · rw [closure_faceSet_eq_closedFace hσ] at hx
    exact level_le_faceLevel hx

/-- **Vertices of level zero** (p. 141). An arrangement of `n` nonvertical hyperplanes in `ℝ^D`,
`D = d + 1`, has at most `2 C(n, ⌊D/2⌋)` vertices of level zero. They are the vertices of the cell
below all hyperplanes, which may be unbounded. -/
theorem page_141_level_zero (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : ∀ i, (f i).linear (Vertical.up d) ≠ 0) :
    {σ ∈ faces f | faceDim f σ = 0 ∧ faceLevel f (Vertical.up d) σ = 0}.ncard ≤
      2 * n.choose ((d + 1) / 2) := by
  have h := IsNonvertical.ncard_vertices_level_zero_le (f := f) hf
  rwa [finrank_euclideanSpace_fin, Fintype.card_fin] at h

/-- **Theorem 6.3.1, Clarkson's theorem on levels** (p. 141). Let `H` be a set of `n` nonvertical
hyperplanes in `ℝ^D`, `D = d + 1`. The vertices are the points that are the intersection of some of
the hyperplanes, and the level of a point is the number of the hyperplanes that lie strictly below
it. There are at most `6 C(n, ⌊D/2⌋) (k + 1) ^ ⌈D/2⌉` vertices of level at most `k`, and this is at
most `6 n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉`. The arrangement need not be simple. -/
theorem theorem_6_3_1 (H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))))
    (hH : ∀ h ∈ H, Vertical.IsNonvertical h) (k : ℕ) :
    {x | (∃ T ⊆ H, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) ∧
      {h | h ∈ H ∧ Vertical.IsAbove x h}.ncard ≤ k}.ncard ≤
        6 * (#H).choose ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) ∧
    6 * (#H).choose ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) ≤
      6 * #H ^ ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) := by
  refine ⟨ceil_half d ▸ Vertical.ncard_vertices_level_le hH k, ?_⟩
  gcongr
  exact Nat.choose_le_pow _ _

/-- **Theorem 6.3.1 in the plane** (p. 142). For `n` nonvertical lines in the plane there are at
most `3 (k + 1) n` vertices of level at most `k`. The lines need not be in general position. -/
theorem page_142_plane (H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hH : ∀ h ∈ H, Vertical.IsNonvertical h) (k : ℕ) :
    {x | (∃ T ⊆ H, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin 2))) = {x}) ∧
      {h | h ∈ H ∧ Vertical.IsAbove x h}.ncard ≤ k}.ncard ≤ 3 * (k + 1) * #H :=
  Vertical.ncard_vertices_level_le_plane hH k

/-- **Inequality (6.2)** (p. 144). In a simple arrangement of `n` nonvertical hyperplanes in `ℝ^D`,
`D = d + 1`, let `M` be an upper bound for the number of vertices of level zero in the arrangements
of any `r ≥ D` of the hyperplanes; one can take `M = 2 C(r, ⌊D/2⌋)`. Then the number of vertices of
level at most `k`, multiplied by `P(k) = C(n - D - k, r - D) / C(n, r)`, is at most `M`. The
vertices are the points on `D` hyperplanes. -/
theorem formula_6_2 (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) (hu : ∀ i, (f i).linear (Vertical.up d) ≠ 0) {k r : ℕ}
    (hr : d + 1 ≤ r) (hrn : r ≤ n) :
    (∀ M : ℕ, (∀ S : Finset (Fin n), #S = r →
      {x | (zeroIndices (fun i : S => f i) x).card = d + 1 ∧
        level (fun i : S => f i) (Vertical.up d) x = 0}.ncard ≤ M) →
      ({x | (zeroIndices f x).card = d + 1 ∧ level f (Vertical.up d) x ≤ k}.ncard : ℝ) *
        ((n - (d + 1) - k).choose (r - (d + 1)) / n.choose r) ≤ M) ∧
    ∀ S : Finset (Fin n), #S = r → {x | (zeroIndices (fun i : S => f i) x).card = d + 1 ∧
      level (fun i : S => f i) (Vertical.up d) x = 0}.ncard ≤ 2 * r.choose ((d + 1) / 2) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  constructor
  · intro M hM
    have h1 := hf.ncard_vertices_level_mul_choose_le (u := Vertical.up d) (k := k) (r := r) (M := M)
      (by rwa [hd]) (by rwa [hd])
    rw [hd, Fintype.card_fin] at h1
    have h2 : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
    rw [← mul_div_assoc, div_le_iff₀ h2]
    exact_mod_cast h1
  · intro S hS
    have h1 := (hf.restrict_val S).ncard_vertices_level_zero_le (u := Vertical.up d)
      fun i => hu i
    rwa [hd, Fintype.card_coe, hS] at h1

/-- **Lemma 6.3.2** (p. 144). Let `d ≥ 1`, `1 ≤ k ≤ n / (2 d) - 1` and `r = ⌊n / (k + 1)⌋`. Then
`2 d ≤ r ≤ n / 2` and `P(k) = C(n - d - k, r - d) / C(n, r) ≥ c_d (k + 1) ^ (-d)` with
`c_d = e⁻¹ 2 ^ (-d)`. -/
theorem lemma_6_3_2 {k r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ n / (2 * d) - 1)
    (hr : r = n / (k + 1)) :
    2 * d ≤ r ∧ (r : ℝ) ≤ n / 2 ∧
      Real.exp (-1) / 2 ^ d * ((k : ℝ) + 1) ^ (-(d : ℤ)) ≤
        ((n - d - k).choose (r - d) : ℝ) / n.choose r := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 2 * d * (k + 1) ≤ n := by
    have h2 : (k : ℝ) + 1 ≤ n / (2 * d) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : ((2 * d * (k + 1) : ℕ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast h3
  have h4 : 2 * d ≤ r := hr ▸ (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 h1
  refine ⟨h4, ?_, ?_⟩
  · rw [le_div_iff₀ two_pos]
    have h5 : r * 2 ≤ n := (Nat.mul_le_mul_left r (by omega)).trans
      (hr ▸ Nat.div_mul_le_self n (k + 1))
    exact_mod_cast h5
  · refine le_trans (le_of_eq ?_) (FiniteSample.le_choose_div_choose hd hr h4)
    rw [zpow_neg, zpow_natCast, mul_pow, mul_inv, div_eq_mul_inv, mul_assoc]

/-- **All faces of level at most `k`** (p. 145). An arrangement of `n ≥ 1` nonvertical hyperplanes
in `ℝ^D`, `D = d + 1`, has at most `6 · 3 ^ D n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉` faces of level at most `k`,
where faces of all dimensions are counted. The arrangement need not be simple. -/
theorem page_145_all_faces (hn : 1 ≤ n) (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : ∀ i, (f i).linear (Vertical.up d) ≠ 0) (k : ℕ) :
    {σ ∈ faces f | faceLevel f (Vertical.up d) σ ≤ k}.ncard ≤
      6 * 3 ^ (d + 1) * n ^ ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) := by
  have h := IsNonvertical.ncard_faces_level_le_pow (f := f) hf (by rwa [Fintype.card_fin]) k
  rwa [finrank_euclideanSpace_fin, Fintype.card_fin, ceil_half] at h

/-- **The level `k` of an arrangement as a surface** (p. 145). For `k < n` the boundary of the set
of all points of level at most `k` meets every vertical line in exactly one point. The height of
this point depends continuously on the line, and the point lies on one of the hyperplanes. With each
point of a face the boundary contains the closure of the face, so it is a subcomplex of the
arrangement. -/
theorem page_145_level_surface (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : ∀ i, (f i).linear (Vertical.up d) ≠ 0) {k : ℕ} (hk : k < n) :
    (∀ x, ∃! t : ℝ, x + t • Vertical.up d ∈ frontier {y | level f (Vertical.up d) y ≤ k}) ∧
    (∃ T : EuclideanSpace ℝ (Fin (d + 1)) → ℝ, Continuous T ∧ ∀ x,
      x + T x • Vertical.up d ∈ frontier {y | level f (Vertical.up d) y ≤ k} ∧
        ∃ i, f i (x + T x • Vertical.up d) = 0) ∧
    ∀ σ ∈ faces f, (faceSet f σ ∩ frontier {y | level f (Vertical.up d) y ≤ k}).Nonempty →
      closure (faceSet f σ) ⊆ frontier {y | level f (Vertical.up d) y ≤ k} := by
  have hf' : AffineArrangement.IsNonvertical f (Vertical.up d) := hf
  have hk' : k < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rw [hf'.frontier_level_le]
  refine ⟨hf'.existsUnique_mem_levelSurface hk', ?_, ?_⟩
  · obtain ⟨T, h1, h2, -⟩ := hf'.exists_continuous_height hk'
    exact ⟨T, h1, fun x => ⟨(h2 x _).2 rfl, exists_eq_zero_of_mem_levelSurface ((h2 x _).2 rfl)⟩⟩
  · rintro σ hσ ⟨x, rfl, hx⟩
    rw [closure_faceSet_eq_closedFace hσ]
    exact hf'.closedFace_subset_levelSurface hx

end LecturesOnDiscreteGeometry

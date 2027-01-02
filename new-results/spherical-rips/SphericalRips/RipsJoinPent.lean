import SphericalRips.RipsFinal
import SphericalRips.RipsVR

/-!
# Pentagonal two-cells of the zero slice (Theorem `thm:pent`, the `Z_r` form)

For a face `σ` of the strict Vietoris–Rips complex `VR(S^n; r)` the points of the realization
`|VR(S^n; r)|` with Euclidean mean zero and barycentric support in `σ` form the cell of the zero
slice `Z_r` on `σ` (`zeroSlice`). It is the balancing polytope `P(σ)` of the points of `σ`
(`zeroCellEquiv`, a bijection given by the barycentric coordinates). The two-cells of the
manuscript are the polytopes `P(σ)` with `|σ| = d + 3 = n + 4`. We show:

* `face_balancing_ncard_le_five`: in the band `r ≤ ζ_{n-1}` every such polytope has at most five
  vertices;
* `face_balancing_ncard_le_four`: for `r ≤ r*_n` it has at most four (no pentagonal two-cells);
* `exists_pentagonal_face_iff`: for every `r > 0` a face with `n + 4` points and a pentagonal
  balancing polytope exists exactly when `r > r*_n` (the face is `X*_d`).

Here the sphere itself is used as vertex set, not the dense set `D` in general position of the
manuscript; the statements about the vertex counts are the same.
-/

noncomputable section

open Real Finset TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace SphericalRips

/-- The points of a finite subset of `S^n` as unit vectors of `ℝ^{n+1}`, indexed by the subset. -/
def facePts {n : ℕ} (σ : Finset (GeoSphere n)) (x : σ) : Eu (n + 1) :=
  ((x : GeoSphere n).toSphere : Eu (n + 1))

theorem facePts_unit {n : ℕ} (σ : Finset (GeoSphere n)) : IsUnit (facePts σ) := fun x => by
  simp [facePts]

/-- The geodesic distance on `S^n` is the arc cosine of the inner product. -/
theorem geo_dist_eq_arccos {n : ℕ} (y z : GeoSphere n) :
    dist y z = arccos ⟪(y.toSphere : Eu (n + 1)), (z.toSphere : Eu (n + 1))⟫ :=
  dist_toGeo (y.toSphere : Eu (n + 1)) (z.toSphere : Eu (n + 1)) (by simp) (by simp)

theorem inner_toSphere_ge {n : ℕ} (y : GeoSphere n) (z : GeoSphere n) :
    -1 ≤ ⟪(y.toSphere : Eu (n + 1)), (z.toSphere : Eu (n + 1))⟫ := by
  have := abs_real_inner_le_norm (y.toSphere : Eu (n + 1)) (z.toSphere : Eu (n + 1))
  simp only [norm_eq_of_mem_sphere, mul_one] at this
  linarith [neg_abs_le ⟪(y.toSphere : Eu (n + 1)), (z.toSphere : Eu (n + 1))⟫]

/-- A distance less than `arccos c` means an inner product greater than `c`. -/
theorem lt_inner_of_dist_lt {n : ℕ} {y z : GeoSphere n} {c : ℝ} (h : dist y z < arccos c) :
    c < ⟪(y.toSphere : Eu (n + 1)), (z.toSphere : Eu (n + 1))⟫ := by
  rw [geo_dist_eq_arccos] at h
  by_contra hle
  push Not at hle
  exact (arccos_le_arccos hle).not_gt h

theorem zeta_pred_eq {n : ℕ} (hn : 1 ≤ n) : zeta (n - 1) = arccos (-1 / (n : ℝ)) := by
  unfold zeta
  congr 2
  rw [Nat.cast_sub hn]
  ring

theorem neg_inv_lt_neg_alphaStar {n : ℕ} (hn : 2 ≤ n) : -1 / (n : ℝ) < -alphaStar n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : (2 : ℝ) < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold alphaStar
  rw [neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **The two-cells of `Z_r` have at most five vertices** (Theorem `thm:pent`, first clause, in
the band): for `n ≥ 2`, `r ≤ ζ_{n-1}` and a face `σ` of `VR(S^n; r)` with `n + 4` points, the
balancing polytope `P(σ)` has at most five extreme points. -/
theorem face_balancing_ncard_le_five {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrz : r ≤ zeta (n - 1)) {σ : Finset (GeoSphere n)}
    (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr) (hcard : σ.card = n + 4) :
    (Set.extremePoints ℝ {p | Balanced (facePts σ) p}).ncard ≤ 5 := by
  classical
  by_contra h
  push Not at h
  have hband : ∀ i j : σ, i ≠ j → -1 / (n : ℝ) < ⟪facePts σ i, facePts σ j⟫ := by
    intro i j _
    have hd := (hσ.2 i i.2 j j.2).trans_le hrz
    rw [zeta_pred_eq (by omega)] at hd
    exact lt_inner_of_dist_lt hd
  have := (pent_threshold hn (by rw [Fintype.card_coe, hcard]) (facePts σ) (facePts_unit σ)
    hband (by omega)).1
  omega

/-- **No pentagonal two-cells up to `r*_n`** (Theorem `thm:pent`, `Z_r` form): for `n ≥ 2`,
`r ≤ r*_n` and a face `σ` of `VR(S^n; r)` with `n + 4` points, the balancing polytope `P(σ)` has at
most four extreme points. -/
theorem face_balancing_ncard_le_four {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrs : r ≤ rStar n) {σ : Finset (GeoSphere n)}
    (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr) (hcard : σ.card = n + 4) :
    (Set.extremePoints ℝ {p | Balanced (facePts σ) p}).ncard ≤ 4 := by
  classical
  by_contra h
  push Not at h
  have hα := alphaStar_pos (n := n) (by omega)
  have hα1 := alphaStar_le_one (n := n) (by omega)
  have hlt : ∀ i j : σ, -alphaStar n < ⟪facePts σ i, facePts σ j⟫ := by
    intro i j
    have hd := (hσ.2 i i.2 j j.2).trans_le hrs
    rw [rStar_eq] at hd
    exact lt_inner_of_dist_lt hd
  have hband : ∀ i j : σ, i ≠ j → -1 / (n : ℝ) < ⟪facePts σ i, facePts σ j⟫ :=
    fun i j _ => (neg_inv_lt_neg_alphaStar hn).trans (hlt i j)
  obtain ⟨-, i, j, -, hij⟩ := pent_threshold hn (by rw [Fintype.card_coe, hcard]) (facePts σ)
    (facePts_unit σ) hband (by omega)
  exact (hlt i j).not_ge hij

/-- The configuration `X*` indexed by its own vertex set. -/
theorem balanced_critSet_ncard (k : ℕ) (hk : 1 ≤ k) :
    (Set.extremePoints ℝ {p | Balanced (facePts (critSet k)) p}).ncard = 5 := by
  classical
  have hinj := (crit_props k).2.1
  have hu := (crit_props k).1
  let f : Idx k → critSet k := fun i =>
    ⟨toGeo (crit k i) (hu i), mem_image_of_mem _ (mem_univ i)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hinj ?_, fun y => ?_⟩
    · have := congrArg (fun y : critSet k => ((y : GeoSphere (k + 1)).toSphere : Eu (k + 2))) h
      simpa [f, toGeo_val] using this
    · obtain ⟨i, -, hi⟩ := mem_image.mp y.2
      exact ⟨i, Subtype.ext hi⟩
  let e : Idx k ≃ critSet k := Equiv.ofBijective f hf
  have hpts : ∀ i, facePts (critSet k) (e i) = crit k i := fun i => toGeo_val _ (hu i)
  let L : (critSet k → ℝ) ≃ₗ[ℝ] (Idx k → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  have himage : L '' {p | Balanced (facePts (critSet k)) p} = {q | Balanced (crit k) q} := by
    ext q
    constructor
    · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
      refine ⟨fun i => h0 (e i), ?_, ?_⟩
      · change ∑ i, p (e i) = 1
        rw [e.sum_comp p]; exact h1
      · change ∑ i, p (e i) • crit k i = 0
        simp_rw [← hpts]
        rw [e.sum_comp (fun y => p y • facePts (critSet k) y)]; exact h2
    · rintro ⟨h0, h1, h2⟩
      refine ⟨L.symm q, ⟨fun y => ?_, ?_, ?_⟩, L.apply_symm_apply q⟩
      · change 0 ≤ q (e.symm y); exact h0 _
      · change ∑ y, q (e.symm y) = 1
        rw [e.symm.sum_comp q]; exact h1
      · change ∑ y, q (e.symm y) • facePts (critSet k) y = 0
        rw [← e.sum_comp (fun y => q (e.symm y) • facePts (critSet k) y)]
        simp_rw [Equiv.symm_apply_apply, hpts]; exact h2
  rw [← crit_balancing_ncard hk, ← himage, ← image_extremePoints L,
    Set.ncard_image_of_injective _ L.injective]

/-- **Pentagonal two-cells exist exactly above `r*_n`** (Theorem `thm:pent`, `Z_r` form): for
`n ≥ 2` and every `r > 0`, some face of `VR(S^n; r)` with `n + 4` points has a balancing
polytope with five extreme points if and only if `r > r*_n`. -/
theorem exists_pentagonal_face_iff {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    (∃ σ ∈ vietorisRipsComplex (GeoSphere n) r hr, σ.card = n + 4 ∧
      (Set.extremePoints ℝ {p | Balanced (facePts σ) p}).ncard = 5) ↔ rStar n < r := by
  constructor
  · rintro ⟨σ, hσ, hcard, h5⟩
    by_contra hle
    push Not at hle
    have := face_balancing_ncard_le_four hn hr hle hσ hcard
    omega
  · intro hlt
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨critSet k, (critSet_mem_vietorisRips_iff k hr).mpr hlt, card_critSet k,
      balanced_critSet_ncard k (by omega)⟩

/-! ## The zero slice of the realization -/

/-- The zero slice `Z_r`: the points of `|VR(S^n; r)|` whose barycentric coordinates have
Euclidean mean zero. -/
def zeroSlice (n : ℕ) (r : ℝ) (hr : 0 < r) :
    Set (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  {w | (w : GeoSphere n →₀ ℝ).sum (fun y t => t • (y.toSphere : Eu (n + 1))) = 0}

theorem realization_coord {n : ℕ} {r : ℝ} {hr : 0 < r}
    (w : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    (∀ v, 0 ≤ (w : GeoSphere n →₀ ℝ) v) ∧ (w : GeoSphere n →₀ ℝ).sum (fun _ t => t) = 1 := by
  classical
  obtain ⟨τ, -, hx⟩ := mem_realization_iff.mp w.2
  rw [Finset.coe_image] at hx
  obtain ⟨h0, h1, -⟩ := mem_standardSimplex_iff.mp hx
  exact ⟨h0, h1⟩

/-- The cell of the zero slice on a face `σ`: its points with barycentric support in `σ`. -/
def zeroCell {n : ℕ} {r : ℝ} {hr : 0 < r} (σ : Finset (GeoSphere n)) :
    Set (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  {w | w ∈ zeroSlice n r hr ∧ (w : GeoSphere n →₀ ℝ).support ⊆ σ}

open Classical in
/-- The barycentric coordinates of a probability vector on the points of `σ`. -/
def cellCoords {n : ℕ} (σ : Finset (GeoSphere n)) (p : σ → ℝ) : GeoSphere n →₀ ℝ :=
  Finsupp.onFinset σ (fun y => if h : y ∈ σ then p ⟨y, h⟩ else 0) fun y hy => by
    by_contra h; exact hy (by simp [h])

theorem cellCoords_apply {n : ℕ} (σ : Finset (GeoSphere n)) (p : σ → ℝ) (y : σ) :
    cellCoords σ p y = p y := by
  classical
  simp [cellCoords]

theorem sum_of_support_subset_face {n : ℕ} {σ : Finset (GeoSphere n)} {M : Type*}
    [AddCommMonoid M] (w : GeoSphere n →₀ ℝ) (hw : w.support ⊆ σ) (g : GeoSphere n → ℝ → M)
    (hg : ∀ y, g y 0 = 0) : w.sum g = ∑ y : σ, g y (w y) := by
  rw [Finsupp.sum_of_support_subset w hw g fun y _ => hg y]
  exact (Finset.sum_coe_sort σ fun y => g y (w y)).symm

/-- **The cells of `Z_r` are the balancing polytopes.** For a face `σ` of `VR(S^n; r)`, the
barycentric coordinates give a bijection from the points of the zero slice `Z_r` with support in
`σ` onto the balancing polytope `P(σ)` of the points of `σ`. -/
def zeroCellEquiv {n : ℕ} {r : ℝ} {hr : 0 < r} {σ : Finset (GeoSphere n)}
    (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr) :
    zeroCell (hr := hr) σ ≃ {p : σ → ℝ // Balanced (facePts σ) p} where
  toFun w := ⟨fun y => (w.1 : GeoSphere n →₀ ℝ) y, by
    obtain ⟨h0, h1⟩ := realization_coord w.1
    have hs := w.2.2
    refine ⟨fun y => h0 y, ?_, ?_⟩
    · rw [← h1, sum_of_support_subset_face _ hs (fun _ t => t) fun _ => rfl]
    · have h := w.2.1
      change (w.1 : GeoSphere n →₀ ℝ).sum (fun y t => t • (y.toSphere : Eu (n + 1))) = 0 at h
      rw [sum_of_support_subset_face _ hs (fun y t => t • (y.toSphere : Eu (n + 1)))
        fun _ => zero_smul _ _] at h
      exact h⟩
  invFun p := ⟨⟨cellCoords σ p.1, by
      classical
      rw [mem_realization_iff]
      refine ⟨σ, hσ, ?_⟩
      rw [Finset.coe_image, mem_standardSimplex_iff]
      have hs : (cellCoords σ p.1).support ⊆ σ := Finsupp.support_onFinset_subset
      refine ⟨fun y => ?_, ?_, hs⟩
      · by_cases h : y ∈ σ
        · simp only [cellCoords, Finsupp.onFinset_apply, h, dite_true]; exact p.2.1 _
        · simp [cellCoords, h]
      · rw [sum_of_support_subset_face _ hs (fun _ t => t) fun _ => rfl]
        simp_rw [cellCoords_apply]; exact p.2.2.1⟩, by
      have hs : (cellCoords σ p.1).support ⊆ σ := Finsupp.support_onFinset_subset
      refine ⟨?_, hs⟩
      change (cellCoords σ p.1).sum (fun y t => t • (y.toSphere : Eu (n + 1))) = 0
      rw [sum_of_support_subset_face _ hs (fun y t => t • (y.toSphere : Eu (n + 1)))
        fun _ => zero_smul _ _]
      simp_rw [cellCoords_apply]; exact p.2.2.2⟩
  left_inv w := by
    classical
    refine Subtype.ext (Subtype.ext (Finsupp.ext fun y => ?_))
    change cellCoords σ (fun y => (w.1 : GeoSphere n →₀ ℝ) y) y = (w.1 : GeoSphere n →₀ ℝ) y
    by_cases h : y ∈ σ
    · exact cellCoords_apply σ _ ⟨y, h⟩
    · simp only [cellCoords, Finsupp.onFinset_apply, h, dite_false]
      exact (Finsupp.notMem_support_iff.mp fun hy => h (w.2.2 hy)).symm
  right_inv p := Subtype.ext (funext fun y => cellCoords_apply σ p.1 y)

end SphericalRips

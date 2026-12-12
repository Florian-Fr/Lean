module

public import TopComb.Index.Dihedral.Chart1
public import TopComb.Index.Dihedral.Slice
public import TopComb.Index.Dihedral.Collar
public import TopComb.Index.Dihedral.Theta0
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# Orientation transfer from the graph chart of `region₁` to the cell `θ₁`

The map `cellToSlice : (x, y) ↦ (|x|² − |y|², x̂, ŷ)` (read in the chart `chart₁` and in the graph
chart `slice₁`) is a diffeomorphism of the cell `θ₁` onto `(−1, 1) × sliceDom₁ n`, with inverse
`sliceToCell` given by `α = arctan (y₀ / x₁)`, `β = arctan (y₁ / √(x₁² + y₀²))`. On the cell the
joined map factors through it (`joinMap_chart₁`), its Jacobian has constant sign on the connected
cell (`sign_jacCell`), and the regular-value formula on both sides
(`TauCeti.brouwerDegree_eq_sum_sign_det`) gives `brouwerDegree_cell₁_eq`: the degree of the joined
map on `θ₁` is a sign `ε`, depending only on the identifications, times the degree of `(φ, ψ)` in
the graph chart.
-/

noncomputable section

open Set Real TauCeti Topology

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-! ### Cone coordinates of the cell and the map to `(−1, 1) × sliceDom₁` -/

/-- `x₁ = ρ cos β cos α`. -/
def cx (u : ℝ × Dom n) : ℝ := rad u.2.2 * cos u.2.1 * cos u.1

/-- `y₀ = ρ cos β sin α`. -/
def cy (u : ℝ × Dom n) : ℝ := rad u.2.2 * cos u.2.1 * sin u.1

/-- `y₁ = ρ sin β`. -/
def cz (u : ℝ × Dom n) : ℝ := rad u.2.2 * sin u.2.1

/-- `|x|²`. -/
def nX (u : ℝ × Dom n) : ℝ := cx u ^ 2 + sqv (u.2.2 0)

/-- `|y|²`. -/
def nY (u : ℝ × Dom n) : ℝ := cy u ^ 2 + cz u ^ 2 + sqv (u.2.2 1)

/-- The map `θ₁ → (−1, 1) × sliceDom₁`,
`z ↦ (|x|² − |y|², (x̂₂, …, x̂_{n+1}), (ŷ₁, …, ŷ_{n+1}))`. -/
def cellToSlice (u : ℝ × Dom n) : ℝ × Sl n :=
  (nX u - nY u, (fun j => u.2.2 0 j / √(nX u),
    fun j => (Fin.cons (cz u) (u.2.2 1) : Fin (n + 1) → ℝ) j / √(nY u)))

theorem sqn_eq_sqv (w : Fin 2 → Fin n → ℝ) : sqn w = sqv (w 0) + sqv (w 1) := by
  simp [sqn, sqv, Fin.sum_univ_two]

theorem sqv_cons {k : ℕ} (a : ℝ) (v : Fin k → ℝ) :
    sqv (Fin.cons a v : Fin (k + 1) → ℝ) = a ^ 2 + sqv v := by
  simp [sqv, Fin.sum_univ_succ]

theorem norm_chart₁_zero_sq (u : ℝ × Dom n) : ‖chart₁ u 0‖ ^ 2 = nX u := by
  simp only [chart₁, Matrix.cons_val_zero]
  rw [norm_col_sq, Fin.sum_univ_succ]
  simp [nX, cx, sqv]

theorem norm_chart₁_one_sq (u : ℝ × Dom n) : ‖chart₁ u 1‖ ^ 2 = nY u := by
  simp only [chart₁, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [norm_col_sq, Fin.sum_univ_succ]
  simp [nY, cy, cz, sqv]; ring

theorem cx_sq_add (u : ℝ × Dom n) :
    cx u ^ 2 + cy u ^ 2 = (rad u.2.2 * cos u.2.1) ^ 2 := by
  simp only [cx, cy]
  have := sin_sq_add_cos_sq u.1
  linear_combination (rad u.2.2 * cos u.2.1) ^ 2 * this

theorem nX_add_nY {u : ℝ × Dom n} (hu : sqn u.2.2 ≤ 1) : nX u + nY u = 1 := by
  have h1 := norm_chart₁_zero_sq u
  have h2 := norm_chart₁_one_sq u
  have h3 := norm_chart₁_sq u
  rw [rad_sq hu] at h3
  linarith

/-- The positivity on the cell domain: `x₁, y₀, ρ cos β > 0`. -/
theorem cell_pos {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    0 < rad u.2.2 ∧ 0 < cos u.2.1 ∧ 0 < cos u.1 ∧ 0 < sin u.1 ∧ 0 < cx u ∧ 0 < cy u := by
  obtain ⟨hα, hβ, hw⟩ := hu
  have hr := rad_pos (n := n) hw
  have hcβ : 0 < cos u.2.1 := cos_pos_of_mem_Ioo hβ
  have hcα : 0 < cos u.1 := cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩
  have hsα : 0 < sin u.1 := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  exact ⟨hr, hcβ, hcα, hsα, by simp only [cx]; positivity, by simp only [cy]; positivity⟩

theorem nX_pos {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) : 0 < nX u := by
  have := (cell_pos hu).2.2.2.2.1
  have : 0 ≤ sqv (u.2.2 0) := sqv_nonneg _
  simp only [nX]; positivity

theorem nY_pos {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) : 0 < nY u := by
  have := (cell_pos hu).2.2.2.2.2
  have : 0 ≤ sqv (u.2.2 1) := sqv_nonneg _
  have : 0 ≤ cz u ^ 2 := sq_nonneg _
  simp only [nY]; positivity

theorem col_smul {k : ℕ} (c a : ℝ) (v : Fin k → ℝ) : col (c * a) (c • v) = c • col a v := by
  ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [col]

theorem fin_cons_smul {k : ℕ} (c a : ℝ) (v : Fin k → ℝ) :
    (Fin.cons (c * a) (c • v) : Fin (k + 1) → ℝ) = c • Fin.cons a v := by
  ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem chart₁_zero_eq (u : ℝ × Dom n) :
    chart₁ u 0 = col 0 (Fin.cons (cx u) (u.2.2 0)) := rfl

theorem chart₁_one_eq (u : ℝ × Dom n) :
    chart₁ u 1 = col (cy u) (Fin.cons (cz u) (u.2.2 1)) := rfl

theorem sqv_div {k : ℕ} (v : Fin k → ℝ) (c : ℝ) : sqv (fun j => v j / c) = sqv v / c ^ 2 := by
  simp only [sqv, div_pow, Finset.sum_div]

/-- The slice coordinates of a point of the cell. -/
theorem sliceVec_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) (i : Fin 2) :
    sliceVec (cellToSlice u).2 i = (‖chart₁ u i‖⁻¹) • chart₁ u i := by
  obtain ⟨_, _, _, _, hx, hy⟩ := cell_pos hu
  have hX := nX_pos hu
  have hY := nY_pos hu
  have hnx : ‖chart₁ u 0‖ = √(nX u) := by
    rw [← norm_chart₁_zero_sq, sqrt_sq (norm_nonneg _)]
  have hny : ‖chart₁ u 1‖ = √(nY u) := by
    rw [← norm_chart₁_one_sq, sqrt_sq (norm_nonneg _)]
  have hsX : 0 < √(nX u) := sqrt_pos.2 hX
  have hsY : 0 < √(nY u) := sqrt_pos.2 hY
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hnx, chart₁_zero_eq]
    simp only [sliceVec, cellToSlice, Matrix.cons_val_zero]
    have h1 : 1 - sqv (fun j => u.2.2 0 j / √(nX u)) = (cx u / √(nX u)) ^ 2 := by
      rw [sqv_div, sq_sqrt hX.le, div_pow, sq_sqrt hX.le]
      field_simp
      simp only [nX]; ring
    rw [h1, sqrt_sq (div_pos hx hsX).le, ← col_smul, mul_zero, div_eq_inv_mul, ← fin_cons_smul]
    congr 2
    ext j; simp [div_eq_inv_mul]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hny, chart₁_one_eq]
    simp only [sliceVec, cellToSlice, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : 1 - sqv (fun j => (Fin.cons (cz u) (u.2.2 1) : Fin (n + 1) → ℝ) j / √(nY u)) =
        (cy u / √(nY u)) ^ 2 := by
      rw [sqv_div, sq_sqrt hY.le, div_pow, sq_sqrt hY.le, sqv_cons]
      field_simp
      simp only [nY]; ring
    rw [h1, sqrt_sq (div_pos hy hsY).le, ← col_smul, div_eq_inv_mul]
    congr 1
    ext j; simp [div_eq_inv_mul]

theorem cellToSlice_mem {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    (cellToSlice u).2 ∈ sliceDom₁ n := by
  obtain ⟨_, _, _, _, hx, hy⟩ := cell_pos hu
  have hX := nX_pos hu
  have hY := nY_pos hu
  constructor
  · show sqv (fun j => u.2.2 0 j / √(nX u)) < 1
    rw [sqv_div, sq_sqrt hX.le, div_lt_one hX]
    simp only [nX]; nlinarith
  · show sqv (fun j => (Fin.cons (cz u) (u.2.2 1) : Fin (n + 1) → ℝ) j / √(nY u)) < 1
    rw [sqv_div, sq_sqrt hY.le, div_lt_one hY, sqv_cons]
    simp only [nY]; nlinarith

theorem ptOf_chart₁ {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    ptOf (chart₁ u) = slice₁ (cellToSlice u).2 := by
  have h := cellToSlice_mem hu
  funext i
  simp only [slice₁, ptOf]
  rw [sliceVec_cellToSlice hu]
  have hne : chart₁ u i ≠ 0 := by
    intro h0
    have hX := nX_pos hu
    have hY := nY_pos hu
    fin_cases i
    · have := norm_chart₁_zero_sq u; simp_all
    · have := norm_chart₁_one_sq u; simp_all
  rw [normalize_smul (inv_pos.2 (norm_pos_iff.2 hne))]

/-- The joined map on the cell, through `cellToSlice`. -/
theorem joinMap_chart₁ (φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ) {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    joinMap φ ψ (chart₁ u) = ((cellToSlice u).1,
      (√(1 - (cellToSlice u).1 ^ 2) / 2) • coordMap φ ψ (slice₁ (cellToSlice u).2)) := by
  have hX := nX_pos hu
  have hY := nY_pos hu
  have hs := nX_add_nY hu.2.2.le
  simp only [joinMap, cellToSlice]
  rw [ptOf_chart₁ hu, norm_chart₁_zero_sq, norm_chart₁_one_sq]
  congr 2
  have hnx : ‖chart₁ u 0‖ = √(nX u) := by
    rw [← norm_chart₁_zero_sq, sqrt_sq (norm_nonneg _)]
  have hny : ‖chart₁ u 1‖ = √(nY u) := by
    rw [← norm_chart₁_one_sq, sqrt_sq (norm_nonneg _)]
  rw [hnx, hny, show 1 - (nX u - nY u) ^ 2 = 2 ^ 2 * (nX u * nY u) by
    have : nY u = 1 - nX u := by linarith
    rw [this]; ring]
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_mul hX.le]
  ring

/-! ### The inverse map `(−1, 1) × sliceDom₁ → θ₁` -/

/-- `x₁` in terms of `(t, v)`. -/
def lX (p : ℝ × Sl n) : ℝ := √((1 + p.1) / 2) * √(1 - sqv p.2.1)

/-- `y₀` in terms of `(t, v)`. -/
def lY (p : ℝ × Sl n) : ℝ := √((1 - p.1) / 2) * √(1 - sqv p.2.2)

/-- `y₁` in terms of `(t, v)`. -/
def lZ (p : ℝ × Sl n) : ℝ := √((1 - p.1) / 2) * p.2.2 0

/-- The inverse of `cellToSlice`: `α = arctan (y₀ / x₁)`, `β = arctan (y₁ / √(x₁² + y₀²))`. -/
def sliceToCell (p : ℝ × Sl n) : ℝ × Dom n :=
  (arctan (lY p / lX p), arctan (lZ p / √(lX p ^ 2 + lY p ^ 2)),
    ![√((1 + p.1) / 2) • p.2.1, fun j => √((1 - p.1) / 2) * p.2.2 j.succ])

theorem sqrt_one_add_div_sq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : c ^ 2 = a ^ 2 + b ^ 2) :
    √(1 + (b / a) ^ 2) = c / a := by
  rw [show 1 + (b / a) ^ 2 = (c / a) ^ 2 by rw [div_pow, div_pow, h]; field_simp]
  exact sqrt_sq (div_pos hc ha).le

/-- Polar coordinates through `arctan`. -/
theorem polar_arctan {X Y Z ρ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hρ : 0 < ρ)
    (h : ρ ^ 2 = X ^ 2 + Y ^ 2 + Z ^ 2) :
    ρ * cos (arctan (Z / √(X ^ 2 + Y ^ 2))) * cos (arctan (Y / X)) = X ∧
      ρ * cos (arctan (Z / √(X ^ 2 + Y ^ 2))) * sin (arctan (Y / X)) = Y ∧
      ρ * sin (arctan (Z / √(X ^ 2 + Y ^ 2))) = Z := by
  set r := √(X ^ 2 + Y ^ 2)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = X ^ 2 + Y ^ 2 := sq_sqrt (by positivity)
  have h1 : √(1 + (Z / r) ^ 2) = ρ / r := sqrt_one_add_div_sq hr hρ (by rw [h, hr2])
  have h2 : √(1 + (Y / X) ^ 2) = r / X := sqrt_one_add_div_sq hX hr hr2
  rw [cos_arctan, sin_arctan, cos_arctan, sin_arctan, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem half_add_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    (1 + (cellToSlice u).1) / 2 = nX u := by
  have := nX_add_nY (n := n) (u := u) hu.2.2.le
  simp only [cellToSlice]; linarith

theorem half_sub_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    (1 - (cellToSlice u).1) / 2 = nY u := by
  have := nX_add_nY (n := n) (u := u) hu.2.2.le
  simp only [cellToSlice]; linarith

theorem lX_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) : lX (cellToSlice u) = cx u := by
  obtain ⟨_, _, _, _, hx, _⟩ := cell_pos hu
  have hX := nX_pos hu
  have hsX : 0 < √(nX u) := sqrt_pos.2 hX
  have h1 : 1 - sqv (fun j => u.2.2 0 j / √(nX u)) = (cx u / √(nX u)) ^ 2 := by
    rw [sqv_div, sq_sqrt hX.le, div_pow, sq_sqrt hX.le]
    field_simp
    simp only [nX]; ring
  simp only [lX]
  rw [half_add_cellToSlice hu]
  simp only [cellToSlice]
  rw [h1, sqrt_sq (div_pos hx hsX).le]
  field_simp

theorem lY_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) : lY (cellToSlice u) = cy u := by
  obtain ⟨_, _, _, _, _, hy⟩ := cell_pos hu
  have hY := nY_pos hu
  have hsY : 0 < √(nY u) := sqrt_pos.2 hY
  have h1 : 1 - sqv (fun j => (Fin.cons (cz u) (u.2.2 1) : Fin (n + 1) → ℝ) j / √(nY u)) =
      (cy u / √(nY u)) ^ 2 := by
    rw [sqv_div, sq_sqrt hY.le, div_pow, sq_sqrt hY.le, sqv_cons]
    field_simp
    simp only [nY]; ring
  simp only [lY]
  rw [half_sub_cellToSlice hu]
  simp only [cellToSlice]
  rw [h1, sqrt_sq (div_pos hy hsY).le]
  field_simp

theorem lZ_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) : lZ (cellToSlice u) = cz u := by
  have hsY : 0 < √(nY u) := sqrt_pos.2 (nY_pos hu)
  simp only [lZ]
  rw [half_sub_cellToSlice hu]
  simp only [cellToSlice, Fin.cons_zero]
  field_simp

/-- `sliceToCell` is a left inverse of `cellToSlice` on the cell. -/
theorem sliceToCell_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    sliceToCell (cellToSlice u) = u := by
  obtain ⟨hr, hcβ, hcα, hsα, hx, hy⟩ := cell_pos hu
  have hX := nX_pos hu
  have hY := nY_pos hu
  have hsX : 0 < √(nX u) := sqrt_pos.2 hX
  have hsY : 0 < √(nY u) := sqrt_pos.2 hY
  obtain ⟨hα, hβ, -⟩ := id hu
  have hrc : √(cx u ^ 2 + cy u ^ 2) = rad u.2.2 * cos u.2.1 := by
    rw [cx_sq_add, sqrt_sq (by positivity)]
  simp only [sliceToCell]
  rw [lX_cellToSlice hu, lY_cellToSlice hu, lZ_cellToSlice hu, hrc,
    half_add_cellToSlice hu, half_sub_cellToSlice hu]
  obtain ⟨α, β, w⟩ := u
  simp only at hα hβ hr hcβ hcα hsα hx hy hX hY hsX hsY ⊢
  have e1 : cy (α, β, w) / cx (α, β, w) = tan α := by
    simp only [cx, cy, tan_eq_sin_div_cos]; field_simp
  have e2 : cz (α, β, w) / (rad w * cos β) = tan β := by
    simp only [cz, tan_eq_sin_div_cos]; field_simp
  rw [e1, e2, arctan_tan (by linarith [hα.1, pi_pos]) hα.2, arctan_tan hβ.1 hβ.2]
  congr 2
  funext i j
  fin_cases i
  · simp [cellToSlice]; field_simp
  · simp [cellToSlice]; field_simp

theorem sqv_succ {k : ℕ} (v : Fin (k + 1) → ℝ) : sqv v = v 0 ^ 2 + sqv (fun j => v j.succ) := by
  simp [sqv, Fin.sum_univ_succ]

/-- `sliceToCell (0, v)` lies in the cell. -/
theorem sliceToCell_mem {v : Sl n} (hv : v ∈ sliceDom₁ n) : sliceToCell (0, v) ∈ cellDom₁ n := by
  obtain ⟨h1, h2⟩ := hv
  have hX : 0 < lX ((0 : ℝ), v) := by
    simp only [lX]; exact mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by linarith))
  have hY : 0 < lY ((0 : ℝ), v) := by
    simp only [lY]; exact mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by linarith))
  refine ⟨⟨arctan_pos.2 (div_pos hY hX), arctan_lt_pi_div_two _⟩,
    ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩, ?_⟩
  show sqn (sliceToCell ((0 : ℝ), v)).2.2 < 1
  rw [sqn_eq_sqv]
  simp only [sliceToCell, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero]
  have hs : √((1 : ℝ) / 2) ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have e1 : sqv (√((1 : ℝ) / 2) • v.1) = 1 / 2 * sqv v.1 := by
    simp only [sqv, Pi.smul_apply, smul_eq_mul, mul_pow, hs, Finset.mul_sum]
  have e2 : sqv (fun j => √((1 : ℝ) / 2) * v.2 j.succ) = 1 / 2 * (sqv v.2 - v.2 0 ^ 2) := by
    rw [sqv_succ v.2]
    simp only [sqv, mul_pow, hs, ← Finset.mul_sum]; ring
  rw [e1, e2]
  nlinarith [sq_nonneg (v.2 0)]

/-- `sliceToCell (0, ·)` is a right inverse of `cellToSlice`. -/
theorem cellToSlice_sliceToCell {v : Sl n} (hv : v ∈ sliceDom₁ n) :
    cellToSlice (sliceToCell (0, v)) = (0, v) := by
  have hmem := sliceToCell_mem hv
  obtain ⟨h1, h2⟩ := hv
  have hs : √((1 : ℝ) / 2) ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √((1 : ℝ) / 2) := sqrt_pos.2 (by norm_num)
  have hX : 0 < lX ((0 : ℝ), v) := by
    simp only [lX]; exact mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by linarith))
  have hY : 0 < lY ((0 : ℝ), v) := by
    simp only [lY]; exact mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by linarith))
  have hX2 : lX ((0 : ℝ), v) ^ 2 = 1 / 2 * (1 - sqv v.1) := by
    simp only [lX, mul_pow, add_zero, hs, sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - sqv v.1)]
  have hY2 : lY ((0 : ℝ), v) ^ 2 = 1 / 2 * (1 - sqv v.2) := by
    simp only [lY, mul_pow, sub_zero, hs, sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - sqv v.2)]
  have hZ2 : lZ ((0 : ℝ), v) ^ 2 = 1 / 2 * v.2 0 ^ 2 := by
    simp only [lZ, mul_pow, sub_zero, hs]
  set u := sliceToCell ((0 : ℝ), v) with hu
  have e1 : sqv (u.2.2 0) = 1 / 2 * sqv v.1 := by
    simp only [u, sliceToCell, Matrix.cons_val_zero, add_zero]
    simp only [sqv, Pi.smul_apply, smul_eq_mul, mul_pow, hs, Finset.mul_sum]
  have e2 : sqv (u.2.2 1) = 1 / 2 * (sqv v.2 - v.2 0 ^ 2) := by
    simp only [u, sliceToCell, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    rw [sqv_succ v.2]
    simp only [sqv, mul_pow, hs, ← Finset.mul_sum]; ring
  have hrad : rad u.2.2 ^ 2 = lX ((0 : ℝ), v) ^ 2 + lY ((0 : ℝ), v) ^ 2 + lZ ((0 : ℝ), v) ^ 2 := by
    rw [rad_sq hmem.2.2.le, sqn_eq_sqv, e1, e2, hX2, hY2, hZ2]; ring
  obtain ⟨p1, p2, p3⟩ := polar_arctan hX hY (rad_pos hmem.2.2) hrad
  have hcx : cx u = lX ((0 : ℝ), v) := p1
  have hcy : cy u = lY ((0 : ℝ), v) := p2
  have hcz : cz u = lZ ((0 : ℝ), v) := p3
  have hnX : nX u = 1 / 2 := by simp only [nX]; rw [hcx, hX2, e1]; ring
  have hnY : nY u = 1 / 2 := by simp only [nY]; rw [hcy, hcz, hY2, hZ2, e2]; ring
  simp only [cellToSlice]
  rw [hnX, hnY, hcz]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · funext j
    simp only [u, sliceToCell, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, add_zero]
    field_simp
  · funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [lZ, Fin.cons_zero, sub_zero]; field_simp
    · simp only [u, sliceToCell, Fin.cons_succ, Matrix.cons_val_one, Matrix.cons_val_zero,
        sub_zero]
      field_simp

/-! ### Smoothness of the two maps -/

theorem contDiff_sqn : ContDiff ℝ 1 (sqn (n := n)) := by unfold sqn; fun_prop

theorem contDiff_sqv {k : ℕ} : ContDiff ℝ 1 (sqv (k := k)) := by unfold sqv; fun_prop

theorem contDiffAt_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    ContDiffAt ℝ 1 cellToSlice u := by
  have hX := nX_pos hu
  have hY := nY_pos hu
  have hw : ContDiff ℝ 1 (fun u : ℝ × Dom n => u.2.2) := contDiff_snd.comp contDiff_snd
  have hr : ContDiffAt ℝ 1 (fun u : ℝ × Dom n => rad u.2.2) u :=
    ((contDiff_const.sub (contDiff_sqn.comp hw)).contDiffAt).sqrt (sub_pos.2 hu.2.2).ne'
  have hcx : ContDiffAt ℝ 1 cx u := by unfold cx; fun_prop
  have hcy : ContDiffAt ℝ 1 cy u := by unfold cy; fun_prop
  have hcz : ContDiffAt ℝ 1 cz u := by unfold cz; fun_prop
  have hw0 : ContDiff ℝ 1 (fun u : ℝ × Dom n => u.2.2 0) := by fun_prop
  have hw1 : ContDiff ℝ 1 (fun u : ℝ × Dom n => u.2.2 1) := by fun_prop
  have hnX : ContDiffAt ℝ 1 nX u := by
    unfold nX; exact (hcx.pow 2).add ((contDiff_sqv.comp hw0).contDiffAt)
  have hnY : ContDiffAt ℝ 1 nY u := by
    unfold nY; exact ((hcy.pow 2).add (hcz.pow 2)).add ((contDiff_sqv.comp hw1).contDiffAt)
  have hsX : ContDiffAt ℝ 1 (fun u => √(nX u)) u := hnX.sqrt hX.ne'
  have hsY : ContDiffAt ℝ 1 (fun u => √(nY u)) u := hnY.sqrt hY.ne'
  unfold cellToSlice
  refine (hnX.sub hnY).prodMk (ContDiffAt.prodMk ?_ ?_)
  · refine contDiffAt_pi.2 fun j => ?_
    exact (by fun_prop : ContDiffAt ℝ 1 (fun x : ℝ × Dom n => x.2.2 0 j) u).div hsX
      (sqrt_pos.2 hX).ne'
  · refine contDiffAt_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero]
      exact hcz.div hsY (sqrt_pos.2 hY).ne'
    · simp only [Fin.cons_succ]
      exact (by fun_prop : ContDiffAt ℝ 1 (fun x : ℝ × Dom n => x.2.2 1 k) u).div hsY
        (sqrt_pos.2 hY).ne'

theorem differentiableAt_sliceToCell {p : ℝ × Sl n} (h₁ : 0 < (1 + p.1) / 2)
    (h₂ : 0 < (1 - p.1) / 2) (h₃ : sqv p.2.1 < 1) (h₄ : sqv p.2.2 < 1) :
    DifferentiableAt ℝ sliceToCell p := by
  have ha : DifferentiableAt ℝ (fun p : ℝ × Sl n => √((1 + p.1) / 2)) p :=
    (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × Sl n => (1 + p.1) / 2) p).sqrt h₁.ne'
  have hb : DifferentiableAt ℝ (fun p : ℝ × Sl n => √((1 - p.1) / 2)) p :=
    (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × Sl n => (1 - p.1) / 2) p).sqrt h₂.ne'
  have hv1 : Differentiable ℝ (fun p : ℝ × Sl n => p.2.1) := by fun_prop
  have hv2 : Differentiable ℝ (fun p : ℝ × Sl n => p.2.2) := by fun_prop
  have hq1 : DifferentiableAt ℝ (fun p : ℝ × Sl n => √(1 - sqv p.2.1)) p :=
    ((differentiable_const _).sub ((contDiff_sqv.differentiable one_ne_zero).comp hv1)
      ).differentiableAt.sqrt (sub_pos.2 h₃).ne'
  have hq2 : DifferentiableAt ℝ (fun p : ℝ × Sl n => √(1 - sqv p.2.2)) p :=
    ((differentiable_const _).sub ((contDiff_sqv.differentiable one_ne_zero).comp hv2)
      ).differentiableAt.sqrt (sub_pos.2 h₄).ne'
  have hX : 0 < lX p := mul_pos (sqrt_pos.2 h₁) (sqrt_pos.2 (sub_pos.2 h₃))
  have hlX : DifferentiableAt ℝ lX p := ha.mul hq1
  have hlY : DifferentiableAt ℝ lY p := hb.mul hq2
  have hlZ : DifferentiableAt ℝ lZ p := by
    unfold lZ; exact hb.mul (by fun_prop)
  have hpos : 0 < lX p ^ 2 + lY p ^ 2 := by nlinarith [pow_pos hX 2, sq_nonneg (lY p)]
  have hr : DifferentiableAt ℝ (fun p => √(lX p ^ 2 + lY p ^ 2)) p :=
    ((hlX.pow 2).add (hlY.pow 2)).sqrt hpos.ne'
  unfold sliceToCell
  simp only [div_eq_mul_inv]
  refine (hlY.mul (hlX.inv hX.ne')).arctan.prodMk
    ((hlZ.mul (hr.inv (sqrt_pos.2 hpos).ne')).arctan.prodMk ?_)
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact ha.smul hv1.differentiableAt
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine differentiableAt_pi.2 fun j => ?_
    exact hb.mul (by fun_prop)

/-! ### The Jacobian of `cellToSlice` has constant sign -/

theorem finrank_cellSp : Module.finrank ℝ (ℝ × Dom n) = 2 * n + 2 := by
  simp [Dom, Module.finrank_prod, Module.finrank_pi_fintype]; ring

theorem finrank_slSp : Module.finrank ℝ (ℝ × Sl n) = 2 * n + 2 := by
  simp [Sl, Module.finrank_prod]; ring

/-- A fixed identification of `ℝ × Sl n` with `ℝ × Dom n`. -/
def slDom (n : ℕ) : (ℝ × Sl n) ≃L[ℝ] (ℝ × Dom n) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_cellSp, finrank_slSp])

/-- The Jacobian determinant of `cellToSlice`, read through `slDom`. -/
def jacCell (u : ℝ × Dom n) : ℝ :=
  ((slDom n : (ℝ × Sl n) →L[ℝ] (ℝ × Dom n)).comp (fderiv ℝ cellToSlice u)).det

theorem hasFDerivAt_cellToSlice {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    HasFDerivAt cellToSlice (fderiv ℝ cellToSlice u) u :=
  ((contDiffAt_cellToSlice hu).differentiableAt one_ne_zero).hasFDerivAt

theorem jacCell_ne_zero {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) : jacCell u ≠ 0 := by
  have hm := cellToSlice_mem hu
  have hΛ := (differentiableAt_sliceToCell (p := cellToSlice u)
    (by rw [half_add_cellToSlice hu]; exact nX_pos hu)
    (by rw [half_sub_cellToSlice hu]; exact nY_pos hu) hm.1 hm.2).hasFDerivAt
  have hcomp := hΛ.comp u (hasFDerivAt_cellToSlice hu)
  have hid : HasFDerivAt (sliceToCell ∘ cellToSlice) (ContinuousLinearMap.id ℝ (ℝ × Dom n)) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_cellDom₁.mem_nhds hu) fun v hv =>
        sliceToCell_cellToSlice hv)
  have huniq := hcomp.unique hid
  set A := fderiv ℝ sliceToCell (cellToSlice u)
  set B := fderiv ℝ cellToSlice u
  set κ := slDom n
  have h1 : ((A.comp (κ.symm : (ℝ × Dom n) →L[ℝ] (ℝ × Sl n))).comp
      ((κ : (ℝ × Sl n) →L[ℝ] (ℝ × Dom n)).comp B)) = ContinuousLinearMap.id ℝ (ℝ × Dom n) := by
    rw [← huniq]; refine ContinuousLinearMap.ext fun x => ?_; simp
  have h2 := congrArg ContinuousLinearMap.det h1
  rw [det_comp_clm] at h2
  intro h0
  simp only [jacCell] at h0
  rw [h0, mul_zero] at h2
  have : (ContinuousLinearMap.id ℝ (ℝ × Dom n)).det = 1 := LinearMap.det_id
  linarith

theorem continuousOn_jacCell : ContinuousOn (jacCell (n := n)) (cellDom₁ n) := by
  have hcd : ContDiffOn ℝ 1 cellToSlice (cellDom₁ n) := fun u hu =>
    (contDiffAt_cellToSlice hu).contDiffWithinAt
  have hfd := hcd.continuousOn_fderiv_of_isOpen isOpen_cellDom₁ le_rfl
  exact ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.clm_comp hfd)

theorem sqn_smul (c : ℝ) (w : Fin 2 → Fin n → ℝ) : sqn (c • w) = c ^ 2 * sqn w := by
  simp only [sqn, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

theorem base_mem_ballW : (0 : Fin 2 → Fin n → ℝ) ∈ ballW n := by
  show sqn (0 : Fin 2 → Fin n → ℝ) < 1
  simp [sqn]

theorem isPreconnected_cellDom₁ : IsPreconnected (cellDom₁ n) := by
  have hball : StarConvex ℝ 0 (ballW n) := by
    intro w hw a b ha hb hab
    show sqn _ < 1
    rw [smul_zero, zero_add, sqn_smul]
    have hw' : sqn w < 1 := hw
    have hb1 : b ≤ 1 := by linarith
    have : b ^ 2 ≤ 1 := by nlinarith
    nlinarith [sqn_nonneg w]
  exact isPreconnected_Ioo.prod (isPreconnected_Ioo.prod
    (StarConvex.isPathConnected hball base_mem_ballW).isConnected.isPreconnected)

/-- A continuous real function without zeros on a preconnected set has constant sign. -/
theorem sign_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {a b : X}
    (ha : a ∈ s) (hb : b ∈ s) : SignType.sign (f a) = SignType.sign (f b) := by
  have key : ∀ a ∈ s, ∀ b ∈ s, f a < 0 → 0 < f b → False := fun a ha b hb h1 h2 => by
    obtain ⟨c, hc, hc0⟩ := hs.intermediate_value ha hb hf ⟨h1.le, h2.le⟩
    exact h0 c hc hc0
  rcases (h0 a ha).lt_or_gt with h1 | h1 <;> rcases (h0 b hb).lt_or_gt with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · exact (key a ha b hb h1 h2).elim
  · exact (key b hb a ha h2 h1).elim
  · rw [sign_pos h1, sign_pos h2]

theorem base_mem_cellDom₁ : ((π / 4 : ℝ), ((0 : ℝ), (0 : Fin 2 → Fin n → ℝ))) ∈ cellDom₁ n := by
  exact ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨by linarith [pi_pos], by positivity⟩,
    base_mem_ballW⟩

theorem sign_jacCell {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    SignType.sign (jacCell u) =
      SignType.sign (jacCell ((π / 4 : ℝ), ((0 : ℝ), (0 : Fin 2 → Fin n → ℝ)))) :=
  sign_eq_of_isPreconnected isPreconnected_cellDom₁ continuousOn_jacCell
    (fun _ hv => jacCell_ne_zero hv) hu base_mem_cellDom₁

/-! ### The slice domain -/

theorem sq_le_sqv {k : ℕ} (v : Fin k → ℝ) (j : Fin k) : v j ^ 2 ≤ sqv v :=
  Finset.single_le_sum (f := fun j' => v j' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem isOpen_sliceDom₁ : IsOpen (sliceDom₁ n) :=
  (isOpen_lt (contDiff_sqv.continuous.comp continuous_fst) continuous_const).inter
    (isOpen_lt (contDiff_sqv.continuous.comp continuous_snd) continuous_const)

theorem norm_le_one_of_sqv {k : ℕ} {v : Fin k → ℝ} (h : sqv v < 1) : ‖v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have := sq_le_sqv v j
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v j), sq_abs (v j)]

theorem isBounded_sliceDom₁ : Bornology.IsBounded (sliceDom₁ n) := by
  refine (Metric.isBounded_closedBall (x := (0 : Sl n)) (r := 1)).subset fun v hv => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (norm_le_one_of_sqv hv.1) (norm_le_one_of_sqv hv.2)

theorem closure_sliceDom₁_subset :
    closure (sliceDom₁ n) ⊆ {v | sqv v.1 ≤ 1 ∧ sqv v.2 ≤ 1} :=
  closure_minimal (fun v (hv : sqv v.1 < 1 ∧ sqv v.2 < 1) => ⟨hv.1.le, hv.2.le⟩)
    ((isClosed_le (contDiff_sqv.continuous.comp continuous_fst) continuous_const).inter
      (isClosed_le (contDiff_sqv.continuous.comp continuous_snd) continuous_const))

theorem frontier_sliceDom₁_subset {v : Sl n} (hv : v ∈ frontier (sliceDom₁ n)) :
    (sqv v.1 ≤ 1 ∧ sqv v.2 ≤ 1) ∧ (sqv v.1 = 1 ∨ sqv v.2 = 1) := by
  have hc := closure_sliceDom₁_subset (frontier_subset_closure hv)
  refine ⟨hc, ?_⟩
  have hn : v ∉ sliceDom₁ n := by rw [isOpen_sliceDom₁.frontier_eq] at hv; exact hv.2
  by_contra h
  push Not at h
  exact hn ⟨lt_of_le_of_ne hc.1 h.1, lt_of_le_of_ne hc.2 h.2⟩

theorem continuous_sliceVec : Continuous (sliceVec (n := n)) := by
  have hq : ∀ {k : ℕ}, Continuous fun v : Fin k → ℝ => √(1 - sqv v) := fun {_} =>
    (continuous_const.sub contDiff_sqv.continuous).sqrt
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_col.comp (continuous_const.prodMk
      ((hq.comp continuous_fst).finCons continuous_fst))
  · exact continuous_col.comp ((hq.comp continuous_snd).prodMk continuous_snd)

theorem continuous_coordMap {φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous (coordMap φ ψ) := by
  refine Continuous.prodMk (continuous_pi fun l => continuous_pi fun k => ?_) hψ
  exact continuous_finsetSum _ fun β _ => continuous_const.mul
    ((continuous_apply β).comp ((continuous_apply l).comp hφ))

theorem continuousOn_slice₁ :
    ContinuousOn (slice₁ (n := n)) (closure (sliceDom₁ n)) := fun v hv => by
  have hc := closure_sliceDom₁_subset hv
  have h0 : sliceVec v 0 ≠ 0 := fun h => by
    have := norm_sliceVec_zero hc.1; rw [h, norm_zero] at this; exact zero_ne_one this
  have h1 : sliceVec v 1 ≠ 0 := fun h => by
    have := norm_sliceVec_one hc.2; rw [h, norm_zero] at this; exact zero_ne_one this
  exact ((continuous_ptOf_at h0 h1).comp continuous_sliceVec.continuousAt).continuousWithinAt

/-! ### Zeros on the walls and on the cell -/

/-- The point `ptOf z` has the signs and zeros of `z` in each coordinate, for `z` with nonzero
factors. -/
theorem ptOf_coord {z : Amb n} {i : Fin 2} (hz : z i ≠ 0) (k : Fin (n + 1)) :
    (ptOf z i : EuclideanSpace ℝ (Fin (n + 1))) k = ‖z i‖⁻¹ * z i k :=
  normalize_coe_apply hz k

/-- On the walls `x₀ = 0, x₁ ≥ 0, y₀ ≥ 0, x₁ y₀ = 0` of the join, the joined map has no zeros,
given no zeros of `(φ, ψ)` on the corresponding walls of `(S^{n+1})²`. -/
theorem joinMap_ne_zero_of_wall {φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, φ x l β = 0)
    (hwall : ∀ p : Pt (n + 1), (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0 →
      0 ≤ (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
      0 ≤ (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 →
      ((p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 = 0 ∨
        (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0) → p ∉ zeroSet φ ψ)
    {z : Amb (n + 1)} (hz : jn z = 1) (a : z 0 0 = 0) (b : 0 ≤ z 0 1) (c : 0 ≤ z 1 0)
    (d : z 0 1 = 0 ∨ z 1 0 = 0) : joinMap φ ψ z ≠ 0 := by
  intro h0
  obtain ⟨hnorm, hzero⟩ := (joinMap_eq_zero_iff hsum hz).1 h0
  have hpos (i : Fin 2) : z i ≠ 0 := by
    intro h0
    have : ‖z 0‖ = 0 := by fin_cases i <;> simp_all
    simp only [jn] at hz
    rw [← hnorm, this] at hz; norm_num at hz
  have hinv0 : 0 < ‖z 0‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hpos 0))
  have hinv1 : 0 < ‖z 1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hpos 1))
  refine hwall (ptOf z) ?_ ?_ ?_ ?_ hzero
  · rw [ptOf_coord (hpos 0), a, mul_zero]
  · rw [ptOf_coord (hpos 0)]; exact mul_nonneg hinv0.le b
  · rw [ptOf_coord (hpos 1)]; exact mul_nonneg hinv1.le c
  · rcases d with d | d
    · left; rw [ptOf_coord (hpos 0), d, mul_zero]
    · right; rw [ptOf_coord (hpos 1), d, mul_zero]

/-- The joined map has no zeros on the frontier of the cell. -/
theorem joinMap_chart₁_ne_zero {φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, φ x l β = 0)
    (hwall : ∀ p : Pt (n + 1), (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0 →
      0 ≤ (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
      0 ≤ (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 →
      ((p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 = 0 ∨
        (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0) → p ∉ zeroSet φ ψ)
    {u : ℝ × Dom n} (hu : u ∈ frontier (cellDom₁ n)) : joinMap φ ψ (chart₁ u) ≠ 0 := by
  have hcosβ : ∀ v ∈ closure (wallDom n), 0 ≤ cos v.1 := fun v hv =>
    cos_nonneg_of_mem_Icc (closure_wallDom_subset hv).1
  rcases frontier_Ioo_prod (by linarith [pi_pos]) u hu with ⟨_, hw⟩ | ⟨hα, hw⟩
  · obtain ⟨hcl, hb⟩ := frontier_wallDom_subset u.2 hw
    have hρ : rad u.2.2 * cos u.2.1 = 0 := by
      rcases hb with h | h | h
      · rw [h, cos_neg, cos_pi_div_two, mul_zero]
      · rw [h, cos_pi_div_two, mul_zero]
      · rw [rad_eq_zero h, zero_mul]
    have h1 : chart₁ u 0 1 = 0 := by rw [chart₁_zero_one]; simp [hρ]
    have h2 : chart₁ u 1 0 = 0 := by rw [chart₁_one_zero]; simp [hρ]
    exact joinMap_ne_zero_of_wall hsum hwall (jn_chart₁ hcl.2) (chart₁_zero_zero _) h1.ge h2.ge
      (Or.inl h1)
  · have hJ := jn_chart₁ (closure_wallDom_subset hw).2
    obtain ⟨α, v⟩ := u
    simp only at hα hw hJ
    rcases hα with rfl | rfl
    · refine joinMap_ne_zero_of_wall hsum hwall hJ (chart₁_zero_zero _) ?_ ?_ (Or.inr ?_)
      · rw [chart₁_zero_one]; simp only [cos_zero, mul_one]
        exact mul_nonneg (rad_nonneg _) (hcosβ v hw)
      · rw [chart₁_one_zero]; simp
      · rw [chart₁_one_zero]; simp
    · refine joinMap_ne_zero_of_wall hsum hwall hJ (chart₁_zero_zero _) ?_ ?_ (Or.inl ?_)
      · rw [chart₁_zero_one]; simp
      · rw [chart₁_one_zero]; simp only [sin_pi_div_two, mul_one]
        exact mul_nonneg (rad_nonneg _) (hcosβ v hw)
      · rw [chart₁_zero_one]; simp

/-- The zeros of the joined map on the cell: `|x| = |y|` and a zero on the slice. -/
theorem joinMap_chart₁_eq_zero_iff (φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ) {u : ℝ × Dom n} (hu : u ∈ cellDom₁ n) :
    joinMap φ ψ (chart₁ u) = 0 ↔
      (cellToSlice u).1 = 0 ∧ coordMap φ ψ (slice₁ (cellToSlice u).2) = 0 := by
  rw [joinMap_chart₁ φ ψ hu, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    refine ⟨h1, (smul_eq_zero.1 h2).resolve_left ?_⟩
    norm_num
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, smul_zero]⟩

/-! ### The Jacobian of the slice-side factor -/

/-- The derivative `(t, v) ↦ (t, L v / 2)` of the slice-side factor at a zero. -/
def halfMap (L : Sl n →L[ℝ] Sl n) : (ℝ × Sl n) →L[ℝ] (ℝ × Sl n) :=
  (ContinuousLinearMap.fst ℝ ℝ (Sl n)).prod
    ((1 / 2 : ℝ) • L.comp (ContinuousLinearMap.snd ℝ ℝ (Sl n)))

theorem sign_det_halfMap (L : Sl n →L[ℝ] Sl n) :
    SignType.sign (halfMap L).det = SignType.sign L.det := by
  have h : (halfMap L : (ℝ × Sl n) →ₗ[ℝ] (ℝ × Sl n)) =
      LinearMap.prodMap LinearMap.id ((1 / 2 : ℝ) • (L : Sl n →ₗ[ℝ] Sl n)) := by
    refine LinearMap.ext fun x => ?_
    simp [halfMap]
  rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_smul, sign_mul, sign_pos (by positivity), one_mul]

/-- **Orientation transfer.** On the cell `θ₁ = (0, π/2) × wallDom`, the degree of the joined map
of `(φ, ψ)` is a fixed sign `ε` times the degree of `(φ, ψ)` on the graph chart `slice₁` of
`region₁`, for every continuous `(φ, ψ)` with Walsh-coordinate sums zero, no zeros on the walls
and regular zeros on the slice. The sign `ε` depends only on `ι` and the dimensions. -/
theorem brouwerDegree_cell₁_eq (hdim : 2 * (n + 1) = 3 * m + 2 * e + 1)
    (ι : Tgt m e ≃L[ℝ] (ℝ × Dom n)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ) (ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ),
        Continuous φ → Continuous ψ → (∀ x l, ∑ β, φ x l β = 0) →
        (∀ p : Pt (n + 1), (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0 →
          0 ≤ (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
          0 ≤ (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 →
          ((p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 = 0 ∨
            (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0) → p ∉ zeroSet φ ψ) →
        (∀ v ∈ sliceDom₁ n, slice₁ v ∈ zeroSet φ ψ → ∃ L : Sl n →L[ℝ] Sl n, L.det ≠ 0 ∧
          HasFDerivAt (fun v => crdSl hdim (coordMap φ ψ (slice₁ v))) L v) →
        brouwerDegree (fun u => ι (joinMap φ ψ (chart₁ u))) (cellDom₁ n) 0 =
          ε * brouwerDegree (fun v => crdSl hdim (coordMap φ ψ (slice₁ v))) (sliceDom₁ n) 0 := by
  classical
  set κ := slDom n
  let J : (ℝ × Sl n) ≃L[ℝ] Tgt m e :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdSl hdim).symm
  let K : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n) := (κ.symm.trans J).trans ι
  have hK : (K : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' K.toLinearEquiv).ne_zero
  set u₀ : ℝ × Dom n := ((π / 4 : ℝ), ((0 : ℝ), (0 : Fin 2 → Fin n → ℝ)))
  have hj₀ : jacCell u₀ ≠ 0 := jacCell_ne_zero base_mem_cellDom₁
  set ε : ℤ := (SignType.sign (K : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) *
    ((SignType.sign (jacCell u₀) : SignType) : ℤ) with hε
  refine ⟨ε, ?_, ?_⟩
  · rcases hK.lt_or_gt with h1 | h1 <;> rcases hj₀.lt_or_gt with h2 | h2 <;>
      simp [hε, sign_neg, sign_pos, h1, h2]
  intro φ ψ hφ hψ hsum hwall hreg
  set R : Sl n → Sl n := fun v => crdSl hdim (coordMap φ ψ (slice₁ v)) with hRdef
  have hRz : ∀ v, R v = 0 ↔ slice₁ v ∈ zeroSet φ ψ := fun v => by
    rw [← coordMap_eq_zero_iff hsum]; exact (crdSl hdim).map_eq_zero_iff
  choose! Lof hLdet hLder using hreg
  -- the slice side
  have hRc : ContinuousOn R (closure (sliceDom₁ n)) :=
    ((crdSl hdim).continuous.comp (continuous_coordMap hφ hψ)).comp_continuousOn
      continuousOn_slice₁
  have hRf : (0 : Sl n) ∉ R '' frontier (sliceDom₁ n) := by
    rintro ⟨v, hv, hRv⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := frontier_sliceDom₁_subset hv
    obtain ⟨c0, c1, c2⟩ := slice₁_coords h1 h2
    refine hwall (slice₁ v) c0 (c1 ▸ sqrt_nonneg _) (c2 ▸ sqrt_nonneg _) ?_ ((hRz v).1 hRv)
    rcases h3 with h | h
    · left; rw [c1, h, sub_self, sqrt_zero]
    · right; rw [c2, h, sub_self, sqrt_zero]
  have hS := brouwerDegree_eq_sum_sign_det (f := R) (f' := Lof) isOpen_sliceDom₁
    isBounded_sliceDom₁ hRc hRf (fun v hv hz => hLder v hv ((hRz v).1 hz))
    (fun v hv hz => hLdet v hv ((hRz v).1 hz))
  -- the cell side
  set f : ℝ × Dom n → ℝ × Dom n := fun u => ι (joinMap φ ψ (chart₁ u)) with hfdef
  have hfz : ∀ u ∈ cellDom₁ n, f u = 0 ↔ (cellToSlice u).1 = 0 ∧ R (cellToSlice u).2 = 0 := by
    intro u hu
    rw [show f u = ι (joinMap φ ψ (chart₁ u)) from rfl, ι.map_eq_zero_iff,
      joinMap_chart₁_eq_zero_iff φ ψ hu]
    simp only [R, (crdSl hdim).map_eq_zero_iff]
  let f' : ℝ × Dom n → (ℝ × Dom n) →L[ℝ] (ℝ × Dom n) := fun u =>
    ((ι : Tgt m e →L[ℝ] (ℝ × Dom n)).comp ((J : (ℝ × Sl n) →L[ℝ] Tgt m e).comp
      (halfMap (Lof (cellToSlice u).2)))).comp (fderiv ℝ cellToSlice u)
  have hfc : ContinuousOn f (closure (cellDom₁ n)) :=
    (ι.continuous.comp ((continuous_joinMap hφ hψ).comp continuous_chart₁)).continuousOn
  have hff : (0 : ℝ × Dom n) ∉ f '' frontier (cellDom₁ n) := by
    rintro ⟨u, hu, hfu⟩
    exact joinMap_chart₁_ne_zero hsum hwall hu (ι.map_eq_zero_iff.1 hfu)
  have hfder : ∀ u ∈ cellDom₁ n, f u = 0 → HasFDerivAt f (f' u) u := by
    intro u hu hfu
    obtain ⟨h1, h2⟩ := (hfz u hu).1 hfu
    set v := (cellToSlice u).2 with hvdef
    have hv : v ∈ sliceDom₁ n := cellToSlice_mem hu
    have hpu : cellToSlice u = ((0 : ℝ), v) := Prod.ext h1 rfl
    let G : ℝ × Sl n → ℝ × Dom n := fun q =>
      ι (q.1, (√(1 - q.1 ^ 2) / 2) • (crdSl hdim).symm (R q.2))
    have hfG : f =ᶠ[𝓝 u] G ∘ cellToSlice :=
      Filter.eventually_of_mem (isOpen_cellDom₁.mem_nhds hu) fun u' hu' => by
        show ι (joinMap φ ψ (chart₁ u')) = ι ((cellToSlice u').1,
          (√(1 - (cellToSlice u').1 ^ 2) / 2) • (crdSl hdim).symm
            (crdSl hdim (coordMap φ ψ (slice₁ (cellToSlice u').2))))
        rw [joinMap_chart₁ φ ψ hu', ContinuousLinearEquiv.symm_apply_apply]
    have hs : DifferentiableAt ℝ (fun q : ℝ × Sl n => √(1 - q.1 ^ 2)) ((0 : ℝ), v) :=
      (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × Sl n => 1 - q.1 ^ 2) ((0 : ℝ), v)).sqrt
        (by simp)
    have hsq : DifferentiableAt ℝ (fun q : ℝ × Sl n => √(1 - q.1 ^ 2) / 2) ((0 : ℝ), v) := by
      simpa only [div_eq_mul_inv] using hs.mul_const (2⁻¹ : ℝ)
    have hR1 := (crdSl hdim).symm.hasFDerivAt.comp v (hLder v hv ((hRz v).1 h2))
    have hsnd : HasFDerivAt (Prod.snd : ℝ × Sl n → Sl n) (ContinuousLinearMap.snd ℝ ℝ (Sl n))
        ((0 : ℝ), v) := hasFDerivAt_snd
    have hR' := HasFDerivAt.comp (g := (crdSl hdim).symm ∘ R) ((0 : ℝ), v) hR1 hsnd
    have hg := (hasFDerivAt_fst (p := ((0 : ℝ), v))).prodMk (hsq.hasFDerivAt.smul hR')
    have hGd : HasFDerivAt G ((ι : Tgt m e →L[ℝ] (ℝ × Dom n)).comp
        ((J : (ℝ × Sl n) →L[ℝ] Tgt m e).comp (halfMap (Lof v)))) ((0 : ℝ), v) := by
      refine (ι.hasFDerivAt.comp _ hg).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun x => ?_
      have h2' : R v = 0 := h2
      simp [halfMap, J, h2']
    rw [← hpu] at hGd
    exact (hGd.comp u (hasFDerivAt_cellToSlice hu)).congr_of_eventuallyEq hfG
  have hdet : ∀ u, (f' u).det = (K : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det *
      (halfMap (Lof (cellToSlice u).2)).det * jacCell u := by
    intro u
    set H := halfMap (Lof (cellToSlice u).2)
    have e : f' u = ((K : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).comp
        (((κ : (ℝ × Sl n) →L[ℝ] (ℝ × Dom n)).comp H).comp
          (κ.symm : (ℝ × Dom n) →L[ℝ] (ℝ × Sl n)))).comp
        ((κ : (ℝ × Sl n) →L[ℝ] (ℝ × Dom n)).comp (fderiv ℝ cellToSlice u)) := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp [f', K, H]
    rw [e, det_comp_clm, det_comp_clm]
    have hconj : (((κ : (ℝ × Sl n) →L[ℝ] (ℝ × Dom n)).comp H).comp
        (κ.symm : (ℝ × Dom n) →L[ℝ] (ℝ × Sl n))).det = H.det :=
      LinearMap.det_conj (H : (ℝ × Sl n) →ₗ[ℝ] (ℝ × Sl n)) κ.toLinearEquiv
    rw [hconj]
    rfl
  have hfdet : ∀ u ∈ cellDom₁ n, f u = 0 → (f' u).det ≠ 0 := by
    intro u hu hfu
    obtain ⟨_, h2⟩ := (hfz u hu).1 hfu
    have hL := hLdet _ (cellToSlice_mem hu) ((hRz _).1 h2)
    have hH : (halfMap (Lof (cellToSlice u).2)).det ≠ 0 := by
      intro h0
      have := sign_det_halfMap (Lof (cellToSlice u).2)
      rw [h0, sign_zero] at this
      exact hL (sign_eq_zero_iff.1 this.symm)
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hK hH) (jacCell_ne_zero hu)
  have hC := brouwerDegree_eq_sum_sign_det (f := f) (f' := f') isOpen_cellDom₁
    ((Metric.isBounded_Ioo _ _).prod isBounded_wallDom) hfc hff hfder hfdet
  have hsign : ∀ u ∈ cellDom₁ n,
      (SignType.sign (f' u).det : ℤ) = ε * SignType.sign (Lof (cellToSlice u).2).det := by
    intro u hu
    rw [hdet, sign_mul, sign_mul, sign_det_halfMap, sign_jacCell hu, hε]
    push_cast
    ring
  -- matching the zeros
  rw [hC, hS, Finset.mul_sum]
  refine Finset.sum_nbij' (fun u => (cellToSlice u).2) (fun v => sliceToCell (0, v))
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finite.mem_toFinset] at hu ⊢
    obtain ⟨hu, hfu⟩ := hu
    exact ⟨cellToSlice_mem hu, ((hfz u hu).1 hfu).2⟩
  · intro v hv
    rw [Finite.mem_toFinset] at hv ⊢
    obtain ⟨hv, hRv⟩ := hv
    have hm := sliceToCell_mem hv
    refine ⟨hm, (hfz _ hm).2 ?_⟩
    rw [cellToSlice_sliceToCell hv]
    exact ⟨rfl, hRv⟩
  · intro u hu
    rw [Finite.mem_toFinset] at hu
    obtain ⟨hu, hfu⟩ := hu
    have h1 := ((hfz u hu).1 hfu).1
    show sliceToCell (0, (cellToSlice u).2) = u
    rw [show ((0 : ℝ), (cellToSlice u).2) = cellToSlice u from Prod.ext h1.symm rfl]
    exact sliceToCell_cellToSlice hu
  · intro v hv
    rw [Finite.mem_toFinset] at hv
    show (cellToSlice (sliceToCell (0, v))).2 = v
    rw [cellToSlice_sliceToCell hv.1]
  · intro u hu
    rw [Finite.mem_toFinset] at hu
    exact hsign u hu.1

end TopComb.Dihedral

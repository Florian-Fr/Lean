module

public import TopComb.Index.Dihedral.Action
public import TopComb.Index.Dihedral.Chart
public import TopComb.Obstruction.DegreeCalculus

@[expose] public section

/-!
# The graph chart of `region₁` and the reference hypotheses on the cell `θ₁`

The region `region₁ n = {x₀ = 0, x₁ > 0, y₀ > 0}` of `(S^{n+1})²` lies over the cell `θ₁` of the
join (arXiv:1509.02959, Section 4, `ℓ = 1`). Its points are determined by the free coordinates
`(x₂, …, x_{n+1})` and `(y₁, …, y_{n+1})`, which form the **graph chart**
`slice₁ (v, v') = ((0, √(1 − |v|²), v), (√(1 − |v'|²), v'))` on the product `sliceDom₁ n` of two
open unit balls in `Sl n = ℝ^n × ℝ^{n+1}`. The frontier of `sliceDom₁ n` goes to the walls
`x₁ = 0` and `y₀ = 0` of `region₁`.

For `2(n + 1) = 3m + 2e + 1` the Walsh coordinates `Crd m e` and `Sl n` have the same dimension
`2n + 1`, and `crdSl` is the linear identification that lists the coordinates in order.

* `Sl`, `sliceDom₁`, `slice₁`, `crdSl`; `isOpen_sliceDom₁`, `isBounded_sliceDom₁`,
  `continuous_sliceVec`;
* `IsReference₁`: a shielded `D₄`-map with no zeros on the diagonal and on the walls of `region₁`,
  regular zeros in the graph chart, and Brouwer degree `≡ 2 mod 4` in the graph chart.
-/

noncomputable section

open Set Real TauCeti

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- The free coordinates `(x₂, …, x_{n+1}; y₁, …, y_{n+1})` of `region₁ n`. -/
abbrev Sl (n : ℕ) := (Fin n → ℝ) × (Fin (n + 1) → ℝ)

/-- The squared Euclidean norm of a coordinate vector. -/
def sqv {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ j, v j ^ 2

/-- The product of the two open unit balls of `Sl n`. -/
def sliceDom₁ (n : ℕ) : Set (Sl n) := {v | sqv v.1 < 1 ∧ sqv v.2 < 1}

/-- The vectors `((0, √(1 − |v|²), v), (√(1 − |v'|²), v'))` of `ℝ^{n+2}`. -/
def sliceVec (v : Sl n) : Amb (n + 1) :=
  ![col 0 (Fin.cons (√(1 - sqv v.1)) v.1), col (√(1 - sqv v.2)) v.2]

/-- **The graph chart of `region₁`**: `slice₁ (v, v') = ((0, √(1 − |v|²), v), (√(1 − |v'|²), v'))`,
radially projected to `(S^{n+1})²` (which changes nothing for `|v|, |v'| ≤ 1`). -/
def slice₁ (v : Sl n) : Pt (n + 1) := ptOf (sliceVec v)

theorem sqv_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ sqv v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sliceVec_zero {v : Sl n} (h : sqv v.1 ≤ 1) : ‖sliceVec v 0‖ = 1 := by
  have h2 : ‖sliceVec v 0‖ ^ 2 = 1 := by
    simp only [sliceVec, Matrix.cons_val_zero]
    rw [norm_col_sq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [sq_sqrt (by linarith)]
    simp only [sqv]; ring
  nlinarith [norm_nonneg (sliceVec v 0)]

theorem norm_sliceVec_one {v : Sl n} (h : sqv v.2 ≤ 1) : ‖sliceVec v 1‖ = 1 := by
  have h2 : ‖sliceVec v 1‖ ^ 2 = 1 := by
    simp only [sliceVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_col_sq, sq_sqrt (by linarith)]
    simp only [sqv]; ring
  nlinarith [norm_nonneg (sliceVec v 1)]

theorem slice₁_coe {v : Sl n} (h₁ : sqv v.1 ≤ 1) (h₂ : sqv v.2 ≤ 1) (i : Fin 2) :
    (slice₁ v i : EuclideanSpace ℝ (Fin (n + 2))) = sliceVec v i := by
  have hn : ‖sliceVec v i‖ = 1 := by
    fin_cases i
    · exact norm_sliceVec_zero h₁
    · exact norm_sliceVec_one h₂
  have h0 : sliceVec v i ≠ 0 := fun h => by simp [h] at hn
  simp only [slice₁, ptOf]
  rw [normalize_coe h0, hn, inv_one, one_smul]

/-- The coordinates of the graph chart: `x₀ = 0`, `x₁ = √(1 − |v|²)`, `y₀ = √(1 − |v'|²)`. -/
theorem slice₁_coords {v : Sl n} (h₁ : sqv v.1 ≤ 1) (h₂ : sqv v.2 ≤ 1) :
    (slice₁ v 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0 ∧
      (slice₁ v 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 = √(1 - sqv v.1) ∧
      (slice₁ v 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 = √(1 - sqv v.2) := by
  rw [slice₁_coe h₁ h₂, slice₁_coe h₁ h₂]
  refine ⟨?_, ?_, ?_⟩
  · simp [sliceVec, col_zero]
  · have := col_succ (0 : ℝ) (Fin.cons (√(1 - sqv v.1)) v.1 : Fin (n + 1) → ℝ) 0
    simpa [sliceVec] using this
  · simp [sliceVec, col_zero]

/-! ### The slice domain -/

theorem contDiff_sqv {k : ℕ} : ContDiff ℝ 1 (sqv (k := k)) := by unfold sqv; fun_prop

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

theorem continuous_sliceVec : Continuous (sliceVec (n := n)) := by
  have hq : ∀ {k : ℕ}, Continuous fun v : Fin k → ℝ => √(1 - sqv v) := fun {_} =>
    (continuous_const.sub contDiff_sqv.continuous).sqrt
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_col.comp (continuous_const.prodMk
      ((hq.comp continuous_fst).finCons continuous_fst))
  · exact continuous_col.comp ((hq.comp continuous_snd).prodMk continuous_snd)

/-- The coordinate list `Crd m e ≃ Fin (3m + 2e) → ℝ`: the Walsh coordinates `(l, k)` in
lexicographic order, then the coordinates `(i, k)` of `(ℝ^e)²`. -/
def crdFin (m e : ℕ) : Crd m e ≃ₗ[ℝ] (Fin (m * 3 + 2 * e) → ℝ) :=
  ((LinearEquiv.curry ℝ ℝ (Fin m) (Fin 3)).symm.prodCongr
      (LinearEquiv.curry ℝ ℝ (Fin 2) (Fin e)).symm).trans <|
    ((LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm).prodCongr
      (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)).trans <|
    (LinearEquiv.sumArrowLequivProdArrow (Fin (m * 3)) (Fin (2 * e)) ℝ ℝ).symm.trans <|
    LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm

/-- The coordinate list `Sl n ≃ Fin (n + (n + 1)) → ℝ`. -/
def slFin (n : ℕ) : Sl n ≃ₗ[ℝ] (Fin (n + (n + 1)) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin (n + 1)) ℝ ℝ).symm.trans <|
    LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm

/-- **The identification `Crd m e ≃ Sl n`** for `2(n + 1) = 3m + 2e + 1`: both coordinate lists
in order. -/
def crdSl (hdim : 2 * (n + 1) = 3 * m + 2 * e + 1) : Crd m e ≃L[ℝ] Sl n :=
  LinearEquiv.toContinuousLinearEquiv <|
    (crdFin m e).trans <|
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by omega : n + (n + 1) = m * 3 + 2 * e))).trans
        (slFin n).symm

/-- **Reference hypotheses on the cell `θ₁`**, for `2(n + 1) = 3m + 2e + 1`. A shielded
`D₄`-map on `(S^{n+1})²` with no zeros on the diagonal `x₁ = x₀` (as points) and on the walls
`x₁ = 0`, `y₀ = 0` of `region₁` (corner included), whose zeros in the graph chart are regular,
and whose Brouwer degree in the graph chart is `2 mod 4`. -/
structure IsReference₁ (hdim : 2 * (n + 1) = 3 * m + 2 * e + 1)
    (φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ) (ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ) :
    Prop where
  isD4Map : IsD4Map φ ψ
  isShielded : IsShielded φ
  notMem_diag : ∀ x : Pt (n + 1), x 1 = x 0 → x ∉ zeroSet φ ψ
  notMem_wall : ∀ p : Pt (n + 1), (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0 →
    0 ≤ (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → 0 ≤ (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 →
    ((p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 = 0 ∨ (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0) →
    p ∉ zeroSet φ ψ
  regular : ∀ v ∈ sliceDom₁ n, slice₁ v ∈ zeroSet φ ψ → ∃ L : Sl n →L[ℝ] Sl n, L.det ≠ 0 ∧
    HasFDerivAt (fun v => crdSl hdim (coordMap φ ψ (slice₁ v))) L v
  residue : brouwerDegree (fun v => crdSl hdim (coordMap φ ψ (slice₁ v))) (sliceDom₁ n) 0 ≡ 2
    [ZMOD 4]

end TopComb.Dihedral

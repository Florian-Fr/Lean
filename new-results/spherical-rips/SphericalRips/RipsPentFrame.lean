import SphericalRips.RipsLift
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The orthogonal polar factor: regular simplices from spanning tuples

Manuscript, Section `sec:second`, the construction of `R⁰` (and Section `sec:initial`,
*Recovery of a regular simplex*). Given `d + 1` vectors `z₀, …, z_d` of `ℝ^d` with `∑ zₖ = 0`
that span `ℝ^d`, let `S = ∑ₖ zₖ zₖᵀ` (the frame operator, `frameMat`). The vectors
`aₖ = S^{-1/2} zₖ` (`frameReg`) form a tight frame, `∑ₖ ⟪aₖ, u⟫ aₖ = u` (`frameReg_tight`),
and hence `⟪aₖ, aₗ⟫ = δₖₗ - 1/(d+1)` (`inner_of_tight`). After scaling by `√((d+1)/d)` they are
the vertices of an inscribed regular simplex (`frameRegU`, `inner_frameRegU`). This is the image
of a fixed regular simplex under the orthogonal polar factor of the linear map sending it to the
`zₖ`.

* `continuousOn_sqrt`: the matrix square root is continuous on positive semidefinite matrices
  (uniqueness of square roots and compactness); hence `continuousAt_frameRegU` at spanning tuples;
* `frameRegU_comp_equiv`: relabeling the `zₖ` relabels the simplex;
* `frameRegU_iso`: `frameRegU (L ∘ z) = L ∘ frameRegU z` for every linear isometry `L`
  (orthogonal equivariance);
* `frameRegU_eq_self`: a regular simplex is fixed.
-/

noncomputable section

open Matrix Finset Topology Filter
open scoped MatrixOrder RealInnerProductSpace

namespace SphericalRips.Law

variable {m : ℕ}

/-! ## Coordinates -/

theorem inner_eq_sum (u v : Eu m) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem vec_injective : Function.Injective fun u : Eu m => u.ofLp := WithLp.ofLp_injective 2

/-! ## The frame operator -/

section Frame

variable {κ : Type*} [Fintype κ]

/-- The matrix with rows `zₖ`. -/
def rowMat (z : κ → Eu m) : Matrix κ (Fin m) ℝ := Matrix.of fun k i => z k i

/-- The frame operator `S = ∑ₖ zₖ zₖᵀ`. -/
def frameMat (z : κ → Eu m) : Matrix (Fin m) (Fin m) ℝ := (rowMat z)ᵀ * rowMat z

theorem frameMat_mulVec (z : κ → Eu m) (u : Eu m) :
    frameMat z *ᵥ u.ofLp = (∑ k, ⟪z k, u⟫ • z k).ofLp := by
  rw [frameMat, ← mulVec_mulVec]
  funext i
  simp only [mulVec, dotProduct, transpose_apply, rowMat, of_apply, inner_eq_sum,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun k _ => by ring

theorem frameMat_posSemidef (z : κ → Eu m) : (frameMat z).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (rowMat z)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem dotProduct_frameMat (z : κ → Eu m) (u : Eu m) :
    u.ofLp ⬝ᵥ (frameMat z *ᵥ u.ofLp) = ∑ k, ⟪z k, u⟫ ^ 2 := by
  rw [frameMat_mulVec, WithLp.ofLp_sum]
  simp only [dotProduct_sum, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sq]; congr 1

/-- The vectors `zₖ` span: only `0` is orthogonal to all of them. -/
def Spans (z : κ → Eu m) : Prop := ∀ u : Eu m, (∀ k, ⟪z k, u⟫ = 0) → u = 0

theorem det_frameMat_ne_zero {z : κ → Eu m} (hz : Spans z) : (frameMat z).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hSv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  set u : Eu m := WithLp.toLp 2 v
  have h1 : u.ofLp ⬝ᵥ (frameMat z *ᵥ u.ofLp) = 0 := by
    change v ⬝ᵥ (frameMat z *ᵥ v) = 0; rw [hSv, dotProduct_zero]
  rw [dotProduct_frameMat] at h1
  have h2 : ∀ k, ⟪z k, u⟫ = 0 := fun k => by
    have := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ⟪z k, u⟫)).mp h1 k (mem_univ k)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact hv (by simpa [u] using congrArg (fun w : Eu m => w.ofLp) (hz u h2))

theorem frameMat_comp_equiv {κ' : Type*} [Fintype κ'] (z : κ → Eu m) (σ : κ' ≃ κ) :
    frameMat (z ∘ σ) = frameMat z := by
  ext i j
  simp only [frameMat, rowMat, Function.comp_apply]
  exact Equiv.sum_comp σ (fun k => z k i * z k j)

end Frame

/-! ## Continuity of the matrix square root -/

section Sqrt

theorem herm_sq_le {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsHermitian) (i j : Fin m) :
    R i j ^ 2 ≤ (R * R) i i := by
  rw [Matrix.mul_apply]
  have : ∀ k, R i k * R k i = R i k ^ 2 := fun k => by
    have h := hR.apply i k
    simp only [star_trivial] at h
    rw [h, sq]
  rw [sum_congr rfl fun k _ => this k]
  exact single_le_sum (f := fun k => R i k ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)

theorem isClosed_posSemidef : IsClosed {S : Matrix (Fin m) (Fin m) ℝ | S.PosSemidef} := by
  have : {S : Matrix (Fin m) (Fin m) ℝ | S.PosSemidef} =
      {S | Sᴴ = S} ∩ ⋂ x : Fin m → ℝ, {S | 0 ≤ star x ⬝ᵥ (S *ᵥ x)} := by
    ext S; simp [posSemidef_iff_dotProduct_mulVec, IsHermitian]
  rw [this]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

/-- **Continuity of the square root** of positive semidefinite matrices, from uniqueness of the
square root (`CFC.sqrt_eq_iff`) and a compactness argument. -/
theorem continuousOn_sqrt :
    ContinuousOn (fun S : Matrix (Fin m) (Fin m) ℝ => CFC.sqrt S) {S | S.PosSemidef} := by
  intro S₀ hS₀
  set M : ℝ := ∑ i, |S₀ i i| + 1
  set r : ℝ := Real.sqrt M
  let K : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin m => Set.Icc (-r) r
  have hK : IsCompact K := isCompact_univ_pi fun _ : Fin m =>
      isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := -r) (b := r)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · have hev : ∀ᶠ S in 𝓝[{S | S.PosSemidef}] S₀, ∀ i, S i i < S₀ i i + 1 := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      refine eventually_all.mpr fun i => ?_
      have hc : Continuous fun S : Matrix (Fin m) (Fin m) ℝ => S i i :=
        (continuous_apply i).comp (continuous_apply i)
      exact hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (S₀ i i)))
    filter_upwards [hev, self_mem_nhdsWithin] with S hS hpsd
    intro i _ j _
    have hR := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    have h1 := herm_sq_le hR i j
    rw [CFC.sqrt_mul_sqrt_self S hpsd.nonneg] at h1
    have h2 : S₀ i i + 1 ≤ M := by
      have : S₀ i i ≤ ∑ i, |S₀ i i| :=
        (le_abs_self _).trans (single_le_sum (f := fun i => |S₀ i i|) (fun _ _ => abs_nonneg _)
          (mem_univ i))
      simp only [M]; linarith
    have h3 : (CFC.sqrt S) i j ^ 2 ≤ M := by linarith [hS i]
    have h4 := Real.abs_le_sqrt h3
    exact abs_le.mp h4
  · intro T _ hT
    have hTpsd : T.PosSemidef := by
      have hmem : {T : Matrix (Fin m) (Fin m) ℝ | T.PosSemidef} ∈
          map (fun S => CFC.sqrt S) (𝓝[{S | S.PosSemidef}] S₀) :=
        Filter.mem_map.mpr (Eventually.of_forall fun S =>
          show (CFC.sqrt S).PosSemidef from nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S))
      have := hT.mem_closure_of_mem _ hmem
      rwa [isClosed_posSemidef.closure_eq] at this
    have htend : Tendsto (fun T : Matrix (Fin m) (Fin m) ℝ => T * T)
        (map (fun S => CFC.sqrt S) (𝓝[{S | S.PosSemidef}] S₀)) (𝓝 S₀) := by
      rw [tendsto_map'_iff]
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with S hS
      exact (CFC.sqrt_mul_sqrt_self S hS.nonneg).symm
    have hcl := ClusterPt.map hT (continuous_id.mul continuous_id).continuousAt htend
    have hTT : T * T = S₀ := eq_of_nhds_neBot hcl
    exact ((CFC.sqrt_eq_iff S₀ T hS₀.nonneg hTpsd.nonneg).mpr hTT).symm

end Sqrt

/-! ## The regularized frame -/

section Reg

variable {κ : Type*} [Fintype κ]

/-- `S^{-1/2}` for the frame operator `S` of `z`. -/
def frameT (z : κ → Eu m) : Matrix (Fin m) (Fin m) ℝ := (CFC.sqrt (frameMat z))⁻¹

/-- The tight frame `aₖ = S^{-1/2} zₖ`. -/
def frameReg (z : κ → Eu m) (k : κ) : Eu m := WithLp.toLp 2 (frameT z *ᵥ (z k).ofLp)

theorem sqrt_frameMat_posSemidef (z : κ → Eu m) : (CFC.sqrt (frameMat z)).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem sqrt_mul_sqrt_frameMat (z : κ → Eu m) :
    CFC.sqrt (frameMat z) * CFC.sqrt (frameMat z) = frameMat z :=
  CFC.sqrt_mul_sqrt_self _ (frameMat_posSemidef z).nonneg

theorem det_sqrt_ne_zero {z : κ → Eu m} (hz : Spans z) : (CFC.sqrt (frameMat z)).det ≠ 0 := by
  intro h
  apply det_frameMat_ne_zero hz
  rw [← sqrt_mul_sqrt_frameMat, det_mul, h, zero_mul]

theorem frameT_transpose (z : κ → Eu m) : (frameT z)ᵀ = frameT z := by
  have hR := (sqrt_frameMat_posSemidef z).isHermitian
  rw [frameT, transpose_nonsing_inv]
  congr 1

theorem frameT_mul_frameMat_mul {z : κ → Eu m} (hz : Spans z) :
    frameT z * frameMat z * frameT z = 1 := by
  have hu : _root_.IsUnit (CFC.sqrt (frameMat z)).det :=
    isUnit_iff_ne_zero.mpr (det_sqrt_ne_zero hz)
  rw [frameT]
  nth_rw 2 [← sqrt_mul_sqrt_frameMat z]
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, mul_nonsing_inv _ hu]

theorem inner_frameReg_left (z : κ → Eu m) (k : κ) (u : Eu m) :
    ⟪frameReg z k, u⟫ = ⟪z k, WithLp.toLp 2 (frameT z *ᵥ u.ofLp)⟫ := by
  have h : ∀ a b : Eu m, ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := fun a b => by
    rw [inner_eq_sum, dotProduct]
  rw [h, h]
  simp only [frameReg]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, frameT_transpose, dotProduct_comm]

/-- **Tight frame**: `∑ₖ ⟪aₖ, u⟫ aₖ = u`. -/
theorem frameReg_tight {z : κ → Eu m} (hz : Spans z) (u : Eu m) :
    ∑ k, ⟪frameReg z k, u⟫ • frameReg z k = u := by
  refine vec_injective ?_
  simp only [inner_frameReg_left]
  change (∑ k, ⟪z k, WithLp.toLp 2 (frameT z *ᵥ u.ofLp)⟫ •
    WithLp.toLp 2 (frameT z *ᵥ (z k).ofLp)).ofLp = u.ofLp
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
  rw [← sum_congr rfl fun k _ => (mulVec_smul (frameT z) _ (z k).ofLp), ← mulVec_sum]
  have h := frameMat_mulVec z (WithLp.toLp 2 (frameT z *ᵥ u.ofLp))
  rw [WithLp.ofLp_sum] at h
  simp only [WithLp.ofLp_smul] at h
  rw [← h, mulVec_mulVec, mulVec_mulVec, frameT_mul_frameMat_mul hz, one_mulVec]

theorem sum_frameReg {z : κ → Eu m} (hsum : ∑ k, z k = 0) : ∑ k, frameReg z k = 0 := by
  refine vec_injective ?_
  simp only [frameReg, WithLp.ofLp_sum]
  change ∑ k, frameT z *ᵥ (z k).ofLp = (0 : Eu m).ofLp
  rw [← mulVec_sum, ← WithLp.ofLp_sum, hsum]; simp

end Reg

/-! ## Tight frames of `m + 1` vectors summing to zero -/

section Tight

theorem sum_norm_sq_of_tight {κ : Type*} [Fintype κ] {a : κ → Eu m}
    (ht : ∀ u, ∑ k, ⟪a k, u⟫ • a k = u) : ∑ k, ‖a k‖ ^ 2 = m := by
  set b := EuclideanSpace.basisFun (Fin m) ℝ
  have h1 : ∀ k, ‖a k‖ ^ 2 = ∑ j, ⟪a k, b j⟫ * ⟪a k, b j⟫ := fun k => by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (a k) (a k)]
    exact sum_congr rfl fun j _ => by rw [real_inner_comm (b j)]
  rw [sum_congr rfl fun k _ => h1 k, sum_comm]
  have h2 : ∀ j, ∑ k, ⟪a k, b j⟫ * ⟪a k, b j⟫ = 1 := fun j => by
    have := congrArg (fun v => ⟪v, b j⟫) (ht (b j))
    simp only [sum_inner, real_inner_smul_left] at this
    rw [this, real_inner_self_eq_norm_sq, b.orthonormal.1 j]; simp
  rw [sum_congr rfl fun j _ => h2 j]; simp

/-- **A tight frame of `m + 1` vectors summing to zero is a regular simplex**:
`⟪aₖ, aₗ⟫ = δₖₗ - 1/(m+1)`. -/
theorem inner_of_tight {κ : Type*} [Fintype κ] [DecidableEq κ] (hκ : Fintype.card κ = m + 1)
    {a : κ → Eu m} (hsum : ∑ k, a k = 0) (ht : ∀ u, ∑ k, ⟪a k, u⟫ • a k = u) (k l : κ) :
    ⟪a k, a l⟫ = (if k = l then 1 else 0) - 1 / ((m : ℝ) + 1) := by
  set c : ℝ := 1 / ((m : ℝ) + 1) with hc
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set W : κ → κ → ℝ := fun l k => ⟪a k, a l⟫ - (if k = l then 1 else 0) + c with hW
  have hWsq : ∀ l, ∑ k, W l k ^ 2 = 1 - c - ‖a l‖ ^ 2 := by
    intro l
    have h1 : ∑ k, W l k • a k = 0 := by
      simp only [hW, add_smul, sub_smul, sum_add_distrib, sum_sub_distrib, ite_smul, one_smul,
        zero_smul, sum_ite_eq', mem_univ, ite_true, ← smul_sum, hsum, smul_zero, add_zero]
      rw [ht (a l), sub_self]
    have h2 : ∑ k, W l k = 0 := by
      simp only [hW, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
        sum_const, card_univ, hκ, nsmul_eq_mul]
      rw [← sum_inner, hsum, inner_zero_left, hc]; push_cast; field_simp; ring
    have h3 : ∑ k, W l k * ⟪a k, a l⟫ = 0 := by
      have := congrArg (fun v => ⟪v, a l⟫) h1
      simpa [sum_inner, real_inner_smul_left] using this
    have h4 : ∑ k, W l k ^ 2 = ∑ k, W l k * ⟪a k, a l⟫ - ∑ k, W l k * (if k = l then 1 else 0)
        + c * ∑ k, W l k := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by simp only [hW]; ring
    rw [h4, h3, h2]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, hW,
      real_inner_self_eq_norm_sq]
    ring
  have htot : ∑ l, ∑ k, W l k ^ 2 = 0 := by
    rw [sum_congr rfl fun l _ => hWsq l, sum_sub_distrib, sum_sub_distrib,
      sum_norm_sq_of_tight ht]
    simp only [sum_const, card_univ, hκ, nsmul_eq_mul, hc]; push_cast; field_simp; ring
  have hz := (sum_eq_zero_iff_of_nonneg fun l _ => sum_nonneg fun k _ => sq_nonneg (W l k)).mp
    htot l (mem_univ l)
  have hzk := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (W l k)).mp hz k (mem_univ k)
  have : W l k = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzk
  simp only [hW] at this
  linarith

end Tight

/-! ## The unit regular simplex -/

section Unit

variable {κ : Type*} [Fintype κ]

/-- The regular simplex `√((m+1)/m) S^{-1/2} zₖ` of unit vectors. -/
def frameRegU (z : κ → Eu m) (k : κ) : Eu m := Real.sqrt (((m : ℝ) + 1) / m) • frameReg z k

/-- **The recovered simplex is regular**: for `m + 1` spanning vectors with sum zero, the
vectors `frameRegU z` are unit vectors with pairwise inner products `-1/m`. -/
theorem inner_frameRegU [DecidableEq κ] (hm : 1 ≤ m) (hκ : Fintype.card κ = m + 1)
    {z : κ → Eu m} (hsum : ∑ k, z k = 0) (hz : Spans z) (k l : κ) :
    ⟪frameRegU z k, frameRegU z l⟫ = if k = l then 1 else -1 / (m : ℝ) := by
  have h := inner_of_tight hκ (sum_frameReg hsum) (frameReg_tight hz) k l
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 ≤ ((m : ℝ) + 1) / m := by positivity
  simp only [frameRegU, real_inner_smul_left, real_inner_smul_right, h, ← mul_assoc,
    Real.mul_self_sqrt hc]
  split_ifs
  · field_simp; ring
  · field_simp; ring

theorem norm_frameRegU [DecidableEq κ] (hm : 1 ≤ m) (hκ : Fintype.card κ = m + 1)
    {z : κ → Eu m} (hsum : ∑ k, z k = 0) (hz : Spans z) (k : κ) : ‖frameRegU z k‖ = 1 := by
  have h := inner_frameRegU hm hκ hsum hz k k
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (frameRegU z k)
  nlinarith

end Unit

/-! ## Continuity -/

section Cont

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
theorem continuous_rowMat : Continuous fun z : κ → Eu m => rowMat z :=
  continuous_matrix fun k i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_apply k)

theorem continuous_frameMat : Continuous fun z : κ → Eu m => frameMat z :=
  continuous_rowMat.matrix_transpose.matrix_mul continuous_rowMat

theorem continuous_sqrt_frameMat : Continuous fun z : κ → Eu m => CFC.sqrt (frameMat z) :=
  continuousOn_sqrt.comp_continuous continuous_frameMat fun z => frameMat_posSemidef z

theorem continuousAt_frameT {z₀ : κ → Eu m} (hz : Spans z₀) :
    ContinuousAt (fun z : κ → Eu m => frameT z) z₀ := by
  have hinv : ContinuousAt Ring.inverse (CFC.sqrt (frameMat z₀)).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (det_sqrt_ne_zero hz)
  exact (continuousAt_matrix_inv _ hinv).comp (x := z₀)
    (f := fun z : κ → Eu m => CFC.sqrt (frameMat z)) continuous_sqrt_frameMat.continuousAt

theorem continuousAt_frameReg {z₀ : κ → Eu m} (hz : Spans z₀) (k : κ) :
    ContinuousAt (fun z : κ → Eu m => frameReg z k) z₀ := by
  have hmv : Continuous fun q : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have h1 : ContinuousAt (fun z : κ → Eu m => frameT z *ᵥ (z k).ofLp) z₀ :=
    hmv.continuousAt.comp (x := z₀) (f := fun z : κ → Eu m => (frameT z, (z k).ofLp))
      ((continuousAt_frameT hz).prodMk
        ((PiLp.continuous_ofLp 2 _).comp (continuous_apply k)).continuousAt)
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp h1

/-- **Continuity of the recovered simplex** at spanning tuples. -/
theorem continuousAt_frameRegU {z₀ : κ → Eu m} (hz : Spans z₀) :
    ContinuousAt (fun z : κ → Eu m => frameRegU z) z₀ :=
  continuousAt_pi.mpr fun k =>
    (continuousAt_frameReg hz k).const_smul (Real.sqrt (((m : ℝ) + 1) / m))

end Cont

/-! ## Equivariance -/

section Equiv

variable {κ : Type*} [Fintype κ]

/-- Relabeling the vectors relabels the recovered simplex. -/
theorem frameRegU_comp_equiv {κ' : Type*} [Fintype κ'] (z : κ → Eu m) (σ : κ' ≃ κ) :
    frameRegU (z ∘ σ) = frameRegU z ∘ σ := by
  funext k
  simp only [frameRegU, frameReg, frameT, frameMat_comp_equiv, Function.comp_apply]

/-- The matrix of a linear isometry in the standard basis. -/
def isoMat (L : Eu m →ₗᵢ[ℝ] Eu m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => L (EuclideanSpace.single j 1) i

theorem isoMat_mulVec (L : Eu m →ₗᵢ[ℝ] Eu m) (u : Eu m) : isoMat L *ᵥ u.ofLp = (L u).ofLp := by
  have hu : u = ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
    refine vec_injective ?_
    funext i
    simp [WithLp.ofLp_sum, Pi.single_apply]
  funext i
  conv_rhs => rw [hu]
  simp [map_sum, map_smul, mulVec, dotProduct, isoMat, WithLp.ofLp_sum, mul_comm]

theorem isoMat_transpose_mul (L : Eu m →ₗᵢ[ℝ] Eu m) : (isoMat L)ᵀ * isoMat L = 1 := by
  ext i j
  have h := L.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  rw [inner_eq_sum, EuclideanSpace.inner_single_left] at h
  simp only [Matrix.mul_apply, transpose_apply, isoMat, of_apply, Matrix.one_apply]
  rw [h]; simp

theorem isoMat_mul_transpose (L : Eu m →ₗᵢ[ℝ] Eu m) : isoMat L * (isoMat L)ᵀ = 1 :=
  mul_eq_one_comm.mp (isoMat_transpose_mul L)

omit [Fintype κ] in
theorem rowMat_iso (L : Eu m →ₗᵢ[ℝ] Eu m) (z : κ → Eu m) :
    rowMat (fun k => L (z k)) = rowMat z * (isoMat L)ᵀ := by
  ext k i
  have h := congrFun (isoMat_mulVec L (z k)) i
  simp only [mulVec, dotProduct] at h
  simp only [rowMat, of_apply, Matrix.mul_apply, transpose_apply]
  rw [← h]
  exact sum_congr rfl fun j _ => by simp [isoMat, mul_comm]

theorem frameMat_iso (L : Eu m →ₗᵢ[ℝ] Eu m) (z : κ → Eu m) :
    frameMat (fun k => L (z k)) = isoMat L * frameMat z * (isoMat L)ᵀ := by
  rw [frameMat, rowMat_iso, transpose_mul, transpose_transpose, frameMat, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem sqrt_frameMat_iso (L : Eu m →ₗᵢ[ℝ] Eu m) (z : κ → Eu m) :
    CFC.sqrt (frameMat fun k => L (z k)) =
      isoMat L * CFC.sqrt (frameMat z) * (isoMat L)ᵀ := by
  set Q := isoMat L
  set R := CFC.sqrt (frameMat z)
  have hpsd : (Q * R * Qᵀ).PosSemidef := by
    have := (sqrt_frameMat_posSemidef z).mul_mul_conjTranspose_same Q
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine (CFC.sqrt_eq_iff _ _ (frameMat_posSemidef _).nonneg hpsd.nonneg).mpr ?_
  rw [frameMat_iso, ← sqrt_mul_sqrt_frameMat z]
  change Q * R * Qᵀ * (Q * R * Qᵀ) = Q * (R * R) * Qᵀ
  have hQ : Qᵀ * Q = 1 := isoMat_transpose_mul L
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

theorem frameT_iso (L : Eu m →ₗᵢ[ℝ] Eu m) {z : κ → Eu m} (hz : Spans z) :
    frameT (fun k => L (z k)) = isoMat L * frameT z * (isoMat L)ᵀ := by
  have hu : _root_.IsUnit (CFC.sqrt (frameMat z)).det :=
    isUnit_iff_ne_zero.mpr (det_sqrt_ne_zero hz)
  rw [frameT, sqrt_frameMat_iso]
  refine inv_eq_right_inv ?_
  set Q := isoMat L
  set R := CFC.sqrt (frameMat z)
  have hQ : Qᵀ * Q = 1 := isoMat_transpose_mul L
  change Q * R * Qᵀ * (Q * R⁻¹ * Qᵀ) = 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc R, mul_nonsing_inv _ hu,
    Matrix.one_mul, isoMat_mul_transpose]

/-- **Orthogonal equivariance**: `frameRegU (L ∘ z) = L ∘ frameRegU z` for a linear isometry `L`. -/
theorem frameRegU_iso (L : Eu m →ₗᵢ[ℝ] Eu m) {z : κ → Eu m} (hz : Spans z) (k : κ) :
    frameRegU (fun k => L (z k)) k = L (frameRegU z k) := by
  rw [frameRegU, frameRegU, map_smul]
  congr 1
  refine vec_injective ?_
  simp only [frameReg]
  change frameT (fun k => L (z k)) *ᵥ (L (z k)).ofLp =
    (L (WithLp.toLp 2 (frameT z *ᵥ (z k).ofLp))).ofLp
  rw [← isoMat_mulVec, ← isoMat_mulVec, frameT_iso L hz, mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, isoMat_transpose_mul, Matrix.mul_one]

omit [Fintype κ] in
/-- A linear isometry preserves spanning. -/
theorem Spans.iso (L : Eu m →ₗᵢ[ℝ] Eu m) {z : κ → Eu m} (hz : Spans z) :
    Spans fun k => L (z k) := by
  intro u hu
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective
  obtain ⟨v, rfl⟩ := hsurj u
  have : v = 0 := hz v fun k => by rw [← L.inner_map_map]; exact hu k
  rw [this, map_zero]

/-- **A regular simplex is fixed**: if the `zₖ` satisfy the tight frame identity of an inscribed
regular simplex, `∑ₖ ⟪zₖ, u⟫ zₖ = (1 + 1/m) u`, then `frameRegU z = z`. -/
theorem frameRegU_eq_self (hm : 1 ≤ m) {z : κ → Eu m}
    (ht : ∀ u, ∑ k, ⟪z k, u⟫ • z k = (1 + 1 / (m : ℝ)) • u) : frameRegU z = z := by
  set c : ℝ := 1 + 1 / (m : ℝ) with hc
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc0 : 0 < c := by positivity
  have hS : frameMat z = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    have h := congrFun (frameMat_mulVec z (WithLp.toLp 2 (Pi.single j 1))) i
    rw [ht] at h
    simpa [mulVec_single, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hR : CFC.sqrt (frameMat z) = Real.sqrt c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hS]
    refine (CFC.sqrt_eq_iff _ _ ?_ ?_).mpr ?_
    · exact (PosSemidef.one.smul hc0.le).nonneg
    · exact (PosSemidef.one.smul (Real.sqrt_nonneg c)).nonneg
    · rw [smul_mul_smul, Matrix.one_mul, Real.mul_self_sqrt hc0.le]
  have hsq : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
  have hT : frameT z = (Real.sqrt c)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [frameT, hR]
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul, Matrix.one_mul, mul_inv_cancel₀ hsq, one_smul]
  have hcm : ((m : ℝ) + 1) / m = c := by rw [hc]; field_simp
  funext k
  simp only [frameRegU, frameReg, hT, hcm]
  refine vec_injective ?_
  simp only [WithLp.ofLp_smul, smul_mulVec, one_mulVec]
  rw [smul_smul, mul_inv_cancel₀ hsq, one_smul]

/-- The tight frame identity of a regular simplex gives spanning. -/
theorem spans_of_tight {z : κ → Eu m} {c : ℝ} (hc : c ≠ 0)
    (ht : ∀ u, ∑ k, ⟪z k, u⟫ • z k = c • u) : Spans z := by
  intro u hu
  have := ht u
  simp only [hu, zero_smul, sum_const_zero] at this
  exact (smul_eq_zero.mp this.symm).resolve_left hc

end Equiv

end SphericalRips.Law

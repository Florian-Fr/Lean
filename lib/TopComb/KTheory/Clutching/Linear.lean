module

public import TopComb.KTheory.Clutching.Product
public import TopComb.KTheory.Clutching.Riesz
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Linear clutching functions

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2; Atiyah,
*K-Theory*, §2.2. Let `a`, `b` be continuous families of matrices over a compact Hausdorff space
`X` such that `z a(x) + b(x)` is invertible for `|z| = 1`. Then it is invertible on a closed
annulus `r₁ ≤ |z| ≤ r₂` with `r₁ < 1 < r₂`, uniformly in `x`, and its Riesz projection
`Q(x) = (2πi)⁻¹ ∮ (z a + b)⁻¹ a dz` is a continuous family of idempotents. The homotopy
`(z a + s b) Q + (s z a + b) (1 - Q)` joins `z a + b` (`s = 1`) to
`(a Q + b (1 - Q)) (z Q + 1 - Q)` through invertible matrices. Hence the clutching by
`z a + b` has class `[Q] [H] + [1 - Q]`.

The analysis is carried out in the Banach algebra of operators on `ℂ^α`, transported along
`Matrix.toEuclideanCLM`.

* `TopComb.KTheory.exists_pencil_annulus`: the uniform annulus of invertibility;
* `TopComb.KTheory.rieszIdem`: the Riesz projection as an idempotent family on `X`;
* `TopComb.KTheory.exists_toK_clutch_linear`: the class of a linear clutching.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Complex Metric Set

open scoped Real

variable {X : Type} [TopologicalSpace X]
variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Operators on `ℂ^α` form a complete space. -/
theorem completeSpace_euclideanEnd :
    CompleteSpace (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) :=
  FiniteDimensional.completeSpace ℂ _

attribute [local instance] completeSpace_euclideanEnd

/-- The algebra isomorphism between matrices and operators on `ℂ^α`. -/
abbrev matToEnd (α : Type) [Fintype α] [DecidableEq α] :
    Matrix α α ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) :=
  Matrix.toEuclideanCLM

theorem continuous_matToEnd : Continuous (matToEnd α) :=
  LinearMap.continuous_of_finiteDimensional
    (matToEnd α).toAlgEquiv.toLinearEquiv.toLinearMap

theorem continuous_matToEnd_symm : Continuous (matToEnd α).symm :=
  LinearMap.continuous_of_finiteDimensional
    (matToEnd α).symm.toAlgEquiv.toLinearEquiv.toLinearMap

theorem isUnit_matToEnd {M : Matrix α α ℂ} (h : M.det ≠ 0) : IsUnit (matToEnd α M) :=
  ((M.isUnit_iff_isUnit_det).2 (isUnit_iff_ne_zero.2 h)).map (matToEnd α)

/-- A matrix whose operator is not a left zero divisor is invertible. -/
theorem det_ne_zero_of_matToEnd (M : Matrix α α ℂ)
    (h : ∀ u, matToEnd α M * u = 0 → u = 0) : M.det ≠ 0 := by
  intro hM
  obtain ⟨v, hv, hMv⟩ := (exists_mulVec_eq_zero_iff (M := M)).2 hM
  let U : Matrix α α ℂ := Matrix.of fun i _ => v i
  have hU : M * U = 0 := by
    ext i j
    have := congrFun hMv i
    simpa [U, Matrix.mul_apply, mulVec, dotProduct] using this
  have hU0 : matToEnd α U = 0 := h _ (by rw [← map_mul, hU, map_zero])
  apply hv
  ext i
  have := congrFun (congrFun ((matToEnd α).injective (hU0.trans (map_zero _).symm)) i) i
  simpa [U] using this

theorem matToEnd_pencil (a b : Matrix α α ℂ) (z : ℂ) :
    matToEnd α (z • a + b) = z • matToEnd α a + matToEnd α b := by
  rw [map_add, map_smul]

variable [CompactSpace X] [T2Space X]

omit [T2Space X] in
/-- **The uniform annulus of invertibility.** -/
theorem exists_pencil_annulus (a b : C(X, Matrix α α ℂ))
    (hP : ∀ x (z : Circle), ((z : ℂ) • a x + b x).det ≠ 0) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧ 1 < r₂ ∧
      ∀ x (w : ℂ), r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → (w • a x + b x).det ≠ 0 := by
  let f : X × ℂ → ℂ := fun q => (q.2 • a q.1 + b q.1).det
  have hf : Continuous f := by
    refine Continuous.matrix_det ?_
    exact (continuous_snd.smul (a.continuous.comp continuous_fst)).add
      (b.continuous.comp continuous_fst)
  have hsub : (univ : Set X) ×ˢ sphere (0 : ℂ) 1 ⊆ f ⁻¹' {0}ᶜ := by
    rintro ⟨x, w⟩ ⟨-, hw⟩
    exact hP x ⟨w, hw⟩
  obtain ⟨u, v, -, hv, hsu, hsv, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_sphere (0 : ℂ) 1) (isOpen_compl_singleton.preimage hf) hsub
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hv hsv
  set δ' := min δ (1 / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by norm_num)
  refine ⟨1 - δ', 1 + δ', by linarith [min_le_right δ (1 / 2)], by linarith, by linarith,
    fun x w h₁ h₂ => ?_⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at h₁
    linarith [min_le_right δ (1 / 2)]
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
  have hmem : w ∈ cthickening δ (sphere (0 : ℂ) 1) := by
    refine mem_cthickening_of_dist_le w ((‖w‖ : ℂ)⁻¹ * w) δ _ ?_ ?_
    · simp [hw0]
    · rw [dist_eq_norm]
      have : w - (‖w‖ : ℂ)⁻¹ * w = ((‖w‖ : ℂ) - 1) * ((‖w‖ : ℂ)⁻¹ * w) := by
        field_simp
      rw [this, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
        (norm_nonneg w), inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0), mul_one]
      have : ‖((‖w‖ : ℂ) - 1)‖ = |‖w‖ - 1| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [this, abs_le]
      constructor <;> linarith [min_le_left δ (1 / 2)]
  have hx : (x, w) ∈ f ⁻¹' {0}ᶜ := huv (Set.mk_mem_prod (hsu (mem_univ x)) (hδv hmem))
  simpa [f] using hx

omit [CompactSpace X] [T2Space X] in
/-- The pencil `z a(x) + b(x)` of operators is invertible on the annulus. -/
theorem pencilUnitOn_matToEnd {a b : C(X, Matrix α α ℂ)} {r₁ r₂ : ℝ}
    (h : ∀ x (w : ℂ), r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → (w • a x + b x).det ≠ 0) (x : X) :
    PencilUnitOn (matToEnd α (a x)) (matToEnd α (b x)) r₁ r₂ := fun w h₁ h₂ => by
  rw [← matToEnd_pencil]
  exact isUnit_matToEnd (h x w h₁ h₂)

/-- The Riesz projection of a family of pencils, as matrices. -/
def rieszMat (a b : C(X, Matrix α α ℂ)) (x : X) : Matrix α α ℂ :=
  (matToEnd α).symm (rieszProj (matToEnd α (a x)) (matToEnd α (b x)) 1)

omit [CompactSpace X] [T2Space X] in
theorem continuous_rieszMat (a b : C(X, Matrix α α ℂ))
    (hP : ∀ x (z : Circle), ((z : ℂ) • a x + b x).det ≠ 0) : Continuous (rieszMat a b) := by
  have hA : Continuous fun x => matToEnd α (a x) := continuous_matToEnd.comp a.continuous
  have hB : Continuous fun x => matToEnd α (b x) := continuous_matToEnd.comp b.continuous
  let F : X → ℝ → (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) := fun x θ =>
    deriv (circleMap 0 1) θ • (pencilInv (matToEnd α (a x)) (matToEnd α (b x))
      (circleMap 0 1 θ) * matToEnd α (a x))
  have hF : Continuous (Function.uncurry F) := by
    have hd : Continuous fun q : X × ℝ => deriv (circleMap 0 1) q.2 :=
      (((continuous_circleMap 0 1).comp continuous_snd).mul continuous_const).congr
        fun q => (deriv_circleMap 0 1 q.2).symm
    refine Continuous.smul hd (Continuous.mul ?_ (hA.comp continuous_fst))
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hu : IsUnit (circleMap 0 1 q.2 • matToEnd α (a q.1) + matToEnd α (b q.1)) := by
      rw [← matToEnd_pencil]
      refine isUnit_matToEnd (hP q.1 ⟨circleMap 0 1 q.2, ?_⟩)
      simp [Submonoid.unitSphere, norm_circleMap_zero]
    refine (NormedRing.inverse_continuousAt hu.unit).comp_of_eq ?_ hu.unit_spec.symm
    exact (((continuous_circleMap 0 1).comp continuous_snd).smul (hA.comp continuous_fst)).add
      (hB.comp continuous_fst) |>.continuousAt
  have hint : Continuous fun x => ∫ θ in (0 : ℝ)..2 * π, F x θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  exact continuous_matToEnd_symm.comp (hint.const_smul ((2 * π * I)⁻¹ : ℂ))

omit [CompactSpace X] [T2Space X] in
theorem rieszMat_mul_self (a b : C(X, Matrix α α ℂ)) {r₁ r₂ : ℝ} (h₀ : 0 < r₁) (h₁ : r₁ < 1)
    (h₂ : 1 < r₂) (h : ∀ x (w : ℂ), r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → (w • a x + b x).det ≠ 0) (x : X) :
    rieszMat a b x * rieszMat a b x = rieszMat a b x := by
  have hP := pencilUnitOn_matToEnd h x
  have hQ1 := (rieszProj_eq_of_le hP h₀ le_rfl h₁.le h₂.le).symm
  have hQ2 := rieszProj_eq_of_le hP h₀ h₁.le h₂.le le_rfl
  have := rieszProj_mul_rieszProj hP h₀ (h₁.trans h₂)
  rw [hQ1, hQ2] at this
  rw [rieszMat, ← map_mul, this]

omit [T2Space X] in
/-- **The Riesz projection** `Q(x) = (2πi)⁻¹ ∮_{|z| = 1} (z a(x) + b(x))⁻¹ a(x) dz` as an
idempotent family. -/
def rieszIdem (a b : C(X, Matrix α α ℂ))
    (hP : ∀ x (z : Circle), ((z : ℂ) • a x + b x).det ≠ 0) : IdemFamily X α :=
  ⟨⟨rieszMat a b, continuous_rieszMat a b hP⟩, fun x => by
    obtain ⟨r₁, r₂, h₀, h₁, h₂, h⟩ := exists_pencil_annulus a b hP
    exact rieszMat_mul_self a b h₀ h₁ h₂ h x⟩

omit [T2Space X] in
theorem matToEnd_rieszIdem (a b : C(X, Matrix α α ℂ))
    (hP : ∀ x (z : Circle), ((z : ℂ) • a x + b x).det ≠ 0) (x : X) :
    matToEnd α (rieszIdem a b hP x) = rieszProj (matToEnd α (a x)) (matToEnd α (b x)) 1 :=
  StarAlgEquiv.apply_symm_apply _ _

/-- **The class of a linear clutching** (Atiyah–Bott): if `z a + b` is invertible on the unit
circle, its clutching has class `[Q] [H] + [1 - Q]` for the Riesz projection `Q`. -/
theorem exists_toK_clutch_linear (a b : C(X, Matrix α α ℂ))
    (hP : ∀ x (z : Circle), ((z : ℂ) • a x + b x).det ≠ 0) (G : C(X × Circle, Matrix α α ℂ))
    (hG : ∀ p, (G p).det ≠ 0) (hGeq : ∀ p, G p = (p.2 : ℂ) • a p.1 + b p.1) :
    ∃ Q : IdemFamily X α, (clutch G hG).idem.toK =
      pull ⟨Prod.fst, continuous_fst⟩ Q.toK * bottK X +
        pull ⟨Prod.fst, continuous_fst⟩ Q.compl.toK := by
  obtain ⟨r₁, r₂, h₀, h₁, h₂, h⟩ := exists_pencil_annulus a b hP
  set Q := rieszIdem a b hP with hQdef
  refine ⟨Q, ?_⟩
  have hQc : Continuous fun x => Q x := Q.continuous
  have hQQ : ∀ x, Q x * Q x = Q x := Q.mul_self
  have ha := a.continuous
  have hb := b.continuous
  -- the homotopy `(z a + s b) Q + (s z a + b) (1 - Q)`
  let H : C(unitInterval × X × Circle, Matrix α α ℂ) :=
    ⟨fun q => ((q.2.2 : ℂ) • a q.2.1 + ((q.1 : ℝ) : ℂ) • b q.2.1) * Q q.2.1 +
      ((((q.1 : ℝ) : ℂ) * q.2.2) • a q.2.1 + b q.2.1) * (1 - Q q.2.1), by fun_prop⟩
  have hφQ : ∀ x, matToEnd α (Q.toFun x) =
      rieszProj (matToEnd α (a x)) (matToEnd α (b x)) 1 := fun x => matToEnd_rieszIdem a b hP x
  have hH : ∀ q, (H q).det ≠ 0 := fun q => by
    refine det_ne_zero_of_matToEnd _ fun u hu => ?_
    have hφ : matToEnd α (H q) = rieszHomotopy (matToEnd α (a q.2.1)) (matToEnd α (b q.2.1))
        ((q.1 : ℝ) : ℂ) (q.2.2 : ℂ) := by
      simp only [H, ContinuousMap.coe_mk, rieszHomotopy, map_add, map_mul, map_smul, map_sub,
        map_one, hφQ]
    rw [hφ] at hu
    exact rieszHomotopy_eq_zero (pencilUnitOn_matToEnd h q.2.1) h₀ h₁ h₂ q.1.2.1 q.1.2.2
      (Circle.norm_coe _) hu
  have hhom := clutch_homotopic H hH (fun p => hH _) (fun p => hH _)
  have e1 : H.comp ⟨fun p => (1, p), by fun_prop⟩ = G := by
    ext1 p
    change ((p.2 : ℂ) • a p.1 + (((1 : unitInterval) : ℝ) : ℂ) • b p.1) * Q p.1 +
      (((((1 : unitInterval) : ℝ) : ℂ) * p.2) • a p.1 + b p.1) * (1 - Q p.1) = G p
    rw [hGeq, Set.Icc.coe_one, Complex.ofReal_one, one_smul, one_mul, ← mul_add,
      add_sub_cancel, mul_one]
  -- the endpoint `(a Q + b (1 - Q)) (z Q + 1 - Q)`
  let C : C(X, Matrix α α ℂ) := ⟨fun x => a x * Q x + b x * (1 - Q x), by fun_prop⟩
  have e0 : ∀ p, H (0, p) = C p.1 * projLoop Q p := fun p => by
    change ((p.2 : ℂ) • a p.1 + (((0 : unitInterval) : ℝ) : ℂ) • b p.1) * Q p.1 +
      (((((0 : unitInterval) : ℝ) : ℂ) * p.2) • a p.1 + b p.1) * (1 - Q p.1) =
      (a p.1 * Q p.1 + b p.1 * (1 - Q p.1)) * projLoop Q p
    rw [projLoop_apply, Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, add_zero, zero_mul,
      zero_smul, zero_add, add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
      Matrix.mul_assoc, hQQ, Matrix.mul_assoc, mul_one_sub_self (hQQ _), Matrix.mul_zero,
      add_zero, Matrix.mul_assoc, one_sub_self_mul (hQQ _), Matrix.mul_zero, smul_zero, zero_add,
      Matrix.mul_assoc, one_sub_mul_one_sub_of_idem (hQQ _), smul_mul_assoc]
  have hC : ∀ x, (C x).det ≠ 0 := fun x => by
    have := hH (0, x, 1)
    rwa [e0, projLoop_apply, Circle.coe_one, one_smul, add_sub_cancel, Matrix.mul_one] at this
  rw [clutch_congr e1.symm hG (fun p => hH _), ← hhom.toK_eq,
    toK_clutch_constMul C hC (projLoop Q) _ (ClutchPath.const Q).twistFun_det_ne_zero
      (fun p => hH _) e0, toK_clutch_projLoop]

end TopComb.KTheory

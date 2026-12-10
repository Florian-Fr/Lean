module

public import AdmissiblePrescribable.PLApprox.Generic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

/-!
# Semicontinuity of kernel dimension (Core Lemma, genericity)

`exists_open_dense_finrank_ker_le`: if the entries of `F v` are affine in `v` and continuous, and
`dim ker F v₁ ≤ κ` at one point, then `dim ker F v ≤ κ` on an open dense set.

Proof: stack `F v` with a constant matrix `C` whose rows are a basis of `ker F v₁`; the stacked
matrix `G v` is injective at `v₁`, hence (Gram trick and `dense_det_ne_zero`, as in
`PLApprox/Generic.lean`) on an open dense set, and there `C` is injective on `ker F v`.
-/

noncomputable section

open Finset Module Matrix

namespace AdmissiblePrescribable

namespace CoreLemma

/-- The matrix `F` stacked on top of the constant matrix `C`. -/
def stack {m n k : Type*} (F : Matrix m n ℝ) (C : Matrix k n ℝ) : Matrix (m ⊕ k) n ℝ :=
  Matrix.of fun i c => Sum.elim (fun a => F a c) (fun b => C b c) i

theorem stack_mulVec {m n k : Type*} [Fintype n] (F : Matrix m n ℝ) (C : Matrix k n ℝ)
    (c : n → ℝ) (i : m ⊕ k) :
    (stack F C *ᵥ c) i = Sum.elim (fun a => (F *ᵥ c) a) (fun b => (C *ᵥ c) b) i := by
  rcases i with a | b <;> rfl

/-- **Semicontinuity of the kernel dimension** for matrices with affine entries. -/
theorem exists_open_dense_finrank_ker_le {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [ContinuousAdd V] [ContinuousSMul ℝ V] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (F : V → Matrix m n ℝ)
    (hF : ∀ y₀ y₁ : V, ∀ τ : ℝ, ∀ i j,
      F (y₀ + τ • (y₁ - y₀)) i j = F y₀ i j + τ * (F y₁ i j - F y₀ i j))
    (hc : Continuous F) {v₁ : V} {κ : ℕ}
    (h₁ : finrank ℝ ↥(LinearMap.ker (F v₁).mulVecLin) ≤ κ) :
    ∃ O : Set V, IsOpen O ∧ Dense O ∧
      ∀ v ∈ O, finrank ℝ ↥(LinearMap.ker (F v).mulVecLin) ≤ κ := by
  classical
  set K := LinearMap.ker (F v₁).mulVecLin
  let b := Module.finBasis ℝ K
  let C : Matrix (Fin (finrank ℝ K)) n ℝ := Matrix.of fun i c => (b i : n → ℝ) c
  let G : V → Matrix (m ⊕ Fin (finrank ℝ K)) n ℝ := fun v => stack (F v) C
  -- injectivity of `G v` from a nonzero Gram-type determinant
  have hinj : ∀ v, ((G v₁).transpose * G v).det ≠ 0 →
      ∀ c, F v *ᵥ c = 0 → C *ᵥ c = 0 → c = 0 := by
    intro v hv c hF0 hC0
    by_contra hne
    apply hv
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hne, ?_⟩
    rw [← Matrix.mulVec_mulVec]
    have : G v *ᵥ c = 0 := by
      funext i
      rw [stack_mulVec]
      rcases i with a | k
      · exact congrFun hF0 a
      · exact congrFun hC0 k
    rw [this, Matrix.mulVec_zero]
  -- at `v₁` the stacked matrix is injective
  have hG₁ : ((G v₁).transpose * G v₁).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hGc : G v₁ *ᵥ c = 0 := by
      have : c ⬝ᵥ (((G v₁).transpose * G v₁) *ᵥ c) = 0 := by rw [hMc, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
      exact dotProduct_self_eq_zero.1 this
    have hF0 : F v₁ *ᵥ c = 0 := funext fun a => by
      have := congrFun hGc (Sum.inl a)
      rwa [stack_mulVec] at this
    have hC0 : C *ᵥ c = 0 := funext fun k => by
      have := congrFun hGc (Sum.inr k)
      rwa [stack_mulVec] at this
    apply hc0
    have hcK : c ∈ K := by
      rw [LinearMap.mem_ker]
      exact hF0
    -- `c` is orthogonal to the basis of `K` and lies in `K`
    have horth : ∀ i, (b i : n → ℝ) ⬝ᵥ c = 0 := fun i => congrFun hC0 i
    have hrepr := b.sum_repr ⟨c, hcK⟩
    have hcc : c ⬝ᵥ c = 0 := by
      have e1 : c = ∑ i, (b.repr ⟨c, hcK⟩ i) • (b i : n → ℝ) := by
        have := congrArg Subtype.val hrepr
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      nth_rewrite 1 [e1]
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, horth i, smul_zero]
    exact dotProduct_self_eq_zero.1 hcc
  refine ⟨{v | ((G v₁).transpose * G v).det ≠ 0}, ?_, ?_, ?_⟩
  · have hG : Continuous G := by
      refine continuous_pi fun i => continuous_pi fun c => ?_
      rcases i with a | k
      · exact (continuous_apply c).comp ((continuous_apply a).comp hc)
      · exact continuous_const
    exact isOpen_ne_fun ((continuous_const.matrix_mul hG).matrix_det) continuous_const
  · refine PLApprox.dense_det_ne_zero (fun v => (G v₁).transpose * G v)
      (fun y₀ y₂ τ i j => ?_) hG₁
    have hG : ∀ a c, G (y₀ + τ • (y₂ - y₀)) a c = G y₀ a c + τ * (G y₂ a c - G y₀ a c) := by
      intro a c
      rcases a with a | k
      · exact hF y₀ y₂ τ a c
      · simp [G, stack]
    simp only [Matrix.mul_apply, hG]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  · intro v hv
    let φ : ↥(LinearMap.ker (F v).mulVecLin) →ₗ[ℝ] (Fin (finrank ℝ K) → ℝ) :=
      C.mulVecLin.comp (Submodule.subtype _)
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨c, hc⟩ h0
      have hF0 : F v *ᵥ c = 0 := by
        rw [LinearMap.mem_ker] at hc
        exact hc
      exact Subtype.ext (hinj v hv c hF0 h0)
    have := LinearMap.finrank_le_finrank_of_injective hφ
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    exact this.trans h₁

end CoreLemma

end AdmissiblePrescribable

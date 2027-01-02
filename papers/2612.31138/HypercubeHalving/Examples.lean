module

public import HypercubeHalving.NorthFacing

/-!
# Two examples for Lemma 1 of arXiv:2612.31138

* `lemma_1_invariance_needed`: for `d ≥ 1` the determinant gives a continuous map from the
  north-facing frames to `ℝ^d` that is odd in `v₀` and has no zero. It changes its sign also with
  `v₁, …, v_d`.
* `lemma_1_index_sharp`: for `d ≥ 2` and `q₀ = (1, 0, …, 0)` the map `(⟪v₀, N⟫, ⟪v₀, q₀⟫, 0, …, 0)`
  is odd in `v₀` and invariant under the signs of `v₁, …, v_d`, and none of its zeros `p` satisfies
  `q₀ ∈ span {p_d, p₀}`. By `lemma_1` there is a zero with `q₀ ∈ span {p_d, p₀, p₁}`.
-/

@[expose] public section

noncomputable section

open Set
open TopComb
open scoped Matrix

namespace HypercubeHalving

variable {d : ℕ}

theorem continuous_coord (i j : Fin (d + 1)) :
    Continuous fun p : northFacing d => p.1.vec i j :=
  (continuous_apply j).comp ((continuous_apply i).comp
    ((Z2.Stiefel.continuous_vec _ _).comp continuous_subtype_val))

/-- **Invariance in Lemma 1.** For `d ≥ 1` there is a continuous map from the north-facing frames of
`ℝ^{d+1}` to `ℝ^d` that is odd in `v₀` and has no zero. The invariance under the signs of
`v₁, …, v_d` is therefore needed in `lemma_1`. -/
theorem lemma_1_invariance_needed (hd : 1 ≤ d) : ∃ f : northFacing d → Fin d → ℝ,
    Continuous f ∧ (∀ p, f (negAt 0 p) = -f p) ∧ ∀ p, f p ≠ 0 := by
  refine ⟨fun p _ => (Matrix.of p.1.vec).det, continuous_pi fun _ => ?_, fun p => ?_,
    fun p h => ?_⟩
  · exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => continuous_coord i j)
  · funext _
    change (Matrix.of (p.1.negAt 0).vec).det = -(Matrix.of p.1.vec).det
    have h : Matrix.of (p.1.negAt 0).vec =
        (Matrix.of p.1.vec).updateRow 0 ((-1 : ℝ) • Matrix.of p.1.vec 0) := by
      ext i j
      rw [Matrix.of_apply, Z2.Stiefel.vec_negAt, neg_one_smul]
      rfl
    rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]
  · have h1 : Matrix.of p.1.vec * (Matrix.of p.1.vec)ᵀ = 1 := by
      ext i j
      rw [Matrix.mul_apply', Matrix.one_apply, ← vec_dotProduct_vec p.1 i j]
      rfl
    have h2 := congrArg Matrix.det h1
    have h0 : (Matrix.of p.1.vec).det = 0 := congrFun h ⟨0, hd⟩
    rw [Matrix.det_mul, h0] at h2
    simp at h2

/-- **The indices in Lemma 1.** For `d ≥ 2` there are a vector `q₀ ∈ ℝ^{d+1}` and a continuous map
from the north-facing frames of `ℝ^{d+1}` to `ℝ^d` that is odd in `v₀` and invariant under the
signs of `v₁, …, v_d`, and that has no zero `p` with `q₀ ∈ span {p_d, p₀}`. -/
theorem lemma_1_index_sharp (hd : 2 ≤ d) : ∃ (q₀ : Fin (d + 1) → ℝ) (f : northFacing d → Fin d → ℝ),
    Continuous f ∧ (∀ p, f (negAt 0 p) = -f p) ∧ (∀ p, ∀ i ≠ 0, f (negAt i p) = f p) ∧
      ∀ p, f p = 0 → q₀ ∉ Submodule.span ℝ {p.1.vec (Fin.last d), p.1.vec 0} := by
  have hlast : Fin.last d ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this; omega
  refine ⟨Pi.single 0 1, fun p l => if (l : ℕ) = 0 then p.1.vec 0 (Fin.last d) else
    if (l : ℕ) = 1 then p.1.vec 0 0 else 0, ?_, fun p => ?_, fun p i hi => ?_, fun p hp hq => ?_⟩
  · refine continuous_pi fun l => ?_
    by_cases h0 : (l : ℕ) = 0
    · simpa only [h0, ↓reduceIte] using continuous_coord _ _
    · by_cases h1 : (l : ℕ) = 1
      · simpa only [h1, one_ne_zero, ↓reduceIte] using continuous_coord _ _
      · simpa only [h0, h1, ↓reduceIte] using continuous_const
  · funext l
    have h : (negAt 0 p).1.vec 0 = -p.1.vec 0 := Z2.Stiefel.negAt_vec_self _ _
    simp only [h, Pi.neg_apply]
    split_ifs <;> simp
  · funext l
    have h : (negAt i p).1.vec 0 = p.1.vec 0 := Z2.Stiefel.negAt_vec_of_ne _ hi.symm
    simp only [h]
  · have h0 : p.1.vec 0 (Fin.last d) = 0 := by simpa using congrFun hp ⟨0, by omega⟩
    have h1 : p.1.vec 0 0 = 0 := by simpa using congrFun hp ⟨1, by omega⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 p.2
    obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.1 hq
    have e1 := congrFun hab (Fin.last d)
    have e2 := congrFun hab 0
    have e3 := congrFun hab' 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, mul_zero, zero_add, north,
      Pi.single_eq_same, Pi.single_eq_of_ne hlast.symm, add_zero] at e1 e2 e3
    rcases mul_eq_zero.1 e2 with h | h
    · rw [h, zero_mul] at e1; exact zero_ne_one e1
    · rw [h, mul_zero] at e3; exact zero_ne_one e3

end HypercubeHalving

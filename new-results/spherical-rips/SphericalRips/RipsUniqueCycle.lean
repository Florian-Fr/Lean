import SphericalRips.RipsLift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The cycle block of the critical configuration (Proposition `prop:pentstress`, final steps)

This module contains the two linear-algebra inputs of the uniqueness of the critical pentagon
configuration `X^*_d` (manuscript, Proposition `prop:pentstress`, paragraphs "The cycle
block" and "The value of α", and the closing sentence "A Gram matrix determines a configuration
up to orthogonal motion").

* `cycle_block_golden`: five vectors `V₀, …, V₄` of common squared norm `N > 0` in a subspace of
  dimension at most three, with `⟪Vₖ, V_{k+2}⟫ = 0` (indices mod 5), positive cycle entries
  `⟪Vₖ, V_{k+1}⟫ > 0`, and a vector `H` with `⟪H, Vₖ⟫ = β ≠ 0` for all `k`, have all cycle
  entries equal to `g N`, `g = (√5 - 1)/2`. (In the manuscript: the Gram matrix `B_C` of the
  five-cycle block has rank three, the all-ones vector in its column space, and then all cycle
  entries equal `(√5-1)/2`.) The manuscript computes in explicit coordinates; here we use the
  orthogonal triple `V_j, V_{j+1}, V_{j+3}`, which is a basis, and obtain the two relations
  `N s_{j+1} + (N + s_j) s_{j+2} = N (N + s_j)` and its reflection, which force `s_j = s_{j+2}`.
* `exists_linearIsometryEquiv_of_inner_eq`: two families in `ℝ^m` with the same Gram matrix
  differ by a linear isometry of `ℝ^m`.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace SphericalRips

/-- The golden ratio conjugate `g = (√5 - 1)/2`, the root of `g² + g = 1` in `(0, 1)`. -/
def goldG : ℝ := (√5 - 1) / 2

theorem goldG_sq_add : goldG ^ 2 + goldG = 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold goldG; nlinarith

theorem goldG_pos : 0 < goldG := by
  have : (1 : ℝ) < √5 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold goldG; linarith

theorem one_add_two_goldG : 1 + 2 * goldG = √5 := by unfold goldG; ring

section Cycle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hypotheses on a weighted five-cycle block (with common squared norm `N`). -/
structure CycleBlock (V : Fin 5 → E) (N : ℝ) : Prop where
  norm : ∀ k, ⟪V k, V k⟫ = N
  orth : ∀ k, ⟪V k, V (k + 2)⟫ = 0
  pos : ∀ k, 0 < ⟪V k, V (k + 1)⟫

/-- Rotating the labels of a cycle block. -/
theorem CycleBlock.rotate {V : Fin 5 → E} {N : ℝ} (h : CycleBlock V N) (j : Fin 5) :
    CycleBlock (fun k => V (k + j)) N where
  norm k := h.norm _
  orth k := by simpa [add_right_comm] using h.orth (k + j)
  pos k := by simpa [add_right_comm] using h.pos (k + j)

theorem inner_swap_sym (V : Fin 5 → E) (k l : Fin 5) : ⟪V k, V l⟫ = ⟪V l, V k⟫ :=
  real_inner_comm _ _

/-- The entries `⟪V_j, V_{j+3}⟫` also vanish. -/
theorem CycleBlock.orth3 {V : Fin 5 → E} {N : ℝ} (h : CycleBlock V N) (k : Fin 5) :
    ⟪V k, V (k + 3)⟫ = 0 := by
  have := h.orth (k + 3)
  rw [real_inner_comm] at this
  simpa [add_assoc, show (3 : Fin 5) + 2 = 0 from rfl] using this

/-- Cycle entries are smaller than the squared norm. -/
theorem CycleBlock.lt_norm {V : Fin 5 → E} {N : ℝ} (h : CycleBlock V N) (k : Fin 5) :
    ⟪V k, V (k + 1)⟫ < N := by
  have hsq := real_inner_self_nonneg (x := V k - V (k + 1))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.norm, h.norm,
    real_inner_comm (V k)] at hsq
  rcases lt_or_eq_of_le hsq with hlt | heq
  · linarith
  · exfalso
    have h0 : ⟪V k - V (k + 1), V k - V (k + 1)⟫ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h.norm, h.norm,
        real_inner_comm (V k)]; linarith
    have hv : V k = V (k + 1) := sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have h1 := h.pos (k + 1)
    rw [← hv, show k + 1 + 1 = k + 2 by rw [add_assoc]; rfl, h.orth] at h1
    exact lt_irrefl _ h1

/-- The orthogonal triple `V₀, V₁, V₃` is linearly independent. -/
theorem CycleBlock.linearIndependent_triple {V : Fin 5 → E} {N : ℝ} (h : CycleBlock V N)
    (hN : 0 < N) : LinearIndependent ℝ ![V 0, V 1, V 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have f30 : ⟪V 3, V 0⟫ = 0 := by rw [real_inner_comm]; simpa using h.orth3 0
  have f31 : ⟪V 3, V 1⟫ = 0 := by rw [real_inner_comm]; simpa using h.orth 1
  have f03 : ⟪V 0, V 3⟫ = 0 := by simpa using h.orth3 0
  have f13 : ⟪V 1, V 3⟫ = 0 := by simpa using h.orth 1
  have f10 : ⟪V 1, V 0⟫ = ⟪V 0, V 1⟫ := real_inner_comm _ _
  have e01 := h.pos 0
  have e01' := h.lt_norm 0
  simp only [zero_add] at e01 e01'
  have i3 := congrArg (fun v => ⟪v, V 3⟫) hg
  have i0 := congrArg (fun v => ⟪v, V 0⟫) hg
  have i1 := congrArg (fun v => ⟪v, V 1⟫) hg
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, h.norm, f30, f31, f03,
    f13, f10] at i3 i0 i1
  have g2 : g 2 = 0 := by
    have : g 2 * N = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith
  have g0 : g 0 = 0 := by
    have : g 0 * (N ^ 2 - ⟪V 0, V 1⟫ ^ 2) = 0 := by
      linear_combination N * i0 - ⟪V 0, V 1⟫ * i1 + (N * 0 - 0) * g2
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · nlinarith
  have g1 : g 1 = 0 := by
    have : g 1 * N = 0 := by rw [g0] at i1; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith
  intro i; fin_cases i <;> simp [g0, g1, g2]

/-- In a subspace of dimension at most three the orthogonal triple spans. -/
theorem CycleBlock.mem_span_triple [FiniteDimensional ℝ E] {V : Fin 5 → E} {N : ℝ}
    (h : CycleBlock V N) (hN : 0 < N) (K : Submodule ℝ E) (hK : finrank ℝ K ≤ 3)
    (hV : ∀ k, V k ∈ K) (w : E) (hw : w ∈ K) :
    w ∈ Submodule.span ℝ (Set.range ![V 0, V 1, V 3]) := by
  have hli := h.linearIndependent_triple hN
  have hle : Submodule.span ℝ (Set.range ![V 0, V 1, V 3]) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [hV]
  have hfr : finrank ℝ (Submodule.span ℝ (Set.range ![V 0, V 1, V 3])) = 3 := by
    rw [finrank_span_eq_card hli]; simp
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]; exact hw

/-- The triple relation `N s₁ + (N + s₀) s₂ = N (N + s₀)` and its reflection
`N s₄ + (N + s₀) s₃ = N (N + s₀)`, from `V₂, V₄ ∈ span (V₀, V₁, V₃)`. -/
theorem CycleBlock.triple_rel {V : Fin 5 → E} {N β : ℝ} (h : CycleBlock V N) (H : E)
    (hβ : β ≠ 0) (hH : ∀ k, ⟪H, V k⟫ = β)
    (h2 : V 2 ∈ Submodule.span ℝ (Set.range ![V 0, V 1, V 3]))
    (h4 : V 4 ∈ Submodule.span ℝ (Set.range ![V 0, V 1, V 3])) :
    N * ⟪V 1, V 2⟫ + (N + ⟪V 0, V 1⟫) * ⟪V 2, V 3⟫ = N * (N + ⟪V 0, V 1⟫) ∧
      N * ⟪V 4, V 0⟫ + (N + ⟪V 0, V 1⟫) * ⟪V 3, V 4⟫ = N * (N + ⟪V 0, V 1⟫) := by
  have f30 : ⟪V 3, V 0⟫ = 0 := by rw [real_inner_comm]; simpa using h.orth3 0
  have f31 : ⟪V 3, V 1⟫ = 0 := by rw [real_inner_comm]; simpa using h.orth 1
  have f03 : ⟪V 0, V 3⟫ = 0 := by simpa using h.orth3 0
  have f13 : ⟪V 1, V 3⟫ = 0 := by simpa using h.orth 1
  have f10 : ⟪V 1, V 0⟫ = ⟪V 0, V 1⟫ := real_inner_comm _ _
  have f20 : ⟪V 2, V 0⟫ = 0 := by rw [real_inner_comm]; simpa using h.orth 0
  have f21 : ⟪V 2, V 1⟫ = ⟪V 1, V 2⟫ := real_inner_comm _ _
  have f41 : ⟪V 4, V 1⟫ = 0 := by rw [real_inner_comm]; simpa using h.orth3 1
  have f43 : ⟪V 4, V 3⟫ = ⟪V 3, V 4⟫ := real_inner_comm _ _
  constructor
  · rw [Submodule.mem_span_range_iff_exists_fun] at h2
    obtain ⟨c, hc⟩ := h2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
    have a0 := congrArg (fun v => ⟪v, V 0⟫) hc
    have a1 := congrArg (fun v => ⟪v, V 1⟫) hc
    have a3 := congrArg (fun v => ⟪v, V 3⟫) hc
    have aH := congrArg (fun v => ⟪H, v⟫) hc
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      at a0 a1 a3 aH
    rw [hH, hH, hH, hH] at aH
    simp only [h.norm, f30, f31, f03, f13, f10, f20, f21] at a0 a1 a3
    have hsum : c 0 + c 1 + c 2 = 1 := by
      have : (c 0 + c 1 + c 2 - 1) * β = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hβ
    linear_combination (-N) * (a0 + a1) - (N + ⟪V 0, V 1⟫) * a3 + N * (N + ⟪V 0, V 1⟫) * hsum
  · rw [Submodule.mem_span_range_iff_exists_fun] at h4
    obtain ⟨c, hc⟩ := h4
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
    have a0 := congrArg (fun v => ⟪v, V 0⟫) hc
    have a1 := congrArg (fun v => ⟪v, V 1⟫) hc
    have a3 := congrArg (fun v => ⟪v, V 3⟫) hc
    have aH := congrArg (fun v => ⟪H, v⟫) hc
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      at a0 a1 a3 aH
    rw [hH, hH, hH, hH] at aH
    simp only [h.norm, f30, f31, f03, f13, f10, f41, f43] at a0 a1 a3
    have hsum : c 0 + c 1 + c 2 = 1 := by
      have : (c 0 + c 1 + c 2 - 1) * β = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hβ
    linear_combination (-N) * (a0 + a1) - (N + ⟪V 0, V 1⟫) * a3 + N * (N + ⟪V 0, V 1⟫) * hsum

/-- **The cycle block** (Proposition `prop:pentstress`): under the hypotheses above, every
cycle entry equals `g N` with `g = (√5 - 1)/2`. -/
theorem cycle_block_golden [FiniteDimensional ℝ E] {V : Fin 5 → E} {N β : ℝ}
    (h : CycleBlock V N) (hN : 0 < N) (K : Submodule ℝ E) (hK : finrank ℝ K ≤ 3)
    (hV : ∀ k, V k ∈ K) (H : E) (hβ : β ≠ 0) (hH : ∀ k, ⟪H, V k⟫ = β) :
    ∀ k, ⟪V k, V (k + 1)⟫ = goldG * N := by
  set s : Fin 5 → ℝ := fun k => ⟪V k, V (k + 1)⟫ with hs
  -- the two relations at every rotation
  have rel : ∀ j : Fin 5, N * s (j + 1) + (N + s j) * s (j + 2) = N * (N + s j) ∧
      N * s (j + 4) + (N + s j) * s (j + 3) = N * (N + s j) := by
    intro j
    have hr := h.rotate j
    have hVr : ∀ k, (fun k => V (k + j)) k ∈ K := fun k => hV _
    have m2 := hr.mem_span_triple hN K hK hVr _ (hV (2 + j))
    have m4 := hr.mem_span_triple hN K hK hVr _ (hV (4 + j))
    have := hr.triple_rel H hβ (fun k => hH (k + j)) m2 m4
    simp only [hs]
    fin_cases j <;> simpa using this
  -- `s j = s (j + 2)`
  have step : ∀ j, s j = s (j + 2) := by
    intro j
    obtain ⟨r1, -⟩ := rel j
    obtain ⟨-, r2⟩ := rel (j + 2)
    have e1 : ∀ j : Fin 5, j + 2 + 4 = j + 1 := by decide
    have e2 : ∀ j : Fin 5, j + 2 + 3 = j := by decide
    rw [e1 j, e2 j] at r2
    nlinarith
  have hall : ∀ k, s k = s 0 := by
    have e2 : s 0 = s 2 := step 0
    have e4 : s 2 = s 4 := step 2
    have e1 : s 4 = s 1 := step 4
    have e3 : s 1 = s 3 := step 1
    intro k; fin_cases k
    · rfl
    · exact (e2.trans (e4.trans e1)).symm
    · exact e2.symm
    · exact (e2.trans (e4.trans (e1.trans e3))).symm
    · exact (e2.trans e4).symm
  -- the quadratic `s² + N s = N²`
  have hq : s 0 ^ 2 + N * s 0 = N ^ 2 := by
    obtain ⟨r1, -⟩ := rel 0
    rw [hall (0 + 1), hall (0 + 2)] at r1
    nlinarith
  have hpos : 0 < s 0 := h.pos 0
  have hg := goldG_sq_add
  have hg0 := goldG_pos
  have key : (s 0 - goldG * N) * (s 0 + (1 + goldG) * N) = 0 := by
    linear_combination hq - N ^ 2 * hg
  have hne : s 0 + (1 + goldG) * N ≠ 0 := by positivity
  have h0 : s 0 = goldG * N := by
    rcases mul_eq_zero.mp key with h' | h'
    · linarith
    · exact absurd h' hne
  intro k
  change s k = _
  rw [hall k, h0]

end Cycle

/-! ## Gram matrices determine configurations up to isometry -/

section Gram

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- Two families in `ℝ^m` with the same Gram matrix differ by a linear isometry of `ℝ^m`. -/
theorem exists_linearIsometryEquiv_of_inner_eq (v w : ι → Eu m)
    (h : ∀ i j, ⟪v i, v j⟫ = ⟪w i, w j⟫) :
    ∃ T : Eu m ≃ₗᵢ[ℝ] Eu m, ∀ i, T (v i) = w i := by
  set A := Fintype.linearCombination ℝ v with hA
  set B := Fintype.linearCombination ℝ w with hB
  have hnorm : ∀ c, ⟪A c, A c⟫ = ⟪B c, B c⟫ := by
    intro c
    simp only [hA, hB, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  set f : LinearMap.range A →ₗ[ℝ] Eu m :=
    ((LinearMap.ker A).liftQ B hker).comp (A.quotKerEquivRange.symm : _ →ₗ[ℝ] _) with hf
  have hfA : ∀ c, f ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    intro c
    simp only [hf, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have : A.quotKerEquivRange.symm ⟨A c, LinearMap.mem_range_self A c⟩ =
        Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]
  have hiso : ∀ y, ‖f y‖ = ‖y‖ := by
    rintro ⟨y, c, rfl⟩
    rw [hfA]
    have e := hnorm c
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
    have : ‖(⟨A c, LinearMap.mem_range_self A c⟩ : LinearMap.range A)‖ = ‖A c‖ := rfl
    rw [this]
    nlinarith [norm_nonneg (A c), norm_nonneg (B c), sq_nonneg (‖A c‖ - ‖B c‖),
      sq_nonneg (‖A c‖ + ‖B c‖)]
  let L : LinearMap.range A →ₗᵢ[ℝ] Eu m := { toLinearMap := f, norm_map' := hiso }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  classical
  have hvi : v i = A (Pi.single i 1) := by
    simp [hA, Fintype.linearCombination_apply, Pi.single_apply]
  have hwi : w i = B (Pi.single i 1) := by
    simp [hB, Fintype.linearCombination_apply, Pi.single_apply]
  change L.extend (v i) = w i
  have := LinearIsometry.extend_apply L ⟨A (Pi.single i 1), LinearMap.mem_range_self A _⟩
  simp only at this
  rw [hvi, this, hwi]
  exact hfA _

end Gram

end SphericalRips

module

public import TopComb.Convex.SymmetricBodies
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The lemma of Dvoretzky and Rogers

Let `K` be a symmetric convex body in the `n`-dimensional Euclidean space, `n ≥ 2`. After a suitable
linear map there is an orthonormal system `u₁, …, u_m`, `m = ⌊n / log₂ n⌋`, such that the norm of
the image of `K` is at most the Euclidean norm on the span of the system and at least `1 / 2` at
each `u_j`.

By John's lemma one can assume `q x ≤ ‖x‖ ≤ √n q x` for the norm `q` of `K`. Let `X` be a subspace
on which `2ⁱ q x ≤ ‖x‖`. If every subspace of `X` of codimension less than `m` contains a unit
vector `u` with `2ⁱ q u ≥ 1 / 2`, then the vectors `u_j` can be chosen in `X` one after the other.
Otherwise there is a subspace of codimension less than `m` in `X` on which `2ⁱ⁺¹ q x ≤ ‖x‖`. The
second case cannot occur `⌊log₂ n⌋` times in succession, because `‖x‖ ≤ √n q x`.

* `TopComb.exists_orthonormal_of_codim`: the choice of the orthonormal system.
* `TopComb.exists_orthonormal_seminorm_ge`: the statement for seminorms.
* `TopComb.IsSymmetricBody.exists_orthonormal_gauge_image_ge`: the statement for bodies.

## References

* A. Dvoretzky, C. A. Rogers, *Absolute and unconditional convergence in normed linear spaces*,
  Proc. Nat. Acad. Sci. U.S.A. 36 (1950), 192–197.
* J. Matoušek, *Lectures on Discrete Geometry*, Lemma 14.6.2.
-/

public section

open Metric Module

open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The part of a subspace that is orthogonal to `j` vectors has codimension at most `j`. -/
private theorem finrank_le_inf_orthogonal (X : Submodule ℝ E) {j : ℕ} (u : Fin j → E) :
    finrank ℝ X ≤ finrank ℝ (X ⊓ (Submodule.span ℝ (Set.range u))ᗮ : Submodule ℝ E) + j := by
  set W := Submodule.span ℝ (Set.range u)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X Wᗮ
  have h2 := W.finrank_add_finrank_orthogonal
  have h3 : finrank ℝ W ≤ j := (finrank_range_le_card u).trans (Fintype.card_fin j).le
  have h4 := Submodule.finrank_le (X ⊔ Wᗮ)
  omega

/-- **Choosing an orthonormal system.** Let `A` be a set of vectors and `X` a subspace. If every
subspace of `X` of codimension less than `k` in `X` contains a unit vector of `A`, then `X` contains
an orthonormal system of `k` vectors of `A`. -/
theorem exists_orthonormal_of_codim (X : Submodule ℝ E) (A : Set E) {k : ℕ}
    (h : ∀ Y ≤ X, finrank ℝ X < finrank ℝ Y + k → ∃ v ∈ Y, ‖v‖ = 1 ∧ v ∈ A) :
    ∃ u : Fin k → E, Orthonormal ℝ u ∧ ∀ j, u j ∈ X ∧ u j ∈ A := by
  suffices h1 : ∀ j ≤ k, ∃ u : Fin j → E, Orthonormal ℝ u ∧ ∀ i, u i ∈ X ∧ u i ∈ A from
    h1 k le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨u, hu, hu'⟩ := ih (by omega)
    obtain ⟨v, hv, hv1, hvA⟩ := h (X ⊓ (Submodule.span ℝ (Set.range u))ᗮ) inf_le_left (by
      have := finrank_le_inf_orthogonal X u
      omega)
    refine ⟨Matrix.vecCons v u, orthonormal_vecCons_iff.2 ⟨hv1, fun i => ?_, hu⟩, fun i => ?_⟩
    · have h2 : u i ∈ Submodule.span ℝ (Set.range u) :=
        Submodule.subset_span (Set.mem_range_self i)
      exact Submodule.inner_left_of_mem_orthogonal h2 hv.2
    · refine Fin.cases ⟨hv.1, hvA⟩ (fun i => ?_) i
      exact hu' i

/-- **The lemma of Dvoretzky and Rogers for seminorms.** Let `q` be a seminorm on the
`n`-dimensional space `E`, `n ≥ 2`, with `q x ≤ ‖x‖ ≤ √n q x`. There are a number `i` and an
orthonormal system of `⌊n / log₂ n⌋` vectors such that `2ⁱ q x ≤ ‖x‖` on the span of the system and
`2ⁱ q u ≥ 1 / 2` for its members. -/
theorem exists_orthonormal_seminorm_ge (q : Seminorm ℝ E) (hn : 2 ≤ finrank ℝ E)
    (h1 : ∀ x, q x ≤ ‖x‖) (h2 : ∀ x, ‖x‖ ≤ √(finrank ℝ E) * q x) :
    ∃ (i : ℕ) (u : Fin ⌊(finrank ℝ E : ℝ) / Real.logb 2 (finrank ℝ E)⌋₊ → E), Orthonormal ℝ u ∧
      (∀ x ∈ Submodule.span ℝ (Set.range u), 2 ^ i * q x ≤ ‖x‖) ∧
        ∀ j, 1 / 2 ≤ 2 ^ i * q (u j) := by
  set n := finrank ℝ E with hnE
  set k := ⌊(n : ℝ) / Real.logb 2 n⌋₊ with hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn0, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hki : Nat.log 2 n * k ≤ n := by
    have h3 : (k : ℝ) ≤ n / Real.logb 2 n :=
      Nat.floor_le (div_nonneg hn0.le ((Nat.cast_nonneg _).trans hlog))
    have h4 : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast hlog1
    rw [le_div_iff₀ (h4.trans_le hlog)] at h3
    have h5 : (Nat.log 2 n : ℝ) * k ≤ n := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast h5
  by_contra hgoal
  -- the subspaces on which the seminorm is small
  have hstep : ∀ i : ℕ, ∃ X : Submodule ℝ E, n ≤ finrank ℝ X + i * (k - 1) ∧
      ∀ x ∈ X, 2 ^ i * q x ≤ ‖x‖ := fun i => by
    induction i with
    | zero => exact ⟨⊤, by simp [hnE], fun x _ => by simpa using h1 x⟩
    | succ i ih =>
      obtain ⟨X, hX, hXq⟩ := ih
      by_cases hall : ∀ Y ≤ X, finrank ℝ X < finrank ℝ Y + k →
          ∃ v ∈ Y, ‖v‖ = 1 ∧ v ∈ {v | 1 / 2 ≤ 2 ^ i * q v}
      · obtain ⟨u, hu, hu'⟩ := exists_orthonormal_of_codim X _ hall
        refine absurd ⟨i, u, hu, fun x hx => hXq x ?_, fun j => (hu' j).2⟩ hgoal
        refine Submodule.span_le.2 ?_ hx
        rintro _ ⟨j, rfl⟩
        exact (hu' j).1
      · push Not at hall
        obtain ⟨Y, -, hY, hYq⟩ := hall
        refine ⟨Y, ?_, fun x hx => ?_⟩
        · rw [add_mul, one_mul]
          omega
        · rcases eq_or_ne x 0 with rfl | hx0
          · simp
          have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx0
          have h3 := hYq (‖x‖⁻¹ • x) (Y.smul_mem _ hx) (norm_smul_inv_norm (𝕜 := ℝ) hx0)
          rw [Set.mem_ofPred_eq, not_le, map_smul_eq_mul,
            Real.norm_of_nonneg (inv_pos.2 hx').le, mul_left_comm, inv_mul_eq_div,
            div_lt_iff₀ hx'] at h3
          rw [pow_succ]
          linarith
  obtain ⟨X, hX, hXq⟩ := hstep (Nat.log 2 n)
  have hXpos : 0 < finrank ℝ X := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hX
      simp only [zero_le, Nat.sub_eq_zero_of_le, mul_zero, add_zero] at hX
      omega
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hk', Nat.succ_eq_add_one, Nat.add_sub_cancel] at hX
      rw [hk', Nat.succ_eq_add_one, mul_add, mul_one] at hki
      omega
  have : Nontrivial X := Module.nontrivial_of_finrank_pos hXpos
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : X)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 fun h => hx0 (Subtype.ext h)
  have h3 := hXq x hx
  have h4 := h2 x
  have h5 : (0 : ℝ) < q x := by
    refine lt_of_le_of_ne (apply_nonneg q x) fun h => ?_
    rw [← h, mul_zero] at h4
    linarith
  have h6 : (2 : ℝ) ^ Nat.log 2 n ≤ √n := le_of_mul_le_mul_right (h3.trans h4) h5
  have h7 : ((2 : ℝ) ^ Nat.log 2 n) ^ 2 ≤ n := by
    rw [← Real.sq_sqrt hn0.le]
    exact pow_le_pow_left₀ (by positivity) h6 2
  have h8 : (2 ^ Nat.log 2 n) ^ 2 ≤ n := by exact_mod_cast h7
  have h9 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h10 : 2 ^ (Nat.log 2 n + 1) ≤ (2 ^ Nat.log 2 n) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The lemma of Dvoretzky and Rogers** (J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 14.6.2). Let `K` be a symmetric convex body in the `n`-dimensional space `E`, `n ≥ 2`. There
are an invertible linear map `T` and an orthonormal system of `⌊n / log₂ n⌋` vectors such that the
norm of `T(K)` is at most the Euclidean norm on the span of the system and at least `1 / 2` at its
members. -/
theorem IsSymmetricBody.exists_orthonormal_gauge_image_ge {K : Set E} (hK : IsSymmetricBody K)
    (hn : 2 ≤ finrank ℝ E) :
    ∃ (T : E ≃L[ℝ] E) (u : Fin ⌊(finrank ℝ E : ℝ) / Real.logb 2 (finrank ℝ E)⌋₊ → E),
      Orthonormal ℝ u ∧ (∀ x ∈ Submodule.span ℝ (Set.range u), gauge (T '' K) x ≤ ‖x‖) ∧
        ∀ j, 1 / 2 ≤ gauge (T '' K) (u j) := by
  obtain ⟨A, hA⟩ := hK.exists_linearEquiv_norm_le_gauge
  have hq : ∀ x, gauge (A '' K) x = gauge K (A.symm x) := fun x => by
    conv_lhs => rw [← A.apply_symm_apply x]
    exact gauge_image_apply K A _
  obtain ⟨i, u, hu, h1, h2⟩ := exists_orthonormal_seminorm_ge (hK.image A).seminorm hn
    (fun x => by simpa [hq] using (hA (A.symm x)).1)
    (fun x => by simpa [hq] using (hA (A.symm x)).2)
  have h0 : ((2 : ℝ) ^ i)⁻¹ ≠ 0 := by positivity
  let D : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft h0.isUnit.unit
  have hT : ∀ x, gauge ((A.trans D) '' K) x = 2 ^ i * gauge (A '' K) x := fun x => by
    have h3 : x = (A.trans D) (A.symm ((2 : ℝ) ^ i • x)) := by
      change x = ((2 : ℝ) ^ i)⁻¹ • A (A.symm ((2 : ℝ) ^ i • x))
      rw [A.apply_symm_apply, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    conv_lhs => rw [h3]
    rw [gauge_image_apply, map_smul, hK.gauge_smul, hq, abs_of_pos (by positivity)]
  exact ⟨A.trans D, u, hu, fun x hx => by rw [hT]; exact h1 x hx,
    fun j => by rw [hT]; exact h2 j⟩

end TopComb

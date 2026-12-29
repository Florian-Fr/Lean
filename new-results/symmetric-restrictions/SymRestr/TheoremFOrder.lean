module

public import SymRestr.Cylinders
public import SymRestr.TheoremF

/-!
# The order in Theorem F for planes

For `k = 2` Theorem F gives common members of continuous fields of convex bodies over the oriented
planes that are within the factor `1 + ε` of a disc, if `n ≥ C m ε^{-1/2}`. By Proposition 6.3 the
order `m ε^{-1/2}` is optimal, already for the sections of origin-symmetric convex bodies.

* `SymRestr.HasCommonRoundMember`: the fields have a common member within the factor `1 + ε` of
  balls with center `0`;
* `SymRestr.theorem_F_two`: the two bounds for `k = 2`.
-/

@[expose] public section

noncomputable section

open Set Module Metric

namespace SymRestr

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The fields `K₁, …, Kₘ` have a common member `V` with Euclidean norms `aᵢ|y|` such that
`aᵢ|y| ≤ ‖y‖_{Kᵢ(V)} ≤ (1 + ε) aᵢ|y|` for `y ∈ V`. -/
def HasCommonRoundMember {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k m : ℕ}
    (ε : ℝ) (K : Fin m → BodyField E k) : Prop :=
  ∃ (V : OrientedSubspace E k) (a : Fin m → ℝ), ∀ i, 0 < a i ∧
    ∀ y, a i * ‖y‖ ≤ (K i).gauge V y ∧ (K i).gauge V y ≤ (1 + ε) * (a i * ‖y‖)

/-- A common almost round member of the fields of sections is a common almost round section. -/
theorem HasCommonRoundMember.hasCommonRoundSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {K : Fin m → ConvexBody E} (h₀ : ∀ i, 0 ∈ interior (K i : Set E))
    (h : HasCommonRoundMember ε fun i => BodyField.ofBody (K i) (h₀ i) k) :
    HasCommonRoundSection k ε fun i => (K i : Set E) := by
  obtain ⟨V, a, h⟩ := h
  have hpos (i) : 0 < (1 + ε) * a i := mul_pos (by linarith) (h i).1
  refine ⟨V.space, V.finrank_eq, fun i => ((1 + ε) * a i)⁻¹, fun i => inv_pos.2 (hpos i),
    fun i => ⟨?_, ?_⟩⟩
  · rintro y ⟨hy, hyV⟩
    refine ⟨?_, hyV⟩
    rw [mem_closedBall_zero_iff] at hy
    have h2 := ((h i).2 ⟨y, hyV⟩).2
    rw [BodyField.gauge_ofBody] at h2
    beta_reduce
    rw [← (K i).isClosed.closure_eq, ← gauge_le_one_iff_mem_closure (K i).convex
      (mem_interior_iff_mem_nhds.1 (h₀ i))]
    refine h2.trans ?_
    rw [← mul_assoc]
    calc (1 + ε) * a i * ‖y‖ ≤ (1 + ε) * a i * ((1 + ε) * a i)⁻¹ :=
          mul_le_mul_of_nonneg_left hy (hpos i).le
      _ = 1 := mul_inv_cancel₀ (hpos i).ne'
  · rintro y ⟨hy, hyV⟩
    refine ⟨?_, hyV⟩
    have h2 := ((h i).2 ⟨y, hyV⟩).1
    rw [BodyField.gauge_ofBody] at h2
    have h3 : a i * ‖y‖ ≤ 1 := h2.trans (gauge_le_one_of_mem hy)
    rw [mem_closedBall_zero_iff]
    beta_reduce
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul,
      ← one_div, le_div_iff₀ (h i).1, mul_comm]
    exact h3

/-- **Theorem F for `k = 2`.** There are constants `c, C > 0` such that the following holds for
`m ≥ 1` and `0 < ε ≤ 1`. If `n ≥ C m ε^{-1/2}`, then any `m` continuous fields of convex bodies over
the oriented planes in `ℝⁿ` have a common member within the factor `1 + ε` of discs with center `0`.
If this holds for all `n ≥ N`, then `N ≥ c m ε^{-1/2}`. -/
theorem theorem_F_two : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (m : ℕ) (ε : ℝ), 1 ≤ m → 0 < ε → ε ≤ 1 →
    (∀ n : ℕ, C * m * ε ^ (-(1 / 2) : ℝ) ≤ n →
      ∀ K : Fin m → BodyField (𝔼 n) 2, HasCommonRoundMember ε K) ∧
    ∀ N : ℕ, (∀ n ≥ N, ∀ K : Fin m → BodyField (𝔼 n) 2, HasCommonRoundMember ε K) →
      c * m * ε ^ (-(1 / 2) : ℝ) ≤ N := by
  obtain ⟨c, hc, hlow⟩ := theorem_F_order_sharp
  obtain ⟨C, hC, hup⟩ := theorem_F le_rfl
  refine ⟨c, C, hc, hC, fun m ε hm hε hε1 => ⟨fun n hn K => ?_, fun N hN => ?_⟩⟩
  · obtain ⟨V, W, ν, -, h⟩ := (hup m n ε hm hε hε1 (by
      rwa [show -((((2 : ℕ) : ℝ) - 1) / 2) = -(1 / 2) by norm_num])).1 1 rfl K
    choose a ha h2 using fun i => (h i).2.2.2 rfl
    refine ⟨V, a, fun i => ⟨ha i, fun y => ?_⟩⟩
    rw [← h2]
    exact (h i).2.2.1 y
  · refine hlow m ε hε hε1 N fun n hn K hK => ?_
    let K' (i : Fin m) : ConvexBody (𝔼 n) :=
      ⟨K i, (hK i).convex, (hK i).isCompact, ⟨0, interior_subset (hK i).zero_mem_interior⟩⟩
    exact (hN n hn fun i => BodyField.ofBody (K' i)
      (hK i).zero_mem_interior 2).hasCommonRoundSection hε

end SymRestr

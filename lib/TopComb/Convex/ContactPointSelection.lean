module

public import TopComb.Convex.EllipsoidContactPoints
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TopComb.ConvexVolume.SimplexDeterminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Selecting few contact points with a polar of small volume

Let `uᵢ` be unit vectors in an `n`-dimensional Euclidean space with weights `wᵢ > 0` such that
`∑ wᵢ uᵢ = 0` and `∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x` (`TopComb.IsContactDecomposition`).

* `TopComb.IsContactDecomposition.exists_orthonormalBasis_mem_span`: the lemma of A. Dvoretzky and
  C. A. Rogers. There are an orthonormal basis `z₁, …, z_n` and vectors `v₁, …, v_n` among the
  `uᵢ` with `v_i ∈ span {z₁, …, z_i}` and `√((n - i + 1) / n) ≤ ⟪v_i, z_i⟫ ≤ 1`.
* `TopComb.exists_conic_combination_card_le_finrank`: Carathéodory's theorem for cones, with a
  bound for the sum of the coefficients.
* `TopComb.IsContactDecomposition.exists_card_le_volume_polar_le`: at most `2n` of the half-spaces
  `{y | ⟪uᵢ, y⟫ ≤ 1}` have an intersection whose volume is at most `e^{n+1} n^{3n/2}` times that of
  the unit ball.

This is the main step in M. Naszódi, *Proof of a conjecture of Bárány, Katchalski and Pach*,
arXiv:1503.07491. The first `n` contact points `v_i` are those of the lemma of Dvoretzky and Rogers.
At most `n` further ones have `-(v₁ + … + v_n) / n` as a combination with nonnegative coefficients
whose sum is at most `n`. Then the polar of the chosen points lies in the simplex given by
`⟪v_i, y⟫ ≤ 1` and `∑ ⟪v_i, y⟫ ≥ -n²`, and the volume of this simplex is known. The paper uses in
place of this simplex the polar of an ellipsoid in the convex hull of the chosen points.
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped RealInnerProductSpace Nat

namespace TopComb

section Conic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Carathéodory's theorem for cones, with a bound for the coefficients.** A combination of
finitely many vectors with nonnegative coefficients is a combination of at most `dim E` of them
with nonnegative coefficients whose sum is not larger. -/
theorem exists_conic_combination_card_le_finrank {ι : Type*} (u : ι → E) (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) : ∃ t ⊆ s, t.card ≤ finrank ℝ E ∧ ∃ c' : ι → ℝ, (∀ i ∈ t, 0 ≤ c' i) ∧
      ∑ i ∈ t, c' i • u i = ∑ i ∈ s, c i • u i ∧ ∑ i ∈ t, c' i ≤ ∑ i ∈ s, c i := by
  classical
  induction hN : s.card using Nat.strong_induction_on generalizing s c with
  | _ N ih =>
    by_cases hcard : s.card ≤ finrank ℝ E
    · exact ⟨s, Finset.Subset.refl s, hcard, c, hc, rfl, le_rfl⟩
    have hli : ¬LinearIndependent ℝ (fun i : s => u i) := fun h =>
      hcard (by simpa using h.fintype_card_le_finrank)
    -- a relation with a coefficient sum that is not negative
    obtain ⟨g, hg, hgs, j, hj, hj0⟩ : ∃ g : ι → ℝ, ∑ i ∈ s, g i • u i = 0 ∧ 0 ≤ ∑ i ∈ s, g i ∧
        ∃ j ∈ s, g j ≠ 0 := by
      rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hg, ⟨j, hj⟩, hj0⟩ := hli
      let g' : ι → ℝ := fun i => if h : i ∈ s then g ⟨i, h⟩ else 0
      have h1 : ∑ i ∈ s, g' i • u i = 0 := by
        rw [← Finset.sum_coe_sort s, ← hg]
        exact Finset.sum_congr rfl fun i _ => by simp [g']
      have h2 : g' j ≠ 0 := by
        rw [show g' j = g ⟨j, hj⟩ from dite_eq_left hj]
        exact hj0
      rcases le_total 0 (∑ i ∈ s, g' i) with h3 | h3
      · exact ⟨g', h1, h3, j, hj, h2⟩
      · refine ⟨-g', ?_, ?_, j, hj, neg_ne_zero.2 h2⟩
        · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, h1, neg_zero]
        · simpa using h3
    obtain ⟨j', hj', hj'0⟩ : ∃ j ∈ s, 0 < g j := by
      by_contra! h
      have h1 : ∑ i ∈ s, g i < ∑ i ∈ s, (0 : ℝ) :=
        Finset.sum_lt_sum h ⟨j, hj, lt_of_le_of_ne (h j hj) hj0⟩
      rw [Finset.sum_const_zero] at h1
      linarith
    obtain ⟨m, hm, hmin⟩ := (s.filter fun i => 0 < g i).exists_min_image (fun i => c i / g i)
      ⟨j', Finset.mem_filter.2 ⟨hj', hj'0⟩⟩
    obtain ⟨hms, hm0⟩ := Finset.mem_filter.1 hm
    have hq : 0 ≤ c m / g m := div_nonneg (hc m hms) hm0.le
    set c₁ : ι → ℝ := fun i => c i - c m / g m * g i with hc₁
    have h0 : c₁ m = 0 := by rw [hc₁]; field_simp; ring
    have hc₁' : ∀ i ∈ s, 0 ≤ c₁ i := by
      intro i hi
      simp only [hc₁]
      rcases le_or_gt (g i) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos hq h
        linarith [hc i hi]
      · have h1 := hmin i (Finset.mem_filter.2 ⟨hi, h⟩)
        rw [le_div_iff₀ h] at h1
        linarith
    obtain ⟨t, h4, h5, c', h6, h7, h8⟩ := ih _ (hN ▸ Finset.card_erase_lt_of_mem hms) (s.erase m) c₁
      (fun i hi => hc₁' i (Finset.mem_of_mem_erase hi)) rfl
    refine ⟨t, h4.trans (Finset.erase_subset _ _), h5, c', h6, ?_, ?_⟩
    · have h9 : ∑ i ∈ s.erase m, c₁ i • u i = ∑ i ∈ s, c₁ i • u i := by
        rw [← Finset.add_sum_erase s _ hms, h0, zero_smul, zero_add]
      rw [h7, h9]
      simp only [hc₁, sub_smul, mul_smul, Finset.sum_sub_distrib]
      rw [← Finset.smul_sum, hg, smul_zero, sub_zero]
    · have h9 : ∑ i ∈ s.erase m, c₁ i = ∑ i ∈ s, c₁ i := by
        rw [← Finset.add_sum_erase s _ hms, h0, zero_add]
      rw [h9] at h8
      refine h8.trans ?_
      simp only [hc₁, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [mul_nonneg hq hgs]

end Conic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {ι : Type*} [Fintype ι] {u : ι → E} {w : ι → ℝ}

/-- For every linear map `T` there is a contact point with `⟪uᵢ, T uᵢ⟫ ≥ trace T / n`
(Claim 3.1 of arXiv:1503.07491). -/
theorem IsContactDecomposition.exists_trace_div_le_inner (h : IsContactDecomposition K u w)
    (hE : 0 < finrank ℝ E) (A : E →L[ℝ] E) :
    ∃ i, LinearMap.trace ℝ E A / finrank ℝ E ≤ ⟪u i, A (u i)⟫ := by
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hE
  by_contra! hlt
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := h.sum_weights
    rw [h0, Finset.sum_empty] at h1
    linarith
  have h1 := Finset.sum_lt_sum_of_nonempty hne fun i _ => mul_lt_mul_of_pos_left (hlt i) (h.pos i)
  rw [h.sum_mul_inner_map, ← Finset.sum_mul, h.sum_weights, mul_div_cancel₀ _ hn.ne'] at h1
  exact lt_irrefl _ h1

private theorem inner_starProjection_self (Y : Submodule ℝ E) (x : E) :
    ⟪x, Y.starProjection x⟫ = ‖Y.starProjection x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem _)]

private theorem exists_orthonormal_mem_span (h : IsContactDecomposition K u w) :
    ∀ m ≤ finrank ℝ E, ∃ (z : Fin m → E) (v : Fin m → ι), Orthonormal ℝ z ∧
      ∀ i, u (v i) ∈ Submodule.span ℝ (z '' Iic i) ∧
        √((finrank ℝ E - (i : ℕ)) / finrank ℝ E) ≤ ⟪u (v i), z i⟫ := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨z, v, hz, hv⟩ := ih (by omega)
    have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (by omega)
    set W := Submodule.span ℝ (range z) with hW
    have hWd : finrank ℝ W = m := by
      rw [finrank_span_eq_card hz.linearIndependent, Fintype.card_fin]
    have hWo := W.finrank_add_finrank_orthogonal
    have htr : LinearMap.trace ℝ E (Wᗮ.starProjection : E →ₗ[ℝ] E) = finrank ℝ E - (m : ℕ) := by
      have h1 : LinearMap.trace ℝ E (Wᗮ.starProjection : E →ₗ[ℝ] E) = finrank ℝ Wᗮ := by
        refine LinearMap.IsProj.trace (p := Wᗮ) ⟨fun x => ?_, fun x hx => ?_⟩
        · exact Wᗮ.starProjection_apply_mem x
        · exact Submodule.starProjection_eq_self_iff.2 hx
      rw [h1, ← hWo, hWd]
      push_cast
      ring
    obtain ⟨l, hl⟩ := h.exists_trace_div_le_inner (by omega) Wᗮ.starProjection
    rw [htr, inner_starProjection_self] at hl
    set q := Wᗮ.starProjection (u l) with hq
    have hpos : 0 < ((finrank ℝ E : ℝ) - (m : ℕ)) / finrank ℝ E := by
      refine div_pos (sub_pos.2 ?_) hn
      exact_mod_cast (show m < finrank ℝ E by omega)
    have hq0 : 0 < ‖q‖ := by
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0] at hl
      linarith
    have hqW : q ∈ Wᗮ := Wᗮ.starProjection_apply_mem _
    have hx : ‖‖q‖⁻¹ • q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hq0)
    have hdec : u l = W.starProjection (u l) + q := by
      have := W.starProjection_add_starProjection_orthogonal (u l)
      exact this.symm
    refine ⟨Fin.snoc z (‖q‖⁻¹ • q), Fin.snoc v l, ?_, ?_⟩
    · have hzq (i : Fin m) : ⟪z i, ‖q‖⁻¹ • q⟫ = 0 := by
        rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (mem_range_self i)) hqW, mul_zero]
      constructor
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact hx
        · rw [Fin.snoc_castSucc]; exact hz.1 i
      · intro i j hij
        change ⟪_, _⟫ = 0
        revert hij
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · exact fun h => absurd rfl h
        · intro _
          rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]
          exact hzq j
        · intro _
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact hzq i
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hz.2 fun e => hij (e ▸ rfl)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, Fin.val_last]
        constructor
        · rw [hdec]
          refine Submodule.add_mem _ ?_ ?_
          · refine Submodule.span_mono ?_ (W.starProjection_apply_mem (u l))
            rintro _ ⟨i, rfl⟩
            exact ⟨i.castSucc, (Fin.le_last _), by rw [Fin.snoc_castSucc]⟩
          · refine (Submodule.smul_mem_iff _ (inv_ne_zero hq0.ne')).1 (Submodule.subset_span
              ⟨Fin.last m, mem_Iic.2 le_rfl, by rw [Fin.snoc_last]⟩)
        · rw [real_inner_smul_right, inner_starProjection_self, sq, inv_mul_cancel_left₀ hq0.ne',
            Real.sqrt_le_left hq0.le]
          exact hl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        refine ⟨Submodule.span_mono ?_ (hv i).1, (hv i).2⟩
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j.castSucc, Fin.castSucc_le_castSucc_iff.2 hj, by rw [Fin.snoc_castSucc]⟩

/-- **The lemma of Dvoretzky and Rogers** for contact points: if `uᵢ` are unit vectors in the
`n`-dimensional space `E` with weights as in John's theorem, then there are an orthonormal basis
`z₀, …, z_{n-1}` and vectors `v₀, …, v_{n-1}` among the `uᵢ` with `v_i ∈ span {z₀, …, z_i}` and
`√((n - i) / n) ≤ ⟪v_i, z_i⟫ ≤ 1` (Lemma 1.4 of arXiv:1503.07491, there with indices from `1`). -/
theorem IsContactDecomposition.exists_orthonormalBasis_mem_span (h : IsContactDecomposition K u w) :
    ∃ (z : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (v : Fin (finrank ℝ E) → ι), ∀ i,
      u (v i) ∈ Submodule.span ℝ (z '' Iic i) ∧
        √((finrank ℝ E - (i : ℕ)) / finrank ℝ E) ≤ ⟪u (v i), z i⟫ ∧ ⟪u (v i), z i⟫ ≤ 1 := by
  obtain ⟨z, v, hz, hv⟩ := exists_orthonormal_mem_span h _ le_rfl
  let o := OrthonormalBasis.mk hz
    (hz.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have ho : ⇑o = z := OrthonormalBasis.coe_mk _ _
  refine ⟨o, v, fun i => ?_⟩
  rw [ho]
  refine ⟨(hv i).1, (hv i).2, (real_inner_le_norm _ _).trans ?_⟩
  rw [h.norm_eq_one, hz.1, one_mul]

variable [MeasurableSpace E] [BorelSpace E]

/-- The simplex `{x | ⟪zᵢ, x⟫ ≤ 1, ∑ ⟪zᵢ, x⟫ ≥ n - s}` for an orthonormal basis has volume at most
`sⁿ / n!`. -/
theorem volume_orthantSimplex_le {n : ℕ} (z : OrthonormalBasis (Fin n) ℝ E) {s : ℝ} (hs : 0 < s) :
    volume {x : E | (∀ i, ⟪z i, x⟫ ≤ 1) ∧ n - s ≤ ∑ i, ⟪z i, x⟫} ≤
      ENNReal.ofReal (s ^ n / n !) := by
  have hfin : finrank ℝ E = n := by rw [finrank_eq_card_basis z.toBasis, Fintype.card_fin]
  let p₀ : E := ∑ i, z i
  let pts : Fin (n + 1) → E := Fin.cons p₀ fun i => p₀ - s • z i
  have hli : LinearIndependent ℝ fun i => (-s) • z i := by
    have := z.toBasis.linearIndependent.units_smul fun _ => Units.mk0 (-s) (by linarith)
    convert! this using 1
  let S : Affine.Simplex ℝ E n :=
    { points := pts
      independent := by
        rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin (n + 1))]
        have h := hli.comp (fun i : {x : Fin (n + 1) // x ≠ 0} ↦ (i : Fin (n + 1)).pred i.2)
          fun a b hab ↦ Subtype.ext (Fin.pred_inj.1 hab)
        convert! h using 2 with i
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 i.2
        simp only [Function.comp_apply, vsub_eq_sub]
        simp [← hj, pts] }
  have hdet : n ! * S.volume = s ^ n := by
    rw [factorial_mul_volume_simplex z]
    have h1 : (fun i : Fin n => S.points i.succ - S.points 0) = fun i => (-s) • z i := by
      funext i
      simp [S, pts]
    rw [h1]
    have h2 : z.toBasis.det (fun i => (-s) • z i) = (-s) ^ n := by
      have h3 := z.toBasis.det.map_smul_univ (fun _ => -s) z.toBasis
      rw [z.toBasis.det_self] at h3
      simpa using h3
    rw [h2, abs_pow, abs_neg, abs_of_pos hs]
  have hsub : {x : E | (∀ i, ⟪z i, x⟫ ≤ 1) ∧ n - s ≤ ∑ i, ⟪z i, x⟫} ⊆ S.closedInterior := by
    rintro x ⟨h1, h2⟩
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    let b : Fin n → ℝ := fun i => (1 - ⟪z i, x⟫) / s
    have hb : ∀ i, 0 ≤ b i := fun i => div_nonneg (by linarith [h1 i]) hs.le
    have hbs : ∑ i, b i ≤ 1 := by
      simp only [b]
      rw [← Finset.sum_div, div_le_one hs, Finset.sum_sub_distrib]
      simp
      linarith
    have hx : ∑ j, (Fin.cons (1 - ∑ i, b i) b : Fin (n + 1) → ℝ) j • S.points j = x := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, S, pts, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sub_smul, one_smul, smul_smul]
      have h3 : ∑ i, (b i * s) • z i = p₀ - x := by
        have h4 : x = ∑ i, ⟪z i, x⟫ • z i := (z.sum_repr' x).symm
        conv_rhs => rw [h4]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [b]
        rw [div_mul_cancel₀ _ hs.ne', sub_smul, one_smul]
      rw [h3]
      abel
    rw [← hx]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => ?_) ?_ fun j _ =>
      subset_convexHull ℝ _ (mem_range_self j)
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hbs
      · simpa using hb i
    · rw [Fin.sum_univ_succ]
      simp
  refine (measure_mono hsub).trans ?_
  have hfm : volume S.closedInterior ≠ ⊤ := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).measure_ne_top
  rw [← ENNReal.ofReal_toReal hfm, ← measureReal_def,
    ← S.volume_eq_volume_real_closedInterior hfin]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← hdet, mul_div_cancel_left₀]
  positivity

/-- The unit ball of an `n`-dimensional Euclidean space contains a cube with edges `2 / √n`. -/
theorem two_div_sqrt_pow_le_volume_closedBall {n : ℕ} (z : OrthonormalBasis (Fin n) ℝ E)
    (hn : 0 < n) : ENNReal.ofReal ((2 / √n) ^ n) ≤ volume (closedBall (0 : E) 1) := by
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hmp : MeasurePreserving (fun x : E => (z.repr x).ofLp) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp z.measurePreserving_repr
  have hsub : (fun x : E => (z.repr x).ofLp) ⁻¹' (univ.pi fun _ => Icc (-(1 / √n)) (1 / √n)) ⊆
      closedBall (0 : E) 1 := by
    intro x hx
    have h2 : ∀ t : ℝ, |t| ≤ 1 / √n → ‖t‖ ^ 2 ≤ 1 / n := by
      intro t ht
      rw [Real.norm_eq_abs, show (1 : ℝ) / n = (1 / √n) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [mem_closedBall_zero_iff, ← z.repr.norm_map, EuclideanSpace.norm_eq,
      Real.sqrt_le_left zero_le_one, one_pow]
    calc ∑ i, ‖z.repr x i‖ ^ 2 ≤ ∑ _i : Fin n, 1 / (n : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |z.repr x i| ≤ 1 / √n := abs_le.2 (hx i (mem_univ i))
          exact h2 _ h1
      _ = 1 := by
          simp
          field_simp
  refine le_trans ?_ (measure_mono hsub)
  rw [hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 1 / √(n : ℝ) - -(1 / √n) = 2 / √n by ring, ← ENNReal.ofReal_pow (by positivity)]

private theorem numeric_bound {n : ℕ} (hn : 0 < n) :
    √((n : ℝ) ^ n / n !) * ((n + n * n : ℝ) ^ n / n !) ≤
      Real.exp (n + 1) * √n ^ (3 * n) * (2 / √n) ^ n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 : (n : ℝ) ^ n / n ! ≤ Real.exp n := Real.pow_div_factorial_le_exp _ hn'.le n
  have h2 : √((n : ℝ) ^ n / n !) ≤ Real.exp (n / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt h1
  have h3 : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * n ^ n := by
    have h4 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      have h5 := Real.add_one_le_exp (1 / (n : ℝ))
      calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := by
            gcongr
            linarith
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    calc ((n : ℝ) + 1) ^ n = (1 + 1 / (n : ℝ)) ^ n * n ^ n := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ _ := by gcongr
  have h4 : ((n + n * n : ℝ) ^ n / n !) ≤ Real.exp n * (Real.exp 1 * n ^ n) := by
    rw [show (n + n * n : ℝ) = n * (n + 1) by ring, mul_pow, mul_div_right_comm]
    gcongr
  have h5 : Real.exp (n / 2) ≤ 2 ^ n := by
    have h6 : Real.exp (1 / 2) ≤ 2 := by
      rw [Real.exp_half, Real.sqrt_le_left (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    calc Real.exp (n / 2) = Real.exp (1 / 2) ^ n := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ _ := by gcongr
  have h7 : √(n : ℝ) ^ (3 * n) * (2 / √n) ^ n = 2 ^ n * n ^ n := by
    have h8 : (n : ℝ) = √n ^ 2 := (Real.sq_sqrt hn'.le).symm
    conv_rhs => rw [h8]
    rw [div_pow, show 3 * n = 2 * n + n by ring, pow_add, ← pow_mul]
    field_simp
  calc _ ≤ Real.exp (n / 2) * (Real.exp n * (Real.exp 1 * n ^ n)) := by gcongr
    _ ≤ 2 ^ n * (Real.exp n * (Real.exp 1 * n ^ n)) := by gcongr
    _ = _ := by rw [mul_assoc, h7, Real.exp_add]; ring

/-- **Few contact points with a polar of small volume.** Let `uᵢ` be unit vectors in the
`n`-dimensional Euclidean space, `n ≥ 1`, with weights as in John's theorem. At most `2n` of the
half-spaces `{y | ⟪uᵢ, y⟫ ≤ 1}` have an intersection whose volume is at most `e^{n+1} n^{3n/2}`
times that of the unit ball (compare the proof of Theorem 1.1 of arXiv:1503.07491). -/
theorem IsContactDecomposition.exists_card_le_volume_polar_le (h : IsContactDecomposition K u w)
    (hE : 0 < finrank ℝ E) : ∃ s : Finset ι, s.card ≤ 2 * finrank ℝ E ∧
      volume {y : E | ∀ i ∈ s, ⟪u i, y⟫ ≤ 1} ≤
        ENNReal.ofReal (Real.exp (finrank ℝ E + 1) * √(finrank ℝ E) ^ (3 * finrank ℝ E)) *
          volume (closedBall (0 : E) 1) := by
  classical
  have hDR := h.exists_orthonormalBasis_mem_span
  generalize hn : finrank ℝ E = n at hDR hE ⊢
  obtain ⟨z, v, hv⟩ := hDR
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hE
  -- the further points, for the vector `-(v₁ + ⋯ + v_n)`
  let x : E := ∑ i, u (v i)
  have hx : ‖x‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp [h.norm_eq_one]
  obtain ⟨t, -, htc, c, hc, hct, hcs⟩ := exists_conic_combination_card_le_finrank u Finset.univ
    (fun i => w i * (‖x‖ - ⟪u i, x⟫)) fun i _ => mul_nonneg (h.pos i).le (by
      have := real_inner_le_norm (u i) x
      rw [h.norm_eq_one, one_mul] at this
      linarith)
  have hct' : ∑ i ∈ t, c i • u i = -x := by
    rw [hct]
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [h.sum_inner_smul]
    have h1 : ∑ i, (w i * ‖x‖) • u i = ‖x‖ • ∑ i, w i • u i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    rw [h1, h.sum_smul_eq_zero, smul_zero, zero_sub]
  have hcs' : ∑ i ∈ t, c i ≤ n * n := by
    refine hcs.trans ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h.sum_mul_inner, sub_zero, ← Finset.sum_mul, h.sum_weights, hn]
    gcongr
  refine ⟨Finset.univ.image v ∪ t, ?_, ?_⟩
  · have h1 : (Finset.univ.image v).card ≤ n := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (by omega)
  -- the linear map with the coordinates `⟪v_i, y⟫`
  let f : E →ₗ[ℝ] E := ∑ i, (innerₛₗ ℝ (u (v i))).smulRight (z i)
  have hf (y : E) : f y = ∑ i, ⟪u (v i), y⟫ • z i := by simp [f]
  have hzf (i) (y : E) : ⟪z i, f y⟫ = ⟪u (v i), y⟫ := by
    rw [hf, inner_sum]
    simp [real_inner_smul_right, z.inner_eq_ite]
  have hsub : {y : E | ∀ i ∈ Finset.univ.image v ∪ t, ⟪u i, y⟫ ≤ 1} ⊆
      f ⁻¹' {x : E | (∀ i, ⟪z i, x⟫ ≤ 1) ∧ n - (n + n * n : ℝ) ≤ ∑ i, ⟪z i, x⟫} := by
    intro y hy
    refine ⟨fun i => ?_, ?_⟩
    · rw [hzf]
      exact hy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · simp only [hzf]
      rw [← sum_inner]
      have h1 : ⟪-x, y⟫ ≤ n * n := by
        rw [← hct', sum_inner]
        refine le_trans (Finset.sum_le_sum fun i hi => ?_) hcs'
        rw [real_inner_smul_left]
        exact mul_le_of_le_one_right (hc i hi) (hy i (Finset.mem_union_right _ hi))
      rw [inner_neg_left] at h1
      change _ ≤ ⟪x, y⟫
      linarith
  have hdet : √((n ! : ℝ) / n ^ n) ≤ LinearMap.det f := by
    rw [← LinearMap.det_toMatrix z.toBasis]
    have h1 (i j) : LinearMap.toMatrix z.toBasis z.toBasis f i j = ⟪u (v i), z j⟫ := by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, z.coe_toBasis_repr_apply,
        z.repr_apply_apply, hzf]
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [h1]
      have h2 : √((n ! : ℝ) / n ^ n) = ∏ i : Fin n, √(((n : ℝ) - (i : ℕ)) / n) := by
        rw [← Real.sqrt_prod _ fun i _ => div_nonneg (sub_nonneg.2 (by
          exact_mod_cast i.isLt.le)) hn'.le, Finset.prod_div_distrib]
        congr 2
        · rw [Fin.prod_univ_eq_prod_range (fun i => (n : ℝ) - (i : ℕ)) n,
            ← Finset.prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial]
          push_cast
          refine Finset.prod_congr rfl fun i hi => ?_
          have := Finset.mem_range.1 hi
          rw [show n - 1 - i = n - (i + 1) by omega, Nat.cast_sub (by omega)]
          push_cast
          ring
        · simp
      rw [h2]
      exact Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => (hv i).2.1
    · intro i j hij
      rw [h1]
      have hij' : i < j := hij
      have h3 : ∀ y ∈ Submodule.span ℝ (z '' Iic i), ⟪y, z j⟫ = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, hk, rfl⟩ := hy
          exact z.orthonormal.2 ((mem_Iic.1 hk).trans_lt hij').ne
        | zero => exact inner_zero_left _
        | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
      exact h3 _ (hv i).1
  have hpos : (0 : ℝ) < √((n ! : ℝ) / n ^ n) := by positivity
  have hdet0 := hpos.trans_le hdet
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_preimage_linearMap _ hdet0.ne']
  calc _ ≤ ENNReal.ofReal √((n : ℝ) ^ n / n !) * ENNReal.ofReal ((n + n * n : ℝ) ^ n / n !) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
          (volume_orthantSimplex_le z (by positivity))
        rw [abs_of_pos (inv_pos.2 hdet0), ← inv_div, Real.sqrt_inv]
        exact inv_anti₀ hpos hdet
    _ = ENNReal.ofReal (√((n : ℝ) ^ n / n !) * ((n + n * n : ℝ) ^ n / n !)) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (n + 1) * √n ^ (3 * n) * (2 / √n) ^ n) :=
        ENNReal.ofReal_le_ofReal (numeric_bound hE)
    _ = ENNReal.ofReal (Real.exp (n + 1) * √n ^ (3 * n)) * ENNReal.ofReal ((2 / √n) ^ n) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by
        gcongr
        exact two_div_sqrt_pow_le_volume_closedBall z hE

end TopComb

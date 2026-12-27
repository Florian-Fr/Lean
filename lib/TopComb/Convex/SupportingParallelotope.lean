module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Hull
import TopComb.Convex.SpanningSegments
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A parallelotope around a convex body by successive linear optimization

Let `K` be a convex body in an `n`-dimensional Euclidean space. Choose a vector `v₁ ≠ 0` and points
`p₁, q₁ ∈ K` where the linear function `⟪v₁, x⟫` has its minimum and its maximum on `K`. Choose
`v₂ ≠ 0` orthogonal to `q₁ - p₁` and points `p₂, q₂`, and so on: `vᵢ` is orthogonal to all `qⱼ - pⱼ`
with `j < i`. After `n` steps `K` lies in the parallelotope
`P = {x | ⟪vᵢ, pᵢ⟫ ≤ ⟪vᵢ, x⟫ ≤ ⟪vᵢ, qᵢ⟫ for all i}` and contains the convex hull `Q` of the `2n`
points. The volume of `P` is `|det (q₁ - p₁, …, qₙ - pₙ)|`, and the volume of `Q` is at least this
number divided by `n!`. Hence `n` pairs of linear optimization problems give the volume of `K` up to
a factor `n!`.

## Main results

* `TopComb.SupportingRun`: the data `v`, `p`, `q` of the `n` steps.
* `TopComb.exists_supportingRun`: every nonempty compact set has such a run.
* `TopComb.SupportingRun.volume_parallelotope`: the volume of `P`.
* `TopComb.SupportingRun.volume_parallelotope_le`: `vol P ≤ n! vol Q`.

## References

* U. Betke, M. Henk, *Approximating the volume of convex bodies*, 1993
* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, p. 321
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {K : Set E}
  {v p q : Fin n → E}

/-- The data of `n` steps of successive linear optimization over `K`: the function `⟪vᵢ, x⟫` has its
minimum on `K` at `pᵢ` and its maximum at `qᵢ`, and `vᵢ ≠ 0` is orthogonal to `qⱼ - pⱼ` for all
`j < i`. -/
structure SupportingRun (K : Set E) (v p q : Fin n → E) : Prop where
  ne_zero : ∀ i, v i ≠ 0
  min_mem : ∀ i, p i ∈ K
  max_mem : ∀ i, q i ∈ K
  min_le : ∀ i, ∀ x ∈ K, ⟪v i, p i⟫ ≤ ⟪v i, x⟫
  le_max : ∀ i, ∀ x ∈ K, ⟪v i, x⟫ ≤ ⟪v i, q i⟫
  orthogonal : ∀ i j, j < i → ⟪v i, q j - p j⟫ = 0

/-- The parallelotope `{x | ⟪vᵢ, pᵢ⟫ ≤ ⟪vᵢ, x⟫ ≤ ⟪vᵢ, qᵢ⟫ for all i}`. -/
def supportingParallelotope (v p q : Fin n → E) : Set E :=
  {x | ∀ i, ⟪v i, p i⟫ ≤ ⟪v i, x⟫ ∧ ⟪v i, x⟫ ≤ ⟪v i, q i⟫}

/-- **The optimization can be carried out for `n` steps** in dimension `n`, for every nonempty
compact set. -/
theorem exists_supportingRun [FiniteDimensional ℝ E] (hK : IsCompact K) (hne : K.Nonempty)
    (hn : n ≤ finrank ℝ E) : ∃ v p q : Fin n → E, SupportingRun K v p q := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨v, p, q, h⟩ := ih (Nat.le_of_succ_le hn)
    set M : Submodule ℝ E := Submodule.span ℝ (range fun j ↦ q j - p j)
    have hM : Mᗮ ≠ ⊥ := by
      intro h0
      have h1 := M.finrank_add_finrank_orthogonal
      have h2 : finrank ℝ M ≤ n := by
        have h3 := finrank_range_le_card (R := ℝ) fun j ↦ q j - p j
        rwa [Fintype.card_fin] at h3
      rw [h0, finrank_bot] at h1
      omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    have huj (j) : ⟪u, q j - p j⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal M u).1 hu _ (Submodule.subset_span (mem_range_self j))
    have hc : ContinuousOn (fun x ↦ ⟪u, x⟫) K := (continuous_const.inner continuous_id).continuousOn
    obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne hc
    obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hne hc
    refine ⟨Fin.snoc v u, Fin.snoc p a, Fin.snoc q b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.lastCases (by simpa using hu0) fun i ↦ by simpa using h.ne_zero i
    · exact Fin.lastCases (by simpa using ha) fun i ↦ by simpa using h.min_mem i
    · exact Fin.lastCases (by simpa using hb) fun i ↦ by simpa using h.max_mem i
    · exact Fin.lastCases (by simpa using fun x hx ↦ hamin hx) fun i ↦ by simpa using h.min_le i
    · exact Fin.lastCases (by simpa using fun x hx ↦ hbmax hx) fun i ↦ by simpa using h.le_max i
    · intro i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · intro j hj
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj.ne
        simpa using huj j
      · intro j hj
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans (Fin.castSucc_lt_last i)).ne
        simpa using h.orthogonal i j (Fin.castSucc_lt_castSucc_iff.1 hj)

namespace SupportingRun

/-- The body lies in the parallelotope. -/
theorem subset_parallelotope (h : SupportingRun K v p q) : K ⊆ supportingParallelotope v p q :=
  fun x hx i ↦ ⟨h.min_le i x hx, h.le_max i x hx⟩

/-- The convex hull of the contact points lies in the body. -/
theorem convexHull_subset (h : SupportingRun K v p q) (hK : Convex ℝ K) :
    convexHull ℝ (range p ∪ range q) ⊆ K :=
  convexHull_min (union_subset (range_subset_iff.2 h.min_mem) (range_subset_iff.2 h.max_mem)) hK

/-- A set with interior points has positive width in every direction `vᵢ`. -/
theorem inner_sub_pos (h : SupportingRun K v p q) (hi : (interior K).Nonempty) (i : Fin n) :
    0 < ⟪v i, q i - p i⟫ := by
  obtain ⟨z, hz⟩ := hi
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), z + t • v i ∈ K := by
    have hc : ContinuousAt (fun t : ℝ ↦ z + t • v i) 0 := by fun_prop
    exact (hc.eventually (by simpa using mem_interior_iff_mem_nhds.1 hz)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 := h.le_max i _ ht
  have h3 := h.min_le i z (interior_subset hz)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h4 : 0 < t * ‖v i‖ ^ 2 := mul_pos ht0 (pow_pos (norm_pos_iff.2 (h.ne_zero i)) 2)
  rw [inner_sub_right]
  linarith

/-- The product of the determinants of `v` and of the vectors `qᵢ - pᵢ` is the product of the
widths, since the matrix `⟪vᵢ, qⱼ - pⱼ⟫` is triangular. -/
theorem det_mul_det (h : SupportingRun K v p q) (o : OrthonormalBasis (Fin n) ℝ E) :
    o.toBasis.det v * o.toBasis.det (fun i ↦ q i - p i) = ∏ i, ⟪v i, q i - p i⟫ := by
  have h1 : (o.toBasis.toMatrix v).transpose * o.toBasis.toMatrix (fun i ↦ q i - p i) =
      Matrix.of fun i j ↦ ⟪v i, q j - p j⟫ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, o.repr_apply_apply, Matrix.of_apply]
    rw [← o.sum_inner_mul_inner (v i)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose (o.toBasis.toMatrix v),
    ← Matrix.det_mul, h1]
  exact Matrix.det_of_isUpperTriangular fun i j hij ↦ h.orthogonal i j hij

/-- The vectors `v₁, …, vₙ` are linearly independent, so that the `n` pairs of hyperplanes bound a
parallelotope. -/
theorem linearIndependent (h : SupportingRun K v p q) (hi : (interior K).Nonempty) :
    LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s g hg
  by_contra! hne
  obtain ⟨i, hi', hgi⟩ := hne
  let S := s.filter fun j ↦ g j ≠ 0
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi', hgi⟩⟩
  set m := S.min' hS with hm
  have hmS := Finset.mem_filter.1 (S.min'_mem hS)
  have h1 : ∑ j ∈ s, g j * ⟪v j, q m - p m⟫ = 0 := by
    simpa [sum_inner, real_inner_smul_left] using congrArg (fun x ↦ ⟪x, q m - p m⟫) hg
  rw [Finset.sum_eq_single m] at h1
  · exact (mul_ne_zero hmS.2 (h.inner_sub_pos hi m).ne') h1
  · intro j hj hjm
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · rw [h.orthogonal j m (lt_of_le_of_ne
        (S.min'_le j (Finset.mem_filter.2 ⟨hj, hgj⟩)) (Ne.symm hjm)), mul_zero]
  · exact fun h2 ↦ absurd hmS.1 h2

variable [MeasurableSpace E] [BorelSpace E]

private theorem volume_box [FiniteDimensional ℝ E] (o : OrthonormalBasis (Fin n) ℝ E)
    (a b : Fin n → ℝ) :
    volume {x : E | ∀ i, a i ≤ ⟪o i, x⟫ ∧ ⟪o i, x⟫ ≤ b i} = ∏ i, ENNReal.ofReal (b i - a i) := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin n)).comp o.measurePreserving_repr
  have h2 := h1.measure_preimage (s := Icc a b) measurableSet_Icc.nullMeasurableSet
  rw [Real.volume_Icc_pi] at h2
  rw [← h2]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Icc, Pi.le_def, forall_and,
    o.repr_apply_apply]

/-- **The volume of the parallelotope** is `|det (q₁ - p₁, …, qₙ - pₙ)|`. -/
theorem volume_parallelotope [FiniteDimensional ℝ E] (h : SupportingRun K v p q)
    (hi : (interior K).Nonempty)
    (o : OrthonormalBasis (Fin n) ℝ E) :
    volume (supportingParallelotope v p q) =
      ENNReal.ofReal |o.toBasis.det fun i ↦ q i - p i| := by
  have hw := h.inner_sub_pos hi
  have hprod := h.det_mul_det o
  have hpos : 0 < ∏ i, ⟪v i, q i - p i⟫ := Finset.prod_pos fun i _ ↦ hw i
  have hv : o.toBasis.det v ≠ 0 := left_ne_zero_of_mul (hprod ▸ hpos.ne')
  let L : E →ₗ[ℝ] E := ∑ i, (innerₛₗ ℝ (v i)).smulRight (o i)
  have hL (x : E) (i) : ⟪o i, L x⟫ = ⟪v i, x⟫ := by
    simp [L, inner_sum, real_inner_smul_right, o.inner_eq_ite]
  have hdet : LinearMap.det L = o.toBasis.det v := by
    rw [← LinearMap.det_toMatrix o.toBasis, Basis.det_apply,
      ← Matrix.det_transpose (o.toBasis.toMatrix v)]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      o.repr_apply_apply]
    rw [hL, real_inner_comm]
  have hpre : supportingParallelotope v p q =
      L ⁻¹' {x : E | ∀ i, ⟪v i, p i⟫ ≤ ⟪o i, x⟫ ∧ ⟪o i, x⟫ ≤ ⟪v i, q i⟫} := by
    ext x
    simp only [supportingParallelotope, mem_ofPred_eq, mem_preimage, hL]
  rw [hpre, Measure.addHaar_preimage_linearMap volume (hdet ▸ hv), volume_box, hdet,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by simpa [inner_sub_right] using (hw i).le,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [← inner_sub_right]
  rw [← hprod] at hpos ⊢
  rw [← abs_of_pos hpos, ← abs_mul, inv_mul_cancel_left₀ hv]

/-- **The volume of the parallelotope is at most `n!` times the volume of the convex hull of the
contact points**, for `n ≥ 1`. Since `Q ⊆ K ⊆ P`, both volumes approximate the volume of `K` up to a
factor `n!`. See J. Matoušek, *Lectures on Discrete Geometry*, p. 321. -/
theorem volume_parallelotope_le [FiniteDimensional ℝ E] [NeZero n]
    (h : SupportingRun K v p q) (hi : (interior K).Nonempty)
    (hn : finrank ℝ E = n) :
    volume (supportingParallelotope v p q) ≤
      n.factorial * volume (convexHull ℝ (range p ∪ range q)) := by
  let o : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  have hdet : o.toBasis.det (fun i ↦ q i - p i) ≠ 0 :=
    right_ne_zero_of_mul (h.det_mul_det o ▸
      (Finset.prod_pos fun i _ ↦ h.inner_sub_pos hi i).ne')
  obtain ⟨hli, hsp⟩ := (o.toBasis.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hdet)
  let d : Basis (Fin n) ℝ E := Basis.mk hli hsp.ge
  have hd (i) : d i = q i - p i := by simp [d]
  have hQne : (convexHull ℝ (range p ∪ range q)).Nonempty :=
    ⟨p 0, subset_convexHull ℝ _ (Or.inl (mem_range_self 0))⟩
  have h1 := ofReal_abs_det_div_factorial_le_volume o d (convex_convexHull ℝ (range p ∪ range q))
    hQne fun i ↦ ⟨p i, subset_convexHull ℝ _ (Or.inl (mem_range_self i)),
      subset_convexHull ℝ _ (Or.inr ⟨i, by rw [hd]; abel⟩)⟩
  have h2 : (d : Fin n → E) = fun i ↦ q i - p i := funext hd
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [h2, Fintype.card_fin] at h1
  rw [h.volume_parallelotope hi o]
  calc ENNReal.ofReal |o.toBasis.det fun i ↦ q i - p i|
      = n.factorial * ENNReal.ofReal (|o.toBasis.det fun i ↦ q i - p i| / n.factorial) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hf.le, mul_div_cancel₀ _ hf.ne']
    _ ≤ _ := by gcongr

end SupportingRun

end TopComb

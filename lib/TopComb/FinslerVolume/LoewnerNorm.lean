module

public import TopComb.FinslerVolume.JohnNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TopComb.MetricCurves.FinslerLength

/-!
# The Euclidean norm of the circumscribed ellipsoid of smallest volume

The unit ball of a norm `p` on `ℝⁿ` is contained in exactly one ellipsoid of smallest volume. The
Euclidean norm `loewnerNorm p`, whose unit ball is this ellipsoid, is the largest Euclidean norm
`≤ p` in the sense of volume. It is obtained by duality from the inscribed ellipsoid of largest
volume: `loewnerNorm p` is dual to `johnNorm p*`, where `p*` is the norm dual to `p`
(`dualSeminorm`).

## Main results

* `loewnerNorm_le`, `loewnerNorm_comp`: the norm `loewnerNorm p` is at most `p`, and it is natural
  with respect to linear automorphisms.
* `IsNormVolume.apply_loewnerNorm`: every volume of norms has at `loewnerNorm p` the value
  `circumscribedVolume p`.
* `continuousOn_dualSeminorm`, `continuousOn_loewnerNorm`: the norms `p*` and `loewnerNorm p` depend
  continuously on `p`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 5.5.15
-/

@[expose] public section

open Module Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {p : Seminorm ℝ (𝔼 n)}

theorem det_adjoint_eq (A : 𝔼 n →ₗ[ℝ] 𝔼 n) :
    LinearMap.det (LinearMap.adjoint A) = LinearMap.det A :=
  (LinearMap.det_adjoint A).trans (star_trivial _)

/-! ### The dual norm -/

theorem exists_dualSeminorm (hp : IsDefinite p) : ∃ q : Seminorm ℝ (𝔼 n), ∀ w C, 0 ≤ C →
    (q w ≤ C ↔ ∀ v, ⟪w, v⟫ ≤ C * p v) := by
  obtain ⟨V, _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  let T : 𝔼 n →ₗ[ℝ] V →L[ℝ] ℝ :=
    { toFun := fun w ↦ (innerSL ℝ w).comp (e.symm : V →L[ℝ] 𝔼 n)
      map_add' := fun w w' ↦ by ext; simp
      map_smul' := fun c w ↦ by ext; simp }
  have hT (w : 𝔼 n) (v : 𝔼 n) : T w (e v) = ⟪w, v⟫ := by simp [T]
  refine ⟨(normSeminorm ℝ (V →L[ℝ] ℝ)).comp T, fun w C hC ↦ ⟨fun h v ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [← hT, ← he]
    exact (le_abs_self _).trans ((T w).le_of_opNorm_le h (e v))
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
    have h1 := h (e.symm y)
    have h2 := h (-e.symm y)
    rw [← hT, ← he, e.apply_symm_apply] at h1
    rw [inner_neg_right, map_neg_eq_map, ← hT, ← he, e.apply_symm_apply] at h2
    exact abs_le.2 ⟨by linarith, h1⟩

open Classical in
/-- The norm that is dual to a norm `p` on `ℝⁿ`: the smallest `C ≥ 0` with `⟪w, v⟫ ≤ C p(v)`. -/
noncomputable def dualSeminorm (p : Seminorm ℝ (𝔼 n)) : Seminorm ℝ (𝔼 n) :=
  if hp : IsDefinite p then (exists_dualSeminorm hp).choose else p

theorem dualSeminorm_le_iff (hp : IsDefinite p) {w : 𝔼 n} {C : ℝ} (hC : 0 ≤ C) :
    dualSeminorm p w ≤ C ↔ ∀ v, ⟪w, v⟫ ≤ C * p v := by
  rw [dualSeminorm, dite_eq_left hp]
  exact (exists_dualSeminorm hp).choose_spec w C hC

theorem inner_le_dualSeminorm_mul (hp : IsDefinite p) (w v : 𝔼 n) :
    ⟪w, v⟫ ≤ dualSeminorm p w * p v :=
  (dualSeminorm_le_iff hp (apply_nonneg _ w)).1 le_rfl v

theorem isDefinite_dualSeminorm (hp : IsDefinite p) : IsDefinite (dualSeminorm p) := fun w hw ↦ by
  have h := inner_le_dualSeminorm_mul hp w w
  rw [hw, zero_mul, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- The dual norm of `p ∘ A` at `Aᵀ w` is the dual norm of `p` at `w`. -/
theorem dualSeminorm_comp_adjoint (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hA : LinearMap.det A ≠ 0) (w : 𝔼 n) :
    dualSeminorm (p.comp A) (LinearMap.adjoint A w) = dualSeminorm p w := by
  have hpA := hp.comp (injective_of_det_ne_zero hA)
  obtain ⟨B, hAB, -, -⟩ := exists_inverse hA
  refine le_antisymm ((dualSeminorm_le_iff hpA (apply_nonneg _ _)).2 fun v ↦ ?_)
    ((dualSeminorm_le_iff hp (apply_nonneg _ _)).2 fun v ↦ ?_)
  · rw [LinearMap.adjoint_inner_left]
    exact inner_le_dualSeminorm_mul hp w (A v)
  · have h1 := inner_le_dualSeminorm_mul hpA (LinearMap.adjoint A w) (B v)
    rwa [LinearMap.adjoint_inner_left, Seminorm.comp_apply, ← LinearMap.comp_apply A, hAB] at h1

theorem dualSeminorm_le_mul {q : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) (hq : IsDefinite q) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v, p v ≤ C * q v) (w : 𝔼 n) : dualSeminorm q w ≤ C * dualSeminorm p w := by
  refine (dualSeminorm_le_iff hq (mul_nonneg hC (apply_nonneg _ _))).2 fun v ↦ ?_
  refine (inner_le_dualSeminorm_mul hp w v).trans ?_
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (h v) (apply_nonneg _ _)

/-- The dual norm depends continuously on the norm. -/
theorem continuousOn_dualSeminorm {P : 𝔼 n → Seminorm ℝ (𝔼 n)} {Ω : Set (𝔼 n)} (hΩ : IsOpen Ω)
    (hdef : ∀ x ∈ Ω, IsDefinite (P x))
    (hP : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ P z.1 z.2) (Ω ×ˢ univ)) :
    ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ dualSeminorm (P z.1) z.2) (Ω ×ˢ univ) := by
  have hF : MetricCurves.IsFinsler (fun x v ↦ P x v) Ω :=
    ⟨hP, fun x k v ↦ map_smul_eq_mul (P x) k v, fun x hx v hv ↦ (hdef x hx).pos hv⟩
  rintro ⟨x₀, v₀⟩ ⟨hx₀ : x₀ ∈ Ω, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hp₀ := hdef x₀ hx₀
  have hc : Continuous (dualSeminorm (P x₀)) := (isDefinite_dualSeminorm hp₀).continuous
  set r := dualSeminorm (P x₀) v₀
  have hev {C : ℝ} (hC : 1 < C) : ∀ᶠ z : 𝔼 n × 𝔼 n in 𝓝 (x₀, v₀),
      dualSeminorm (P z.1) z.2 ≤ C * dualSeminorm (P x₀) z.2 ∧
        C⁻¹ * dualSeminorm (P x₀) z.2 ≤ dualSeminorm (P z.1) z.2 := by
    have hC0 : 0 < C := one_pos.trans hC
    have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ∧ ∀ v, P x v ≤ C * P x₀ v ∧ P x₀ v ≤ C * P x v :=
      (hΩ.eventually_mem hx₀).and (hF.eventually_le_mul hΩ hx₀ hC)
    filter_upwards [(continuous_fst.tendsto (x₀, v₀)).eventually h1] with z hz
    refine ⟨dualSeminorm_le_mul hp₀ (hdef _ hz.1) hC0.le (fun v ↦ (hz.2 v).2) _, ?_⟩
    rw [inv_mul_le_iff₀ hC0]
    exact dualSeminorm_le_mul (hdef _ hz.1) hp₀ hC0.le (fun v ↦ (hz.2 v).1) _
  have hlim (c : ℝ) : Tendsto (fun z : 𝔼 n × 𝔼 n ↦ c * dualSeminorm (P x₀) z.2) (𝓝 (x₀, v₀))
      (𝓝 (c * r)) := ((hc.comp continuous_snd).tendsto (x₀, v₀)).const_mul c
  have h1 : Tendsto (fun C : ℝ ↦ C * r) (𝓝[>] 1) (𝓝 r) := by
    have h : Tendsto (fun C : ℝ ↦ C * r) (𝓝 1) (𝓝 (1 * r)) := tendsto_id.mul_const r
    rw [one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun C : ℝ ↦ C⁻¹ * r) (𝓝[>] 1) (𝓝 r) := by
    have h : Tendsto (fun C : ℝ ↦ C⁻¹ * r) (𝓝 1) (𝓝 (1⁻¹ * r)) :=
      (tendsto_inv₀ one_ne_zero).mul_const r
    rw [inv_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨C, hC, hC1⟩ := ((h2.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    filter_upwards [hev hC1, (hlim C⁻¹).eventually (lt_mem_nhds hC)] with z hz hz' using
      hz'.trans_le hz.2
  · obtain ⟨C, hC, hC1⟩ := ((h1.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    filter_upwards [hev hC1, (hlim C).eventually (gt_mem_nhds hC)] with z hz hz' using
      hz.1.trans_lt hz'

/-! ### The circumscribed ellipsoid -/

/-- The Euclidean norm whose unit ball is the ellipsoid of smallest volume that contains the unit
ball of the norm `p`. -/
noncomputable def loewnerNorm (p : Seminorm ℝ (𝔼 n)) : Seminorm ℝ (𝔼 n) :=
  dualSeminorm (johnNorm (dualSeminorm p))

/-- The norm `loewnerNorm p` in terms of an ellipsoid of largest volume in the dual unit ball. -/
theorem loewnerNorm_apply (hp : IsDefinite p) {L : 𝔼 n →L[ℝ] 𝔼 n}
    (hL : IsInscribed (dualSeminorm p) L) (v : 𝔼 n) :
    loewnerNorm p v = ‖LinearMap.adjoint (L : 𝔼 n →ₗ[ℝ] 𝔼 n) v‖ := by
  have hd := isDefinite_dualSeminorm hp
  have hj := isDefinite_johnNorm hd
  set w := LinearMap.adjoint (L : 𝔼 n →ₗ[ℝ] 𝔼 n) v
  have hw (y : 𝔼 n) : ⟪v, L y⟫ = ⟪w, y⟫ :=
    (LinearMap.adjoint_inner_left (L : 𝔼 n →ₗ[ℝ] 𝔼 n) y v).symm
  refine le_antisymm ((dualSeminorm_le_iff hj (norm_nonneg _)).2 fun u ↦ ?_) ?_
  · obtain ⟨y, rfl⟩ : ∃ y, L y = u := ⟨_, (inverse_apply_eq (hL.det_ne_zero hd)).2.2 u⟩
    rw [johnNorm_apply hd hL, hw]
    exact real_inner_le_norm _ _
  · have h := inner_le_dualSeminorm_mul hj v (L w)
    rw [johnNorm_apply hd hL, hw, real_inner_self_eq_norm_mul_norm] at h
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]
      exact apply_nonneg _ _
    · exact le_of_mul_le_mul_right h h0

/-- The norm `loewnerNorm p` is less than or equal to `p`. -/
theorem loewnerNorm_le (hp : IsDefinite p) : loewnerNorm p ≤ p := fun v ↦ by
  obtain ⟨L, hL⟩ := exists_isInscribed (isDefinite_dualSeminorm hp)
  rw [loewnerNorm_apply hp hL]
  set w := LinearMap.adjoint (L : 𝔼 n →ₗ[ℝ] 𝔼 n) v
  have h1 : ⟪L w, v⟫ = ‖w‖ * ‖w‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    exact (LinearMap.adjoint_inner_right (L : 𝔼 n →ₗ[ℝ] 𝔼 n) w v).symm
  have h2 := (inner_le_dualSeminorm_mul hp (L w) v).trans
    (mul_le_mul_of_nonneg_right (hL.1 w) (apply_nonneg p v))
  rw [h1] at h2
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]
    exact apply_nonneg _ _
  · exact le_of_mul_le_mul_left h2 h0

/-- The largest determinants for a norm and for its dual norm agree. -/
theorem maxDet_dualSeminorm (hp : IsDefinite p) :
    maxDet (dualSeminorm p) (normSeminorm ℝ (𝔼 n)) = circumscribedVolume p := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  have hd := isDefinite_dualSeminorm hp
  refine le_antisymm ?_ ?_
  · obtain ⟨L, hL⟩ := exists_isInscribed hd
    rw [← hL.2, ContinuousLinearMap.det, ← det_adjoint_eq]
    exact abs_det_le_maxDet hE hp fun v ↦
      (loewnerNorm_apply hp hL v).symm.trans_le (loewnerNorm_le hp v)
  · obtain ⟨L, hL, h1, -⟩ := exists_maxDet hE hp
    rw [circumscribedVolume, ← h1, ← det_adjoint_eq]
    refine abs_det_le_maxDet hd hE fun y ↦
      (dualSeminorm_le_iff hp (C := ‖y‖) (norm_nonneg _)).2 fun v ↦ ?_
    rw [LinearMap.adjoint_inner_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hL v) (norm_nonneg _))

/-- The norm `loewnerNorm p` is Euclidean: it is the norm of the image under a linear
automorphism. -/
theorem exists_loewnerNorm_eq (hp : IsDefinite p) :
    ∃ B : 𝔼 n →ₗ[ℝ] 𝔼 n, (∀ v, loewnerNorm p v = ‖B v‖) ∧ LinearMap.det B ≠ 0 ∧
      |LinearMap.det B| = circumscribedVolume p := by
  have hd := isDefinite_dualSeminorm hp
  obtain ⟨L, hL⟩ := exists_isInscribed hd
  have hdet : LinearMap.det (LinearMap.adjoint (L : 𝔼 n →ₗ[ℝ] 𝔼 n)) = L.det :=
    det_adjoint_eq _
  exact ⟨_, loewnerNorm_apply hp hL, hdet.symm ▸ hL.det_ne_zero hd,
    by rw [hdet, hL.2, maxDet_dualSeminorm hp]⟩

theorem isDefinite_loewnerNorm (hp : IsDefinite p) : IsDefinite (loewnerNorm p) :=
  isDefinite_dualSeminorm (isDefinite_johnNorm (isDefinite_dualSeminorm hp))

/-- Every volume of norms has at `loewnerNorm p` the circumscribed Euclidean volume of `p` as its
value. -/
theorem IsNormVolume.apply_loewnerNorm {ν : Seminorm ℝ (𝔼 n) → ℝ} (hν : IsNormVolume ν)
    (hp : IsDefinite p) : ν (loewnerNorm p) = circumscribedVolume p := by
  obtain ⟨B, hB, hd, hdet⟩ := exists_loewnerNorm_eq hp
  have h : loewnerNorm p = (normSeminorm ℝ (𝔼 n)).comp B := Seminorm.ext hB
  rw [h, hν.comp (IsDefinite.normSeminorm _) hd, hν.euclidean, mul_one, hdet]

/-- The norm `loewnerNorm p` is natural with respect to linear automorphisms. -/
theorem loewnerNorm_comp (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n} (hA : LinearMap.det A ≠ 0) :
    loewnerNorm (p.comp A) = (loewnerNorm p).comp A := by
  have hpA := hp.comp (injective_of_det_ne_zero hA)
  have hAt : LinearMap.det (LinearMap.adjoint A) ≠ 0 := by rwa [det_adjoint_eq]
  have h1 : (dualSeminorm (p.comp A)).comp (LinearMap.adjoint A) = dualSeminorm p :=
    Seminorm.ext fun w ↦ dualSeminorm_comp_adjoint hp hA w
  have h2 := johnNorm_comp (isDefinite_dualSeminorm hpA) hAt
  rw [h1] at h2
  have h3 := isDefinite_johnNorm (isDefinite_dualSeminorm hpA)
  ext v
  have h4 := dualSeminorm_comp_adjoint h3 hAt v
  rw [LinearMap.adjoint_adjoint, ← h2] at h4
  exact h4.symm

/-- **The circumscribed ellipsoid of smallest volume depends continuously on the norm.** -/
theorem continuousOn_loewnerNorm {P : 𝔼 n → Seminorm ℝ (𝔼 n)} {Ω : Set (𝔼 n)} (hΩ : IsOpen Ω)
    (hdef : ∀ x ∈ Ω, IsDefinite (P x))
    (hP : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ P z.1 z.2) (Ω ×ˢ univ)) :
    ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ loewnerNorm (P z.1) z.2) (Ω ×ˢ univ) :=
  continuousOn_dualSeminorm hΩ
    (fun x hx ↦ isDefinite_johnNorm (isDefinite_dualSeminorm (hdef x hx)))
    (continuousOn_johnNorm hΩ (fun x hx ↦ isDefinite_dualSeminorm (hdef x hx))
      (continuousOn_dualSeminorm hΩ hdef hP))

end TopComb.FinslerVolume

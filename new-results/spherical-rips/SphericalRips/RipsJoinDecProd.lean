import SphericalRips.RipsJoinDecTilt

/-!
# The join decomposition of a realization in general position (proof of Theorem `thm:join`)

For a simplicial complex `K` with vertex vectors `E : ι → ℝ^m` in general position on its faces
(`GenFaces E K`), the weak realization is covered by the open sets
`U = tiltSet E` (points balanced by some tilt) and `V = vSet E` (points of nonzero mean).

* `pEquiv`: `U ∩ V ≃ S^{m-1} × Z` through `μ ↦ (m(μ)/‖m(μ)‖, T_{w_μ} μ)`, with inverse
  `(x, ν) ↦ T_x ν`. The direction of the mean of `T_x ν` is homotopic to `x` by normalized
  segments, because `⟨x, m(T_x ν)⟩ > 0` (`inner_tM_pos`).
* `joinMap`: the map `|K| → S^{m-1} ∗ Z`, `μ ↦ [m(μ)/‖m(μ)‖, T_{w_μ} μ, 1 - ρ(μ)]`.
* `exists_homotopyEquiv_joinMap`: **if the normalized mean `V → S^{m-1}` is a homotopy
  equivalence, then `joinMap` is a homotopy equivalence** (the gluing lemma for the cover
  `{U, V}` against the cover `{t < 1, t > 0}` of the join).
* `joinMap_natural`: the map is natural for inclusions of complexes.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TauCeti.SetLike
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {m : ℕ}

/-- The unit sphere of `ℝ^m`. -/
abbrev SphM (m : ℕ) := ↥(Metric.sphere (0 : Eu m) 1)

/-- Normalization `v ↦ v / ‖v‖`. -/
def nrm (v : Eu m) : Eu m := ‖v‖⁻¹ • v

theorem nrm_mem {v : Eu m} (hv : v ≠ 0) : nrm v ∈ Metric.sphere (0 : Eu m) 1 := by
  rw [mem_sphere_zero_iff_norm, nrm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem nrm_of_mem {x : Eu m} (hx : x ∈ Metric.sphere (0 : Eu m) 1) : nrm x = x := by
  rw [nrm, mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]

theorem nrm_smul {c : ℝ} (hc : 0 < c) (v : Eu m) : nrm (c • v) = nrm v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [nrm]
  rw [nrm, nrm, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

theorem continuousAt_nrm {v : Eu m} (hv : v ≠ 0) : ContinuousAt nrm v :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul continuousAt_id

theorem continuous_nrm_comp {Y : Type*} [TopologicalSpace Y] {h : Y → Eu m} (hc : Continuous h)
    (hne : ∀ y, h y ≠ 0) : Continuous fun y => nrm (h y) := by
  unfold nrm
  exact (hc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hne y)).smul hc

theorem inner_nrm_pos {v w : Eu m} (h : 0 < ⟪v, w⟫) : 0 < ⟪nrm v, w⟫ := by
  have hv : v ≠ 0 := by rintro rfl; simp at h
  rw [nrm, inner_smul_left]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) h

/-- Two maps into the sphere with pointwise positive inner product are homotopic. -/
theorem homotopic_sph_of_inner_pos {Y : Type*} [TopologicalSpace Y] {f g : C(Y, SphM m)}
    (h : ∀ y, 0 < ⟪(f y : Eu m), (g y : Eu m)⟫) : f.Homotopic g := by
  have hne : ∀ (s : I) (y : Y), (1 - (s : ℝ)) • (f y : Eu m) + (s : ℝ) • (g y : Eu m) ≠ 0 := by
    intro s y h0
    have hf : ⟪(f y : Eu m), (f y : Eu m)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (f y).2, one_pow]
    have hg : ⟪(g y : Eu m), (g y : Eu m)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (g y).2, one_pow]
    have h1 := congrArg (fun v => ⟪v, (f y : Eu m) + (g y : Eu m)⟫) h0
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_zero_left, hf, hg,
      real_inner_comm (f y : Eu m) (g y : Eu m), RCLike.conj_to_real] at h1
    have := h y
    nlinarith
  refine ⟨{ toFun := fun q =>
              ⟨nrm ((1 - (q.1 : ℝ)) • (f q.2 : Eu m) + (q.1 : ℝ) • (g q.2 : Eu m)),
                nrm_mem (hne q.1 q.2)⟩
            continuous_toFun := ?_
            map_zero_left := fun y => Subtype.ext ?_
            map_one_left := fun y => Subtype.ext ?_ }⟩
  · have hc : Continuous fun q : I × Y =>
        (1 - (q.1 : ℝ)) • (f q.2 : Eu m) + (q.1 : ℝ) • (g q.2 : Eu m) := by fun_prop
    exact (continuous_nrm_comp hc fun q => hne q.1 q.2).subtype_mk _
  · simp [nrm_of_mem (f y).2]
  · simp [nrm_of_mem (g y).2]

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {E : ι → Eu m}

/-! ## Positivity of the tilted mean -/

/-- For a balanced point `ν` in general position and `v ≠ 0`, the tilt `T_v ν` has mean with
positive inner product with `v`: `⟨v, ∑ ν(i) e^{⟨v, E i⟩} E i⟩ > 0`. -/
theorem inner_tM_pos (hK : GenFaces E K) {μ : Realization K} (hμ : μ ∈ zeroSet E) {v : Eu m}
    (hv : v ≠ 0) : 0 < ⟪v, tM E v μ⟫ := by
  classical
  have hm : meanR E μ = 0 := hμ
  have hsum : ⟪v, tM E v μ⟫ =
      ∑ i ∈ μ.1.support, μ.1 i * (⟪v, E i⟫ * (exp ⟪v, E i⟫ - 1)) := by
    have h0 : ∑ i ∈ μ.1.support, μ.1 i * ⟪v, E i⟫ = 0 := by
      have := congrArg (fun w => ⟪v, w⟫) hm
      simp only [meanR, Finsupp.sum, inner_sum, inner_smul_right, inner_zero_right] at this
      exact this
    rw [tM, Finsupp.sum, inner_sum]
    simp only [inner_smul_right]
    rw [← sub_zero (∑ i ∈ μ.1.support, _), ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  have hnn : ∀ i ∈ μ.1.support, 0 ≤ μ.1 i * (⟪v, E i⟫ * (exp ⟪v, E i⟫ - 1)) := fun i _ =>
    mul_nonneg (Realization.nonneg K μ i) (mul_exp_sub_one_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun h => hv ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm
  have ha : ∀ i ∈ μ.1.support, ⟪v, E i⟫ = 0 := fun i hi =>
    eq_zero_of_mul_exp_sub_one ((mul_eq_zero.1 (hz i hi)).resolve_left
      (Finsupp.mem_support_iff.1 hi))
  have htM : tM E v μ = 0 := by
    rw [← hm, tM, meanR, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ha i hi, exp_zero, mul_one]
  have h1 := eq_balP hK htM
  have h2 := eq_balP hK (show tM E 0 μ = 0 by rw [tM_zero]; exact hm)
  rw [h1, ← h2]

/-! ## Continuity in the weak topology -/

theorem continuous_tiltPt₂ : Continuous fun p : Eu m × Realization K => tiltPt E p.1 p.2 :=
  continuous_prod_iff_faceInclusion.2 fun τ =>
    continuous_tiltPt_face τ continuous_snd continuous_fst

theorem continuous_tM₂ : Continuous fun p : Eu m × Realization K => tM E p.1 p.2 :=
  continuous_prod_iff_faceInclusion.2 fun τ =>
    continuous_tM_face τ continuous_snd continuous_fst

theorem continuous_balP_tiltSet (hK : GenFaces E K) :
    Continuous fun μ : tiltSet (K := K) E => balP E μ.1 :=
  continuous_tiltSet_of_face hK fun τ => continuous_balP_face hK τ

/-! ## The cover -/

variable (E) in
/-- The set `V` of points with nonzero mean. -/
def vSet : Set (Realization K) := {μ | meanR E μ ≠ 0}

theorem isOpen_vSet : IsOpen (vSet (K := K) E) :=
  isOpen_ne_fun continuous_meanR continuous_const

theorem mem_vSet_of_not_mem_tiltSet {μ : Realization K} (h : μ ∉ tiltSet E) : μ ∈ vSet E :=
  fun h' => h (zeroSet_subset_tiltSet h')

theorem balP_ne_zero (hK : GenFaces E K) {μ : Realization K} (hU : μ ∈ tiltSet E)
    (hV : μ ∈ vSet E) : balP E μ ≠ 0 := fun h => hV ((balP_eq_zero_iff hK hU).1 h)

theorem tiltPt_neg_balP (μ : Realization K) : tiltPt E (-balP E μ) (nuPt E μ) = μ := by
  rw [nuPt, tiltPt_tiltPt, add_neg_cancel, tiltPt_zero]

theorem nuPt_tiltPt (hK : GenFaces E K) {ν : Realization K} (hν : ν ∈ zeroSet E) (v : Eu m) :
    nuPt E (tiltPt E v ν) = ν := by
  rw [nuPt, balP_tiltPt hK (zeroSet_subset_tiltSet hν), tiltPt_tiltPt, add_sub_cancel,
    ← nuPt, nuPt_of_mem_zeroSet hK hν]

theorem meanR_tiltPt_ne_zero (hK : GenFaces E K) {ν : Realization K} (hν : ν ∈ zeroSet E)
    {v : Eu m} (hv : v ≠ 0) : meanR E (tiltPt E v ν) ≠ 0 := by
  rw [meanR_tiltPt]
  refine smul_ne_zero (inv_ne_zero (tZ_pos v ν).ne') fun h => ?_
  have := inner_tM_pos hK hν hv
  rw [h, inner_zero_right] at this
  exact lt_irrefl _ this

/-- The mean of `μ ∈ U ∩ V` has positive inner product with `-w_μ`. -/
theorem inner_meanR_neg_balP_pos (hK : GenFaces E K) {μ : Realization K} (hU : μ ∈ tiltSet E)
    (hV : μ ∈ vSet E) : 0 < ⟪meanR E μ, -balP E μ⟫ := by
  have hν := nuPt_mem_zeroSet hU
  have hw : -balP E μ ≠ 0 := neg_ne_zero.2 (balP_ne_zero hK hU hV)
  have he : meanR E μ = meanR E (tiltPt E (-balP E μ) (nuPt E μ)) := by
    rw [tiltPt_neg_balP]
  rw [he, meanR_tiltPt, inner_smul_left, real_inner_comm]
  exact mul_pos (by simpa using (tZ_pos _ _)) (inner_tM_pos hK hν hw)

/-! ## `U ∩ V ≃ S × Z` -/

/-- The normalized mean `V → S^{m-1}`. -/
def hSMap : C(vSet (K := K) E, SphM m) :=
  ⟨fun μ => ⟨nrm (meanR E μ.1), nrm_mem μ.2⟩, by
    exact (continuous_nrm_comp ((continuous_meanR (E := E) (K := K)).comp
      continuous_subtype_val) fun μ => μ.2).subtype_mk _⟩

/-- `U ∩ V → S × Z`, `μ ↦ (m(μ)/‖m(μ)‖, T_{w_μ} μ)`. -/
def pMap (hK : GenFaces E K) : C(↥(tiltSet (K := K) E ∩ vSet E), SphM m × ZSl E K) :=
  ⟨fun μ => (hSMap ⟨μ.1, μ.2.2⟩, nuMap hK ⟨μ.1, μ.2.1⟩), by
    refine Continuous.prodMk ?_ ?_
    · exact hSMap.continuous.comp (continuous_subtype_val.subtype_mk fun μ => μ.2.2)
    · exact (nuMap hK).continuous.comp (continuous_subtype_val.subtype_mk fun μ => μ.2.1)⟩

/-- `S × Z → U ∩ V`, `(x, ν) ↦ T_x ν`. -/
def gMap (hK : GenFaces E K) : C(SphM m × ZSl E K, ↥(tiltSet (K := K) E ∩ vSet E)) :=
  ⟨fun q => ⟨tiltPt E (q.1 : Eu m) q.2.1,
      tiltPt_mem_tiltSet (zeroSet_subset_tiltSet q.2.2) _,
      meanR_tiltPt_ne_zero hK q.2.2 (ne_zero_of_mem_unit_sphere q.1)⟩, by
    have h : Continuous fun q : SphM m × ZSl E K => ((q.1 : Eu m), (q.2 : Realization K)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk ((continuous_tiltPt₂ (E := E) (K := K)).comp h) _⟩

theorem pMap_gMap_homotopic (hK : GenFaces E K) :
    ((pMap hK).comp (gMap hK)).Homotopic (ContinuousMap.id (SphM m × ZSl E K)) := by
  let f : C(SphM m × ZSl E K, SphM m) := ContinuousMap.fst.comp ((pMap hK).comp (gMap hK))
  have heq : (pMap hK).comp (gMap hK) = f.prodMk ContinuousMap.snd := by
    ext q : 1
    refine Prod.ext rfl (Subtype.ext ?_)
    exact nuPt_tiltPt hK q.2.2 _
  have hid : ContinuousMap.id (SphM m × ZSl E K) =
      (ContinuousMap.fst : C(SphM m × ZSl E K, SphM m)).prodMk ContinuousMap.snd := rfl
  rw [heq, hid]
  refine ContinuousMap.Homotopic.prodMk (homotopic_sph_of_inner_pos fun q => ?_) (.refl _)
  change 0 < ⟪nrm (meanR E (tiltPt E (q.1 : Eu m) q.2.1)), (q.1 : Eu m)⟫
  refine inner_nrm_pos ?_
  rw [meanR_tiltPt, inner_smul_left, real_inner_comm]
  exact mul_pos (by simpa using tZ_pos _ _)
    (inner_tM_pos hK q.2.2 (ne_zero_of_mem_unit_sphere q.1))

/-- The tilt parameters along the homotopy `g ∘ p ≃ id`. -/
def pth (s : I) (μ : Realization K) : Eu m :=
  (1 - (s : ℝ)) • nrm (meanR E μ) + (s : ℝ) • (-balP E μ)

theorem inner_pth_pos (hK : GenFaces E K) (s : I) {μ : Realization K} (hU : μ ∈ tiltSet E)
    (hV : μ ∈ vSet E) : 0 < ⟪pth (E := E) s μ, -balP E μ⟫ := by
  have h1 := inner_nrm_pos (inner_meanR_neg_balP_pos hK hU hV)
  have h2 : 0 < ⟪-balP E μ, -balP E μ⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (neg_ne_zero.2 (balP_ne_zero hK hU hV))) 2
  rw [pth, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have := s.2.1
  have := s.2.2
  rcases eq_or_lt_of_le s.2.1 with h | h
  · rw [← h]; simpa using h1
  · nlinarith

theorem pth_ne_zero (hK : GenFaces E K) (s : I) {μ : Realization K} (hU : μ ∈ tiltSet E)
    (hV : μ ∈ vSet E) : pth (E := E) s μ ≠ 0 := fun h => by
  have := inner_pth_pos hK s hU hV
  rw [h, inner_zero_left] at this
  exact lt_irrefl _ this

theorem gMap_pMap_homotopic (hK : GenFaces E K) :
    ((gMap hK).comp (pMap hK)).Homotopic (ContinuousMap.id ↥(tiltSet (K := K) E ∩ vSet E)) := by
  have hb : Continuous fun μ : ↥(tiltSet (K := K) E ∩ vSet E) => balP E μ.1 :=
    (continuous_balP_tiltSet hK).comp (continuous_subtype_val.subtype_mk fun μ => μ.2.1)
  let incl : C(↥(tiltSet (K := K) E ∩ vSet E), tiltSet (K := K) E) :=
    ⟨fun μ => ⟨μ.1, μ.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hnu : Continuous fun μ : ↥(tiltSet (K := K) E ∩ vSet E) => nuPt E μ.1 :=
    continuous_subtype_val.comp ((nuMap hK).comp incl).continuous
  have hm : Continuous fun μ : ↥(tiltSet (K := K) E ∩ vSet E) => meanR E μ.1 :=
    (continuous_meanR (E := E) (K := K)).comp continuous_subtype_val
  have hn : Continuous fun μ : ↥(tiltSet (K := K) E ∩ vSet E) => nrm (meanR E μ.1) :=
    continuous_nrm_comp hm fun μ => (μ.2.2 : meanR E μ.1 ≠ 0)
  refine ⟨{ toFun := fun q => ⟨tiltPt E (pth q.1 q.2.1) (nuPt E q.2.1),
      tiltPt_mem_tiltSet (zeroSet_subset_tiltSet (nuPt_mem_zeroSet q.2.2.1)) _,
      meanR_tiltPt_ne_zero hK (nuPt_mem_zeroSet q.2.2.1) (pth_ne_zero hK q.1 q.2.2.1 q.2.2.2)⟩
            continuous_toFun := ?_
            map_zero_left := fun μ => Subtype.ext ?_
            map_one_left := fun μ => Subtype.ext ?_ }⟩
  · refine Continuous.subtype_mk ((continuous_tiltPt₂ (E := E) (K := K)).comp
      (Continuous.prodMk ?_ (hnu.comp continuous_snd))) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hn.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul ((hb.comp continuous_snd).neg))
  · simp [pth, gMap, pMap, hSMap, nuMap]
  · simp only [pth, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
      ContinuousMap.id_apply]
    exact tiltPt_neg_balP μ.1

/-- **`U ∩ V ≃ S^{m-1} × Z`.** -/
def pEquiv (hK : GenFaces E K) : ↥(tiltSet (K := K) E ∩ vSet E) ≃ₕ SphM m × ZSl E K where
  toFun := pMap hK
  invFun := gMap hK
  left_inv := gMap_pMap_homotopic hK
  right_inv := pMap_gMap_homotopic hK

end SphericalRips.JoinDec

module

public import TopComb.Manifold.StrongWhitney.DimLE
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

@[expose] public section

/-!
# Generic linear projections of a family of parametrized pieces

Whitney's generic projection, in local coordinates. Let `φ i : ℝ^p → F` (`i` in a countable
index type) be `C^∞` on open sets `T i`, immersive, with secants and tangent vectors in general
position (`GeneralPosition`: for distinct values, the secant and the two tangent spaces are
linearly independent, and the two secants from a point to two others are independent). Then for
almost every linear map `A : F → ℝ^m`:

* `m ≥ 2p`: every `A ∘ φ i` is an immersion;
* `m ≥ 2p + 1`: `A` separates distinct values;
* `m = 2p`: at every double point the two branches are transverse, and there are no triple points.

Each failure is a solution `(q, A)` of a linear equation `Ψ (q, A) = 0` that is onto in `A`, with
`q` in a set of dimension smaller than the number of equations (`smoothDimLE_bad_params`):

* immersion: `A (Dφ_i(u) v) = 0`, `(u, v) ∈ T i × S^{p-1}`: `2p - 1 < m` unknowns;
* injectivity: `A (φ_i u - φ_j w) = 0`: `2p < m`;
* transversality: `A (φ_i u - φ_j w) = 0` and `λ ∘ A ∘ Dφ_i(u) = 0`, `λ ∘ A ∘ Dφ_j(w) = 0` for a
  unit covector `λ`: `2p + m - 1` unknowns, `m + 2p` equations;
* triple points: `A (φ_i u - φ_j w) = 0`, `A (φ_i u - φ_k z) = 0`: `3p < 2m`.

## Main results

* `TopComb.StrongWhitney.GeneralPosition`: the hypotheses.
* `TopComb.StrongWhitney.GeneralPosition.exists_odd`: a linear `A : F → ℝ^{2p+1}` making every
  piece immersive and separating distinct values.
* `TopComb.StrongWhitney.GeneralPosition.exists_even`: a linear `A : F → ℝ^{2p}` making every
  piece immersive, with transverse double points and no triple points.
-/

noncomputable section

open Set Function Metric Module Topology
open scoped ContDiff RealInnerProductSpace

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- In finite dimensions, a continuous linear map on the image of an injective map `J` extends:
every `R` factors as `B ∘ J`. -/
theorem exists_comp_eq_of_injective {W F V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (J : W →L[ℝ] F) (hJ : Injective J) (R : W →L[ℝ] V) :
    ∃ B : F →L[ℝ] V, ∀ w, B (J w) = R w := by
  obtain ⟨K, hK⟩ := (J : W →ₗ[ℝ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hJ)
  refine ⟨R.comp (LinearMap.toContinuousLinearMap K), fun w => ?_⟩
  have := LinearMap.congr_fun hK w
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at this
  simp [this]

theorem finrank_strongDual_euclidean (p : ℕ) : finrank ℝ (E p →L[ℝ] ℝ) = p := by
  rw [← (LinearMap.toContinuousLinearMap : (E p →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E p →L[ℝ] ℝ)).finrank_eq]
  exact (Subspace.dual_finrank_eq (K := ℝ) (V := E p)).trans finrank_euclideanSpace_fin

/-- Linear maps into `ℝ^m`, `m ≥ 1`, from a nontrivial finite-dimensional space form a space of
positive dimension. -/
theorem finrank_clm_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] {m : ℕ} (hm : 1 ≤ m) : 0 < finrank ℝ (F →L[ℝ] E m) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hx
  let r : E m := EuclideanSpace.single ⟨0, hm⟩ 1
  have hr : r ≠ 0 := by
    intro h
    have := congrArg (fun v : E m => v ⟨0, hm⟩) h
    simp [r] at this
  have : Nontrivial (F →L[ℝ] E m) := ⟨⟨f.smulRight r, 0, fun h => hr (by
    simpa [hf] using congrArg (fun B : F →L[ℝ] E m => B x) h)⟩⟩
  exact Module.finrank_pos

/-- **General position of a family of pieces.** `φ i` is `C^∞` and immersive on the open set
`T i`; for distinct values, the secant and the two tangent spaces are independent; for three
distinct values, the two secants from the first are independent. -/
structure GeneralPosition {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (T : ι → Set (E p)) (φ : ι → E p → F) : Prop where
  isOpen : ∀ i, IsOpen (T i)
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (φ i) (T i)
  injective_fderiv : ∀ i, ∀ u ∈ T i, Injective (fderiv ℝ (φ i) u)
  secant_tangent : ∀ i j, ∀ u ∈ T i, ∀ w ∈ T j, φ i u ≠ φ j w → ∀ (α : ℝ) (t s : E p),
    α • (φ i u - φ j w) + fderiv ℝ (φ i) u t + fderiv ℝ (φ j) w s = 0 → α = 0 ∧ t = 0 ∧ s = 0
  secant : ∀ i j k, ∀ u ∈ T i, ∀ w ∈ T j, ∀ z ∈ T k, φ i u ≠ φ j w → φ i u ≠ φ k z →
    φ j w ≠ φ k z → ∀ α β : ℝ, α • (φ i u - φ j w) + β • (φ i u - φ k z) = 0 → α = 0 ∧ β = 0

namespace GeneralPosition

variable {p m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} {T : ι → Set (E p)} {φ : ι → E p → F}

omit [FiniteDimensional ℝ F] in
theorem contDiffOn_fderiv (hG : GeneralPosition T φ) (i : ι) :
    ContDiffOn ℝ 1 (fderiv ℝ (φ i)) (T i) :=
  ((hG.contDiffOn i).fderiv_of_isOpen (hG.isOpen i) (m := 1) (by simp)).of_le le_rfl

theorem smoothDimLE_open {S : Set (E p × E p)} : SmoothDimLE S (p + p) :=
  smoothDimLE_of_finrank_le (by simp) S

theorem smoothDimLE_open₃ {S : Set ((E p × E p) × E p)} : SmoothDimLE S (p + p + p) :=
  smoothDimLE_of_finrank_le (by simp) S

theorem smoothDimLE_sphere_euclidean (n : ℕ) : SmoothDimLE (sphere (0 : E n) 1) (n - 1) := by
  simpa [finrank_euclideanSpace_fin] using smoothDimLE_sphere (F := E n)

/-- Parameters `A` for which `A ∘ φ i` fails to be immersive. -/
theorem smoothDimLE_bad_immersion (hG : GeneralPosition T φ) (hm : p + (p - 1) < m) (i : ι) :
    SmoothDimLE {A : F →L[ℝ] E m | ∃ q ∈ T i ×ˢ sphere (0 : E p) 1,
      A (fderiv ℝ (φ i) q.1 q.2) = 0} (finrank ℝ (F →L[ℝ] E m) - 1) := by
  refine smoothDimLE_bad_params (Ψ := fun z : (E p × E p) × (F →L[ℝ] E m) =>
      z.2 (fderiv ℝ (φ i) z.1.1 z.1.2))
    ((smoothDimLE_of_finrank_le (a := p) (by simp) (T i)).prod
      (smoothDimLE_sphere_euclidean p)) ((hG.isOpen i).prod isOpen_ne)
    (prod_mono subset_rfl fun v hv => ne_zero_of_mem_unit_sphere ⟨v, hv⟩) ?_ ?_ ?_
    (by simpa [finrank_euclideanSpace_fin] using hm)
  · have hD : ContDiffOn ℝ 1 (fun z : (E p × E p) × (F →L[ℝ] E m) => fderiv ℝ (φ i) z.1.1)
        ((T i ×ˢ {v : E p | v ≠ 0}) ×ˢ univ) :=
      (hG.contDiffOn_fderiv i).comp (contDiff_fst.comp contDiff_fst).contDiffOn
        fun z hz => hz.1.1
    exact contDiffOn_snd.clm_apply (hD.clm_apply (contDiff_snd.comp contDiff_fst).contDiffOn)
  · intro q _ A B t; simp
  · intro q hq r
    have hw : fderiv ℝ (φ i) q.1 q.2 ≠ 0 := fun h =>
      hq.2 ((hG.injective_fderiv i q.1 hq.1) (h.trans (map_zero _).symm))
    obtain ⟨B, hB⟩ := exists_comp_eq_of_injective (ContinuousLinearMap.toSpanSingleton ℝ
      (fderiv ℝ (φ i) q.1 q.2)) (fun a b h => by
        simpa [hw, sub_eq_zero] using (show (a - b) • fderiv ℝ (φ i) q.1 q.2 = 0 by
          rw [sub_smul]; simpa [sub_eq_zero] using h))
      (ContinuousLinearMap.toSpanSingleton ℝ r)
    exact ⟨B, by simpa using hB 1⟩

omit [FiniteDimensional ℝ F] in
theorem isOpen_offDiag (hG : GeneralPosition T φ) (i j : ι) :
    IsOpen {q : E p × E p | q ∈ T i ×ˢ T j ∧ φ i q.1 ≠ φ j q.2} := by
  have hc : ContinuousOn (fun q : E p × E p => (φ i q.1, φ j q.2)) (T i ×ˢ T j) :=
    ((hG.contDiffOn i).continuousOn.comp continuousOn_fst
      fun q (hq : q ∈ T i ×ˢ T j) => hq.1).prodMk
      ((hG.contDiffOn j).continuousOn.comp continuousOn_snd fun q (hq : q ∈ T i ×ˢ T j) => hq.2)
  exact hc.isOpen_inter_preimage ((hG.isOpen i).prod (hG.isOpen j))
    (isOpen_ne_fun continuous_fst continuous_snd)

omit [FiniteDimensional ℝ F] in
theorem contDiffOn_sub (hG : GeneralPosition T φ) (i j : ι) :
    ContDiffOn ℝ 1 (fun q : E p × E p => φ i q.1 - φ j q.2) (T i ×ˢ T j) :=
  (((hG.contDiffOn i).of_le (by simp)).comp contDiff_fst.contDiffOn
    fun q (hq : q ∈ T i ×ˢ T j) => hq.1).sub
    (((hG.contDiffOn j).of_le (by simp)).comp contDiff_snd.contDiffOn
      fun q (hq : q ∈ T i ×ˢ T j) => hq.2)

omit [FiniteDimensional ℝ F] in
/-- A continuous linear map out of `ℝ` sending `1` to a nonzero vector is injective. -/
theorem injective_toSpanSingleton {w : F} (hw : w ≠ 0) :
    Injective (ContinuousLinearMap.toSpanSingleton ℝ w) := by
  intro a b h
  have : (a - b) • w = 0 := by rw [sub_smul]; simpa [sub_eq_zero] using h
  simpa [hw, sub_eq_zero] using this

/-- Parameters `A` that do not separate two distinct values. -/
theorem smoothDimLE_bad_injective (hG : GeneralPosition T φ) (hm : p + p < m) (i j : ι) :
    SmoothDimLE {A : F →L[ℝ] E m | ∃ q ∈ {q : E p × E p | q ∈ T i ×ˢ T j ∧ φ i q.1 ≠ φ j q.2},
      A (φ i q.1 - φ j q.2) = 0} (finrank ℝ (F →L[ℝ] E m) - 1) := by
  refine smoothDimLE_bad_params (Ψ := fun z : (E p × E p) × (F →L[ℝ] E m) =>
      z.2 (φ i z.1.1 - φ j z.1.2)) smoothDimLE_open (hG.isOpen_offDiag i j) subset_rfl ?_ ?_ ?_
    (by simpa [finrank_euclideanSpace_fin] using hm)
  · exact contDiffOn_snd.clm_apply ((hG.contDiffOn_sub i j).comp contDiff_fst.contDiffOn
      fun z hz => hz.1.1)
  · intro q _ A B t; simp
  · intro q hq r
    have hw : φ i q.1 - φ j q.2 ≠ 0 := sub_ne_zero.2 hq.2
    obtain ⟨B, hB⟩ := exists_comp_eq_of_injective _ (injective_toSpanSingleton hw)
      (ContinuousLinearMap.toSpanSingleton ℝ r)
    exact ⟨B, by simpa using hB 1⟩

/-- Parameters `A` with two distinct values `φ i u`, `φ j w` sent to the same point at which the
two branches are not transverse: some unit covector `λ` kills `A (φ i u - φ j w)` and the images
of both tangent spaces. -/
theorem smoothDimLE_bad_transverse (hG : GeneralPosition T φ) (hm : 1 ≤ m) (i j : ι) :
    SmoothDimLE {A : F →L[ℝ] E m | ∃ q ∈ {q : E p × E p | q ∈ T i ×ˢ T j ∧ φ i q.1 ≠ φ j q.2} ×ˢ
      sphere (0 : E m) 1, (A (φ i q.1.1 - φ j q.1.2),
        (innerSL ℝ q.2).comp (A.comp (fderiv ℝ (φ i) q.1.1)),
        (innerSL ℝ q.2).comp (A.comp (fderiv ℝ (φ j) q.1.2))) = 0}
      (finrank ℝ (F →L[ℝ] E m) - 1) := by
  set U₀ := {q : E p × E p | q ∈ T i ×ˢ T j ∧ φ i q.1 ≠ φ j q.2}
  refine smoothDimLE_bad_params (Ψ := fun z : ((E p × E p) × E m) × (F →L[ℝ] E m) =>
      (z.2 (φ i z.1.1.1 - φ j z.1.1.2),
        (innerSL ℝ z.1.2).comp (z.2.comp (fderiv ℝ (φ i) z.1.1.1)),
        (innerSL ℝ z.1.2).comp (z.2.comp (fderiv ℝ (φ j) z.1.1.2))))
    (U := U₀ ×ˢ {v : E m | v ≠ 0})
    (smoothDimLE_open.prod (smoothDimLE_sphere_euclidean m))
    ((hG.isOpen_offDiag i j).prod isOpen_ne)
    (prod_mono subset_rfl fun v hv => ne_zero_of_mem_unit_sphere ⟨v, hv⟩) ?_ ?_ ?_ ?_
  · have h1 : ContDiffOn ℝ 1 (fun z : ((E p × E p) × E m) × (F →L[ℝ] E m) =>
        φ i z.1.1.1 - φ j z.1.1.2) ((U₀ ×ˢ {v : E m | v ≠ 0}) ×ˢ univ) :=
      (hG.contDiffOn_sub i j).comp (contDiff_fst.comp contDiff_fst).contDiffOn
        fun z hz => hz.1.1.1
    have hl' : ContDiffOn ℝ 1 (fun z : ((E p × E p) × E m) × (F →L[ℝ] E m) =>
        innerSL ℝ z.1.2) ((U₀ ×ˢ {v : E m | v ≠ 0}) ×ˢ univ) :=
      ((innerSL ℝ).contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
    have hDi : ContDiffOn ℝ 1 (fun z : ((E p × E p) × E m) × (F →L[ℝ] E m) =>
        fderiv ℝ (φ i) z.1.1.1) ((U₀ ×ˢ {v : E m | v ≠ 0}) ×ˢ univ) :=
      (hG.contDiffOn_fderiv i).comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
        fun z hz => hz.1.1.1.1
    have hDj : ContDiffOn ℝ 1 (fun z : ((E p × E p) × E m) × (F →L[ℝ] E m) =>
        fderiv ℝ (φ j) z.1.1.2) ((U₀ ×ˢ {v : E m | v ≠ 0}) ×ˢ univ) :=
      (hG.contDiffOn_fderiv j).comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
        fun z hz => hz.1.1.1.2
    exact (contDiffOn_snd.clm_apply h1).prodMk
      ((hl'.clm_comp (contDiffOn_snd.clm_comp hDi)).prodMk
        (hl'.clm_comp (contDiffOn_snd.clm_comp hDj)))
  · intro q _ A B t
    ext <;> simp [ContinuousLinearMap.comp_add]
  · rintro ⟨⟨u, w⟩, l⟩ ⟨⟨⟨hu, hw⟩, hne⟩, hl⟩ ⟨r, μ, ν⟩
    set d := φ i u - φ j w
    set T₁ := fderiv ℝ (φ i) u
    set T₂ := fderiv ℝ (φ j) w
    let J : ℝ × E p × E p →L[ℝ] F :=
      (ContinuousLinearMap.fst ℝ ℝ (E p × E p)).smulRight d +
        T₁.comp ((ContinuousLinearMap.fst ℝ (E p) (E p)).comp (ContinuousLinearMap.snd ℝ ℝ _)) +
        T₂.comp ((ContinuousLinearMap.snd ℝ (E p) (E p)).comp (ContinuousLinearMap.snd ℝ ℝ _))
    have hJ : ∀ x, J x = x.1 • d + T₁ x.2.1 + T₂ x.2.2 := fun x => by simp [J]
    have hJinj : Injective J := by
      refine (injective_iff_map_eq_zero J).2 fun x hx => ?_
      rw [hJ] at hx
      obtain ⟨h1, h2, h3⟩ := hG.secant_tangent i j u hu w hw hne x.1 x.2.1 x.2.2 hx
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hl1 : ‖l‖ ≠ 0 := norm_ne_zero_iff.2 hl
    have hl0 : ‖l‖ ^ 2 ≠ 0 := pow_ne_zero 2 hl1
    let R : ℝ × E p × E p →L[ℝ] E m :=
      (ContinuousLinearMap.fst ℝ ℝ (E p × E p)).smulRight r +
        ((‖l‖ ^ 2)⁻¹ • (μ.comp ((ContinuousLinearMap.fst ℝ (E p) (E p)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)) + ν.comp ((ContinuousLinearMap.snd ℝ (E p) (E p)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)))).smulRight l
    have hR : ∀ x, R x = x.1 • r + ((‖l‖ ^ 2)⁻¹ * (μ x.2.1 + ν x.2.2)) • l := fun x => by
      simp [R, mul_add]
    obtain ⟨B, hB⟩ := exists_comp_eq_of_injective J hJinj R
    refine ⟨B, ?_⟩
    have hd : B d = r := by simpa [hJ, hR, d] using hB (1, 0, 0)
    have h₁ : ∀ t, B (T₁ t) = ((‖l‖ ^ 2)⁻¹ * μ t) • l := fun t => by
      simpa [hJ, hR] using hB (0, t, 0)
    have h₂ : ∀ s, B (T₂ s) = ((‖l‖ ^ 2)⁻¹ * ν s) • l := fun s => by
      simpa [hJ, hR] using hB (0, 0, s)
    have hll : ⟪l, l⟫ = ‖l‖ ^ 2 := real_inner_self_eq_norm_sq l
    show (B d, (innerSL ℝ l).comp (B.comp T₁), (innerSL ℝ l).comp (B.comp T₂)) = (r, μ, ν)
    refine Prod.ext hd (Prod.ext ?_ ?_)
    · ext t
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, h₁, inner_smul_right, hll]
      field_simp
    · ext s
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, h₂, inner_smul_right, hll]
      field_simp
  · simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_strongDual_euclidean]
    omega

/-- Parameters `A` with a triple point. -/
theorem smoothDimLE_bad_triple (hG : GeneralPosition T φ) (hm : p + p + p < m + m)
    (i j k : ι) :
    SmoothDimLE {A : F →L[ℝ] E m | ∃ q ∈ {q : (E p × E p) × E p | q ∈ (T i ×ˢ T j) ×ˢ T k ∧
      φ i q.1.1 ≠ φ j q.1.2 ∧ φ i q.1.1 ≠ φ k q.2 ∧ φ j q.1.2 ≠ φ k q.2},
      (A (φ i q.1.1 - φ j q.1.2), A (φ i q.1.1 - φ k q.2)) = 0}
      (finrank ℝ (F →L[ℝ] E m) - 1) := by
  have hc : ∀ i : ι, ContinuousOn (φ i) (T i) := fun i => (hG.contDiffOn i).continuousOn
  have hU : IsOpen {q : (E p × E p) × E p | q ∈ (T i ×ˢ T j) ×ˢ T k ∧
      φ i q.1.1 ≠ φ j q.1.2 ∧ φ i q.1.1 ≠ φ k q.2 ∧ φ j q.1.2 ≠ φ k q.2} := by
    have hf : ContinuousOn (fun q : (E p × E p) × E p => (φ i q.1.1, φ j q.1.2, φ k q.2))
        ((T i ×ˢ T j) ×ˢ T k) :=
      ((hc i).comp (continuous_fst.comp continuous_fst).continuousOn
        fun q (hq : q ∈ (T i ×ˢ T j) ×ˢ T k) => hq.1.1).prodMk
        (((hc j).comp (continuous_snd.comp continuous_fst).continuousOn
          fun q (hq : q ∈ (T i ×ˢ T j) ×ˢ T k) => hq.1.2).prodMk
          ((hc k).comp continuous_snd.continuousOn fun q (hq : q ∈ (T i ×ˢ T j) ×ˢ T k) => hq.2))
    have ho : IsOpen {x : F × F × F | x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2} :=
      (isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)).inter
        ((isOpen_ne_fun continuous_fst (continuous_snd.comp continuous_snd)).inter
          (isOpen_ne_fun (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd)))
    exact hf.isOpen_inter_preimage (((hG.isOpen i).prod (hG.isOpen j)).prod (hG.isOpen k)) ho
  refine smoothDimLE_bad_params (Ψ := fun z : ((E p × E p) × E p) × (F →L[ℝ] E m) =>
      (z.2 (φ i z.1.1.1 - φ j z.1.1.2), z.2 (φ i z.1.1.1 - φ k z.1.2)))
    smoothDimLE_open₃ hU subset_rfl ?_ ?_ ?_ ?_
  · refine ContDiffOn.mono (s := ((T i ×ˢ T j) ×ˢ T k) ×ˢ univ) ?_
      fun z hz => ⟨hz.1.1, mem_univ _⟩
    have hij : ContDiffOn ℝ 1 (fun q : (E p × E p) × E p => φ i q.1.1 - φ j q.1.2)
        ((T i ×ˢ T j) ×ˢ T k) :=
      (hG.contDiffOn_sub i j).comp contDiff_fst.contDiffOn
        fun q (hq : q ∈ (T i ×ˢ T j) ×ˢ T k) => hq.1
    have hik : ContDiffOn ℝ 1 (fun q : (E p × E p) × E p => φ i q.1.1 - φ k q.2)
        ((T i ×ˢ T j) ×ˢ T k) :=
      (((hG.contDiffOn i).of_le (by simp)).comp (contDiff_fst.comp contDiff_fst).contDiffOn
        fun q (hq : q ∈ (T i ×ˢ T j) ×ˢ T k) => hq.1.1).sub
        (((hG.contDiffOn k).of_le (by simp)).comp contDiff_snd.contDiffOn
          fun q (hq : q ∈ (T i ×ˢ T j) ×ˢ T k) => hq.2)
    have hfst : MapsTo (fun z : ((E p × E p) × E p) × (F →L[ℝ] E m) => z.1)
        (((T i ×ˢ T j) ×ˢ T k) ×ˢ univ) ((T i ×ˢ T j) ×ˢ T k) := fun z hz => hz.1
    exact (contDiffOn_snd.clm_apply (hij.comp contDiff_fst.contDiffOn hfst)).prodMk
      (contDiffOn_snd.clm_apply (hik.comp contDiff_fst.contDiffOn hfst))
  · intro q _ A B t
    ext <;> simp
  · rintro ⟨⟨u, w⟩, z⟩ ⟨⟨⟨hu, hw⟩, hz⟩, h12, h13, h23⟩ ⟨r₁, r₂⟩
    set d₁ := φ i u - φ j w
    set d₂ := φ i u - φ k z
    let J : ℝ × ℝ →L[ℝ] F := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d₁ +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight d₂
    have hJ : ∀ x, J x = x.1 • d₁ + x.2 • d₂ := fun x => by simp [J]
    have hJinj : Injective J := by
      refine (injective_iff_map_eq_zero J).2 fun x hx => ?_
      rw [hJ] at hx
      obtain ⟨h1, h2⟩ := hG.secant i j k u hu w hw z hz h12 h13 h23 x.1 x.2 hx
      exact Prod.ext h1 h2
    obtain ⟨B, hB⟩ := exists_comp_eq_of_injective J hJinj
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight r₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight r₂)
    refine ⟨B, Prod.ext ?_ ?_⟩
    · simpa [hJ, d₁] using hB (1, 0)
    · simpa [hJ, d₂] using hB (0, 1)
  · simp only [finrank_prod, finrank_euclideanSpace_fin]
    omega

omit [FiniteDimensional ℝ F] in
/-- From the immersion condition on unit vectors to injectivity. -/
theorem injective_of_forall_sphere {m : ℕ} {A : F →L[ℝ] E m} {D : E p →L[ℝ] F}
    (h : ∀ v ∈ sphere (0 : E p) 1, A (D v) ≠ 0) : Injective (A.comp D) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  refine h (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]) ?_
  rw [map_smul, map_smul]
  simpa using congrArg (fun x => ‖v‖⁻¹ • x) hv

/-- **Generic projection to `ℝ^{2p+1}`.** Some linear map `A : F → ℝ^{2p+1}` makes every piece
`A ∘ φ i` immersive and separates distinct values of the family. -/
theorem exists_odd [Countable ι] [Nontrivial F] (hG : GeneralPosition T φ) :
    ∃ A : F →L[ℝ] E (2 * p + 1),
      (∀ i, ∀ u ∈ T i, Injective (A.comp (fderiv ℝ (φ i) u))) ∧
      (∀ i j, ∀ u ∈ T i, ∀ w ∈ T j, φ i u ≠ φ j w → A (φ i u) ≠ A (φ j w)) := by
  let S : Set (F →L[ℝ] E (2 * p + 1)) :=
    (⋃ i, {A | ∃ q ∈ T i ×ˢ sphere (0 : E p) 1, A (fderiv ℝ (φ i) q.1 q.2) = 0}) ∪
    (⋃ i, ⋃ j, {A | ∃ q ∈ {q : E p × E p | q ∈ T i ×ˢ T j ∧ φ i q.1 ≠ φ j q.2},
      A (φ i q.1 - φ j q.2) = 0})
  have hS : SmoothDimLE S (finrank ℝ (F →L[ℝ] E (2 * p + 1)) - 1) :=
    (SmoothDimLE.iUnion fun i => hG.smoothDimLE_bad_immersion (by omega) i).union
      (SmoothDimLE.iUnion fun i => SmoothDimLE.iUnion fun j =>
        hG.smoothDimLE_bad_injective (by omega) i j)
  have hpos := finrank_clm_pos (F := F) (m := 2 * p + 1) (by omega)
  obtain ⟨A, hA⟩ := (hS.dense_compl (by omega)).nonempty
  refine ⟨A, fun i u hu => injective_of_forall_sphere fun v hv h0 => hA ?_,
    fun i j u hu w hw hne heq => hA ?_⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, (u, v), ⟨hu, hv⟩, h0⟩)
  · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, (u, w), ⟨⟨hu, hw⟩, hne⟩,
      by rw [map_sub, heq, sub_self]⟩⟩)

/-- **Generic projection to `ℝ^{2p}`.** Some linear map `A : F → ℝ^{2p}` makes every piece
`A ∘ φ i` immersive, makes the two branches transverse at every pair of distinct values with
the same image, and has no triple points. -/
theorem exists_even [Countable ι] [Nontrivial F] (hG : GeneralPosition T φ) (hp : 1 ≤ p) :
    ∃ A : F →L[ℝ] E (2 * p),
      (∀ i, ∀ u ∈ T i, Injective (A.comp (fderiv ℝ (φ i) u))) ∧
      (∀ i j, ∀ u ∈ T i, ∀ w ∈ T j, φ i u ≠ φ j w → A (φ i u) = A (φ j w) →
        LinearMap.range (A.comp (fderiv ℝ (φ i) u)).toLinearMap ⊔
          LinearMap.range (A.comp (fderiv ℝ (φ j) w)).toLinearMap = ⊤) ∧
      (∀ i j k, ∀ u ∈ T i, ∀ w ∈ T j, ∀ z ∈ T k, φ i u ≠ φ j w → φ i u ≠ φ k z →
        φ j w ≠ φ k z → A (φ i u) = A (φ j w) → A (φ i u) ≠ A (φ k z)) := by
  let S : Set (F →L[ℝ] E (2 * p)) :=
    (⋃ i, {A | ∃ q ∈ T i ×ˢ sphere (0 : E p) 1, A (fderiv ℝ (φ i) q.1 q.2) = 0}) ∪
    ((⋃ i, ⋃ j, {A : F →L[ℝ] E (2 * p) |
      ∃ q ∈ {q : E p × E p | q ∈ T i ×ˢ T j ∧ φ i q.1 ≠ φ j q.2} ×ˢ sphere (0 : E (2 * p)) 1,
        (A (φ i q.1.1 - φ j q.1.2), (innerSL ℝ q.2).comp (A.comp (fderiv ℝ (φ i) q.1.1)),
          (innerSL ℝ q.2).comp (A.comp (fderiv ℝ (φ j) q.1.2))) = 0}) ∪
    (⋃ i, ⋃ j, ⋃ k, {A : F →L[ℝ] E (2 * p) | ∃ q ∈ {q : (E p × E p) × E p |
      q ∈ (T i ×ˢ T j) ×ˢ T k ∧ φ i q.1.1 ≠ φ j q.1.2 ∧ φ i q.1.1 ≠ φ k q.2 ∧
        φ j q.1.2 ≠ φ k q.2}, (A (φ i q.1.1 - φ j q.1.2), A (φ i q.1.1 - φ k q.2)) = 0}))
  have hS : SmoothDimLE S (finrank ℝ (F →L[ℝ] E (2 * p)) - 1) :=
    (SmoothDimLE.iUnion fun i => hG.smoothDimLE_bad_immersion (by omega) i).union
      ((SmoothDimLE.iUnion fun i => SmoothDimLE.iUnion fun j =>
        hG.smoothDimLE_bad_transverse (by omega) i j).union
        (SmoothDimLE.iUnion fun i => SmoothDimLE.iUnion fun j => SmoothDimLE.iUnion fun k =>
          hG.smoothDimLE_bad_triple (by omega) i j k))
  have hpos := finrank_clm_pos (F := F) (m := 2 * p) (by omega)
  obtain ⟨A, hA⟩ := (hS.dense_compl (by omega)).nonempty
  refine ⟨A, fun i u hu => injective_of_forall_sphere fun v hv h0 => hA ?_,
    fun i j u hu w hw hne heq => ?_, fun i j k u hu w hw z hz h12 h13 h23 heq heq' => hA ?_⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, (u, v), ⟨hu, hv⟩, h0⟩)
  · by_contra htop
    set K := LinearMap.range (A.comp (fderiv ℝ (φ i) u)).toLinearMap ⊔
      LinearMap.range (A.comp (fderiv ℝ (φ j) w)).toLinearMap
    have hK : Kᗮ ≠ ⊥ := fun h => htop (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨l, hlK, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hl'K : ‖l‖⁻¹ • l ∈ Kᗮ := Kᗮ.smul_mem _ hlK
    have hzero : ∀ (a : ι) (x : E p) (t : E p),
        A (fderiv ℝ (φ a) x t) ∈ K → ⟪‖l‖⁻¹ • l, A (fderiv ℝ (φ a) x t)⟫ = 0 :=
      fun a x t hmem => by
        rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hmem hl'K
    refine hA (Or.inr (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ((u, w), ‖l‖⁻¹ • l),
      ⟨⟨⟨hu, hw⟩, hne⟩, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hl0)]⟩, ?_⟩⟩)))
    refine Prod.ext (by simp [map_sub, heq]) (Prod.ext ?_ ?_)
    · ext t
      exact hzero i u t (Submodule.mem_sup_left (LinearMap.mem_range_self _ t))
    · ext t
      exact hzero j w t (Submodule.mem_sup_right (LinearMap.mem_range_self _ t))
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, ((u, w), z),
      ⟨⟨⟨hu, hw⟩, hz⟩, h12, h13, h23⟩, Prod.ext (by simp [map_sub, heq])
        (by simp [map_sub, heq'])⟩⟩⟩))

end GeneralPosition

end TopComb.StrongWhitney

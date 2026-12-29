module

public import SymRestr.FlagCount.Main
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Equivariant maps on the Stiefel manifold with nondegenerate zeros

For all weights `w_l ∈ ℤˢ`, `1 ≤ l ≤ s (n - s - 1)`, there is a smooth equivariant map on the
Stiefel manifold `V_{2s}(ℝⁿ)` whose zeros are all nondegenerate. It is a generic linear combination
of the monomials in the coordinates and their conjugates which have the given weights.

* `SymRestr.measure_degenerate_eq_zero`: in a linear family of maps between spaces of the same
  dimension that contains a nonvanishing multiple of every component, the parameters of the maps
  with a degenerate zero form a set of measure zero;
* `SymRestr.exists_stiefel_chart`: local charts of `V_{2s}(ℝⁿ) / (S¹)ˢ`;
* `SymRestr.exists_nondegenerate_stiefel`: the existence of such a map.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace SymRestr

variable {s n : ℕ} {ι : Type*} [Fintype ι]

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-! ### Generic members of a linear family -/

/-- Let `x ↦ (∑_c M_{l c}(x) q_{l c})_l`, `q ∈ ℂ^{ι × C}`, be a linear family of maps from an open
set of `ℂ^ι` to `ℂ^ι`, and let `κ : ι → C`. The parameters `q` for which this map has a zero `x`
with `M_{l κ(l)}(x) ≠ 0` for all `l` and with a derivative that is not injective form a set of
measure zero. -/
theorem measure_degenerate_eq_zero {C : Type*} [Fintype C] [DecidableEq C]
    (M : ι → C → (ι → ℂ) → ℂ) (Ω : Set (ι → ℂ))
    (hM : ∀ x ∈ Ω, ∀ l c, DifferentiableAt ℝ (M l c) x) (κ : ι → C) :
    volume {q : ι × C → ℂ | ∃ x ∈ Ω, (∀ l, M l (κ l) x ≠ 0) ∧ (∀ l, ∑ c, M l c x * q (l, c) = 0) ∧
      ∃ ξ ≠ 0, ∀ l, ∑ c, fderiv ℝ (M l c) x ξ * q (l, c) = 0} = 0 := by
  let r : (ι × C → ℂ) →L[ℝ] (ι → ℂ) := .pi fun l ↦ .proj (l, κ l)
  let Ψ (q : ι × C → ℂ) (p : ι × C) : ℂ := if p.2 = κ p.1 then
    -(∑ c ∈ Finset.univ.erase (κ p.1), M p.1 c (r q) * q (p.1, c)) * (M p.1 (κ p.1) (r q))⁻¹
    else q p
  have hΨ (q : ι × C → ℂ) (l : ι) (h : M l (κ l) (r q) ≠ 0) :
      ∑ c, M l c (r q) * Ψ q (l, c) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (κ l))]
    have h1 : ∑ c ∈ Finset.univ.erase (κ l), M l c (r q) * Ψ q (l, c) =
        ∑ c ∈ Finset.univ.erase (κ l), M l c (r q) * q (l, c) :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [show Ψ q (l, c) = q (l, c) from ite_eq_right (Finset.ne_of_mem_erase hc)]
    have h2 : Ψ q (l, κ l) = -(∑ c ∈ Finset.univ.erase (κ l), M l c (r q) * q (l, c)) *
        (M l (κ l) (r q))⁻¹ := ite_eq_left rfl
    rw [h1, h2]
    field_simp
    ring
  let S : Set (ι × C → ℂ) := {q | r q ∈ Ω ∧ (∀ l, M l (κ l) (r q) ≠ 0) ∧
    ∃ ξ ≠ 0, ∀ l, ∑ c, fderiv ℝ (M l c) (r q) ξ * Ψ q (l, c) = 0}
  have hMr (q) (hq : r q ∈ Ω) (l c) : DifferentiableAt ℝ (fun q ↦ M l c (r q)) q :=
    DifferentiableAt.comp q (hM _ hq l c) r.differentiableAt
  have hd (q) (hq : q ∈ S) : DifferentiableAt ℝ Ψ q := by
    refine differentiableAt_pi.2 fun p ↦ ?_
    by_cases hp : p.2 = κ p.1
    · simp only [Ψ, hp, ite_true]
      refine DifferentiableAt.mul (DifferentiableAt.neg (DifferentiableAt.fun_sum fun c _ ↦
        (hMr q hq.1 _ c).mul (differentiableAt_apply _ _))) ?_
      exact (hMr q hq.1 _ _).inv (hq.2.1 _)
    · simp only [Ψ, hp, ite_false]
      exact differentiableAt_apply _ _
  have hsub : {q : ι × C → ℂ | ∃ x ∈ Ω, (∀ l, M l (κ l) x ≠ 0) ∧
      (∀ l, ∑ c, M l c x * q (l, c) = 0) ∧
      ∃ ξ ≠ 0, ∀ l, ∑ c, fderiv ℝ (M l c) x ξ * q (l, c) = 0} ⊆ Ψ '' S := by
    rintro q ⟨x, hx, h1, h2, h3⟩
    let q' : ι × C → ℂ := fun p ↦ if p.2 = κ p.1 then x p.1 else q p
    have hr : r q' = x := funext fun l ↦ ite_eq_left rfl
    have hq' : Ψ q' = q := by
      funext p
      obtain ⟨l, c⟩ := p
      by_cases hc : c = κ l
      · subst hc
        have h4 := h2 l
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (κ l))] at h4
        have h5 : ∑ c ∈ Finset.univ.erase (κ l), M l c x * q' (l, c) =
            ∑ c ∈ Finset.univ.erase (κ l), M l c x * q (l, c) :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [show q' (l, c) = q (l, c) from ite_eq_right (Finset.ne_of_mem_erase hc)]
        simp only [Ψ, ite_true, hr, h5]
        rw [← eq_neg_of_add_eq_zero_left h4]
        exact mul_div_cancel_left₀ _ (h1 l)
      · simp only [Ψ, q', hc, ite_false]
    exact ⟨q', ⟨hr.symm ▸ hx, hr.symm ▸ h1, by rw [hq', hr]; exact h3⟩, hq'⟩
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun q ↦ fderiv ℝ Ψ q) (fun q hq ↦ (hd q hq).hasFDerivAt.hasFDerivWithinAt) ?_)
  rintro q ⟨hq, h1, ξ, hξ, h2⟩
  let η : ι × C → ℂ := fun p ↦ if p.2 = κ p.1 then ξ p.1 else 0
  have hrη : r η = ξ := funext fun l ↦ ite_eq_left rfl
  have hη : η ≠ 0 := fun h ↦ hξ (by rw [← hrη, h, map_zero])
  suffices h : fderiv ℝ Ψ q η = 0 by
    by_contra h3
    refine hη ((LinearMap.ker_eq_bot.1 ?_) (h.trans (map_zero _).symm))
    exact LinearMap.ker_eq_bot'.2 fun v hv ↦
      ((LinearMap.equivOfDetNeZero _ h3).injective (hv.trans (map_zero _).symm))
  have hdΨ := (hd q ⟨hq, h1, ξ, hξ, h2⟩).hasFDerivAt
  have h3 (l : ι) (c : C) (hc : c ≠ κ l) : fderiv ℝ Ψ q η (l, c) = 0 := by
    have h4 := hasFDerivAt_pi'.1 hdΨ (l, c)
    have h5 : (fun y ↦ Ψ y (l, c)) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × C ↦ ℂ)
        (l, c)) := funext fun y ↦ ite_eq_right hc
    rw [h5] at h4
    refine (DFunLike.congr_fun (h4.unique (ContinuousLinearMap.hasFDerivAt _)) η).trans ?_
    exact ite_eq_right hc
  funext p
  obtain ⟨l, c⟩ := p
  by_cases hc : c = κ l
  swap
  · exact h3 l c hc
  subst hc
  have h4 : HasFDerivAt (fun y ↦ ∑ c, M l c (r y) * Ψ y (l, c)) _ q :=
    HasFDerivAt.fun_sum fun c _ ↦ (hMr q hq l c).hasFDerivAt.mul (hasFDerivAt_pi'.1 hdΨ (l, c))
  have h5 : ∀ᶠ y in 𝓝 q, ∑ c, M l c (r y) * Ψ y (l, c) = 0 := by
    filter_upwards [(hMr q hq l (κ l)).continuousAt.eventually_ne (h1 l)] with y hy
    exact hΨ y l hy
  have h6 := DFunLike.congr_fun (h4.unique ((hasFDerivAt_const (0 : ℂ) q).congr_of_eventuallyEq h5))
    η
  have h7 (c : C) : fderiv ℝ (fun y ↦ M l c (r y)) q η = fderiv ℝ (M l c) (r q) ξ := by
    rw [← hrη]
    exact DFunLike.congr_fun ((hM _ hq l c).hasFDerivAt.comp q r.hasFDerivAt).fderiv η
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h7,
    Finset.sum_add_distrib, _root_.zero_apply] at h6
  rw [Finset.sum_congr rfl fun c _ ↦ mul_comm (Ψ q (l, c)) _, h2 l, add_zero,
    Finset.sum_eq_single (κ l)] at h6
  · exact (mul_eq_zero.1 h6).resolve_left (h1 l)
  · intro c _ hc
    exact mul_eq_zero_of_right _ (h3 l c hc)
  · simp

/-! ### Charts -/

omit [Fintype ι] in
theorem contDiff_stiefelRelation : ContDiff ℝ 1 (stiefelRelation (s := s) (n := n)) := by
  have h (i : Fin s) (k : Fin n) : ContDiff ℝ 1 fun z : Fin s → 𝔼 n ↦ z i k :=
    (((EuclideanSpace.proj k : (𝔼 n) →L[ℂ] ℂ).restrictScalars ℝ) ∘L
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ 𝔼 n) i).contDiff
  have h' (i : Fin s) : ContDiff ℝ 1 fun z : Fin s → 𝔼 n ↦ z i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ 𝔼 n) i).contDiff
  refine contDiff_pi.2 fun q ↦ ?_
  rcases q with i | p | p <;> simp only [stiefelRelation, Sum.elim_inl, Sum.elim_inr]
  · exact ContDiff.sum fun k _ ↦ (h i k).mul (h i k)
  · exact ContDiff.sum fun k _ ↦ (h p.1 k).mul (h p.2.1 k)
  · exact (h' p.1).inner ℂ (h' p.2.1)

/-- At the points of the Stiefel manifold the map `N_z` is onto. -/
theorem normalMap_surjective {z : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n) :
    Function.Surjective (normalMap z) := by
  rintro ⟨b, a⟩
  have h1 (i j : Fin s) : ⟪z i, z j⟫_ℂ = if i = j then 1 else 0 := by
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, hz.1 j]
      simp
    · exact hz.2.2 i j h
  let zc (i : Fin s) : 𝔼 n := WithLp.toLp 2 fun k ↦ conj (z i k)
  let α (i j : Fin s) : ℂ := if i = j then a j else
    if h : i < j then b (.inr (.inr ⟨i, j, Finset.mem_Ioi.2 h⟩)) else 0
  let β (i j : Fin s) : ℂ := if i = j then b (.inl j) / 2 else
    if h : i < j then b (.inr (.inl ⟨i, j, Finset.mem_Ioi.2 h⟩)) else 0
  let v (j : Fin s) : 𝔼 n := ∑ i, (α i j • z i + β i j • zc i)
  have hzc (i l : Fin s) : ⟪z i, zc l⟫_ℂ = 0 := by
    rw [inner_eq_sum]
    simp only [zc, ← map_mul, ← map_sum]
    rw [hz.2.1 l i, map_zero]
  have hα (i j : Fin s) : ⟪z i, v j⟫_ℂ = α i j := by
    simp only [v, inner_sum, inner_add_right, inner_smul_right, h1, hzc]
    simp
  have hβ (i j : Fin s) : ∑ k, z i k * v j k = β i j := by
    have h2 (k : Fin n) : z i k * v j k =
        ∑ l, (α l j * (z i k * z l k) + β l j * (z i k * conj (z l k))) := by
      simp only [v, zc, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz.2.1 i, ← inner_eq_sum, h1]
    simp
  have hβ' (i j : Fin s) (h : i < j) : β j i = 0 := by
    simp only [β, h.ne', ite_false, h.not_gt, dite_false]
  have hα' (i j : Fin s) (h : i < j) : α j i = 0 := by
    simp only [α, h.ne', ite_false, h.not_gt, dite_false]
  obtain ⟨A, hA, hAv⟩ := hasFDerivAt_stiefelRelation z
  refine ⟨v, Prod.ext ?_ (funext fun j ↦ (hα j j).trans (ite_eq_left rfl))⟩
  change fderiv ℝ stiefelRelation z v = b
  rw [hA.fderiv, hAv]
  have h3 (i j : Fin s) : ∑ k, (z i k * v j k + v i k * z j k) = β i j + β j i := by
    rw [Finset.sum_add_distrib, hβ, ← hβ j i]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  funext q
  rcases q with i | p | p
  · refine (h3 i i).trans ?_
    simp only [β, ite_true]
    ring
  · have hp := Finset.mem_Ioi.1 p.2.2
    refine (h3 _ _).trans ?_
    rw [hβ' _ _ hp, add_zero]
    simp only [β, hp.ne, ite_false, hp, dite_true]
  · have hp := Finset.mem_Ioi.1 p.2.2
    change ⟪z p.1, v p.2.1⟫_ℂ + ⟪v p.1, z p.2.1⟫_ℂ = _
    rw [← inner_conj_symm (v p.1), hα, hα, hα' _ _ hp, map_zero, add_zero]
    simp only [α, hp.ne, ite_false, hp, dite_true]

/-- The horizontal space has the real dimension `2 s (n - s - 1)`. -/
theorem finrank_stiefelHorizontal (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    {z : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n) :
    finrank ℝ (stiefelHorizontal z) = finrank ℝ (ι → ℂ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (normalMap z)
  rw [LinearMap.range_eq_top.2 (normalMap_surjective hz), finrank_top, ker_normalMap,
    finrank_real_of_complex (Fin s → 𝔼 n), finrank_frames hn hcard, ← finrank_real_of_complex,
    finrank_prod (M := ι → ℂ)] at h
  omega

/-- **Charts of the flag manifold.** Near a point `z₀` of the Stiefel manifold the tuples `y` which
satisfy its equations and `⟨z₀_j, y_j⟩ = 1` are parametrized by an open set of `ℂ^ι`,
`|ι| = s (n - s - 1)`. The parametrization `φ` is differentiable, a linear map `P` is inverse to it,
and the vectors `u` tangent to this set are the values of the derivative of `φ` at `P u`. -/
theorem exists_stiefel_chart (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    {z₀ : Fin s → 𝔼 n} (hz : z₀ ∈ stiefelFrames s n) :
    ∃ (φ : (ι → ℂ) → Fin s → 𝔼 n) (P : (Fin s → 𝔼 n) →ₗ[ℝ] (ι → ℂ)),
      ∀ᶠ y in 𝓝 z₀, stiefelRelation y = 0 → (∀ j, ⟪z₀ j, y j⟫_ℂ = 1) →
        DifferentiableAt ℝ φ (P y) ∧ φ (P y) = y ∧
        ∀ u, fderiv ℝ stiefelRelation y u = 0 → (∀ j, ⟪z₀ j, u j⟫_ℂ = 0) →
          fderiv ℝ φ (P y) (P u) = u := by
  let e : stiefelHorizontal z₀ ≃ₗ[ℝ] (ι → ℂ) :=
    .ofFinrankEq _ _ (finrank_stiefelHorizontal hn hcard hz)
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (e : stiefelHorizontal z₀ →ₗ[ℝ] (ι → ℂ))
  let T : (Fin s → 𝔼 n) →ₗ[ℝ] (ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ) :=
    P.prod (normalMap z₀)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h1 : v ∈ stiefelHorizontal z₀ := ker_normalMap z₀ ▸ congrArg Prod.snd hv
    have h2 : e ⟨v, h1⟩ = 0 := (LinearMap.congr_fun hP ⟨v, h1⟩).symm.trans (congrArg Prod.fst hv)
    exact congrArg Subtype.val (e.map_eq_zero_iff.1 h2)
  have hdim : finrank ℝ (Fin s → 𝔼 n) =
      finrank ℝ ((ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ)) := by
    rw [finrank_real_of_complex, finrank_real_of_complex, finrank_frames hn hcard]
  let T' := (LinearEquiv.ofInjectiveOfFinrankEq T hT hdim).toContinuousLinearEquiv
  let Θ (y : Fin s → 𝔼 n) : (ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ) :=
    (P y, stiefelRelation y, radialMap z₀ y)
  let ρ : (Fin s → 𝔼 n) →L[ℝ] (Fin s → ℂ) :=
    ((radialMap z₀).restrictScalars ℝ).toContinuousLinearMap
  have hΘ : ContDiff ℝ 1 Θ :=
    P.toContinuousLinearMap.contDiff.prodMk (contDiff_stiefelRelation.prodMk ρ.contDiff)
  have hΘd (y u) : fderiv ℝ Θ y u = (P u, fderiv ℝ stiefelRelation y u, radialMap z₀ u) := by
    have h1 := P.toContinuousLinearMap.hasFDerivAt.prodMk
      ((contDiff_stiefelRelation.differentiable one_ne_zero y).hasFDerivAt.prodMk
        (ρ.hasFDerivAt (x := y)))
    exact DFunLike.congr_fun h1.fderiv u
  have hΘ₀ : HasFDerivAt Θ (T' : (Fin s → 𝔼 n) →L[ℝ] _) z₀ := by
    refine (hΘ.differentiable one_ne_zero z₀).hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u ↦ hΘd z₀ u
  have hs := hΘ.contDiffAt.hasStrictFDerivAt hΘ₀ one_ne_zero
  let g := hΘ.contDiffAt.localInverse hΘ₀ one_ne_zero
  have hg : ContDiffAt ℝ 1 g (Θ z₀) := hΘ.contDiffAt.to_localInverse hΘ₀ one_ne_zero
  have hg1 : ∀ᶠ y in 𝓝 z₀, ContDiffAt ℝ 1 g (Θ y) :=
    hΘ.continuous.continuousAt.eventually (hg.eventually (by simp))
  have hg2 : ∀ᶠ y in 𝓝 z₀, ∀ᶠ y' in 𝓝 y, g (Θ y') = y' :=
    hs.eventually_left_inverse.eventually_nhds
  refine ⟨fun x ↦ g (x, 0, 1), P, ?_⟩
  filter_upwards [hg1, hg2] with y h1 h2 h3 h4
  have hy : ((P y, 0, 1) : (ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ)) = Θ y := by
    refine Prod.ext rfl (Prod.ext h3.symm (funext fun j ↦ (h4 j).symm))
  have h5 : HasFDerivAt (fun x : ι → ℂ ↦ g (x, 0, 1))
      ((fderiv ℝ g (Θ y)) ∘L .inl ℝ (ι → ℂ) ((RelationIndex s → ℂ) × (Fin s → ℂ))) (P y) := by
    have h6 : HasFDerivAt g (fderiv ℝ g (Θ y)) (P y, 0, 1) :=
      hy ▸ (h1.differentiableAt one_ne_zero).hasFDerivAt
    exact h6.comp (P y) (hasFDerivAt_prodMk_left (P y) ((0, 1) : (RelationIndex s → ℂ) × _))
  refine ⟨h5.differentiableAt, ?_, fun u hu hu' ↦ ?_⟩
  · change g (P y, 0, 1) = y
    rw [hy]
    exact h2.self_of_nhds
  · rw [h5.fderiv]
    have h6 := ((h1.differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hΘ.differentiable one_ne_zero y).hasFDerivAt)
    have h7 := h6.unique ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq h2)
    refine Eq.trans ?_ (DFunLike.congr_fun h7 u)
    change fderiv ℝ g (Θ y) (P u, 0) = fderiv ℝ g (Θ y) (fderiv ℝ Θ y u)
    rw [hΘd, hu]
    exact congrArg _ (Prod.ext rfl (Prod.ext rfl (funext fun j ↦ (hu' j).symm)))

/-! ### The generic map -/

omit [Fintype ι] in
theorem conjMonomial_smul_complex (k : Fin s → ℤ) (c : Fin s → Fin n) (a : Fin s → ℂ)
    (z : Fin s → 𝔼 n) :
    conjMonomial k c (a • z) = (∏ j, conjPow (k j) (a j)) * conjMonomial k c z := by
  rw [conjMonomial, conjMonomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change conjPow (k j) (a j * z j (c j)) = _
  rw [conjPow, conjPow, conjPow, map_mul, mul_pow, mul_pow]
  ring

omit [Fintype ι] in
theorem equivariantSum_smul_complex (w : ι → Fin s → ℤ) (q : ι × (Fin s → Fin n) → ℂ)
    (a : Fin s → ℂ) (z : Fin s → 𝔼 n) (l : ι) : equivariantSum w q (a • z) l =
      (∏ j, conjPow (w l j) (a j)) * equivariantSum w q z l := by
  simp only [equivariantSum, conjMonomial_smul_complex, mul_assoc, Finset.mul_sum]

/-- The factors by which the equations of the Stiefel manifold change under multiplication of the
vectors `z_j` by complex numbers. -/
def relationFactor (a : Fin s → ℂ) : RelationIndex s → ℂ :=
  Sum.elim (fun i ↦ a i * a i) (Sum.elim (fun p ↦ a p.1 * a p.2.1) fun p ↦ conj (a p.1) * a p.2.1)

omit [Fintype ι] in
theorem stiefelRelation_smul_complex (a : Fin s → ℂ) (z : Fin s → 𝔼 n) (q : RelationIndex s) :
    stiefelRelation (a • z) q = relationFactor a q * stiefelRelation z q := by
  have hz (i : Fin s) (k : Fin n) : (a • z) i k = a i * z i k := rfl
  have hz' (i : Fin s) : (a • z) i = a i • z i := rfl
  rcases q with i | p | p <;>
    simp only [stiefelRelation, relationFactor, Sum.elim_inl, Sum.elim_inr, hz, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _
  · exact Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _
  · rw [hz', hz', inner_smul_left, inner_smul_right, mul_assoc]

omit [Fintype ι] in
theorem fderiv_smul_complex {κ : Type*} [Fintype κ] {G : (Fin s → 𝔼 n) → κ → ℂ}
    (hG : Differentiable ℝ G) {a : Fin s → ℂ} {χ : κ → ℂ}
    (h : ∀ y q, G (a • y) q = χ q * G y q) (z v : Fin s → 𝔼 n) (q : κ) :
    fderiv ℝ G (a • z) (a • v) q = χ q * fderiv ℝ G z v q := by
  let T : (Fin s → 𝔼 n) →L[ℝ] (Fin s → 𝔼 n) :=
    .pi fun j ↦ (a j • ContinuousLinearMap.id ℝ (𝔼 n)) ∘L .proj j
  have hT (y) : T y = a • y := rfl
  have h1 := hasFDerivAt_pi'.1 ((hG (T z)).hasFDerivAt.comp z T.hasFDerivAt) q
  have h2 := (hasFDerivAt_pi'.1 (hG z).hasFDerivAt q).const_mul (χ q)
  have h3 : (fun y ↦ (G ∘ T) y q) = fun y ↦ χ q * G y q := funext fun y ↦ h y q
  rw [h3] at h1
  exact DFunLike.congr_fun (h1.unique h2) v

theorem contDiff_equivariantSum (w : ι → Fin s → ℤ) (q : ι × (Fin s → Fin n) → ℂ) :
    ContDiff ℝ 1 (equivariantSum w q : (Fin s → 𝔼 n) → ι → ℂ) := by
  refine contDiff_pi.2 fun l ↦ ContDiff.sum fun c _ ↦ ContDiff.mul ?_ contDiff_const
  refine contDiff_prod fun j _ ↦ ?_
  have h : ContDiff ℝ 1 fun z : Fin s → 𝔼 n ↦ z j (c j) :=
    (((EuclideanSpace.proj (c j) : (𝔼 n) →L[ℂ] ℂ).restrictScalars ℝ) ∘L
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ 𝔼 n) j).contDiff
  exact (h.pow _).mul ((Complex.conjCLE.contDiff.comp h).pow _)

omit [Fintype ι] in
theorem equivariantSum_eq (w : ι → Fin s → ℤ) (q : ι × (Fin s → Fin n) → ℂ) (z : Fin s → 𝔼 n)
    (l : ι) : equivariantSum w q z l = ∑ c, conjMonomial (w l) c z * q (l, c) :=
  Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

theorem fderiv_equivariantSum (w : ι → Fin s → ℤ) (q : ι × (Fin s → Fin n) → ℂ)
    (y u : Fin s → 𝔼 n) (l : ι) : fderiv ℝ (equivariantSum w q) y u l =
      ∑ c, fderiv ℝ (conjMonomial (w l) c) y u * q (l, c) := by
  have h1 := hasFDerivAt_pi'.1 (((contDiff_equivariantSum w q).differentiable one_ne_zero
    y).hasFDerivAt) l
  have h2 : HasFDerivAt (fun y ↦ ∑ c, conjMonomial (w l) c y * q (l, c)) _ y :=
    HasFDerivAt.fun_sum fun c _ ↦ ((differentiable_conjMonomial (w l) c y).hasFDerivAt.mul_const
      (q (l, c)))
  simp only [equivariantSum_eq] at h1
  refine (DFunLike.congr_fun (h1.unique h2) u).trans ?_
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_comm]

/-- Near a point of the Stiefel manifold the generic map has only nondegenerate zeros. -/
theorem exists_null_degenerate (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    (w : ι → Fin s → ℤ) {z₀ : Fin s → 𝔼 n} (hz₀ : z₀ ∈ stiefelFrames s n) :
    ∃ N : Set (ι × (Fin s → Fin n) → ℂ), volume N = 0 ∧ ∀ᶠ z in 𝓝 z₀, z ∈ stiefelFrames s n →
      ∀ q ∉ N, equivariantSum w q z = 0 → IsStiefelNondegenerateZero (equivariantSum w q) z := by
  classical
  obtain ⟨φ, P, hφ⟩ := exists_stiefel_chart hn hcard hz₀
  have hc (j : Fin s) : ∃ k, z₀ j k ≠ 0 := by
    by_contra! h
    have h1 : z₀ j = 0 := PiLp.ext h
    have h2 := hz₀.1 j
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  choose c₀ hc₀ using hc
  let M (l : ι) (c : Fin s → Fin n) (x : ι → ℂ) : ℂ := conjMonomial (w l) c (φ x)
  have hM (x) (hx : x ∈ {x | DifferentiableAt ℝ φ x}) (l c) : DifferentiableAt ℝ (M l c) x :=
    (differentiable_conjMonomial (w l) c (φ x)).comp x hx
  refine ⟨_, measure_degenerate_eq_zero M _ hM fun _ ↦ c₀, ?_⟩
  let a (z : Fin s → 𝔼 n) (j : Fin s) : ℂ := (⟪z₀ j, z j⟫_ℂ)⁻¹
  have ha₀ (j : Fin s) : ⟪z₀ j, z₀ j⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hz₀.1 j]
    simp
  have hinner (j : Fin s) : ContinuousAt (fun z : Fin s → 𝔼 n ↦ ⟪z₀ j, z j⟫_ℂ) z₀ :=
    (continuous_inner_apply z₀ j).continuousAt
  have hy₀ : a z₀ • z₀ = z₀ := funext fun j ↦ by
    change (⟪z₀ j, z₀ j⟫_ℂ)⁻¹ • z₀ j = z₀ j
    rw [ha₀, inv_one, one_smul]
  have hyc : Tendsto (fun z : Fin s → 𝔼 n ↦ a z • z) (𝓝 z₀) (𝓝 z₀) := by
    have h : ContinuousAt (fun z : Fin s → 𝔼 n ↦ a z • z) z₀ := continuousAt_pi.2 fun j ↦
      ((hinner j).inv₀ (by rw [ha₀]; exact one_ne_zero)).smul (continuous_apply j).continuousAt
    rwa [ContinuousAt, hy₀] at h
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ j, ⟪z₀ j, z j⟫_ℂ ≠ 0 := eventually_all.2 fun j ↦
    (hinner j).eventually_ne (by rw [ha₀]; exact one_ne_zero)
  have h2 : ∀ᶠ y : Fin s → 𝔼 n in 𝓝 z₀, ∀ j, y j (c₀ j) ≠ 0 := eventually_all.2 fun j ↦
    ((EuclideanSpace.proj (c₀ j) : (𝔼 n) →L[ℂ] ℂ).continuous.comp
      (continuous_apply j)).continuousAt.eventually_ne (hc₀ j)
  filter_upwards [h1, hyc.eventually h2, hyc.eventually hφ] with z hz1 hz2 hz3 hz q hq h0
  have ha (j : Fin s) : a z j ≠ 0 := inv_ne_zero (hz1 j)
  set y := a z • z with hy
  have hrel (b : Fin s → ℂ) : stiefelRelation (b • y) = 0 := funext fun p ↦ by
    rw [stiefelRelation_smul_complex, hy, stiefelRelation_smul_complex,
      (mem_stiefelFrames_iff.1 hz).2, Pi.zero_apply, mul_zero, mul_zero]
  have hF (b : Fin s → ℂ) : equivariantSum w q (b • y) = 0 := funext fun l ↦ by
    rw [equivariantSum_smul_complex, hy, equivariantSum_smul_complex, h0, Pi.zero_apply, mul_zero,
      mul_zero]
  have hy1 (j : Fin s) : ⟪z₀ j, y j⟫_ℂ = 1 := by
    change ⟪z₀ j, a z j • z j⟫_ℂ = 1
    rw [inner_smul_right]
    exact inv_mul_cancel₀ (hz1 j)
  have hone : (1 : Fin s → ℂ) • y = y := funext fun j ↦ one_smul ℂ (y j)
  obtain ⟨h3, h4, h5⟩ := hz3 (by rw [← hone]; exact hrel 1) hy1
  have hdF := (contDiff_equivariantSum w q).differentiable (𝕜 := ℝ) (E := Fin s → 𝔼 n) one_ne_zero
  have hdR := (contDiff_stiefelRelation (s := s) (n := n)).differentiable one_ne_zero
  have hinj (v : Fin s → 𝔼 n) (hv : v ∈ stiefelHorizontal z)
      (hv0 : fderiv ℝ (equivariantSum w q) z v = 0) : v = 0 := by
    have hvR : fderiv ℝ stiefelRelation z v = 0 := congrArg Prod.fst
      (LinearMap.mem_ker.1 (ker_normalMap z ▸ hv : v ∈ LinearMap.ker (normalMap z)))
    let b (j : Fin s) : ℂ := ⟪z₀ j, a z j • v j⟫_ℂ
    let u : Fin s → 𝔼 n := a z • v - b • y
    have hby : b • y ∈ lineSum y := ⟨b, rfl⟩
    have hu1 : fderiv ℝ stiefelRelation y u = 0 := by
      rw [map_sub, fderiv_eq_zero_of_lineSum (hdR y).hasFDerivAt (fun d _ ↦ hrel d) _ hby, sub_zero]
      funext p
      rw [fderiv_smul_complex hdR (stiefelRelation_smul_complex (a z)), hvR]
      exact mul_zero _
    have hu2 : fderiv ℝ (equivariantSum w q) y u = 0 := by
      rw [map_sub, fderiv_eq_zero_of_lineSum (hdF y).hasFDerivAt (fun d _ ↦ hF d) _ hby, sub_zero]
      funext l
      rw [fderiv_smul_complex hdF (equivariantSum_smul_complex w q (a z)), hv0]
      exact mul_zero _
    have hu3 (j : Fin s) : ⟪z₀ j, u j⟫_ℂ = 0 := by
      change ⟪z₀ j, a z j • v j - b j • y j⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right _ _ (b j), hy1, mul_one]
      exact sub_self _
    have h6 := h5 u hu1 hu3
    have h7 : P u = 0 := by
      by_contra h7
      refine hq ⟨P y, h3, fun l ↦ ?_, fun l ↦ ?_, P u, h7, fun l ↦ ?_⟩
      · change conjMonomial _ _ (φ (P y)) ≠ 0
        rw [h4]
        exact conjMonomial_ne_zero _ hz2
      · change ∑ c, conjMonomial (w l) c (φ (P y)) * q (l, c) = 0
        rw [h4, ← equivariantSum_eq, ← hone]
        exact congrFun (hF 1) l
      · refine Eq.trans ?_ ((fderiv_equivariantSum w q y u l).symm.trans (congrFun hu2 l))
        refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * q (l, c)) ?_
        have h8 := (differentiable_conjMonomial (w l) c (φ (P y))).hasFDerivAt.comp (P y)
          h3.hasFDerivAt
        refine (DFunLike.congr_fun h8.fderiv (P u)).trans ?_
        change fderiv ℝ (conjMonomial (w l) c) (φ (P y)) (fderiv ℝ φ (P y) (P u)) = _
        rw [h6, h4]
    rw [h7, map_zero] at h6
    funext j
    have h8 : a z j • v j = a z j • (b j • z j) := by
      rw [smul_comm]
      exact sub_eq_zero.1 (congrFun h6.symm j)
    have h9 : v j = b j • z j := smul_right_injective _ (ha j) h8
    have h10 := (mem_stiefelHorizontal.1 hv).2 j
    rw [h9, inner_smul_right, inner_self_eq_norm_sq_to_K, hz.1 j] at h10
    rw [h9, show b j = 0 by simpa using h10, zero_smul]
    rfl
  have h6 : Function.Injective ((fderiv ℝ (equivariantSum w q) z).toLinearMap.domRestrict
      (stiefelHorizontal z)) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hinj v.1 v.2 hv)
  exact ⟨h0, h6, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_stiefelHorizontal hn hcard hz)).1 h6⟩

/-- **Existence of equivariant maps with nondegenerate zeros.** For all weights `w_l ∈ ℤˢ`,
`1 ≤ l ≤ s (n - s - 1)`, there is a continuously differentiable map with
`F_l (t z) = t^{w_l} F_l (z)` on the Stiefel manifold `V_{2s}(ℝⁿ)` whose zeros in the Stiefel
manifold are nondegenerate. -/
theorem exists_nondegenerate_stiefel (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    (w : ι → Fin s → ℤ) : ∃ F : (Fin s → 𝔼 n) → ι → ℂ, IsStiefelEquivariant w F ∧
      ContDiff ℝ 1 F ∧ ∀ z ∈ stiefelFrames s n, F z = 0 → IsStiefelNondegenerateZero F z := by
  have hK : IsCompact (stiefelFrames s n) :=
    isCompact_unitSpheres.of_isClosed_subset isClosed_stiefelFrames fun z hz ↦ hz.1
  obtain ⟨N, hN, h⟩ : ∃ N : Set (ι × (Fin s → Fin n) → ℂ), volume N = 0 ∧
      ∀ z ∈ stiefelFrames s n, z ∈ stiefelFrames s n → ∀ q ∉ N, equivariantSum w q z = 0 →
        IsStiefelNondegenerateZero (equivariantSum w q) z := by
    refine hK.induction_on (p := fun K ↦ ∃ N : Set (ι × (Fin s → Fin n) → ℂ), volume N = 0 ∧
      ∀ z ∈ K, z ∈ stiefelFrames s n → ∀ q ∉ N, equivariantSum w q z = 0 →
        IsStiefelNondegenerateZero (equivariantSum w q) z) ⟨∅, measure_empty, by simp⟩ ?_ ?_ ?_
    · rintro K K' hK' ⟨N, hN, h⟩
      exact ⟨N, hN, fun z hz ↦ h z (hK' hz)⟩
    · rintro K K' ⟨N, hN, h⟩ ⟨N', hN', h'⟩
      refine ⟨N ∪ N', measure_union_null hN hN', fun z hz hz' q hq ↦ ?_⟩
      rw [mem_union, not_or] at hq
      exact hz.elim (fun hz ↦ h z hz hz' q hq.1) fun hz ↦ h' z hz hz' q hq.2
    · intro z₀ hz₀
      obtain ⟨N, hN, h⟩ := exists_null_degenerate hn hcard w hz₀
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, N, hN, fun z hz ↦ hz⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∉ N := by
    by_contra! hN'
    rw [eq_univ_of_forall hN'] at hN
    exact isOpen_univ.measure_ne_zero volume univ_nonempty hN
  exact ⟨equivariantSum w q, fun t z hz ↦ isTorusEquivariant_equivariantSum w q t z hz.1,
    contDiff_equivariantSum w q, fun z hz ↦ h z hz hz q hq⟩

end SymRestr

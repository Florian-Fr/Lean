module

public import TopComb.PLTop.Whitney.SheetApprox
public import TopComb.PLTop.GenericCone
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Perturbed sheets meeting in two transverse points

Two `C¹` sheets `F_s : I^p → ℝ^d`, `G_s : I^q → ℝ^d`, `p + q = d`, with injective derivatives,
meeting exactly in `X = F_s u_X = G_s v_X` and `Y = F_s u_Y = G_s v_Y`, transversally. Then
(`exists_sep_perturbed`) the perturbed sheets `F_s + e_F` and `G_s + e_G` still meet exactly in
`X` and `Y`, for all perturbations that are `κ`-Lipschitz, `η`-small and vanish at the four
points: near `(u_X, v_X)` by a linear lower bound from transversality (`exists_near_sep`),
elsewhere by a positive distance.

Also: cut-off functions `bumpSet A r` (`1` on the `r`-neighbourhood of `A`, `0` off its
`2r`-neighbourhood, `1/r`-Lipschitz), the product rule for Lipschitz constants, and compactness of
cones.
-/

noncomputable section

open Set Metric Filter Topology Module

namespace TopComb

/-! ### Linear lower bounds -/

/-- An injective linear map on a finite-dimensional space is bounded below. -/
theorem exists_pos_mul_le_norm_of_injective {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : E →L[ℝ] W) (hT : Function.Injective T) : ∃ μ > 0, ∀ v, μ * ‖v‖ ≤ ‖T v‖ := by
  obtain ⟨K, hK, hKa⟩ := LinearMap.exists_antilipschitzWith (T : E →ₗ[ℝ] W)
    (LinearMap.ker_eq_bot.2 hT)
  refine ⟨1 / K, by positivity, fun v => ?_⟩
  have h := hKa.le_mul_dist v 0
  simp only [dist_zero_right, ContinuousLinearMap.coe_coe, map_zero] at h
  have hK' : (0 : ℝ) < K := hK
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK', mul_comm]
  exact h

/-- **Transverse sheets meet in an isolated point, robustly.** -/
theorem exists_near_sep {p q d : ℕ} (hd : p + q = d) {Fs : (Fin p → ℝ) → Fin d → ℝ}
    {Gs : (Fin q → ℝ) → Fin d → ℝ} (hF : ContDiffOn ℝ 1 Fs (unitCube p))
    (hG : ContDiffOn ℝ 1 Gs (unitCube q)) {u₀ : Fin p → ℝ} {v₀ : Fin q → ℝ}
    (hu₀ : u₀ ∈ unitCube p) (hv₀ : v₀ ∈ unitCube q) (h0 : Fs u₀ = Gs v₀)
    (hDF : Function.Injective (fderivWithin ℝ Fs (unitCube p) u₀))
    (hDG : Function.Injective (fderivWithin ℝ Gs (unitCube q) v₀))
    (hT : LinearMap.range (fderivWithin ℝ Fs (unitCube p) u₀ :
        (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊔
      LinearMap.range (fderivWithin ℝ Gs (unitCube q) v₀ :
        (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) = ⊤) :
    ∃ κ > 0, ∃ R > 0, ∀ (eF : (Fin p → ℝ) → Fin d → ℝ) (eG : (Fin q → ℝ) → Fin d → ℝ),
      (∀ x ∈ unitCube p, ∀ y ∈ unitCube p, ‖eF x - eF y‖ ≤ κ * ‖x - y‖) →
      (∀ x ∈ unitCube q, ∀ y ∈ unitCube q, ‖eG x - eG y‖ ≤ κ * ‖x - y‖) →
      eF u₀ = 0 → eG v₀ = 0 →
      ∀ u ∈ unitCube p, ∀ v ∈ unitCube q, ‖u - u₀‖ ≤ R → ‖v - v₀‖ ≤ R →
        Fs u + eF u = Gs v + eG v → u = u₀ ∧ v = v₀ := by
  set DF := fderivWithin ℝ Fs (unitCube p) u₀
  set DG := fderivWithin ℝ Gs (unitCube q) v₀
  -- the ranges are independent
  have hinf : LinearMap.range (DF : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊓
      LinearMap.range (DG : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) = ⊥ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (DF : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ))
      (LinearMap.range (DG : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ))
    rw [hT, finrank_top, LinearMap.finrank_range_of_inj hDF,
      LinearMap.finrank_range_of_inj hDG] at h1
    simp only [Module.finrank_fin_fun] at h1
    exact Submodule.finrank_eq_zero.1 (by omega)
  set T : ((Fin p → ℝ) × (Fin q → ℝ)) →L[ℝ] Fin d → ℝ := DF.coprod (-DG)
  have hTapp : ∀ a b, T (a, b) = DF a - DG b := fun a b => by
    simp [T, sub_eq_add_neg]
  have hker : ∀ a b, T (a, b) = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hab' : DF a = DG b := sub_eq_zero.1 ((hTapp a b).symm.trans hab)
    have hmem : DF a ∈ LinearMap.range (DF : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊓
        LinearMap.range (DG : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) :=
      ⟨LinearMap.mem_range_self _ a, hab' ▸ LinearMap.mem_range_self _ b⟩
    rw [hinf, Submodule.mem_bot] at hmem
    exact ⟨hDF (hmem.trans (map_zero DF).symm),
      hDG ((hab'.symm.trans hmem).trans (map_zero DG).symm)⟩
  have hTinj : Function.Injective T := fun z w h => by
    have h0 : T (z - w) = 0 := by rw [map_sub, h, sub_self]
    have := hker (z - w).1 (z - w).2 h0
    exact sub_eq_zero.1 (Prod.ext this.1 this.2)
  obtain ⟨μ, hμ, hμT⟩ := exists_pos_mul_le_norm_of_injective T hTinj
  obtain ⟨δF, hδF, hflatF⟩ := exists_flat_of_contDiffOn hF (by positivity : 0 < μ / 8)
  obtain ⟨δG, hδG, hflatG⟩ := exists_flat_of_contDiffOn hG (by positivity : 0 < μ / 8)
  refine ⟨μ / 8, by positivity, min δF δG, lt_min hδF hδG, fun eF eG heF heG heF0 heG0 u hu v hv
    huR hvR heq => ?_⟩
  set a := u - u₀
  set b := v - v₀
  have hrF := hflatF u₀ hu₀ u hu u₀ hu₀ (huR.trans (min_le_left _ _))
    (by rw [sub_self, norm_zero]; exact hδF.le)
  have hrG := hflatG v₀ hv₀ v hv v₀ hv₀ (hvR.trans (min_le_right _ _))
    (by rw [sub_self, norm_zero]; exact hδG.le)
  have heFa := heF u hu u₀ hu₀
  have heGb := heG v hv v₀ hv₀
  rw [heF0, sub_zero] at heFa
  rw [heG0, sub_zero] at heGb
  -- `0 = T (a, b) + (remainders)`
  have hsum : T (a, b) = -((Fs u - Fs u₀ - DF (u - u₀)) - (Gs v - Gs v₀ - DG (v - v₀)) +
      (eF u - eG v)) := by
    rw [hTapp]
    have : eF u = Gs v + eG v - Fs u := by rw [← heq]; abel
    rw [this, h0]
    abel
  have hz := hμT (a, b)
  have hna : ‖a‖ ≤ ‖(a, b)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hnb : ‖b‖ ≤ ‖(a, b)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hbound : ‖T (a, b)‖ ≤ μ / 2 * ‖(a, b)‖ := by
    rw [hsum, norm_neg]
    calc _ ≤ ‖Fs u - Fs u₀ - DF (u - u₀)‖ + ‖Gs v - Gs v₀ - DG (v - v₀)‖ + ‖eF u - eG v‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ μ / 8 * ‖a‖ + μ / 8 * ‖b‖ + (μ / 8 * ‖a‖ + μ / 8 * ‖b‖) := by
          refine add_le_add (add_le_add hrF hrG) ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          · exact heFa
          · exact heGb
      _ ≤ μ / 2 * ‖(a, b)‖ := by nlinarith
  have hzero : ‖(a, b)‖ = 0 := by nlinarith [norm_nonneg (a, b)]
  rw [norm_eq_zero, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at hzero
  exact hzero

/-- **Perturbed sheets meet only in `X` and `Y`.** -/
theorem exists_sep_perturbed {p q d : ℕ} (hd : p + q = d) {Fs : (Fin p → ℝ) → Fin d → ℝ}
    {Gs : (Fin q → ℝ) → Fin d → ℝ} (hF : ContDiffOn ℝ 1 Fs (unitCube p))
    (hG : ContDiffOn ℝ 1 Gs (unitCube q)) {uX uY : Fin p → ℝ} {vX vY : Fin q → ℝ}
    (huX : uX ∈ unitCube p) (huY : uY ∈ unitCube p) (hvX : vX ∈ unitCube q)
    (hvY : vY ∈ unitCube q) (hX : Fs uX = Gs vX) (hY : Fs uY = Gs vY)
    (hDF : ∀ u ∈ unitCube p, Function.Injective (fderivWithin ℝ Fs (unitCube p) u))
    (hDG : ∀ v ∈ unitCube q, Function.Injective (fderivWithin ℝ Gs (unitCube q) v))
    (hTX : LinearMap.range (fderivWithin ℝ Fs (unitCube p) uX :
        (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊔
      LinearMap.range (fderivWithin ℝ Gs (unitCube q) vX :
        (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) = ⊤)
    (hTY : LinearMap.range (fderivWithin ℝ Fs (unitCube p) uY :
        (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊔
      LinearMap.range (fderivWithin ℝ Gs (unitCube q) vY :
        (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) = ⊤)
    (hmeet : ∀ u ∈ unitCube p, ∀ v ∈ unitCube q, Fs u = Gs v →
      (u = uX ∧ v = vX) ∨ (u = uY ∧ v = vY)) :
    ∃ κ > 0, ∃ η > 0, ∀ (eF : (Fin p → ℝ) → Fin d → ℝ) (eG : (Fin q → ℝ) → Fin d → ℝ),
      (∀ x ∈ unitCube p, ∀ y ∈ unitCube p, ‖eF x - eF y‖ ≤ κ * ‖x - y‖) →
      (∀ x ∈ unitCube q, ∀ y ∈ unitCube q, ‖eG x - eG y‖ ≤ κ * ‖x - y‖) →
      (∀ x ∈ unitCube p, ‖eF x‖ ≤ η) → (∀ x ∈ unitCube q, ‖eG x‖ ≤ η) →
      eF uX = 0 → eF uY = 0 → eG vX = 0 → eG vY = 0 →
      ∀ u ∈ unitCube p, ∀ v ∈ unitCube q, Fs u + eF u = Gs v + eG v →
        (u = uX ∧ v = vX) ∨ (u = uY ∧ v = vY) := by
  obtain ⟨κ₁, hκ₁, R₁, hR₁, hsep₁⟩ := exists_near_sep hd hF hG huX hvX hX (hDF uX huX)
    (hDG vX hvX) hTX
  obtain ⟨κ₂, hκ₂, R₂, hR₂, hsep₂⟩ := exists_near_sep hd hF hG huY hvY hY (hDF uY huY)
    (hDG vY hvY) hTY
  set R := min R₁ R₂
  -- the pairs away from `(u_X, v_X)` and `(u_Y, v_Y)`
  set Q := (unitCube p ×ˢ unitCube q) ∩
    ({z : (Fin p → ℝ) × (Fin q → ℝ) | R ≤ ‖z.1 - uX‖ ∨ R ≤ ‖z.2 - vX‖} ∩
      {z | R ≤ ‖z.1 - uY‖ ∨ R ≤ ‖z.2 - vY‖})
  have hQc : IsCompact Q := by
    refine ((isCompact_unitCube p).prod (isCompact_unitCube q)).inter_right ?_
    simp only [Set.ofPred_or]
    refine IsClosed.inter (IsClosed.union ?_ ?_) (IsClosed.union ?_ ?_) <;>
      exact isClosed_le continuous_const (by fun_prop)
  have hFc := hF.continuousOn
  have hGc := hG.continuousOn
  have hR : 0 < R := lt_min hR₁ hR₂
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_le_of_isCompact hQc
    (g := fun z : (Fin p → ℝ) × (Fin q → ℝ) => ‖Fs z.1 - Gs z.2‖)
    (((hFc.comp continuousOn_fst fun z (hz : z ∈ Q) => hz.1.1).sub
      (hGc.comp continuousOn_snd fun z (hz : z ∈ Q) => hz.1.2)).norm)
    (fun z hz => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      rcases hmeet z.1 hz.1.1 z.2 hz.1.2 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hz.2.1 with h3 | h3 <;> simp [h1, h2] at h3 <;> linarith
      · rcases hz.2.2 with h3 | h3 <;> simp [h1, h2] at h3 <;> linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, μ / 3, by positivity, fun eF eG heF heG hbF hbG hFX hFY
    hGX hGY u hu v hv heq => ?_⟩
  have heF₁ : ∀ x ∈ unitCube p, ∀ y ∈ unitCube p, ‖eF x - eF y‖ ≤ κ₁ * ‖x - y‖ :=
    fun x hx y hy => (heF x hx y hy).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have heF₂ : ∀ x ∈ unitCube p, ∀ y ∈ unitCube p, ‖eF x - eF y‖ ≤ κ₂ * ‖x - y‖ :=
    fun x hx y hy => (heF x hx y hy).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have heG₁ : ∀ x ∈ unitCube q, ∀ y ∈ unitCube q, ‖eG x - eG y‖ ≤ κ₁ * ‖x - y‖ :=
    fun x hx y hy => (heG x hx y hy).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have heG₂ : ∀ x ∈ unitCube q, ∀ y ∈ unitCube q, ‖eG x - eG y‖ ≤ κ₂ * ‖x - y‖ :=
    fun x hx y hy => (heG x hx y hy).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  by_cases h1 : ‖u - uX‖ < R ∧ ‖v - vX‖ < R
  · exact Or.inl (hsep₁ eF eG heF₁ heG₁ hFX hGX u hu v hv
      (h1.1.le.trans (min_le_left _ _)) (h1.2.le.trans (min_le_left _ _)) heq)
  by_cases h2 : ‖u - uY‖ < R ∧ ‖v - vY‖ < R
  · exact Or.inr (hsep₂ eF eG heF₂ heG₂ hFY hGY u hu v hv
      (h2.1.le.trans (min_le_right _ _)) (h2.2.le.trans (min_le_right _ _)) heq)
  exfalso
  have hQ : (u, v) ∈ Q := by
    refine ⟨⟨hu, hv⟩, ?_, ?_⟩
    · by_contra h
      simp only [mem_ofPred_eq, not_or, not_le] at h
      exact h1 h
    · by_contra h
      simp only [mem_ofPred_eq, not_or, not_le] at h
      exact h2 h
  have hlow := hμle _ hQ
  have hdiff : Fs u - Gs v = eG v - eF u := by
    rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
  simp only at hlow
  rw [hdiff] at hlow
  have := (norm_sub_le (eG v) (eF u)).trans (add_le_add (hbG v hv) (hbF u hu))
  linarith

/-! ### Cut-off functions -/

/-- The cut-off at a set `A` of radius `r`: `1` on the `r`-neighbourhood of `A`, `0` off its
`2r`-neighbourhood, `1/r`-Lipschitz. -/
def bumpSet {E : Type*} [PseudoMetricSpace E] (A : Set E) (r : ℝ) (u : E) : ℝ :=
  max 0 (min 1 (2 - infDist u A / r))

section BumpSet

variable {E : Type*} [PseudoMetricSpace E]

theorem bumpSet_nonneg (A : Set E) (r : ℝ) (u : E) : 0 ≤ bumpSet A r u := le_max_left _ _

theorem bumpSet_le_one (A : Set E) (r : ℝ) (u : E) : bumpSet A r u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem bumpSet_eq_one {A : Set E} {u : E} {r : ℝ} (hr : 0 < r) (h : infDist u A ≤ r) :
    bumpSet A r u = 1 := by
  have : 1 ≤ 2 - infDist u A / r := by
    rw [le_sub_comm, div_le_iff₀ hr]
    linarith
  simp [bumpSet, min_eq_left this]

theorem bumpSet_eq_zero {A : Set E} {u : E} {r : ℝ} (hr : 0 < r) (h : 2 * r ≤ infDist u A) :
    bumpSet A r u = 0 := by
  have : 2 - infDist u A / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]
    linarith
  simp only [bumpSet]
  exact max_eq_left ((min_le_right _ _).trans this)

theorem abs_bumpSet_sub_le (A : Set E) {r : ℝ} (hr : 0 < r) (x y : E) :
    |bumpSet A r x - bumpSet A r y| ≤ dist x y / r := by
  unfold bumpSet
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - infDist x A / r)) 0
    (min 1 (2 - infDist y A / r))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (2 - infDist x A / r) 1 (2 - infDist y A / r)
  have h3 : |(2 - infDist x A / r) - (2 - infDist y A / r)| ≤ dist x y / r := by
    rw [show (2 - infDist x A / r) - (2 - infDist y A / r) = (infDist y A - infDist x A) / r by
      ring, abs_div, abs_of_pos hr]
    refine div_le_div_of_nonneg_right ?_ hr.le
    have := (lipschitz_infDist_pt A).dist_le_mul y x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at this
    exact this
  simp only [sub_self, abs_zero] at h1 h2
  have hpos : 0 ≤ dist x y / r := div_nonneg dist_nonneg hr.le
  exact h1.trans (max_le hpos (h2.trans (max_le hpos h3)))

theorem continuous_bumpSet (A : Set E) (r : ℝ) : Continuous (bumpSet A r) := by
  unfold bumpSet
  fun_prop

end BumpSet

/-- The product rule for Lipschitz constants: a `[0,1]`-valued `L₁`-Lipschitz cut-off times an
`L₂`-Lipschitz map bounded by `B` is `(L₁ B + L₂)`-Lipschitz. -/
theorem norm_smul_sub_smul_le {E V : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {χ : E → ℝ} {e : E → V} {S : Set E}
    {L₁ L₂ B : ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχL : ∀ x y, |χ x - χ y| ≤ L₁ * ‖x - y‖) (hL₁ : 0 ≤ L₁)
    (heL : ∀ x ∈ S, ∀ y ∈ S, ‖e x - e y‖ ≤ L₂ * ‖x - y‖) (heB : ∀ x ∈ S, ‖e x‖ ≤ B) :
    ∀ x ∈ S, ∀ y ∈ S, ‖χ x • e x - χ y • e y‖ ≤ (L₁ * B + L₂) * ‖x - y‖ := by
  intro x hx y hy
  have e1 : χ x • e x - χ y • e y = χ x • (e x - e y) + (χ x - χ y) • e y := by
    rw [smul_sub, sub_smul]
    abel
  rw [e1]
  calc _ ≤ ‖χ x • (e x - e y)‖ + ‖(χ x - χ y) • e y‖ := norm_add_le _ _
    _ = χ x * ‖e x - e y‖ + |χ x - χ y| * ‖e y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ0 x), Real.norm_eq_abs]
    _ ≤ 1 * (L₂ * ‖x - y‖) + (L₁ * ‖x - y‖) * B := by
        refine add_le_add (mul_le_mul (hχ1 x) (heL x hx y hy) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hχL x y) (heB y hy) (norm_nonneg _) (by positivity))
    _ = (L₁ * B + L₂) * ‖x - y‖ := by ring

/-- The cone over a compact set is compact. -/
theorem isCompact_coneOver_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E)
    {S : Set E} (hS : IsCompact S) : IsCompact (coneOver a S) := by
  have : coneOver a S =
      (fun z : ℝ × E => AffineMap.lineMap a z.2 z.1) '' (Icc (0 : ℝ) 1 ×ˢ S) := by
    ext w
    constructor
    · rintro ⟨z, hz, t, ht, rfl⟩
      exact ⟨(t, z), ⟨ht, hz⟩, rfl⟩
    · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      exact ⟨z, hz, t, ht, rfl⟩
  rw [this]
  refine (isCompact_Icc.prod hS).image ?_
  simp only [AffineMap.lineMap_apply_module']
  fun_prop

end TopComb

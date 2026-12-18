module

public import TopComb.Manifold.StrongWhitney.Kink
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# A kink in a chart

Let `g : ℝ^p → ℝ^{2p}` be smooth on an open set `Ω`, with injective derivative at `q ∈ Ω`.
Split `ℝ^{2p}` as the image of `N = Dg(q)` plus a complement: `π ∘ N = id`, `π ∘ Q = 0`, `Q`
injective (`exists_splitting`). Then `ζ u = q + π (g u - g q)` is a local diffeomorphism at `q`
(inverse function theorem, `Z`), and in the coordinate `y = ζ u` the map `g` is the graph
`Φ (y - q, 0)` of `Φ (w₁, w₂) = g (Z⁻¹ (q + w₁)) + Q w₂`, which is injective with injective
derivative. Replacing `(y - q, 0)` by a rescaled kink `(id × R) (kinkAt e m l (y - q))` (`R` a
linear isometry) gives a map `G` that

* agrees with `g` off a compact set `C` near `q`, and stays `dd`-close to `g q` on `C`;
* is an immersion, injective on a neighbourhood `O` of `q` except for exactly one double point,
  at two prescribed points `a ≠ b` near `q`;
* has `(DG(a), DG(b)) = P ∘ (id × R) ∘ L` with bijective `P`, `L` that do not depend on `R`.

This is `exists_localKink`; choosing `R` (the identity or a reflection) fixes the sign of the new
double point.
-/

noncomputable section

open Set Function Metric Module Topology Filter
open scoped ContDiff RealInnerProductSpace

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {p : ℕ}

/-- **A splitting of `ℝ^{2p}` along an injective `N : ℝ^p → ℝ^{2p}`.** -/
theorem exists_splitting (N : E p →L[ℝ] E (2 * p)) (hN : Injective N) :
    ∃ (π : E (2 * p) →L[ℝ] E p) (Q : E p →L[ℝ] E (2 * p)),
      (∀ v, π (N v) = v) ∧ (∀ w, π (Q w) = 0) ∧ Injective Q := by
  set R := LinearMap.range (N : E p →ₗ[ℝ] E (2 * p))
  have hR : finrank ℝ R = p := by
    rw [LinearMap.finrank_range_of_inj hN, finrank_euclideanSpace_fin]
  have hC : finrank ℝ Rᗮ = p := by
    have := Submodule.finrank_add_finrank_orthogonal R
    rw [hR, finrank_euclideanSpace_fin] at this
    omega
  let ψ : E p ≃ₗ[ℝ] Rᗮ := LinearEquiv.ofFinrankEq _ _ (by rw [hC, finrank_euclideanSpace_fin])
  let T₀ : (E p × E p) →ₗ[ℝ] E (2 * p) :=
    (N : E p →ₗ[ℝ] E (2 * p)).coprod (Rᗮ.subtype ∘ₗ ψ.toLinearMap)
  have hT₀ : ∀ v w, T₀ (v, w) = N v + (ψ w : E (2 * p)) := fun v w => rfl
  have hinj : Injective T₀ := by
    refine (injective_iff_map_eq_zero T₀).2 fun x hx => ?_
    obtain ⟨v, w⟩ := x
    rw [hT₀] at hx
    have hmem : N v ∈ R ⊓ Rᗮ := by
      refine ⟨⟨v, rfl⟩, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hx]
      exact Rᗮ.neg_mem (ψ w).2
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    have hv : v = 0 := hN (hmem.trans (map_zero N).symm)
    rw [hmem, zero_add] at hx
    have hw : w = 0 := ψ.injective (Subtype.ext (by simpa using hx))
    rw [hv, hw]
    rfl
  let T : (E p × E p) ≃ₗ[ℝ] E (2 * p) := LinearMap.linearEquivOfInjective T₀ hinj (by
    simp only [finrank_prod, finrank_euclideanSpace_fin]; ring)
  have hT : ∀ x, T x = T₀ x := fun x => rfl
  refine ⟨(LinearMap.fst ℝ (E p) (E p) ∘ₗ T.symm.toLinearMap).toContinuousLinearMap,
    (T₀ ∘ₗ LinearMap.inr ℝ (E p) (E p)).toContinuousLinearMap, fun v => ?_, fun w => ?_, ?_⟩
  · have h : T.symm (N v) = (v, 0) := T.symm_apply_eq.2 (by rw [hT, hT₀]; simp)
    simp [h]
  · have h : T.symm (T₀ (0, w)) = (0, w) := T.symm_apply_eq.2 (hT _).symm
    simp [h]
  · intro w w' h
    have := hinj h
    simpa using this

set_option maxHeartbeats 1000000 in
/-- **A kink in a chart.** See the module docstring. -/
theorem exists_localKink {g : E p → E (2 * p)} {Ω : Set (E p)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {q : E p} (hq : q ∈ Ω) (hN : Injective (fderiv ℝ g q))
    {r : ℝ} (hr : 0 < r) :
    ∃ O : Set (E p), IsOpen O ∧ q ∈ O ∧ O ⊆ Ω ∩ ball q r ∧ ∀ dd > 0, ∃ δ > 0, ball q δ ⊆ O ∧
      ∀ a ∈ ball q δ, ∀ b ∈ ball q δ, a ≠ b →
      ∃ (P : (E p × E p) →L[ℝ] E (2 * p)) (L : (E p × E p) →L[ℝ] (E p × E p)),
        Bijective P ∧ Bijective L ∧ ∀ R : E p ≃ₗᵢ[ℝ] E p,
        ∃ (G : E p → E (2 * p)) (C : Set (E p)), IsCompact C ∧ C ⊆ O ∧
          ContDiffOn ℝ ∞ G O ∧ EqOn G g (O \ C) ∧ (∀ u ∈ C, dist (G u) (g q) < dd) ∧
          (∀ u ∈ O, ∀ v ∈ O, G u = G v → u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
          G a = G b ∧ (∀ u ∈ O, Injective (fderiv ℝ G u)) ∧
          (fderiv ℝ G a).coprod (fderiv ℝ G b) =
            P ∘L ((ContinuousLinearMap.id ℝ (E p)).prodMap (R : E p →L[ℝ] E p)) ∘L L := by
  have hgq : ContDiffAt ℝ ∞ g q := hg.contDiffAt (hΩ.mem_nhds hq)
  have hgd : ∀ u ∈ Ω, HasFDerivAt g (fderiv ℝ g u) u := fun u hu =>
    ((hg.contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨π, Q, hπN, hπQ, hQ⟩ := exists_splitting (fderiv ℝ g q) hN
  -- the coordinate `ζ`
  set ζ : E p → E p := fun u => q + π (g u - g q) with hζdef
  have hζs : ContDiffOn ℝ ∞ ζ Ω :=
    contDiffOn_const.add (π.contDiff.comp_contDiffOn (hg.sub contDiffOn_const))
  have hζq : ζ q = q := by simp [ζ]
  have hζd : ∀ u ∈ Ω, HasFDerivAt ζ (π ∘L fderiv ℝ g u) u := fun u hu =>
    (π.hasFDerivAt.comp u ((hgd u hu).sub_const (g q))).const_add q
  have hπNid : π ∘L fderiv ℝ g q = ContinuousLinearMap.id ℝ (E p) := by
    ext1 v; simp [hπN]
  have hstrict : HasStrictFDerivAt ζ
      ((ContinuousLinearEquiv.refl ℝ (E p) : E p ≃L[ℝ] E p) : E p →L[ℝ] E p) q := by
    have h1 : HasStrictFDerivAt g (fderiv ℝ g q) q := hgq.hasStrictFDerivAt (hgd q hq) (by simp)
    have h2 := (π.hasStrictFDerivAt.comp q (h1.sub_const (g q))).const_add q
    rw [hπNid] at h2
    exact h2
  set Z := hstrict.toOpenPartialHomeomorph ζ with hZdef
  have hZ : ⇑Z = ζ := hstrict.toOpenPartialHomeomorph_coe
  have hqZ : q ∈ Z.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hZq : Z q = q := by rw [hZ]; exact hζq
  have hZsq : Z.symm q = q := by
    have := Z.left_inv hqZ
    rwa [hZq] at this
  -- the region where `Dζ` has positive determinant
  have hcont : ContinuousOn (fun u => (π ∘L fderiv ℝ g u).det) Ω :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.clm_comp (hg.continuousOn_fderiv_of_isOpen hΩ (by simp)))
  set O₁ := Ω ∩ (fun u => (π ∘L fderiv ℝ g u).det) ⁻¹' Ioi 0
  have hO₁ : IsOpen O₁ := hcont.isOpen_inter_preimage hΩ isOpen_Ioi
  set O := Z.source ∩ O₁ ∩ ball q r with hOdef
  have hO : IsOpen O := (Z.open_source.inter hO₁).inter isOpen_ball
  have hdet1 : (0 : ℝ) < (π ∘L fderiv ℝ g q).det := by
    rw [hπNid, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  have hqO : q ∈ O := ⟨⟨hqZ, hq, hdet1⟩, mem_ball_self hr⟩
  have hOΩ : ∀ {u}, u ∈ O → u ∈ Ω := fun hu => hu.1.2.1
  have hOZ : ∀ {u}, u ∈ O → u ∈ Z.source := fun hu => hu.1.1
  have hOdet : ∀ {u}, u ∈ O → (π ∘L fderiv ℝ g u).det ≠ 0 := fun {u} hu =>
    ne_of_gt (show (0 : ℝ) < (π ∘L fderiv ℝ g u).det from hu.1.2.2)
  refine ⟨O, hO, hqO, fun u hu => ⟨hOΩ hu, hu.2⟩, fun dd hdd => ?_⟩
  -- the inverse of `ζ`
  set Tg := Z.target ∩ Z.symm ⁻¹' O
  have hTg : IsOpen Tg := Z.continuousOn_symm.isOpen_inter_preimage Z.open_target hO
  have hqT : q ∈ Tg := ⟨hZq ▸ Z.map_source hqZ, by rw [mem_preimage, hZsq]; exact hqO⟩
  have hsymm : ∀ y ∈ Tg, ContDiffAt ℝ ∞ Z.symm y := fun y hy => by
    have hu : Z.symm y ∈ O := hy.2
    refine Z.contDiffAt_symm (f₀' := (π ∘L fderiv ℝ g (Z.symm y)).toContinuousLinearEquivOfDetNeZero
      (hOdet hu)) hy.1 ?_ ?_
    · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, hZ]
      exact hζd _ (hOΩ hu)
    · rw [hZ]; exact hζs.contDiffAt (hΩ.mem_nhds (hOΩ hu))
  have hζZ : ∀ y ∈ Z.target, ζ (Z.symm y) = y := fun y hy => by
    rw [← hZ]; exact Z.right_inv hy
  -- `π ∘ g ∘ Z⁻¹` is a translation
  have hπg : ∀ y ∈ Z.target, π (g (Z.symm y)) = y - q + π (g q) := fun y hy => by
    have h : q + (π (g (Z.symm y)) - π (g q)) = y := by
      have := hζZ y hy
      simpa only [ζ, map_sub] using this
    linear_combination (norm := module) h
  have hgZ : ∀ y ∈ Tg, ContDiffAt ℝ ∞ (g ∘ Z.symm) y := fun y hy =>
    (hg.contDiffAt (hΩ.mem_nhds (hOΩ hy.2))).comp y (hsymm y hy)
  have hπgZ : ∀ y ∈ Tg, π ∘L fderiv ℝ (g ∘ Z.symm) y = ContinuousLinearMap.id ℝ (E p) := by
    intro y hy
    have h1 : HasFDerivAt (g ∘ Z.symm) (fderiv ℝ (g ∘ Z.symm) y) y :=
      ((hgZ y hy).differentiableAt (by simp)).hasFDerivAt
    have h2 := π.hasFDerivAt.comp y h1
    have h3 : (π ∘ g ∘ Z.symm) =ᶠ[𝓝 y] fun y => y - q + π (g q) := by
      filter_upwards [Z.open_target.mem_nhds hy.1] with y' hy'
      exact hπg y' hy'
    have h4 : HasFDerivAt (fun y => y - q + π (g q)) (ContinuousLinearMap.id ℝ (E p)) y :=
      ((hasFDerivAt_id y).sub_const q).add_const _
    exact h2.unique (h4.congr_of_eventuallyEq h3)
  -- the graph map `Φ`
  set Φ : (E p × E p) → E (2 * p) := fun w => g (Z.symm (q + w.1)) + Q w.2 with hΦdef
  have hΦ0 : Φ 0 = g q := by simp [Φ, hZsq]
  have hΦc : ContinuousAt Φ 0 := by
    have h1 : ContinuousAt (fun w : E p × E p => Z.symm (q + w.1)) 0 :=
      (Z.continuousAt_symm hqT.1).comp_of_eq
        ((continuous_const.add continuous_fst).continuousAt) (by simp)
    exact (hgq.continuousAt.comp_of_eq h1 (by simp [hZsq])).add
      (Q.continuous.comp continuous_snd).continuousAt
  have hπΦ : ∀ w : E p × E p, q + w.1 ∈ Z.target → π (Φ w) = w.1 + π (g q) := fun w hw => by
    simp only [Φ, map_add, hπQ, add_zero, hπg _ hw]
    abel
  have hΦinj : ∀ w w' : E p × E p, q + w.1 ∈ Z.target → q + w'.1 ∈ Z.target →
      Φ w = Φ w' → w = w' := by
    intro w w' hw hw' h
    have h1 : w.1 = w'.1 := by
      have := congrArg π h
      rw [hπΦ w hw, hπΦ w' hw'] at this
      exact add_right_cancel this
    have h2 : w.2 = w'.2 := by
      refine hQ ?_
      simp only [Φ, h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  have hΦD : ∀ w : E p × E p, q + w.1 ∈ Tg → HasFDerivAt Φ
      ((fderiv ℝ (g ∘ Z.symm) (q + w.1)) ∘L ContinuousLinearMap.fst ℝ (E p) (E p) +
        Q ∘L ContinuousLinearMap.snd ℝ (E p) (E p)) w := by
    intro w hw
    have h1 : HasFDerivAt (g ∘ Z.symm) (fderiv ℝ (g ∘ Z.symm) (q + w.1)) (q + w.1) :=
      ((hgZ _ hw).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : E p × E p => q + w.1)
        (ContinuousLinearMap.fst ℝ (E p) (E p)) w := (hasFDerivAt_fst).const_add q
    exact (h1.comp w h2).add (Q.hasFDerivAt.comp w hasFDerivAt_snd)
  have hΦDinj : ∀ y ∈ Tg, Injective ((fderiv ℝ (g ∘ Z.symm) y) ∘L
      ContinuousLinearMap.fst ℝ (E p) (E p) + Q ∘L ContinuousLinearMap.snd ℝ (E p) (E p)) := by
    intro y hy x x' h
    have e : ∀ z : E p × E p, ((fderiv ℝ (g ∘ Z.symm) y) ∘L ContinuousLinearMap.fst ℝ (E p) (E p) +
        Q ∘L ContinuousLinearMap.snd ℝ (E p) (E p)) z = fderiv ℝ (g ∘ Z.symm) y z.1 + Q z.2 :=
      fun z => rfl
    rw [e, e] at h
    have e1 : ∀ v, π (fderiv ℝ (g ∘ Z.symm) y v) = v := fun v =>
      congrArg (fun A : E p →L[ℝ] E p => A v) (hπgZ y hy)
    have h1 : x.1 = x'.1 := by
      have := congrArg π h
      rwa [map_add, map_add, e1, e1, hπQ, hπQ, add_zero, add_zero] at this
    have h2 : x.2 = x'.2 := by
      refine hQ ?_
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  -- radii
  obtain ⟨ρ₁, hρ₁, hρ₁T⟩ := Metric.isOpen_iff.1 hTg q hqT
  obtain ⟨ρ₂, hρ₂, hρ₂Φ⟩ := Metric.continuousAt_iff.1 hΦc dd hdd
  set ρ₀ := min ρ₁ ρ₂ / 2 with hρ₀def
  have hρ₀ : 0 < ρ₀ := by positivity
  have hρ₀T : ball q (2 * ρ₀) ⊆ Tg := (ball_subset_ball (by
    rw [hρ₀def]; linarith [min_le_left ρ₁ ρ₂])).trans hρ₁T
  have hρ₀Φ : ∀ w : E p × E p, ‖w‖ < 2 * ρ₀ → dist (Φ w) (g q) < dd := fun w hw => by
    rw [← hΦ0]
    refine hρ₂Φ ?_
    rw [dist_zero_right]
    linarith [min_le_right ρ₁ ρ₂]
  set B := 11 + 2 * Kink.coeff with hBdef
  have hB : 0 < B := by have := Kink.coeff_pos; positivity
  set κ := 4 + B
  have hκ : 0 < κ := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁ζ⟩ := Metric.continuousAt_iff.1
    (hζs.continuousOn.continuousAt (hΩ.mem_nhds hq)) (ρ₀ / κ) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := Metric.isOpen_iff.1 hO q hqO
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (ball_subset_ball (min_le_right _ _)).trans hδ₂O, ?_⟩
  intro a ha b hb hab
  have haO : a ∈ O := hδ₂O (ball_subset_ball (min_le_right _ _) ha)
  have hbO : b ∈ O := hδ₂O (ball_subset_ball (min_le_right _ _) hb)
  have hsmall : ∀ u ∈ ball q (min δ₁ δ₂), ‖ζ u - q‖ < ρ₀ / κ := fun u hu => by
    have := hδ₁ζ (lt_of_lt_of_le (mem_ball.1 hu) (min_le_left _ _))
    rwa [hζq, dist_eq_norm] at this
  set a' := ζ a - q
  set b' := ζ b - q
  have ha' : ‖a'‖ < ρ₀ / κ := hsmall a ha
  have hb' : ‖b'‖ < ρ₀ / κ := hsmall b hb
  have hab' : a' ≠ b' := fun h => hab (Z.injOn (hOZ haO) (hOZ hbO) (by
    rw [hZ]; exact sub_left_injective h))
  have hba : b' - a' ≠ 0 := sub_ne_zero.2 hab'.symm
  set l := ‖b' - a'‖ / 2 with hldef
  have hl : 0 < l := by have := norm_pos_iff.2 hba; positivity
  set e := ‖b' - a'‖⁻¹ • (b' - a')
  have he : ‖e‖ = 1 := norm_smul_inv_norm hba
  set m := (1 / 2 : ℝ) • (a' + b')
  have hle : l • e = (1 / 2 : ℝ) • (b' - a') := by
    rw [smul_smul]
    congr 1
    have hn : ‖b' - a'‖ ≠ 0 := norm_ne_zero_iff.2 hba
    rw [hldef]
    field_simp
  have hma : m - l • e = a' := by rw [hle]; module
  have hmb : m + l • e = b' := by rw [hle]; module
  have hm : ‖m‖ < ρ₀ / κ := by
    calc ‖m‖ ≤ (1 / 2) * (‖a'‖ + ‖b'‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ < ρ₀ / κ := by linarith
  have hl' : l < ρ₀ / κ := by
    calc l ≤ (1 / 2) * (‖a'‖ + ‖b'‖) := by
          rw [hldef]
          have := norm_sub_le b' a'
          linarith
      _ < ρ₀ / κ := by linarith
  have hρκ : ρ₀ / κ * κ = ρ₀ := div_mul_cancel₀ _ hκ.ne'
  -- the rescaled kink
  set k := Kink.kinkAt e m l with hkdef
  have hk : ∀ z : E p, k z = (z, 0) ∨ (‖z - m‖ < 2 * l ∧ ‖k z‖ < ρ₀) := by
    intro z
    rcases Kink.kinkAt_eq_or_norm_le he hl z with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      have h3 : ‖((m, 0) : E p × E p)‖ = ‖m‖ := by simp
      calc ‖k z‖ ≤ ‖k z - (m, 0)‖ + ‖((m, 0) : E p × E p)‖ := norm_le_norm_sub_add _ _
        _ ≤ B * l + ‖m‖ := by rw [h3]; exact add_le_add_left h2 _
        _ < ρ₀ := by nlinarith
  have hka : k a' = k b' := by rw [← hma, ← hmb]; exact Kink.kinkAt_sub he hl.ne'
  have hdom : ∀ u ∈ O, q + (k (ζ u - q)).1 ∈ Tg := by
    intro u hu
    rcases hk (ζ u - q) with h | ⟨-, h⟩
    · rw [h, add_sub_cancel]
      refine ⟨?_, ?_⟩
      · rw [← hZ]; exact Z.map_source (hOZ hu)
      · rw [mem_preimage, ← hZ, Z.left_inv (hOZ hu)]; exact hu
    · refine hρ₀T (mem_ball_iff_norm.2 ?_)
      rw [add_sub_cancel_left]
      calc ‖(k (ζ u - q)).1‖ ≤ ‖k (ζ u - q)‖ := norm_fst_le _
        _ < 2 * ρ₀ := by linarith
  -- the derivatives of `ζ`
  have hDζ : ∀ u ∈ O, Bijective (π ∘L fderiv ℝ g u) := fun u hu => by
    have := ((π ∘L fderiv ℝ g u).toContinuousLinearEquivOfDetNeZero (hOdet hu)).bijective
    have h : ⇑((π ∘L fderiv ℝ g u).toContinuousLinearEquivOfDetNeZero (hOdet hu)) =
        ⇑(π ∘L fderiv ℝ g u) :=
      funext (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _)
    rwa [h] at this
  set y₀ := q + (k a').1
  have hy₀ : y₀ ∈ Tg := hdom a haO
  set P := (fderiv ℝ (g ∘ Z.symm) y₀) ∘L ContinuousLinearMap.fst ℝ (E p) (E p) +
    Q ∘L ContinuousLinearMap.snd ℝ (E p) (E p)
  set L := ((fderiv ℝ k a').coprod (fderiv ℝ k b')) ∘L
    ((π ∘L fderiv ℝ g a).prodMap (π ∘L fderiv ℝ g b))
  have hPinj : Injective P := hΦDinj y₀ hy₀
  have hP : Bijective P := ⟨hPinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (P : (E p × E p) →ₗ[ℝ] E (2 * p)))
    (by simp only [finrank_prod, finrank_euclideanSpace_fin]; ring)).1 hPinj⟩
  have hka' : fderiv ℝ k a' = fderiv ℝ (Kink.model e) (-e) := by
    rw [hkdef, Kink.fderiv_kinkAt hl.ne', ← hma, Kink.smul_sub_sub hl.ne']
  have hkb' : fderiv ℝ k b' = fderiv ℝ (Kink.model e) e := by
    rw [hkdef, Kink.fderiv_kinkAt hl.ne', ← hmb, Kink.smul_add_sub hl.ne']
  have hL : Bijective L := by
    have h1 : Bijective ((fderiv ℝ k a').coprod (fderiv ℝ k b')) := by
      rw [hka', hkb']; exact Kink.bijective_coprod_fderiv_model he
    have h2 : Bijective ((π ∘L fderiv ℝ g a).prodMap (π ∘L fderiv ℝ g b)) := by
      rw [ContinuousLinearMap.coe_prodMap']
      exact (hDζ a haO).prodMap (hDζ b hbO)
    have h3 : ⇑L = ⇑((fderiv ℝ k a').coprod (fderiv ℝ k b')) ∘
        ⇑((π ∘L fderiv ℝ g a).prodMap (π ∘L fderiv ℝ g b)) := rfl
    rw [h3]
    exact h1.comp h2
  refine ⟨P, L, hP, hL, fun R => ?_⟩
  -- the kinked map
  set J := (ContinuousLinearMap.id ℝ (E p)).prodMap (R : E p →L[ℝ] E p) with hJdef
  have hJapp : ∀ w, J w = (w.1, R w.2) := fun w => rfl
  have hJ1 : ∀ w, (J w).1 = w.1 := fun w => rfl
  have hJinj : Injective J := fun w w' h => by
    rw [hJapp, hJapp, Prod.mk.injEq] at h
    exact Prod.ext h.1 (R.injective h.2)
  have hJnorm : ∀ w, ‖J w‖ = ‖w‖ := fun w => by
    rw [hJapp, Prod.norm_mk, LinearIsometryEquiv.norm_map, Prod.norm_def]
  have hn0 : ∀ z : E p, ‖((z, 0) : E p × E p)‖ = ‖z‖ := fun z => by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg z)]
  set G : E p → E (2 * p) := fun u => Φ (J (k (ζ u - q))) with hGdef
  have hG' : ∀ u, G u = Φ (J (k (ζ u - q))) := fun u => rfl
  set C := Z.symm '' closedBall (q + m) (2 * l)
  have hCT : closedBall (q + m) (2 * l) ⊆ Tg := fun y hy => hρ₀T (by
    rw [mem_ball_iff_norm]
    rw [mem_closedBall_iff_norm] at hy
    calc ‖y - q‖ = ‖(y - (q + m)) + m‖ := by congr 1; abel
      _ ≤ ‖y - (q + m)‖ + ‖m‖ := norm_add_le _ _
      _ < 2 * ρ₀ := by nlinarith)
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    (Z.continuousOn_symm.mono fun y hy => (hCT hy).1)
  have hCO : C ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hCT hy).2
  -- off `C` the kink is trivial
  have htriv : ∀ u ∈ O, u ∉ C → k (ζ u - q) = (ζ u - q, 0) := by
    intro u hu huC
    rcases hk (ζ u - q) with h | ⟨h, -⟩
    · exact h
    · refine absurd ⟨ζ u, ?_, ?_⟩ huC
      · rw [mem_closedBall_iff_norm]
        have : ζ u - (q + m) = ζ u - q - m := by abel
        rw [this]; exact h.le
      · rw [← hZ]; exact Z.left_inv (hOZ hu)
  refine ⟨G, C, hC, hCO, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro u hu
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun u => J (k (ζ u - q))) u :=
      J.contDiff.contDiffAt.comp u ((Kink.contDiff_kinkAt e m l).contDiffAt.comp u
        ((hζs.contDiffAt (hΩ.mem_nhds (hOΩ hu))).sub contDiffAt_const))
    set w₀ := J (k (ζ u - q))
    have hy : q + w₀.1 ∈ Tg := by rw [hJ1]; exact hdom u hu
    have hin : ContDiffAt ℝ ∞ (fun w : E p × E p => q + w.1) w₀ :=
      contDiffAt_const.add contDiffAt_fst
    have h3 : ContDiffAt ℝ ∞ ((g ∘ Z.symm) ∘ fun w : E p × E p => q + w.1) w₀ :=
      (hgZ (q + w₀.1) hy).comp w₀ hin
    have h2 : ContDiffAt ℝ ∞ Φ w₀ :=
      h3.add (Q.contDiff.contDiffAt.comp w₀ contDiffAt_snd)
    have hGc : G = Φ ∘ fun u => J (k (ζ u - q)) := rfl
    rw [hGc]
    exact h2.comp u h1
  · -- agreement off `C`
    intro u ⟨hu, huC⟩
    have h1 : Φ (J (ζ u - q, 0)) = g (Z.symm (q + (ζ u - q))) + Q (R 0) := rfl
    rw [hG', htriv u hu huC, h1, map_zero, map_zero, add_zero, add_sub_cancel, ← hZ,
      Z.left_inv (hOZ hu)]
  · -- closeness on `C`
    rintro _ ⟨y, hy, rfl⟩
    have hyT := hCT hy
    have hζy : ζ (Z.symm y) - q = y - q := by rw [hζZ y hyT.1]
    rw [hG', hζy]
    refine hρ₀Φ _ ?_
    rw [hJnorm]
    rw [mem_closedBall_iff_norm] at hy
    rcases hk (y - q) with h | ⟨-, h⟩
    · rw [h, hn0]
      calc ‖y - q‖ = ‖(y - (q + m)) + m‖ := by congr 1; abel
        _ ≤ ‖y - (q + m)‖ + ‖m‖ := norm_add_le _ _
        _ < 2 * ρ₀ := by nlinarith
    · linarith
  · -- injectivity up to the double point
    intro u hu v hv h
    have h1 := hΦinj _ _ (by rw [hJ1]; exact (hdom u hu).1) (by rw [hJ1]; exact (hdom v hv).1) h
    have h2 := hJinj h1
    rw [Kink.kinkAt_eq_kinkAt_iff he hl.ne', hma, hmb] at h2
    have hζinj : ∀ {u v}, u ∈ O → v ∈ O → ζ u - q = ζ v - q → u = v := fun hu hv h =>
      Z.injOn (hOZ hu) (hOZ hv) (by rw [hZ]; exact sub_left_injective h)
    rcases h2 with h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (hζinj hu hv h2)
    · exact Or.inr (Or.inl ⟨hζinj hu haO h3, hζinj hv hbO h4⟩)
    · exact Or.inr (Or.inr ⟨hζinj hu hbO h3, hζinj hv haO h4⟩)
  · -- the double point
    rw [hG', hG']
    exact congrArg (fun z => Φ (J z)) hka
  · -- immersion
    intro u hu
    have hw := hdom u hu
    rw [← hJ1] at hw
    have hD : HasFDerivAt G (((fderiv ℝ (g ∘ Z.symm) (q + (J (k (ζ u - q))).1)) ∘L
        ContinuousLinearMap.fst ℝ (E p) (E p) + Q ∘L ContinuousLinearMap.snd ℝ (E p) (E p)) ∘L
        (J ∘L (fderiv ℝ k (ζ u - q) ∘L (π ∘L fderiv ℝ g u)))) u := by
      have hk' : HasFDerivAt k (fderiv ℝ k (ζ u - q)) (ζ u - q) :=
        ((Kink.contDiff_kinkAt e m l).differentiable (by simp) _).hasFDerivAt
      exact (hΦD _ hw).comp u (J.hasFDerivAt.comp u (hk'.comp u
        ((hζd u (hOΩ hu)).sub_const q)))
    have hkinj : Injective (fderiv ℝ k (ζ u - q)) := by
      rw [hkdef, Kink.fderiv_kinkAt hl.ne']
      exact Kink.injective_fderiv_model he _
    rw [hD.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_comp]
    exact (hΦDinj _ hw).comp (hJinj.comp (hkinj.comp (hDζ u hu).1))
  · -- the two branches at the double point
    have hDa : HasFDerivAt G (P ∘L (J ∘L (fderiv ℝ k a' ∘L (π ∘L fderiv ℝ g a)))) a := by
      have hk' : HasFDerivAt k (fderiv ℝ k a') a' :=
        ((Kink.contDiff_kinkAt e m l).differentiable (by simp) _).hasFDerivAt
      have hw : q + (J (k a')).1 ∈ Tg := by rw [hJ1]; exact hy₀
      have := (hΦD _ hw).comp a (J.hasFDerivAt.comp a (hk'.comp a
        ((hζd a (hOΩ haO)).sub_const q)))
      exact this
    have hDb : HasFDerivAt G (P ∘L (J ∘L (fderiv ℝ k b' ∘L (π ∘L fderiv ℝ g b)))) b := by
      have hk' : HasFDerivAt k (fderiv ℝ k b') b' :=
        ((Kink.contDiff_kinkAt e m l).differentiable (by simp) _).hasFDerivAt
      have hw : q + (J (k b')).1 ∈ Tg := by rw [hJ1, ← hka]; exact hy₀
      have := (hΦD _ hw).comp b (J.hasFDerivAt.comp b (hk'.comp b
        ((hζd b (hOΩ hbO)).sub_const q)))
      rw [hJ1, ← hka] at this
      exact this
    rw [hDa.fderiv, hDb.fderiv]
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨v, w⟩ := x
    simp [L]

end TopComb.StrongWhitney

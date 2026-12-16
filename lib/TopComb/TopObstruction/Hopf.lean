module

public import TopComb.Index.Products.RamosDegree.Basic
public import TopComb.AKS.Extension
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section

/-!
# Extension over a convex body when the degree vanishes

`exists_extension_of_brouwerDegree_eq_zero`: let `Ω` be a bounded open convex set in a real
vector space `E` of dimension at least two, and `f` continuous on `closure Ω` without zeros on
the frontier. If the Brouwer degree of `f` on `Ω` at `0` vanishes, then `f|frontier Ω` extends to
a map `closure Ω → E ∖ 0`.

A homeomorphism of `E` carries `Ω` to the open unit ball (`gaugeRescale`); the degree of the
transported map is still `0`, so is the degree of its normalized boundary map
(`brouwerDegree_ball_eq_normalizedSphereDegree`), which is therefore null-homotopic by Hopf's
theorem. The cone over the null-homotopy, joined to the boundary map by a straight-line
homotopy, is the extension (`exists_ball_extension`).
-/

noncomputable section

open Metric Set TauCeti Topology Filter

namespace TopComb.TopObstruction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cone over a null-homotopy of the normalized boundary map extends a nowhere-zero map on
the unit sphere to the unit ball. -/
theorem exists_ball_extension {F : E → E} (hF : ContinuousOn F (sphere (0 : E) 1))
    (hF0 : ∀ y ∈ sphere (0 : E) 1, F y ≠ 0)
    (hnull : (normalizedSphereMap F hF hF0).Nullhomotopic) :
    ∃ g : E → E, ContinuousOn g (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : E) 1, g z ≠ 0) ∧
      ∀ z ∈ sphere (0 : E) 1, g z = F z := by
  classical
  obtain ⟨c, ⟨H⟩⟩ := hnull
  have hcpt : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  -- the radial projection, with an arbitrary value at `0`
  let usph : E → sphere (0 : E) 1 := fun z => if hz : z = 0 then c else
    ⟨‖z‖⁻¹ • z, normalize_mem_sphere hz⟩
  have husph : ∀ z, z ≠ 0 → (usph z : E) = ‖z‖⁻¹ • z := fun z hz => by simp [usph, hz]
  have hcont_usph : ∀ z, z ≠ 0 → ContinuousAt usph z := by
    intro z hz
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hev : (fun z => ‖z‖⁻¹ • z) =ᶠ[𝓝 z] (Subtype.val ∘ usph) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [husph w hw]
    refine ContinuousAt.congr ?_ hev
    exact ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hz)).smul continuousAt_id
  let s : E → unitInterval := fun z => projIcc 0 1 zero_le_one (1 - 2 * ‖z‖)
  have hs : Continuous s :=
    continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_norm))
  let inner : E → E := fun z => (H (s z, usph z) : E)
  let outer : E → E := fun z =>
    (2 * ‖z‖ - 1) • F (‖z‖⁻¹ • z) + (2 - 2 * ‖z‖) • (‖F (‖z‖⁻¹ • z)‖⁻¹ • F (‖z‖⁻¹ • z))
  let g : E → E := fun z => if ‖z‖ ≤ 1 / 2 then inner z else outer z
  have hN : ∀ y : sphere (0 : E) 1, (normalizedSphereMap F hF hF0 y : E) = ‖F y‖⁻¹ • F y :=
    fun y => rfl
  have hinner_cont : Continuous inner := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · subst hz
      have hs1 : Tendsto s (𝓝 0) (𝓝 1) := by
        have := hs.tendsto 0
        simpa [s] using this
      have h1 := AKS.tendsto_homotopy_one H (y := usph) hs1
      have hval : inner 0 = (c : E) := by
        simp only [inner, s, norm_zero, mul_zero, sub_zero, projIcc_right]
        exact congrArg Subtype.val (H.apply_one (usph 0))
      rw [ContinuousAt, hval]
      exact (continuous_subtype_val.tendsto c).comp h1
    · exact continuous_subtype_val.continuousAt.comp
        (H.continuous.continuousAt.comp (hs.continuousAt.prodMk (hcont_usph z hz)))
  have hsphere : ∀ z : E, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 :=
    fun z hz => normalize_mem_sphere hz
  have hB : IsClosed {z : E | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hBne : ∀ z ∈ {z : E | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, z ≠ 0 := by
    rintro z ⟨h1, _⟩ rfl
    norm_num at h1
  have hFu : ContinuousOn (fun z => F (‖z‖⁻¹ • z)) {z : E | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    refine hF.comp ?_ fun z hz => hsphere z (hBne z hz)
    exact ((continuous_norm.continuousOn).inv₀ fun z hz => norm_ne_zero_iff.2 (hBne z hz)).smul
      continuousOn_id
  have hFu0 : ∀ z ∈ {z : E | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, F (‖z‖⁻¹ • z) ≠ 0 :=
    fun z hz => hF0 _ (hsphere z (hBne z hz))
  have houter_cont : ContinuousOn outer {z : E | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    refine (((continuous_const.mul continuous_norm).sub continuous_const).continuousOn.smul
      hFu).add (((continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn).smul
      ((hFu.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hFu0 z hz)).smul hFu))
  have hhalf : ∀ z : E, ‖z‖ = 1 / 2 → inner z = outer z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
    simp only [inner, outer, s, hz]
    norm_num
    rw [hN, husph z hz0, hz]
    norm_num
  refine ⟨g, ?_, ?_, ?_⟩
  · have hsub : closedBall (0 : E) 1 ⊆ closedBall 0 (1 / 2) ∪ {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      by_cases h : ‖z‖ ≤ 1 / 2
      · exact Or.inl (by rwa [mem_closedBall, dist_zero_right])
      · exact Or.inr ⟨(not_le.1 h).le, hz⟩
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall hB) hsub
    · refine hinner_cont.continuousOn.congr fun z hz => ?_
      rw [mem_closedBall, dist_zero_right] at hz
      exact ite_eq_left hz
    · refine houter_cont.congr fun z hz => ?_
      by_cases h : ‖z‖ ≤ 1 / 2
      · rw [show g z = inner z from ite_eq_left h]
        exact hhalf z (le_antisymm h hz.1)
      · exact ite_eq_right h
  · intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    by_cases h : ‖z‖ ≤ 1 / 2
    · rw [show g z = inner z from ite_eq_left h]
      intro h0
      have : ‖inner z‖ = 1 := by
        simp only [inner]
        exact mem_sphere_zero_iff_norm.1 (H (s z, usph z)).2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · rw [show g z = outer z from ite_eq_right h]
      simp only [outer]
      have hz0 : z ≠ 0 := by
        rintro rfl
        simp at h
      have hFz := hF0 _ (hsphere z hz0)
      set v := F (‖z‖⁻¹ • z)
      have hcoef : 0 < (2 * ‖z‖ - 1) + (2 - 2 * ‖z‖) * ‖v‖⁻¹ := by
        have : 0 ≤ (2 - 2 * ‖z‖) * ‖v‖⁻¹ :=
          mul_nonneg (by linarith) (inv_nonneg.2 (norm_nonneg _))
        linarith [not_le.1 h]
      rw [smul_smul, ← add_smul]
      exact smul_ne_zero hcoef.ne' hFz
  · intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h : ¬ ‖z‖ ≤ 1 / 2 := by rw [hz1]; norm_num
    rw [show g z = outer z from ite_eq_right h]
    simp only [outer, hz1]
    norm_num

/-- **Hopf extension over a convex body.** -/
theorem exists_extension_of_brouwerDegree_eq_zero (hE : 2 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    {f : E → E} (hf : ContinuousOn f (closure Ω)) (hf0 : ∀ x ∈ frontier Ω, f x ≠ 0)
    (hdeg : brouwerDegree f Ω 0 = 0) :
    ∃ g : E → E, ContinuousOn g (closure Ω) ∧ (∀ x ∈ closure Ω, g x ≠ 0) ∧
      ∀ x ∈ frontier Ω, g x = f x := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le two_pos hE)
  obtain ⟨h, hint, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (by rwa [hΩ.interior_eq]) hb
  rw [hΩ.interior_eq] at hint
  have hsymm_cl : ∀ z ∈ closedBall (0 : E) 1, h.symm z ∈ closure Ω := by
    intro z hz
    rw [← hcl] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa using hx
  have hsymm_fr : ∀ z ∈ sphere (0 : E) 1, h.symm z ∈ frontier Ω := by
    intro z hz
    rw [← hfr] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa using hx
  set F : E → E := f ∘ h.symm with hFdef
  have hFc : ContinuousOn F (closedBall 0 1) := hf.comp h.symm.continuous.continuousOn hsymm_cl
  have hF0 : ∀ y ∈ sphere (0 : E) 1, F y ≠ 0 := fun y hy => hf0 _ (hsymm_fr y hy)
  -- the transported map has degree `0` on the ball
  have hdegF : brouwerDegree F (ball 0 1) 0 = 0 := by
    have h1 := brouwerDegree_conj_homeomorph h f Ω 0
    have h2 := brouwerDegree_comp_homeomorph h.symm (h ∘ f ∘ h.symm) (h '' Ω) (h 0)
    have hcomp : (h.symm ∘ (h ∘ f ∘ h.symm)) = F := by
      funext z
      simp [F]
    rw [hcomp, h1, hdeg, zero_mul, h.symm_apply_apply, hint] at h2
    exact h2
  have hsph := brouwerDegree_ball_eq_normalizedSphereDegree F hFc hF0
  rw [hdegF] at hsph
  have hnull : (normalizedSphereMap F (hFc.mono sphere_subset_closedBall) hF0).Nullhomotopic :=
    (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero hE).2 hsph.symm
  obtain ⟨g, hgc, hg0, hgF⟩ := exists_ball_extension (hFc.mono sphere_subset_closedBall) hF0 hnull
  have hmaps : ∀ x ∈ closure Ω, h x ∈ closedBall (0 : E) 1 := fun x hx =>
    hcl ▸ mem_image_of_mem h hx
  refine ⟨g ∘ h, hgc.comp h.continuous.continuousOn hmaps, fun x hx => hg0 _ (hmaps x hx),
    fun x hx => ?_⟩
  have hx' : h x ∈ sphere (0 : E) 1 := hfr ▸ mem_image_of_mem h hx
  show g (h x) = f x
  rw [hgF _ hx']
  simp [F]

end TopComb.TopObstruction

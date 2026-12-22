module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong

/-!
# Compactly supported perturbations in the strong Whitney topology

A weakly continuous family of smooth maps is strongly continuous if the maps agree off
a fixed compact set. Indeed, only finitely many charts of any given strong Whitney
neighbourhood meet this set. Apply this to simultaneous perturbations at finitely many points.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Manifold
open Filter Set Topology ContMDiffMap

namespace TopComb.Multijet

variable {E H X V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι]

/-- Simultaneous perturbation with scalar coefficients and independent target vectors. -/
def perturb (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯) (ψ : ι → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (p : ι → V) : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ :=
  ⟨fun x ↦ f x + ∑ i, ψ i x • p i,
    f.contMDiff.add (ContMDiff.sum fun i _ ↦ (ψ i).contMDiff.smul contMDiff_const)⟩

variable (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯) (ψ : ι → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)

@[simp] theorem perturb_apply (p : ι → V) (x : X) :
    perturb f ψ p x = f x + ∑ i, ψ i x • p i := rfl

@[simp] theorem perturb_zero : perturb f ψ 0 = f := by
  ext x
  simp

variable [IsManifold I ∞ X]

open scoped TauCeti.ManifoldWeakWhitney in
/-- The perturbation depends continuously on the parameter in the weak Whitney topology. -/
theorem continuous_perturb_weak : Continuous (perturb f ψ) := by
  apply ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ, ι → V))
  change ContMDiff (𝓘(ℝ, ι → V).prod I) 𝓘(ℝ, V) ∞
    (fun z : (ι → V) × X ↦ f z.2 + ∑ i, ψ i z.2 • z.1 i)
  refine (f.contMDiff.comp contMDiff_snd).add (ContMDiff.sum fun i _ ↦ ?_)
  exact ((ψ i).contMDiff.comp contMDiff_snd).smul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i).contDiff.contMDiff.comp
      contMDiff_fst)

open scoped TauCeti.ManifoldStrongWhitney

variable [T2Space X]

/-- Upgrade weak continuity to strong continuity for a family fixed off a common compact set. -/
theorem continuous_strong_of_eqOn_compl_compact {P : Type*} [TopologicalSpace P]
    {g : P → C^∞⟮I, X; 𝓘(ℝ, V), V⟯}
    (hg : @Continuous _ _ _ manifoldWeakWhitneyTopology g)
    {K : Set X} (hK : IsCompact K) (heq : ∀ p q, EqOn (g p) (g q) Kᶜ) :
    Continuous g := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  refine (hasBasis_nhds_manifoldStrongWhitney (g p)).tendsto_right_iff.mpr fun c _ ↦ ?_
  let A : c.ι → Set X := fun i ↦ (extChartAt I (c.center i)).symm ''
    (Subtype.val '' (c.compact i : Set (extChartAt I (c.center i)).target))
  have hfin : {i | (A i ∩ K).Nonempty}.Finite :=
    c.locallyFinite.finite_nonempty_inter_compact hK
  have hlt : ∀ i ∈ {i | (A i ∩ K).Nonempty}, ∀ᶠ q in 𝓝 p,
      chartCkSeminorm (c.center i) (c.compact i) c.order c.order_le (g q - g p) <
        c.tolerance i := by
    intro i _
    let _ : TopologicalSpace C^∞⟮I, X; 𝓘(ℝ, V), V⟯ := manifoldWeakWhitneyTopology
    have hopen := isOpen_ball_chartCkSeminorm (c.center i) (c.compact i) c.order
      c.order_le (g p) (c.tolerance i)
    exact (hopen.preimage hg).mem_nhds (by simp [Seminorm.mem_ball])
  filter_upwards [(eventually_all_finite hfin).mpr hlt] with q hq
  refine StrongCkControl.mem_ball.mpr fun i ↦ ?_
  by_cases hi : (A i ∩ K).Nonempty
  · exact hq i hi
  · rw [chartCkSeminorm_eq_zero_of_eventuallyEq_zero _ _ _ _]
    · exact c.tolerance_pos i
    intro z hz
    have hz' : (extChartAt I (c.center i)).symm z ∈ Kᶜ :=
      fun h ↦ hi ⟨_, ⟨z, ⟨z, hz, rfl⟩, rfl⟩, h⟩
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz'] with x hx
    exact sub_eq_zero.mpr (heq q p hx)

/-- Compact support of the coefficients gives strong Whitney continuity on the whole
parameter space, including when the source manifold is noncompact. -/
theorem continuous_perturb_strong (hc : ∀ i, HasCompactSupport (ψ i)) :
    Continuous (perturb f ψ) := by
  refine continuous_strong_of_eqOn_compl_compact (continuous_perturb_weak f ψ)
    (K := ⋃ i, tsupport (ψ i)) (isCompact_iUnion hc) ?_
  intro p q x hx
  have hz : ∀ i, ψ i x = 0 := fun i ↦ image_eq_zero_of_notMem_tsupport
    (fun h ↦ hx (mem_iUnion.mpr ⟨i, h⟩))
  simp [hz]

/-- Small simultaneous perturbations approach the original map in the strong Whitney topology. -/
theorem tendsto_perturb_strong (hc : ∀ i, HasCompactSupport (ψ i)) :
    Tendsto (perturb f ψ) (𝓝 0) (𝓝 f) := by
  simpa only [perturb_zero] using (continuous_perturb_strong f ψ hc).tendsto 0

end TopComb.Multijet

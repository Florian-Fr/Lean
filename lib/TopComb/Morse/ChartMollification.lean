module

public import TauCeti.Geometry.Manifold.Morse.Generic.Strong
public import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

@[expose] public section

/-!
# Mollification in charts

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ChartMollification.lean`.
-/

noncomputable section
namespace TopComb.EquivariantMorse

open Set Function Filter Topology TopologicalSpace TauCeti ContMDiffMap
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "C₂" => C^2⟮I, M; 𝓘(ℝ), ℝ⟯
local notation "Cinf" => C^∞⟮I, M; 𝓘(ℝ), ℝ⟯

/-- Forget derivatives above order two. -/
def toCtwo (g : Cinf) : C₂ := ⟨g,g.contMDiff.of_le (by simp)⟩

/-- A function transported by a partial equivalence and set to zero off its target. -/
private noncomputable def transport {X Y : Type} (e : PartialEquiv X Y) (f : X → ℝ) (y : Y) :=
  e.target.indicator (f ∘ e.symm) y

private theorem support_transport {X Y : Type} (e : PartialEquiv X Y) (f : X → ℝ) :
    support (transport e f) ⊆ e '' support f := by
  classical
  intro y hy
  by_cases ht : y ∈ e.target
  · refine ⟨e.symm y,?_,e.right_inv ht⟩
    simpa [mem_support,transport,ht] using hy
  · simp [mem_support,transport,ht] at hy

private theorem transport_eventually {X Y : Type} [TopologicalSpace Y] (e : PartialEquiv X Y)
    (h : IsOpen e.target) (f : X → ℝ) {z : Y} (hz : z ∈ e.target) :
    transport e f =ᶠ[𝓝 z] f ∘ e.symm := by
  filter_upwards [h.mem_nhds hz] with w hw
  exact indicator_of_mem hw _

/-- Smooth approximation of a compactly supported chart summand. All approximants have
support in a common compact subset of the prescribed open set, and converge through order
two on every compact coordinate set in the original chart. -/
theorem mollify_in_chart (x : M) (V : Set M) (hV : IsOpen V)
    (hVs : V ⊆ (extChartAt I x).source) (f : C₂)
    (hfc : HasCompactSupport (f : M → ℝ)) (hfV : tsupport (f : M → ℝ) ⊆ V) :
    ∃ (K : Set M) (g : ℕ → Cinf), IsCompact K ∧ K ⊆ V ∧ tsupport (f : M → ℝ) ⊆ K ∧
      (∀ n, tsupport (g n : M → ℝ) ⊆ K) ∧
      ∀ (L : Compacts (extChartAt I x).target) (δ : ℝ), 0 < δ →
        ∀ᶠ n in atTop, chartCkSeminorm x L 2 (n := (2 : WithTop ℕ∞)) le_rfl (toCtwo (g n) - f) < δ := by
  classical
  let e := extChartAt I x
  let W := e.target ∩ e.symm ⁻¹' V
  have ho : IsOpen e.target := isOpen_extChartAt_target x
  have hos : IsOpen e.source := isOpen_extChartAt_source x
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage ho hV
  let F := transport e (f : M → ℝ)
  have hcA : IsCompact (e '' tsupport (f : M → ℝ)) :=
    hfc.image_of_continuousOn ((continuousOn_extChartAt x).mono (hfV.trans hVs))
  have hFA : tsupport F ⊆ e '' tsupport (f : M → ℝ) :=
    closure_minimal ((support_transport e f).trans (image_mono subset_closure)) hcA.isClosed
  have hFW : tsupport F ⊆ W := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hFA hz
    have hs := hVs (hfV hy)
    exact ⟨e.map_source hs,by change e.symm (e y) ∈ V; rw [e.left_inv hs]; exact hfV hy⟩
  have hF : ContDiff ℝ 2 F := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : z ∈ e.target
    · have hc : ContDiffOn ℝ 2 (f ∘ e.symm) e.target :=
        contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
      exact (hc.contDiffAt (ho.mem_nhds hz)).congr_of_eventuallyEq (transport_eventually e ho f hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hFW h).1)
  obtain ⟨u,L,hL,hLW,hu,hlim⟩ := hF.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
    (hcA.of_isClosed_subset (isClosed_tsupport _) hFA) hW hFW
  let B := e.symm '' L
  have hB : IsCompact B := hL.image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono fun z hz => (hLW hz).1)
  have hBV : B ⊆ V := by rintro _ ⟨z,hz,rfl⟩; exact (hLW hz).2
  let v (n : ℕ) := transport e.symm (u n)
  have hvB (n) : tsupport (v n) ⊆ B := closure_minimal
    ((support_transport e.symm (u n)).trans (image_mono (subset_closure.trans (hu n).2))) hB.isClosed
  have hv (n) : ContMDiff I 𝓘(ℝ) ∞ (v n) := fun y => by
    by_cases hy : y ∈ e.source
    · have hh := (hu n).1.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' («I» := I) (x := x) (by simpa only [e,extChartAt_source] using hy))
      exact hh.congr_of_eventuallyEq (transport_eventually e.symm hos (u n) hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (hVs (hBV (hvB n h))))
  let g (n : ℕ) : Cinf := ⟨v n,hv n⟩
  refine ⟨B ∪ tsupport (f : M → ℝ),g,hB.union hfc,(union_subset hBV hfV),subset_union_right,
    fun n => (hvB n).trans subset_union_left,fun A δ hδ => ?_⟩
  have hall (m : Fin 3) : ∀ᶠ n in atTop, ∀ z, dist (iteratedFDeriv ℝ m.val (u n) z)
      (iteratedFDeriv ℝ m.val F z) < δ :=
    (Metric.tendstoUniformly_iff.mp (hlim m.val (by exact_mod_cast (show m.val ≤ 2 by omega)))) δ hδ |>.mono
      fun n hn z => (dist_comm (iteratedFDeriv ℝ m.val (u n) z) (iteratedFDeriv ℝ m.val F z)).le.trans_lt (hn z)
  filter_upwards [Filter.eventually_all.mpr hall] with n hn
  apply (Seminorm.mem_ball _).mp
  refine (mem_ball_chartCkSeminorm_iff x A 2 le_rfl f (toCtwo (g n)) hδ).mpr fun k hk z _ => ?_
  have he₁ : (toCtwo (g n) ∘ e.symm) =ᶠ[𝓝 (z : E)] u n := by
    filter_upwards [ho.mem_nhds z.2] with w hw
    change e.source.indicator (u n ∘ e) (e.symm w) = _
    rw [indicator_of_mem (e.map_target hw),Function.comp_apply,e.right_inv hw]
  have he₂ := transport_eventually e ho (f : M → ℝ) z.2
  rw [chartIteratedFDeriv_self_target_apply,chartIteratedFDeriv_self_target_apply,
    iteratedFDerivWithin_of_isOpen k ho z.2,iteratedFDerivWithin_of_isOpen k ho z.2,
    (he₁.iteratedFDeriv ℝ k).eq_of_nhds,← (he₂.iteratedFDeriv ℝ k).eq_of_nhds,← dist_eq_norm]
  exact hn ⟨k,by omega⟩ z

end TopComb.EquivariantMorse

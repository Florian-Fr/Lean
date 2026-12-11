module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TopComb.Morse.Stability
public import TauCeti.Geometry.Manifold.Morse.Generic.Strong
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

@[expose] public section

/-!
# Jet control

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/MorseJetControl.lean`.
-/

noncomputable section

namespace TopComb.EquivariantMorse

open Set Filter Topology TopologicalSpace TauCeti ContMDiffMap
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Coordinates of a compact set contained in one preferred chart. -/
def chartCompact (x : M) (K : Set M) (hK : IsCompact K) (hsrc : K ⊆ (extChartAt I x).source) :
    Compacts (extChartAt I x).target :=
  ⟨Subtype.val ⁻¹' (extChartAt I x '' K),
    IsInducing.subtypeVal.isCompact_preimage'
      (hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hsrc))
      (by rintro _ ⟨y,hy,rfl⟩; exact ⟨⟨_,(extChartAt I x).map_source (hsrc hy)⟩,rfl⟩)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartCompact_image (x : M) (K : Set M) (hK : IsCompact K) (hs : K ⊆ (extChartAt I x).source) :
    (extChartAt I x).symm '' (Subtype.val '' (chartCompact x K hK hs : Set (extChartAt I x).target)) = K := by
  ext y
  constructor
  · rintro ⟨_,⟨z,⟨u,hu,he⟩,rfl⟩,rfl⟩
    rw [← he, (extChartAt I x).left_inv (hs hu)]
    exact hu
  · intro hy
    exact ⟨extChartAt I x y,⟨⟨_,(extChartAt I x).map_source (hs hy)⟩,⟨y,hy,rfl⟩,rfl⟩,
      (extChartAt I x).left_inv (hs hy)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem continuousAt_jet (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    ContinuousAt (jet (E := E) f x) x := by
  let F := inChart (E := E) f x
  have hF : ContDiffAt ℝ 2 F (extChartAt I x x) := (hf x).contDiffAt_comp_extChartAt_symm
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ F) (extChartAt I x x) := hF.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ F)) (extChartAt I x x) := h₁.fderiv_right (by norm_num)
  exact (h₁.continuousAt.prodMk h₂.continuousAt).comp (continuousAt_extChartAt x)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem jet_dist_lt {f g : M → ℝ} (x y : M) {r : ℝ}
    (hh : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ‖iteratedFDeriv ℝ k (inChart (E := E) g x) (extChartAt I x y) -
        iteratedFDeriv ℝ k (inChart (E := E) f x) (extChartAt I x y)‖ < r) :
    dist (jet (E := E) g x y) (jet f x y) < r := by
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · change dist (fderiv ℝ (inChart (E := E) g x) _) (fderiv ℝ (inChart (E := E) f x) _) < r
    rw [← continuousMultilinearCurryFin1_iteratedFDeriv_one, ← continuousMultilinearCurryFin1_iteratedFDeriv_one,
      LinearIsometryEquiv.dist_map]
    simpa only [dist_eq_norm] using hh 1 le_rfl (by decide)
  · change dist (fderiv ℝ (fderiv ℝ (inChart (E := E) g x)) _) (fderiv ℝ (fderiv ℝ (inChart (E := E) f x)) _) < r
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, ← continuousMultilinearCurryFin2_iteratedFDeriv_two,
      LinearIsometryEquiv.dist_map]
    simpa only [dist_eq_norm] using hh 2 (by decide) le_rfl

/-- Chartwise tolerances for a fine two-jet neighbourhood, including a uniform value tolerance. -/
theorem exists_jet_control (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (U : M → Set (Dual E × Bilin E)) (hU : ∀ x, U x ∈ 𝓝 (jet f x x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : StrongCkControl I M 2, c.order = 2 ∧ ∀ g : C^2⟮I, M; 𝓘(ℝ), ℝ⟯,
      g ∈ c.ball (⟨f,hf⟩ : C^2⟮I, M; 𝓘(ℝ), ℝ⟯) →
        (∀ y, |g y - f y| < ε) ∧ ∀ y, ∃ x, y ∈ (chartAt E x).source ∧ jet g x y ∈ U x := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose r hr hball using fun x => (Metric.mem_nhds_iff (α := Dual E × Bilin E)).mp (hU x)
  let V (x : M) := {y : M | dist (jet (E := E) f x y) (jet f x x) < r x / 2}
  have hV (x : M) : V x ∈ 𝓝 x := by
    change (jet (E := E) f x) ⁻¹' Metric.ball (jet f x x) (r x / 2) ∈ 𝓝 x
    exact (continuousAt_jet f hf x).preimage_mem_nhds (Metric.ball_mem_nhds (jet (E := E) f x x) (half_pos (hr x)))
  obtain ⟨ι,B,hB⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ (fun x _ => hV x)
  let K (i : ι) := tsupport (B i)
  let c : StrongCkControl I M 2 := {
    ι := ι
    center := B.c
    compact i := chartCompact _ (K i) (B i).hasCompactSupport (B i).tsupport_subset_extChartAt_source
    order := 2
    order_le := le_rfl
    tolerance i := min ε (r (B.c i) / 2)
    tolerance_pos i := lt_min hε (half_pos (hr _))
    locallyFinite := B.locallyFinite.closure.subset (fun i =>
      (chartCompact_image (B.c i) (K i) (B i).hasCompactSupport (B i).tsupport_subset_extChartAt_source).le) }
  refine ⟨c,rfl,fun g hg => ?_⟩
  have h (y : M) : ∃ x, y ∈ (chartAt E x).source ∧ |g y - f y| < ε ∧ jet g x y ∈ U x := by
    let i := B.ind y (mem_univ y)
    let x := B.c i
    have hy : y ∈ K i := subset_closure (B.mem_support_ind y (mem_univ y))
    have hys := (B i).tsupport_subset_extChartAt_source hy
    let z : (extChartAt I x).target := ⟨_,(extChartAt I x).map_source hys⟩
    have hz : z ∈ c.compact i := ⟨y,hy,rfl⟩
    have hb (k : ℕ) (hk : k ≤ 2) :
        ‖iteratedFDeriv ℝ k (inChart (E := E) g x) z -
          iteratedFDeriv ℝ k (inChart (E := E) f x) z‖ < min ε (r x / 2) := by
      have H := StrongCkControl.mem_ball_iff_forall_norm_sub_lt.mp hg i k hk z hz
      rw [chartIteratedFDeriv_self_target_apply g,
        chartIteratedFDeriv_self_target_apply (⟨f,hf⟩ : C^2⟮I, M; 𝓘(ℝ), ℝ⟯)] at H
      simpa only [ContMDiffMap.coeFn_mk,c,x,iteratedFDerivWithin_of_isOpen k (isOpen_extChartAt_target _) z.2, inChart] using H
    refine ⟨x,(B i).tsupport_subset_chartAt_source hy,?_,hball x ?_⟩
    · have H := (hb 0 (by decide)).trans_le (min_le_left _ _)
      rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at H
      simpa only [inChart, Function.comp_apply, z, (extChartAt I x).left_inv hys, Real.norm_eq_abs] using H
    · have Hj := jet_dist_lt (f := f) (g := g) x y (fun k _ hk => (hb k hk).trans_le (min_le_right _ _))
      exact (dist_triangle _ _ _).trans_lt (by linarith [Hj, (show dist (jet (E := E) f x y) (jet f x x) < r x / 2 from hB i hy)])
  exact ⟨fun y => (h y).elim fun _ hx => hx.2.1,fun y => (h y).imp fun _ hx => ⟨hx.1,hx.2.2⟩⟩

end TopComb.EquivariantMorse

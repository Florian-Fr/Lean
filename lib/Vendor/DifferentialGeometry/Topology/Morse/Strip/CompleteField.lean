module

public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
public import Mathlib.Dynamics.Flow

/-!
# Complete vector fields that are controlled outside a compact set

This file is not part of the upstream source; see `MODIFICATIONS.md`. It holds the statements on
flows that replace the compactness of a strip `f ⁻¹' [a, b]` when the strip is only a product
outside a compact set.

* `exists_globalIntegralCurve_of_eq_off_compact`: a smooth field that agrees outside a compact set
  with a complete smooth field is complete.
* `exists_globalIntegralCurve_neg`: the negative of a complete field is complete.
* `exists_isCompact_orbit_hull`: if `f` decreases at rate one along a flow at the points of the
  strip outside a compact set, then the orbit segments in the strip that start in a compact set
  lie in one compact set.
-/

public section

noncomputable section

open Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {I : ModelWithCorners ℝ E H}

/-- **Completeness is decided outside a compact set.** A smooth vector field that agrees outside a
compact set with a complete smooth vector field is complete. -/
theorem exists_globalIntegralCurve_of_eq_off_compact [FiniteDimensional ℝ E]
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (v w : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M => (⟨x, w x⟩ : TangentBundle I M)))
    (hcw : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ w)
    {K : Set M} (hK : IsCompact K) (hvw : ∀ x ∉ K, v x = w x) :
    ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hcont : Continuous (fun p : ℝ × M => curveAt w hcw p.2 p.1) :=
    (contMDiff_curveAt w hw hcw).continuous
  set L : Set M := (fun p : ℝ × M => curveAt w hcw p.2 p.1) '' (Icc (-1) 1 ×ˢ K) with hL
  have hLc : IsCompact L := (isCompact_Icc.prod hK).image hcont
  obtain ⟨ε, hε, hflow⟩ := exists_uniform_localFlow_on_compact v hv hLc
  have hlocal : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-(min ε 1)) (min ε 1)) := by
    intro x
    by_cases hx : x ∈ L
    · obtain ⟨U, hxU, -, Ψ, hinit, -, hbare⟩ := hflow x hx
      refine ⟨Ψ x, hinit x hxU, fun t ht => ?_⟩
      have ht' : t ∈ Ioo (-ε) ε :=
        ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
      exact (hbare x hxU t ht').hasMFDerivWithinAt
    · refine ⟨curveAt w hcw x, curveAt_zero w hcw x, fun t ht => ?_⟩
      have hnot : curveAt w hcw x t ∉ K := by
        intro hmem
        refine hx ⟨(-t, curveAt w hcw x t), ⟨⟨?_, ?_⟩, hmem⟩, ?_⟩
        · linarith [ht.2, min_le_right ε 1]
        · linarith [ht.1, min_le_right ε 1]
        · change curveAt w hcw (curveAt w hcw x t) (-t) = x
          rw [← curveAt_add w (hw.of_le h1) hcw x t (-t), add_neg_cancel, curveAt_zero]
      have h := curveAt_integralCurve w hcw x t
      rw [← hvw _ hnot] at h
      exact h.hasMFDerivWithinAt
  exact fun x => exists_isMIntegralCurve_of_isMIntegralCurveOn (hv.of_le h1)
    (lt_min hε one_pos) hlocal x

/-- **The negative of a complete vector field is complete.** -/
theorem exists_globalIntegralCurve_neg (w : (x : M) → TangentSpace I x)
    (hcw : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ w) :
    ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (-w) := by
  intro x
  obtain ⟨γ, h0, hγ⟩ := hcw x
  refine ⟨γ ∘ (· * (-1)), by simpa using h0, ?_⟩
  simpa using hγ.comp_mul (-1)

/-- **Orbit segments in a controlled strip stay in a compact set.** Let `f` have derivative `d`
along a flow, equal to `-1` at the points of `f ⁻¹' [a, b]` outside a compact set `K`. Then the
orbit segments in `f ⁻¹' [a, b]` that start in a compact set `A` lie in one compact set: a segment
that does not meet `K` has length at most `b - a`. -/
theorem exists_isCompact_orbit_hull {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) {f d : X → ℝ}
    (hd : ∀ x t, HasDerivAt (fun s => f (φ s x)) (d (φ t x)) t) {a b : ℝ} {K : Set X}
    (hK : IsCompact K) (hdK : ∀ x, f x ∈ Icc a b → x ∉ K → d x = -1) {A : Set X}
    (hA : IsCompact A) :
    ∃ C : Set X, IsCompact C ∧ A ⊆ C ∧ ∀ x ∈ A, ∀ t : ℝ,
      (∀ s ∈ uIcc 0 t, f (φ s x) ∈ Icc a b) → φ t x ∈ C := by
  set L : ℝ := |b - a| + 1 with hL
  have hL0 : 0 < L := by positivity
  have hLab : b - a < L := by linarith [le_abs_self (b - a)]
  have key : ∀ (x : X) (u v : ℝ), v - u = L → (∀ s ∈ Icc u v, f (φ s x) ∈ Icc a b) →
      ∃ s ∈ Icc u v, φ s x ∈ K := by
    intro x u v huv hin
    by_contra hcon
    push Not at hcon
    have huv' : u ≤ v := by linarith
    have hc := constant_of_has_deriv_right_zero (f := fun s => f (φ s x) + s) (a := u) (b := v)
      (fun s _ => ((hd x s).continuousAt.add continuousAt_id).continuousWithinAt)
      (fun s hs => by
        have h := ((hd x s).add (hasDerivAt_id' s)).hasDerivWithinAt (s := Ici s)
        have hs' : s ∈ Icc u v := ⟨hs.1, hs.2.le⟩
        rw [hdK _ (hin s hs') (hcon s hs'), neg_add_cancel] at h
        exact h) v (right_mem_Icc.2 huv')
    have h1 := hin u (left_mem_Icc.2 huv')
    have h2 := hin v (right_mem_Icc.2 huv')
    linarith [h1.2, h2.1]
  refine ⟨(fun p : ℝ × X => φ p.1 p.2) '' (Icc (-L) L ×ˢ (K ∪ A)),
    (isCompact_Icc.prod (hK.union hA)).image φ.cont', fun x hx => ?_, fun x hx t ht => ?_⟩
  · exact ⟨(0, x), ⟨⟨by linarith, hL0.le⟩, Or.inr hx⟩, φ.map_zero_apply x⟩
  have hhit : ∀ s, φ s x ∈ K → t - s ∈ Icc (-L) L →
      φ t x ∈ (fun p : ℝ × X => φ p.1 p.2) '' (Icc (-L) L ×ˢ (K ∪ A)) := fun s hs hts =>
    ⟨(t - s, φ s x), ⟨hts, Or.inl hs⟩, by
      change φ (t - s) (φ s x) = φ t x
      rw [← φ.map_add, sub_add_cancel]⟩
  rcases le_or_gt |t| L with htL | htL
  · exact ⟨(t, x), ⟨abs_le.1 htL, Or.inr hx⟩, rfl⟩
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at htL
    obtain ⟨s, hs, hsK⟩ := key x (t - L) t (by ring) fun s hs => ht s (by
      rw [uIcc_of_le h0]; exact ⟨by linarith [hs.1], hs.2⟩)
    exact hhit s hsK ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [abs_of_nonpos h0] at htL
    obtain ⟨s, hs, hsK⟩ := key x t (t + L) (by ring) fun s hs => ht s (by
      rw [uIcc_of_ge h0]; exact ⟨hs.1, by linarith [hs.2]⟩)
    exact hhit s hsK ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- **Orbits at the end of a controlled strip.** In the situation of `exists_isCompact_orbit_hull`,
the orbits of the points outside some compact set move at rate one as long as they stay in
`f ⁻¹' [a, b]`. -/
theorem exists_isCompact_rate_one {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) {f d : X → ℝ}
    (hd : ∀ x t, HasDerivAt (fun s => f (φ s x)) (d (φ t x)) t) {a b : ℝ} {K : Set X}
    (hK : IsCompact K) (hdK : ∀ x, f x ∈ Icc a b → x ∉ K → d x = -1) :
    ∃ C : Set X, IsCompact C ∧ ∀ x ∉ C, ∀ t : ℝ,
      (∀ s ∈ uIcc 0 t, f (φ s x) ∈ Icc a b) → f (φ t x) = f x - t := by
  obtain ⟨C, hC, -, hCmem⟩ := exists_isCompact_orbit_hull φ hd hK hdK hK
  refine ⟨C, hC, fun x hx t ht => ?_⟩
  have havoid : ∀ s ∈ uIcc 0 t, φ s x ∉ K := fun s hs hsK => hx <| by
    have h := hCmem _ hsK (-s) fun u hu => by
      rw [← φ.map_add]
      refine ht _ (uIcc_subset_uIcc left_mem_uIcc hs ?_)
      rw [mem_uIcc] at hu ⊢
      rcases hu with hu | hu
      · right; constructor <;> linarith [hu.1, hu.2]
      · left; constructor <;> linarith [hu.1, hu.2]
    rwa [← φ.map_add, neg_add_cancel, φ.map_zero_apply] at h
  have hder : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => f (φ s x) + s) 0 s := fun s hs => by
    have h := (hd x s).add (hasDerivAt_id' s)
    rwa [hdK _ (ht s hs) (havoid s hs), neg_add_cancel] at h
  have hconst : f (φ t x) + t = f (φ 0 x) + 0 := by
    rcases le_total 0 t with h0 | h0
    · rw [uIcc_of_le h0] at hder
      exact constant_of_has_deriv_right_zero (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hder s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t (right_mem_Icc.2 h0)
    · rw [uIcc_of_ge h0] at hder
      exact (constant_of_has_deriv_right_zero
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hder s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 0 (right_mem_Icc.2 h0)).symm
  rw [φ.map_zero_apply, add_zero] at hconst
  linarith

end DifferentialGeometry.Analysis.ODE

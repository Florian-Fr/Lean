module

public import KushkuleyBalanov.Chapter3.CylinderClamp
public import KushkuleyBalanov.Chapter3.CylinderModel
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Geometry.Manifold.RegularValue.Covering

/-!
# Chapter 3. Local index at a regular zero in a cylinder

A smooth representative of a cylinder germ at an interior time is also
a representative of the clamped map on the open cylinder. At a regular
point in equal dimensions the inverse function theorem gives a local
diffeomorphism, so the index is a unit.
-/

@[expose] public section

open Set Filter Topology Module TauCeti unitInterval
open scoped Manifold ContDiff

namespace KushkuleyBalanov

attribute [local instance] cylinderChartedSpace

variable {M E V : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} (o : HomologicalOrientation (M × ℝ) (E × ℝ) n)
  (v : HomologicalOrientation V V n)
  (he : finrank ℝ E + 1 = n) (hv : finrank ℝ V = n)
  {F : C(M × I, V)} {p : M × I}

include he hv in
/-- The local index of a regular germ on the interior of the cylinder. -/
theorem localIndex_cylinderClamp_of_regular (h₀ : p.2 ≠ 0) (h₁ : p.2 ≠ 1)
    {H : M × ℝ → V} (hH : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H)
    (h : F =ᶠ[𝓝 p] H ∘ cylinderIncl M)
    (hr : IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p)) :
    o.localIndex v (F.comp (cylinderClamp M)) (cylinderIncl M p) = 1 ∨
    o.localIndex v (F.comp (cylinderClamp M)) (cylinderIncl M p) = -1 := by
  let g : C(M × ℝ, V) := ⟨H, hH.continuous⟩
  have hfg : F.comp (cylinderClamp M) =ᶠ[𝓝 (cylinderIncl M p)] g := by
    have ht := (cylinderClamp M).continuous.tendsto' _ _ (cylinderClamp_incl M p)
    filter_upwards [h.comp_tendsto ht, cylinderIncl_clamp M p h₀ h₁] with q hq hq'
    exact hq.trans (congrArg H hq')
  have hd : finrank ℝ (E × ℝ) = finrank ℝ V := by
    rw [finrank_prod, finrank_self, he, hv]
  have : IsManifold 𝓘(ℝ, E × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) M ℝ
  have hl : IsLocalDiffeomorphOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ g {cylinderIncl M p} := by
    rintro ⟨x, hx⟩
    obtain rfl := mem_singleton_iff.mp hx
    exact hr.isLocalDiffeomorphAt hd hH (by simp) BoundarylessManifold.isInteriorPoint
  rw [o.localIndex_congr v hv hfg]
  exact o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn v hv
    hl.isLocalHomeomorphOn (mem_singleton _)

/-- Each interior zero off the prescribed subcylinder has local index
one or minus one under the regularity hypothesis of Lemma 3.8. -/
theorem RegularCylinderOff.localIndex {N : Set M} (hr : RegularCylinderOff E N F)
    (hd : finrank ℝ E + 1 = finrank ℝ V)
    (s : HomologicalOrientation (M × ℝ) (E × ℝ) (finrank ℝ V))
    (w : HomologicalOrientation V V (finrank ℝ V))
    (hN : p.1 ∉ N) (hz : F p = 0) (h₀ : p.2 ≠ 0) (h₁ : p.2 ≠ 1) :
    s.localIndex w (F.comp (cylinderClamp M)) (cylinderIncl M p) = 1 ∨
    s.localIndex w (F.comp (cylinderClamp M)) (cylinderIncl M p) = -1 := by
  obtain ⟨_, _, H, hH, h⟩ := hr
  exact localIndex_cylinderClamp_of_regular s w hd rfl h₀ h₁ hH (h p hN hz).1 (h p hN hz).2

end KushkuleyBalanov

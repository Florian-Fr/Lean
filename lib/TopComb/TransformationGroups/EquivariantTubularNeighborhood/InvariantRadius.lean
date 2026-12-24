module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TopComb.TransformationGroups.InvariantPartitions
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral

/-!
# Smooth invariant functions below a positive function

Let the compact Lie group `G` act smoothly on the manifold `M`.

* `contMDiff_invariantAverage`: the Haar average `x ↦ ∫_G φ(g x) dg` of a smooth function `φ` is
  smooth;
* `exists_invariant_contMDiff_pos_le`: below every positive continuous function on `M` there is a
  positive smooth function which is constant on the orbits.

The second statement provides the radii of equivariant tubular neighbourhoods of submanifolds that
need not be compact.
-/

public section

open Set Topology Filter MeasureTheory Manifold

open scoped ContDiff Manifold

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContinuousSMul G M] [ContMDiffSMul I IM ∞ G M]

include I in
/-- **Averages of smooth functions.** For a smooth action of a compact Lie group `G` on `M` and a
smooth function `φ` on `M` the Haar average `x ↦ ∫_G φ(g x) dg` is smooth. -/
theorem contMDiff_invariantAverage (φ : C(M, ℝ)) (hφ : ContMDiff IM 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiff IM 𝓘(ℝ, ℝ) ∞ (invariantAverage G φ) := by
  borelize G
  have h : (invariantAverage G φ : M → ℝ) = fun x ↦ ∫ g, φ (g • x) ∂TauCeti.haarProb G :=
    funext fun x ↦ (invariantAverage_apply φ x).trans (haarIntegral_eq_integral _)
  rw [h]
  intro x
  refine TauCeti.contMDiffAt_parametric_integral (J := I) (f := fun x (g : G) ↦ φ (g • x))
    fun g ↦ ?_
  have h1 : ContMDiff (IM.prod I) IM ∞ fun p : M × G ↦ p.2 • p.1 :=
    (contMDiff_smul (I := I) (I' := IM) (n := ∞) (G := G) (M := M)).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  exact (hφ.comp h1) (x, g)

include I in
/-- **Smooth invariant functions below a positive function.** Let the compact Lie group `G` act
smoothly on `M` and let `r` be a positive continuous function on `M`. Then there is a smooth
function `ρ` on `M` with `0 < ρ ≤ r` and `ρ(g x) = ρ(x)` for all `g ∈ G`. -/
theorem exists_invariant_contMDiff_pos_le [FiniteDimensional ℝ EM] [T2Space M]
    [SigmaCompactSpace M] {r : M → ℝ} (hr : Continuous r) (hpos : ∀ x, 0 < r x) :
    ∃ ρ : M → ℝ, ContMDiff IM 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ x ≤ r x) ∧
      ∀ (g : G) (x : M), ρ (g • x) = ρ x := by
  let t : M → Set ℝ := fun y ↦ {c | 0 < c ∧ ∀ h : G, c < r (h • y)}
  have ht : ∀ y, Convex ℝ (t y) := fun y ↦ by
    have : t y = Ioi 0 ∩ ⋂ h : G, Iio (r (h • y)) := by
      ext c
      simp [t]
    rw [this]
    exact (convex_Ioi 0).inter (convex_iInter fun h ↦ convex_Iio _)
  obtain ⟨s, hs⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const IM (n := ⊤) ht fun x ↦ by
    have hc : Continuous fun h : G ↦ r (h • x) := by fun_prop
    obtain ⟨h₀, -, hh₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    refine ⟨r (h₀ • x) / 2, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 x, ∀ h ∈ (univ : Set G), r (h₀ • x) / 2 < r (h • y) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun h _ ↦ ?_
      have h2 : Continuous fun p : M × G ↦ r (p.2 • p.1) := by fun_prop
      refine h2.continuousAt.eventually (lt_mem_nhds ?_)
      exact (half_lt_self (hpos _)).trans_le (hh₀ (mem_univ h))
    filter_upwards [h1] with y hy using ⟨half_pos (hpos _), fun h ↦ hy h (mem_univ h)⟩
  have hsm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ s := s.contMDiff
  let φ : C(M, ℝ) := ⟨s, hsm.continuous⟩
  refine ⟨invariantAverage G φ, contMDiff_invariantAverage I φ hsm, fun x ↦ ?_, fun x ↦ ?_,
    fun g x ↦ invariantAverage_smul φ g x⟩
  · obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (orbitFunction G φ x).continuous.continuousOn
    have h1 : 0 ≤ haarIntegral G (orbitFunction G φ x - φ (g₀ • x) • (1 : C(G, ℝ))) :=
      haarIntegral_nonneg _ fun g ↦ by
        simpa [orbitFunction] using (hg₀ (mem_univ g) : φ (g₀ • x) ≤ φ (g • x))
    rw [map_sub, map_smul, haarIntegral_one, smul_eq_mul, mul_one, sub_nonneg] at h1
    exact (hs (g₀ • x)).1.trans_le h1
  · have h1 : 0 ≤ haarIntegral G (r x • (1 : C(G, ℝ)) - orbitFunction G φ x) :=
      haarIntegral_nonneg _ fun g ↦ by
        have h2 := (hs (g • x)).2 g⁻¹
        rw [inv_smul_smul] at h2
        have h3 : φ (g • x) ≤ r x := h2.le
        simpa [orbitFunction] using h3
    rw [map_sub, map_smul, haarIntegral_one, smul_eq_mul, mul_one, sub_nonneg] at h1
    exact h1

end TopComb

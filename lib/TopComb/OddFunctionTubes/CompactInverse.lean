module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TopComb.OddFunctionTubes.SubsetParam

/-!
# The inverse function theorem near a compact set

* `TopComb.OddFunctionTubes.exists_openPartialHomeomorph_nhds_compact`: a smooth map between
  finite-dimensional vector spaces that is injective on a compact set `K`, with bijective
  derivatives at the points of `K`, is a diffeomorphism of an open neighbourhood of `K` onto an open
  set;
* `TopComb.OddFunctionTubes.exists_contDiff_eq_near_compact`: a function that is smooth on an open
  neighbourhood of a compact set `K` agrees near `K` with a smooth function on the whole space.
-/

public section

noncomputable section

open Set Filter Topology Module Manifold

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The inverse function theorem near a compact set.** -/
theorem exists_openPartialHomeomorph_nhds_compact {N : E → E'} (hN : ContDiff ℝ ∞ N) {K : Set E}
    (hK : IsCompact K) (hi : InjOn N K) (hd : finrank ℝ E = finrank ℝ E')
    (hD : ∀ x ∈ K, ∀ a, fderiv ℝ N x a = 0 → a = 0) :
    ∃ Φ : OpenPartialHomeomorph E E', K ⊆ Φ.source ∧ (∀ x, Φ x = N x) ∧
      ∀ v ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm v := by
  have := FiniteDimensional.completeSpace ℝ E
  have hloc : ∀ x ∈ K, ∃ L : E ≃L[ℝ] E', HasFDerivAt N (L : E →L[ℝ] E') x := fun x hx =>
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ N x : E →ₗ[ℝ] E')
      ((injective_iff_map_eq_zero _).2 (hD x hx)) hd).toContinuousLinearEquiv, by
        convert (hN.differentiable (by simp) x).hasFDerivAt using 1
        ext a
        rfl⟩
  choose L hL using hloc
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := exists_isOpenEmbedding_restrict hK hi fun x hx =>
    ⟨hN.contDiffAt.toOpenPartialHomeomorph N (hL x hx) (by simp),
      hN.contDiffAt.mem_toOpenPartialHomeomorph_source (hL x hx) (by simp), fun _ _ => rfl⟩
  let U : Set E := {x | fderiv ℝ N x ∈ range ((↑) : (E ≃L[ℝ] E') → E →L[ℝ] E')}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage
    (hN.continuous_fderiv (by simp))
  have hO : IsOpen (O ∩ U) := h1.inter hU
  let Φ : OpenPartialHomeomorph E E' := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((h4.mono (inter_subset_left (t := U))).toPartialEquiv) (h3.mono inter_subset_left)
    (fun W hW => by
      obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
      have h6 := h5 ((O ∩ U) ∩ W') (fun x hx => hx.1.1) (hO.inter hW')
      convert h6 using 1
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x.2, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨⟨x, hx⟩, hx', rfl⟩) hO
  refine ⟨Φ, fun x hx => ⟨h2 hx, L x hx, (hL x hx).fderiv.symm⟩, fun _ => rfl, fun v hv => ?_⟩
  obtain ⟨L', hL'⟩ := (Φ.map_target hv).2
  refine Φ.contDiffAt_symm hv (f₀' := L') ?_ hN.contDiffAt
  rw [hL']
  exact (hN.differentiable (by simp) _).hasFDerivAt

omit [FiniteDimensional ℝ E'] in
/-- **Smooth extension of germs along a compact set.** -/
theorem exists_contDiff_eq_near_compact {h : E → E'} {K O : Set E} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hh : ∀ v ∈ O, ContDiffAt ℝ ∞ h v) :
    ∃ k : E → E', ContDiff ℝ ∞ k ∧ ∀ y ∈ K, k =ᶠ[𝓝 y] h := by
  obtain ⟨C, hC, hKC, hCO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) (n := ⊤)
    hK.isClosed hKC
  have h1' := mem_nhdsSet_iff_forall.1 h1
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun v => χ v • h v, contDiff_iff_contDiffAt.2 fun v => ?_, fun y hy => ?_⟩
  · by_cases hv : v ∈ O
    · exact hχ.contDiffAt.smul (hh v hv)
    · have h3 : Cᶜ ∈ 𝓝 v := hC.isClosed.isOpen_compl.mem_nhds fun h => hv (hCO h)
      refine (contDiffAt_const (c := (0 : E'))).congr_of_eventuallyEq ?_
      filter_upwards [h3] with w hw
      rw [h2 w hw, zero_smul]
  · filter_upwards [h1' y hy] with v hv
    have h4 : χ v = 1 := hv
    rw [h4, one_smul]

end TopComb.OddFunctionTubes

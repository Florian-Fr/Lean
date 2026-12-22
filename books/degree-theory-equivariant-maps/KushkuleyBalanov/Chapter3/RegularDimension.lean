module

public import TopComb.Dimension.RegularLevel
import TopComb.Index.EquivHopf.ManifoldApprox
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Chapter 3. Dimension estimates in Lemma B

After perturbation one has regularity for the equations cutting out the
translates of a subspace. Each inverse image has dimension bounded by the
source dimension minus the number of equations. For countably many translates
the same bound follows by the closed sum theorem inside their union.
-/

@[expose] public section

open Set Topology TopologicalSpace Module TauCeti TopComb
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M V W G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K U : Set M} {f : M → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [MetrizableSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Transversality to the kernel of a surjective linear map is precisely
regularity of the composite. -/
theorem isRegularPoint_comp_iff_sup_ker_eq_top (q : V →L[ℝ] W) (hq : Function.Surjective q)
    {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) f x) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (q ∘ f) x ↔
      (mvfderiv 𝓘(ℝ, E) f x).toLinearMap.range ⊔ q.toLinearMap.ker = ⊤ := by
  have he : mvfderiv 𝓘(ℝ, E) (q ∘ f) x = q.comp (mvfderiv 𝓘(ℝ, E) f x) :=
    ContinuousLinearMap.ext fun v => q.mvfderiv_comp_apply hf v
  rw [isRegularPoint_iff_surjective_mvfderiv, he]
  change Function.Surjective (q.toLinearMap.comp (mvfderiv 𝓘(ℝ, E) f x).toLinearMap) ↔ _
  rw [← LinearMap.range_eq_top, LinearMap.range_comp]
  exact LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr hq)

/-- A regular linear equation cuts out a set of the expected dimension or
less, with regularity required only at its zeros in K. -/
theorem lemma_B_dimension_single (q : V →L[ℝ] W) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f)
    (hreg : ∀ x ∈ K, q (f x) = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (q ∘ f) x) :
    HasCoveringDimLE {x ∈ K | q (f x) = 0} (finrank ℝ E - finrank ℝ W) :=
  hasCoveringDimLE_regular_level (by simp) isOpen_univ (subset_univ K)
    (q.contMDiff.comp hf).contMDiffOn hreg

variable [Group G] (ρ : G →* (V ≃L[ℝ] V)) (q : V →L[ℝ] W)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [MetrizableSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The group translate formulation uses the derivative of the original map
and the image of the kernel under the given group element. -/
theorem isRegularPoint_translate_iff (hq : Function.Surjective q)
    {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) f x) (g : G) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (fun y => q (ρ g⁻¹ (f y))) x ↔
      (mvfderiv 𝓘(ℝ, E) f x).toLinearMap.range ⊔
        q.toLinearMap.ker.map (ρ g).toLinearEquiv.toLinearMap = ⊤ := by
  rw [map_inv, Submodule.map_equiv_eq_comap_symm]
  exact isRegularPoint_comp_iff_sup_ker_eq_top (q.comp (ρ g).symm.toContinuousLinearMap)
    (hq.comp (ρ g).symm.surjective) hf

/-- On an open set of smoothness, the simultaneous dimension estimate applies
to any portion K on which all translated equations are regular at their zeros. -/
theorem lemma_B_dimension_on [Countable G] (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f U)
    (hreg : ∀ g : G, ∀ x ∈ K, q (ρ g⁻¹ (f x)) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (fun y => q (ρ g⁻¹ (f y))) x) :
    HasCoveringDimLE {x ∈ K | ∃ g : G, q (ρ g⁻¹ (f x)) = 0} (finrank ℝ E - finrank ℝ W) :=
  hasCoveringDimLE_regular_levels (r := ∞) (φ := fun g y => q (ρ g⁻¹ (f y))) (b := fun _ => 0)
    (by simp) hu hk
    (fun g => q.contMDiff.comp_contMDiffOn ((ρ g⁻¹).contDiff.contMDiff.comp_contMDiffOn hf)) hreg

/-- **Lemma B**, dimension bound for a finite group. The equation at g
defines the translate of the kernel of q by the action of g. -/
theorem lemma_B_dimension [Finite G] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f)
    (hreg : ∀ g : G, ∀ x ∈ K, q (ρ g⁻¹ (f x)) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (fun y => q (ρ g⁻¹ (f y))) x) :
    HasCoveringDimLE {x ∈ K | ∃ g : G, q (ρ g⁻¹ (f x)) = 0} (finrank ℝ E - finrank ℝ W) :=
  lemma_B_dimension_on ρ q isOpen_univ (subset_univ K) hf.contMDiffOn hreg

/-- A dimension bound stated directly in terms of transversality to each
translate of the kernel of a quotient map. -/
theorem lemma_B_dimension_of_transverse [Countable G] (hq : Function.Surjective q)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f)
    (ht : ∀ g : G, ∀ x ∈ K, q (ρ g⁻¹ (f x)) = 0 →
      (mvfderiv 𝓘(ℝ, E) f x).toLinearMap.range ⊔
        q.toLinearMap.ker.map (ρ g).toLinearEquiv.toLinearMap = ⊤) :
    HasCoveringDimLE {x ∈ K | ∃ g : G, q (ρ g⁻¹ (f x)) = 0} (finrank ℝ E - finrank ℝ W) :=
  lemma_B_dimension_on ρ q isOpen_univ (subset_univ K) hf.contMDiffOn fun g x hx h =>
    (isRegularPoint_translate_iff ρ q hq (hf.mdifferentiable (by simp) x) g).mpr (ht g x hx h)

omit [MetrizableSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- At equal dimensions compactness strengthens the dimension estimate
to finiteness of the union of all intersections. -/
theorem lemma_B_finite [Finite G] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f)
    (hreg : ∀ g : G, ∀ x ∈ K, q (ρ g⁻¹ (f x)) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (fun y => q (ρ g⁻¹ (f y))) x)
    (hK : IsCompact K) (he : finrank ℝ E = finrank ℝ W) :
    {x ∈ K | ∃ g : G, q (ρ g⁻¹ (f x)) = 0}.Finite := by
  have h (g : G) : {x ∈ K | q (ρ g⁻¹ (f x)) = 0}.Finite :=
    EquivHopf.finite_regular_zeros_on (H := fun y => q (ρ g⁻¹ (f y))) he
      (q.continuous.comp ((ρ g⁻¹).continuous.comp hf.continuous)) hK (hreg g)
  refine (Set.finite_iUnion h).subset ?_
  rintro x ⟨hx, g, hg⟩
  exact mem_iUnion.mpr ⟨g, hx, hg⟩

/-- **Lemma B**, avoidance in negative expected dimension. There can be
no intersection if the number of equations exceeds the source dimension. -/
theorem lemma_B_avoidance (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f)
    (hreg : ∀ g : G, ∀ x ∈ K, q (ρ g⁻¹ (f x)) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (fun y => q (ρ g⁻¹ (f y))) x)
    (hlt : finrank ℝ E < finrank ℝ W) :
    ∀ g : G, ∀ x ∈ K, q (ρ g⁻¹ (f x)) ≠ 0 := by
  intro g x hx he
  have : Nonempty {y ∈ K | q (ρ g⁻¹ (f y)) = 0} := ⟨⟨x, hx, he⟩⟩
  have hd := coveringDim_regular_level_add_le (r := ∞) (f := fun y => q (ρ g⁻¹ (f y)))
    (c := 0)
    (by simp) isOpen_univ (subset_univ K)
    (q.contMDiff.comp ((ρ g⁻¹).contDiff.contMDiff.comp hf)).contMDiffOn (hreg g)
  have hle := natCast_le_of_add_le (coveringDim_nonneg_of_nonempty _) hd
  exact hlt.not_ge (by exact_mod_cast hle)

end KushkuleyBalanov

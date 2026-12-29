module

public import TopComb.MetricThickening.Vietoris.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import TopComb.MetricThickening.Vietoris.LocalContraction
import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Contractible neighborhoods in Vietoris metric thickenings

Let `K` be a simplicial complex on a metric space `X` such that every face lies in an open set all
of whose nonempty finite subsets are faces (`TopComb.HasOpenFaces`), for example the Vietoris
complex of an open cover. Every point `μ` of the metric thickening of `K` has arbitrarily small open
neighborhoods `N` that contract to `μ` within themselves, by a homotopy that fixes `μ`
(`TopComb.HasOpenFaces.exists_contractible_nhds`). So the open contractible sets are a neighborhood
basis at every point (`TopComb.HasOpenFaces.hasBasis_nhds_contractible`), and the thickening is
strongly locally contractible, locally contractible and locally path-connected. The faces of `K` may
have arbitrarily large diameters, and `X` need not be locally connected.

The neighborhood `N` is the convex set of `TopComb.LocalContraction.nearSet`, for balls around the
points of the support of `μ` that lie in an open set as above. The contraction follows the segment
from `ν` to a measure `ν₁` whose support lies in the support of `ν` and in the union of the balls
(`TopComb.LocalContraction.gather`), and then the segment from `ν₁` to `μ`.

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Topology Filter unitInterval Metric Set

namespace TopComb

namespace HasOpenFaces

open LocalContraction FiniteProbability

variable {X : Type*} [MetricSpace X] {K : AbstractSimplicialComplex X}

/-- **Contractible neighborhoods in Vietoris metric thickenings.** Let `K` be a simplicial complex
on a metric space such that every face lies in an open set all of whose nonempty finite subsets are
faces. Then every neighborhood `V` of a point `μ` of the metric thickening of `K` contains an open
neighborhood `N` of `μ` with a continuous map `H : [0, 1] × N → N` such that `H(0, ν) = ν` and
`H(1, ν) = μ` for all `ν ∈ N`, and `H(t, μ) = μ` for all `t`. -/
theorem exists_contractible_nhds (hK : HasOpenFaces K) (μ : ComplexThickening K)
    {V : Set (ComplexThickening K)} (hV : V ∈ 𝓝 μ) :
    ∃ (N : Set (ComplexThickening K)) (hμ : μ ∈ N), IsOpen N ∧ N ⊆ V ∧
      ∃ H : I × N → N, Continuous H ∧ (∀ ν, H (0, ν) = ν) ∧ (∀ ν, H (1, ν) = ⟨μ, hμ⟩) ∧
        ∀ t, H (t, ⟨μ, hμ⟩) = ⟨μ, hμ⟩ := by
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨U, hU, hμU, hUK⟩ := hK _ μ.2
  obtain ⟨δ, hδ, hthick⟩ :=
    μ.1.weights.support.finite_toSet.isCompact.exists_thickening_subset_open hU hμU
  obtain ⟨s, ε, h, hsδ, hsmall⟩ := exists_isLocalScale μ.1 hδ hδ'
  let N : Set (ComplexThickening K) := Subtype.val ⁻¹' nearSet μ.1 s ε
  have hμN : μ ∈ N := h.self_mem_nearSet
  let ι : N → nearSet μ.1 s ε := fun ν => ⟨ν.1.1, ν.2⟩
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hgU (ν : N) : ((gather h (ι ν)).weights.support : Set X) ⊆ U := fun x hx => by
    obtain ⟨-, y, hy, hxy⟩ := exists_of_mem_support_gather h hx
    exact hthick (mem_thickening_iff.2 ⟨y, hy, hxy.trans hsδ⟩)
  -- the segment from `ν` to `ν₁`
  have hK₁ (p : I × N) : (mix p.1 p.2.1.1 (gather h (ι p.2))).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces p.2.1.2).2 (fun x hx => ?_) (support_nonempty _)
    rcases support_mix_subset _ _ _ hx with hx | hx
    · exact hx
    · exact (exists_of_mem_support_gather h hx).1
  -- the segment from `ν₁` to `μ`
  have hK₂ (p : I × N) : (mix p.1 (gather h (ι p.2)) μ.1).weights.support ∈ K :=
    hUK _ (support_nonempty _) ((support_mix_subset _ _ _).trans (union_subset (hgU p.2) hμU))
  have hg : Continuous fun p : I × N => gather h (ι p.2) :=
    (continuous_gather h).comp (hι.comp continuous_snd)
  have hself : gather h (ι ⟨μ, hμN⟩) = μ.1 := gather_self h
  have hmix (t : I) : mix t μ.1 μ.1 = μ.1 :=
    FiniteProbability.ext (Finsupp.ext fun x => by simp; ring)
  let g : C(N, N) :=
    ⟨fun ν => ⟨⟨gather h (ι ν), hUK _ (support_nonempty _) (hgU ν)⟩, gather_mem_nearSet h (ι ν)⟩,
      (((continuous_gather h).comp hι).subtype_mk _).subtype_mk _⟩
  let H₁ : (ContinuousMap.id N).HomotopyRel g {⟨μ, hμN⟩} :=
    { toFun := fun p => ⟨⟨mix p.1 p.2.1.1 (gather h (ι p.2)), hK₁ p⟩,
        mix_mem_nearSet p.1 p.2.2 (gather_mem_nearSet h (ι p.2))⟩
      continuous_toFun := ((continuous_mix.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          hg))).subtype_mk _).subtype_mk _
      map_zero_left := fun ν => Subtype.ext (Subtype.ext (mix_zero _ _))
      map_one_left := fun ν => Subtype.ext (Subtype.ext (mix_one _ _))
      prop' := by
        rintro t _ rfl
        refine Subtype.ext (Subtype.ext ?_)
        change mix t μ.1 (gather h (ι ⟨μ, hμN⟩)) = μ.1
        rw [hself, hmix] }
  let H₂ : g.HomotopyRel (ContinuousMap.const N ⟨μ, hμN⟩) {⟨μ, hμN⟩} :=
    { toFun := fun p => ⟨⟨mix p.1 (gather h (ι p.2)) μ.1, hK₂ p⟩,
        mix_mem_nearSet p.1 (gather_mem_nearSet h (ι p.2)) hμN⟩
      continuous_toFun := ((continuous_mix.comp (continuous_fst.prodMk
        (hg.prodMk continuous_const))).subtype_mk _).subtype_mk _
      map_zero_left := fun ν => Subtype.ext (Subtype.ext (mix_zero _ _))
      map_one_left := fun ν => Subtype.ext (Subtype.ext (mix_one _ _))
      prop' := by
        rintro t _ rfl
        refine Subtype.ext (Subtype.ext ?_)
        change mix t (gather h (ι ⟨μ, hμN⟩)) μ.1 = gather h (ι ⟨μ, hμN⟩)
        rw [hself, hmix] }
  let H := H₁.trans H₂
  exact ⟨N, hμN, (isOpen_nearSet h.pos).preimage continuous_subtype_val,
    fun ν hν => hball (hsmall hν), H, H.continuous, H.apply_zero, H.apply_one,
    fun t => H.eq_fst t (mem_singleton _)⟩

/-- Every point of the metric thickening has a neighborhood basis of open contractible sets. -/
theorem hasBasis_nhds_contractible (hK : HasOpenFaces K) (μ : ComplexThickening K) :
    (𝓝 μ).HasBasis (fun N => μ ∈ N ∧ IsOpen N ∧ ContractibleSpace N) id := by
  refine ⟨fun V => ⟨fun hV => ?_, fun ⟨N, ⟨hμ, hN, _⟩, hNV⟩ =>
    mem_of_superset (hN.mem_nhds hμ) hNV⟩⟩
  obtain ⟨N, hμ, hN, hNV, H, hH, h0, h1, -⟩ := hK.exists_contractible_nhds μ hV
  exact ⟨N, ⟨hμ, hN, (contractible_iff_id_nullhomotopic N).2
    ⟨⟨μ, hμ⟩, ⟨⟨⟨H, hH⟩, h0, h1⟩⟩⟩⟩, hNV⟩

/-- The metric thickening is strongly locally contractible. -/
theorem stronglyLocallyContractibleSpace (hK : HasOpenFaces K) :
    StronglyLocallyContractibleSpace (ComplexThickening K) :=
  .of_bases hK.hasBasis_nhds_contractible fun _ _ h => h.2.2

/-- The metric thickening is locally contractible. -/
theorem locallyContractibleSpace (hK : HasOpenFaces K) :
    LocallyContractibleSpace (ComplexThickening K) :=
  have := hK.stronglyLocallyContractibleSpace
  StronglyLocallyContractibleSpace.locallyContractible

/-- The metric thickening is locally path-connected. -/
theorem locallyPathConnectedSpace (hK : HasOpenFaces K) :
    LocallyPathConnectedSpace (ComplexThickening K) :=
  have := hK.stronglyLocallyContractibleSpace
  inferInstance

end HasOpenFaces

end TopComb

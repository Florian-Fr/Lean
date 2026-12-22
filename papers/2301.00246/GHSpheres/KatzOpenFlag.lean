module

public import GHSpheres.KatzApproximation
public import GHSpheres.KatzParametric

/-!
# Recovering the vertex space from an open flag complex

Suppose the reflexive relation is open on a locally compact metrizable space,
and the common neighborhood of every clique is contractible in this space.
The weak realization of the flag complex is homotopy equivalent to its vertex
space. The reconstruction and its inverse use the common neighborhoods and
a partition of unity, respectively.
-/

@[expose] public section

noncomputable section
namespace GHSpheres.Katz

open AbstractSimplicialComplex TopComb TauCeti.SetLike
open scoped Classical ContinuousMap

namespace Approx

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
  {G : FlagComplex.Data X} (g : FlagComplex.Refl G)

local notation "K" => FlagComplex.complex G g

/-- The reconstruction is inverse up to homotopy to sampling the vertex space. -/
theorem open_flag_metric (ho : IsOpen {p : X × X | G.R p.1 p.2})
    (hc : ∀ s ∈ K, ContractibleSpace (neighbors G s)) :
    Nonempty ((K).Realization ≃ₕ X) := by
  let D := antitoneCarrier K (neighbors G)
    (fun _ _ _ _ h _ hx i hi => hx i (h hi)) hc
  obtain ⟨f, hf⟩ := D.exists_map
  obtain ⟨a, ha, hfin⟩ := sample g ho
  let b : C((sd K).Realization, (K).Realization) := baryHomeo K
  let c : C((K).Realization, (sd K).Realization) := (baryHomeo K).symm
  let U (σ : Finset (Face K)) :=
    {x : X | ∀ s ∈ σ, ∀ i ∈ s.1, dist x i ≤ size G x}
  have hmono : ∀ σ ∈ sd K, ∀ τ ∈ sd K, σ ⊆ τ → U τ ⊆ U σ :=
    fun _ _ _ _ h _ hx s hs => hx s (h hs)
  have hclosed (σ : Finset (Face K)) (_ : σ ∈ sd K) : IsClosed (U σ) := by
    have he : U σ = ⋂ s ∈ σ, ⋂ i ∈ s.1, {x | dist x i ≤ size G x} := by
      ext x
      simp [U]
    rw [he]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le (continuous_id.dist continuous_const)
        (size_continuous G)
  have hsub (σ : Finset (Face K)) (hσ : σ ∈ sd K) : U σ ⊆ D.sets σ := by
    intro x hx
    obtain ⟨s, hs⟩ := ((sd K).isRelLowerSet_faces hσ).1
    exact ⟨s, hs, fun i hi =>
      relates ((dist_self x).trans_lt (size_pos g ho x)) (hx s hs i hi)⟩
  have hx (x : X) : x ∈ U ((c.comp (sampler g a)) x).1.support := by
    obtain ⟨s, -, he, hm⟩ := bary_support (c (sampler g a x))
    change ((baryHomeo K) ((baryHomeo K).symm _)).1.support = _ at he
    rw [Homeomorph.apply_symm_apply] at he
    intro t ht i hi
    have hi' : i ∈ (sampler g a x).1.support := he.symm ▸ hm t ht hi
    exact (lt_min_iff.mp (ha (x, ⟨1, zero_lt_one⟩) i hi')).1.le
  refine ⟨⟨f.comp c, sampler g a, ?_, D.homotopic_comp f hf _ U hmono hclosed hsub hx⟩⟩
  have he : b.comp c = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => (baryHomeo K).apply_symm_apply x
  rw [← he]
  exact (sample_reconstruction g ho a ha hfin f hf).comp (ContinuousMap.Homotopic.refl c)

end Approx

/-- A flag complex with contractible common neighborhoods models its vertex space. -/
theorem open_flag {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [LocallyCompactSpace X] {G : FlagComplex.Data X} (g : FlagComplex.Refl G)
    (ho : IsOpen {p : X × X | G.R p.1 p.2})
    (hc : ∀ s ∈ FlagComplex.complex G g, ContractibleSpace (neighbors G s)) :
    Nonempty ((FlagComplex.complex G g).Realization ≃ₕ X) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  exact Approx.open_flag_metric g ho hc

end GHSpheres.Katz

module

public import TopComb.Cohomology.ModTwo.Basic
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength
public import TopComb.Cohomology.ModTwo.LocalVanishing
public import TopologicalFLM.Compress

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Height
open TopComb.Height
open CategoryTheory Limits MonoidalCategory TauCeti
open scoped Simplicial

variable {X : Type} [TopologicalSpace X]

theorem cover {V : Type} [Fintype V] [Nonempty V] (K : AbstractSimplicialComplex V) (a : H K.Realization 1) :
    ∃ U : Fin (D V + 1) → TopologicalSpace.Opens K.Realization, (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, res (U i : Set K.Realization) a = 0 := by
  classical
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (cl (Sing K.Realization))).mp inferInstance a
  have hb (i : V) : ∃ b, Primitive z (Stars.star K i) b :=
    exists_primitive z _ (@res_contractible _ _ _ (Stars.single K i) _)
  choose b hb using hb
  have conn (i j : V) (hh : (Stars.star K i ∩ Stars.star K j).Nonempty) :
      ContractibleSpace ↥(Stars.star K i ∩ Stars.star K j) := by
    have he : Stars.star K i ∩ Stars.star K j = Stars.common K {i,j} := by ext; simp [Stars.star,Stars.common]
    rw [he]; exact Stars.contraction K _ (by simp) (he ▸ hh)
  choose t ht using fun i j => constant_difference (conn i j) (hb i) (hb j)
  obtain ⟨U,hu,hh⟩ := compress K b t (fun i j x hi hj => ht i j x hi hj)
  refine ⟨U,hu,fun i => ?_⟩
  obtain ⟨f,hf⟩ := hh i
  refine local_zero f (fun x hx => ?_)
  obtain ⟨j,c,o,ho,hxo,hs,he⟩ := hf _ hx
  refine ⟨o,ho,hxo,fun σ hσ => ?_⟩
  rw [hb j σ (hσ.trans hs),he (lst σ) (hσ (mem_range_self _)),he (fst σ) (hσ (mem_range_self _))]
  abel

end Height

end TopologicalFLM

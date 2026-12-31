import RandomThresholds.PlanarEnumerationCleanLeaf
import RandomThresholds.FlagQuotient

/-! A simplex-image quotient is not generally flag. Recover a clean
cap from the original flag graph using genuine consistent original
vertex lifts on all unmarked sheet facets. This projects a real
triangle into the actual quotient, without adding any spurious
cliques. -/
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type} [LinearOrder V] [Fintype V]
variable {n : ℕ} (G : SimpleGraph (Fin n)) (cls : Fin n→Fin n)
variable {S : PC V} {r : Finset V} {T : BlockTree V} {b : IrredBlock V}
variable {M : Finset (Finset V)} (lab0 : V→Fin n)

theorem clean_actual_lift_cap
    (h : Represents S r T) (hleaf : LeafIn b T)
    (hclean : ∀ f∈b.sphere,f.card=3→f∉M)
    (hOrig : ∀ f∈S,f.card=3→f∉M→f.image lab0∈G.cliqueComplex) :
    b.root.image lab0∈G.cliqueComplex := by
  apply SimpleGraph.mem_cliqueComplex_iff.mpr
  refine ⟨(card_pos.mp (show 0<b.root.card by rw [b.root_card]; decide)).image lab0,?_⟩
  intro v hv w hw hne
  obtain ⟨a,ha,hae⟩ := mem_image.mp (show v∈b.root.image lab0 from hv)
  obtain ⟨c,hc,hce⟩ := mem_image.mp (show w∈b.root.image lab0 from hw)
  have hn : a≠c := fun he=>hne (hae.symm.trans (he ▸ hce))
  have he : ({a,c}:Finset V)∈b.sphere :=
    (b.sphere.isRelLowerSet_faces b.root_mem).2
      (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hc⟩) (by simp)
  obtain ⟨f,hf,hfc,hfn,hsub⟩ := noncap_triangle_over_edge b he (card_pair hn)
  have hF := hOrig f (represented_leaf_facet h hleaf hf hfc hfn) hfc (hclean f hf hfc)
  apply (SimpleGraph.mem_cliqueComplex_iff.mp hF).2
  · exact hae ▸ mem_image_of_mem lab0 (hsub (mem_insert_self _ _))
  · exact hce ▸ mem_image_of_mem lab0 (hsub (mem_insert_of_mem (mem_singleton_self _)))
  · exact hne

theorem clean_actual_quotient_cap
    (h : Represents S r T) (hleaf : LeafIn b T)
    (hclean : ∀ f∈b.sphere,f.card=3→f∉M)
    (hOrig : ∀ f∈S,f.card=3→f∉M→f.image lab0∈G.cliqueComplex) :
    b.root.image (fun v=>cls (lab0 v))∈actualFlagQuotient G.cliqueComplex cls := by
  have hc := clean_actual_lift_cap G lab0 h hleaf hclean hOrig
  refine ⟨?_,Or.inr ⟨b.root.image lab0,hc,?_⟩⟩
  · exact (card_pos.mp (show 0<b.root.card by rw [b.root_card]; decide)).image _
  · rw [image_image]
    rfl

#print axioms clean_actual_quotient_cap
end
end RandomThresholds.PlanarEnumeration

import RandomThresholds.LocalGlobalReplacementBoundary

/-! Exact relabeling of any finite complex to a Fin type, transporting
actual faces, coface cardinalities, realization and vertex maps. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace FiniteRelabel
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

def equivFin : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm

def relabel : AbstractSimplicialComplex (Fin (Fintype.card V)) where
  toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex.comap (equivFin (V:=V))
  singleton_mem v := by
    change ({v}:Finset _).image (equivFin (V:=V)) ∈ K
    rw [image_singleton]
    exact K.singleton_mem _

def faceLabel (s : Finset (Fin (Fintype.card V))) : Finset V := s.map (equivFin (V:=V)).toEmbedding

omit [DecidableEq V] in
theorem faceLabel_injective : Function.Injective (faceLabel (V:=V)) := map_injective _
omit [DecidableEq V] in
theorem faceLabel_surjective : Function.Surjective (faceLabel (V:=V)) := by
  intro t
  refine ⟨t.map (equivFin (V:=V)).symm.toEmbedding,?_⟩
  simp [faceLabel,map_map]

omit [DecidableEq V] in
@[simp] theorem faceLabel_card (s : Finset (Fin (Fintype.card V))) : (faceLabel (V:=V) s).card=s.card :=
  card_map _

theorem mem_relabel {s : Finset (Fin (Fintype.card V))} :
    s ∈ relabel K ↔ faceLabel (V:=V) s∈K := by
  change s.image (equivFin (V:=V)) ∈ K ↔ _
  rw [faceLabel,map_eq_image]
  rfl

theorem relabel_map_eq :
    (relabel K).toPreAbstractSimplicialComplex.map (equivFin (V:=V))=K.toPreAbstractSimplicialComplex := by
  ext s
  change s ∈ (relabel K).toPreAbstractSimplicialComplex.map (equivFin (V:=V)) ↔ s∈K
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa only [faceLabel,map_eq_image,Equiv.coe_toEmbedding] using (mem_relabel K).mp ht
  · intro hs
    obtain ⟨t,ht⟩ := faceLabel_surjective (V:=V) s
    refine ⟨t,(mem_relabel K).mpr (ht.symm ▸ hs),?_⟩
    simpa only [faceLabel,map_eq_image,Equiv.coe_toEmbedding] using ht

def realizationHomeo : (relabel K).Realization ≃ₜ K.Realization :=
  ((relabel K).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (equivFin (V:=V)).toEmbedding (relabel_map_eq K) rfl le_rfl).trans
    ((Homeomorph.setCongr (s:={x : K.Realization | x.val.support∈K.toPreAbstractSimplicialComplex})
      (t:=Set.univ) (Set.eq_univ_of_forall (K.support_mem))).trans (Homeomorph.Set.univ K.Realization))

theorem faces_exact (n : ℕ) : (sizeFaces (relabel K) n).image (faceLabel (V:=V)) =
    RimGluing.finiteFaces K n := by
  ext s
  constructor
  · rintro hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨ht,hc⟩ := (mem_sizeFaces _ _).mp ht
    exact (RimGluing.mem_finiteFaces _ _ _).mpr ⟨(mem_relabel K).mp ht,by rw [faceLabel_card,hc]⟩
  · intro hs
    obtain ⟨hs,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
    obtain ⟨t,he⟩ := faceLabel_surjective (V:=V) s
    exact mem_image.mpr ⟨t,(mem_sizeFaces _ _).mpr ⟨(mem_relabel K).mpr (he.symm ▸ hs),by rw [← faceLabel_card (V:=V) t,he,hc]⟩,he⟩

theorem relabel_dimension (h : ∀ s∈K, s.card≤3) : ∀ s∈relabel K, s.card≤3 :=
  fun s hs => by rw [← faceLabel_card (V:=V) s]; exact h _ ((mem_relabel K).mp hs)

theorem relabel_degree (s : Finset (Fin (Fintype.card V))) (hs : s.card=2) :
    ((sizeFaces (relabel K) 3).filter fun t => s∈t.powersetCard 2).card =
      cofaceDegree K (faceLabel (V:=V) s) := by
  unfold cofaceDegree
  rw [← faces_exact K, RimGluing.card_filter_image _ faceLabel_injective]
  congr 1
  ext t
  simp [Function.comp_def,mem_powersetCard,hs,faceLabel]

theorem relabel_area : (sizeFaces (relabel K) 3).card=(RimGluing.finiteFaces K 3).card := by
  rw [← faces_exact K,card_image_of_injective _ faceLabel_injective]

end FiniteRelabel
end
end RandomThresholds.LocalGlobal

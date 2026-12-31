import RandomThresholds.PlanarEnumerationLMClass
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

/-- Direct recovery applies to every triangular disk, including the bare
triangle, without using its possibly degenerate capped sphere. -/
theorem lmDiskFaces_recovers_disk (D E : OrderedDisk V 0)
    (p : Option V ≃ Option V) (hp : p none=none)
    (horder : ∀ i : Fin 3, p (some (D.order i))=some (E.order i))
    (hT : (lmDiskFaces D).image (fun f=>f.map p.toEmbedding)=lmDiskFaces E) :
    ∃ e : Equiv.Perm V, (∀ v, p (some v)=some (e v)) ∧
      D.disk.map e=E.disk ∧ ∀ i,e (D.order i)=E.order i := by
  obtain ⟨e,he⟩ := option_perm_old p hp
  have ho (i : Fin 3) := Option.some.inj ((he (D.order i)).symm.trans (horder i))
  have hF (f : Finset V) (hc : f.card=3) : f∈D.disk ↔ f.map e.toEmbedding∈E.disk := by
    have hm : (f.image some).map p.toEmbedding=(f.map e.toEmbedding).image some := by
      ext a
      simp only [Finset.mem_map,Finset.mem_image,Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u,⟨v,hv,rfl⟩,h⟩
        exact ⟨e v,⟨v,hv,rfl⟩, (he v).symm.trans h⟩
      · rintro ⟨u,⟨v,hv,rfl⟩,h⟩
        exact ⟨some v,⟨v,hv,rfl⟩,(he v).trans h⟩
    have hh : f.image some∈lmDiskFaces D ↔
        (f.map e.toEmbedding).image some∈lmDiskFaces E := by
      rw [←hT,←hm]
      exact ⟨fun h=>mem_image.mpr ⟨_,h,rfl⟩,fun h=>by
        obtain ⟨g,hg,he'⟩:=mem_image.mp h
        have he'' := Finset.map_injective p.toEmbedding he'
        exact he'' ▸ hg⟩
    rw [lmDiskFaces_old_iff,lmDiskFaces_old_iff,Finset.card_map] at hh
    simpa [hc] using hh
  refine ⟨e,he,?_,ho⟩
  apply le_antisymm
  · intro F hF'
    obtain ⟨f,hf,rfl⟩ := mem_map_iff.mp hF'
    obtain ⟨g,hg,hfg,hgc⟩ := D.isBall.isPure.exists_coface hf
    have hgc' : g.card=3 := by omega
    exact (E.disk.isRelLowerSet_faces ((hF g hgc').mp hg)).2
      (by simpa [Finset.map_eq_image] using Finset.image_subset_image hfg)
      (by simpa [Finset.map_eq_image] using (D.disk.isRelLowerSet_faces hf).1)
  · intro F hF'
    obtain ⟨g,hg,hfg,hgc⟩ := E.isBall.isPure.exists_coface hF'
    let f := g.map e.symm.toEmbedding
    have hfe : f.map e.toEmbedding=g := by simp [f,Finset.map_map]
    have hfc : f.card=3 := by simp [f]; omega
    have hf := (hF f hfc).mpr (hfe.symm ▸ hg)
    have hgm : g∈D.disk.map e := mem_map_iff.mpr ⟨f,hf,by simpa [Finset.map_eq_image] using hfe⟩
    exact ((D.disk.map e).isRelLowerSet_faces hgm).2 hfg (E.disk.isRelLowerSet_faces hF').1

theorem lmType_test_injective {k : ℕ} {t u : LMType k}
    (p : Option (Fin (k+3)) ≃ Option (Fin (k+3))) (hp : p none=none)
    (ho : ∀ i : Fin 3,p (some ((lmTypeDisk t).order i))=some ((lmTypeDisk u).order i))
    (hT : (lmDiskFaces (lmTypeDisk t)).image (fun f=>f.map p.toEmbedding)=lmDiskFaces (lmTypeDisk u)) :
    t=u := by
  obtain ⟨e,_,hm,he⟩ := lmDiskFaces_recovers_disk _ _ p hp ho hT
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair (lmTypeEmbed t : Fin (k+3)→Fin (k+5))
    ((lmTypeEmbed u) ∘ e) (lmTypeEmbed t).injective ((lmTypeEmbed u).injective.comp e.injective)
  have hmap : (lmTypeDiskLarge t).disk.map g=(lmTypeDiskLarge u).disk := by
    rw [← lmTypeDisk_map t,PreAbstractSimplicialComplex.map_map,← lmTypeDisk_map u,← hm,
      PreAbstractSimplicialComplex.map_map]
    congr 1
    funext v
    exact hg v
  have hroot (i : Fin 3) : g ((lmTypeDiskLarge t).order i)=(lmTypeDiskLarge u).order i := by
    rw [← lmTypeDisk_order t i, hg]
    change lmTypeEmbed u (e ((lmTypeDisk t).order i))=_
    rw [he,lmTypeDisk_order u]
  apply Subtype.ext
  rw [← Quotient.out_eq t.val,← Quotient.out_eq u.val]
  exact Quotient.sound ⟨g,hmap,hroot⟩

theorem lmType_test_rigid {k : ℕ} (t : LMType k)
    (p : Option (Fin (k+3)) ≃ Option (Fin (k+3))) (hp : p none=none)
    (ho : ∀ i : Fin 3,p (some ((lmTypeDisk t).order i))=some ((lmTypeDisk t).order i))
    (hT : (lmDiskFaces (lmTypeDisk t)).image (fun f=>f.map p.toEmbedding)=lmDiskFaces (lmTypeDisk t)) :
    p=Equiv.refl _ := by
  obtain ⟨e,he,hm,hr⟩ := lmDiskFaces_recovers_disk _ _ p hp ho hT
  have hf := disk_chart_aut_rigid (lmTypeDisk t) e hm hr
  apply Equiv.ext
  intro v
  cases v with
  | none => exact hp
  | some v => rw [he,hf v (by rw [lmTypeDisk_full]; trivial)]; rfl

#print axioms lmDiskFaces_recovers_disk
#print axioms lmType_test_injective
#print axioms lmType_test_rigid
end
end RandomThresholds.PlanarEnumeration

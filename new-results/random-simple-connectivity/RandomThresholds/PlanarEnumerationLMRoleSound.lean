import RandomThresholds.PlanarEnumerationLMRoleUnique
namespace RandomThresholds.PlanarEnumeration
open Finset LMActualPaths
open scoped Classical
noncomputable section
variable {k n : ℕ}

theorem lmActualTemplate_sound (t : LMType k) (Y : Finset (Finset (Fin n)))
    (e : Role k↪Fin n) (h : ∀ f∈(lmActualTemplate t).tests,f.map e∈Y) :
    LMSprinkleGraph.twoEdge Y (e (rolePole k false)) (e (Sum.inr (Sum.inl 0))) (e (rolePole k true)) =
      LMSprinkleGraph.twoEdge Y (e (rolePole k false)) (e (Sum.inr (Sum.inl 1))) (e (rolePole k true)) := by
  let φ : Option (Fin (k+3))↪Fin n := (lmRoleEquiv t).symm.toEmbedding.trans e
  have hh : ∀ f∈lmDiskFaces (lmTypeDisk t), f.image φ∈Y := by
    intro f hf
    have ht : f.map (lmRoleEquiv t).symm.toEmbedding∈(lmActualTemplate t).tests :=
      mem_image.mpr ⟨f,hf,rfl⟩
    simpa [Finset.map_map,Finset.map_eq_image,Finset.image_image,φ] using h _ ht
  have H := lmDiskFaces_sound Y (lmTypeDisk t) φ φ.injective hh
  have hp0 : φ none=e (rolePole k false) := by
    change e ((lmRoleEquiv t).symm none)=_
    rw [show (lmRoleEquiv t).symm none=rolePole k false from
      (lmRoleEquiv t).symm_apply_eq.mpr (lmRoleEquiv_pole t false).symm]
  have hp1 : φ (some ((lmTypeDisk t).order 0))=e (rolePole k true) := by
    change e ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order 0)))=_
    rw [show (lmRoleEquiv t).symm (some ((lmTypeDisk t).order 0))=rolePole k true from
      (lmRoleEquiv t).symm_apply_eq.mpr (lmRoleEquiv_pole t true).symm]
  have hs0 : φ (some ((lmTypeDisk t).order 1))=e (Sum.inr (Sum.inl 0)) := by
    change e ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order 1)))=_
    rw [← lmRoleEquiv_state0 t,Equiv.symm_apply_apply]
  have hs1 : φ (some ((lmTypeDisk t).order 2))=e (Sum.inr (Sum.inl 1)) := by
    change e ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order 2)))=_
    rw [← lmRoleEquiv_state1 t,Equiv.symm_apply_apply]
  rw [hp0,hp1,hs0,hs1] at H
  exact H

#print axioms lmActualTemplate_sound
end
end RandomThresholds.PlanarEnumeration

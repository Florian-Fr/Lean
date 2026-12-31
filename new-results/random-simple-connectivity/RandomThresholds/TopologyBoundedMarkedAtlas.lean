import RandomThresholds.TopologyLiteralMarkedCatalogue
import RandomThresholds.LocalGlobalFiniteAtlas

/-! Concrete bounded finite code for actual chart geometry.
No new n-dependent labels are introduced in the local code. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n m W q0 D : ℕ}

theorem bounded_marked_atlas_of_catalogue (q J : Fin m→ℕ)
    (C : ∀ i,MarkedClass (Fin (q i)) (J i)) (labels : ∀ i,Fin (q i)→Fin n)
    (E : ∀ i,Finset (Finset (Fin (q i))))
    (L S : Finset (Finset (Fin n))) (V : Finset (Fin n))
    (hDecode : S=L ∪ univ.biUnion (fun i => (chartTriangles (C i) \ E i).image (fun f=>f.image (labels i))))
    (hV : ∀ v:Fin n,v∈V↔∃ i a,labels i a=v) (hW : V.card=W)
    (hL : ∀ f∈L, f.card=3 ∧ ∀ v∈f,v∈V)
    (hm : m≤D) (hsize : (∑ i,q i)≤q0+D) (hrep : (∑ i,q i)-W≤D)
    (hmark : (∑ i,J i)≤D) (herase : (∑ i,(E i).card)+L.card≤D)
    (h3 : ∀ i, 3≤q i) :
    ∃ A : BoundedMarkedAtlas q0 W D, ∃ l : Fin W→Fin n,
      univ.image l=V ∧ boundedMarkedTriangles A l=S := by
  let additional : Fin 0→Fin n := Fin.elim0
  let lab := flattenAtlasLabels q labels additional
  have hlabel : univ.image lab=V := by
    ext v
    rw [hV]
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      let a := (atlasRoleIndex m 0 q).symm i
      have ha : atlasRoleIndex m 0 q a=i := (atlasRoleIndex m 0 q).apply_symm_apply i
      rcases a with ⟨j,b⟩ | c
      · exact ⟨j,b,(flattenAtlasLabels_chart q labels additional j b).symm.trans (ha ▸ hi)⟩
      · exact Fin.elim0 c
    · rintro ⟨i,a,rfl⟩
      exact mem_image.mpr ⟨atlasRoleIndex m 0 q (.inl ⟨i,a⟩),mem_univ _,
        flattenAtlasLabels_chart q labels additional i a⟩
  have hW' : (univ.image lab).card=W := by rw [hlabel,hW]
  have hl : ∀ f∈L,∀ v∈f,∃ i,lab i=v := by
    intro f hf v hv
    obtain ⟨i,_,hi⟩ := mem_image.mp (hlabel.symm ▸ (hL f hf).2 v hv)
    exact ⟨i,hi⟩
  let E' (i : Fin m) := E i ∩ chartTriangles (C i)
  have hE' (i : Fin m) (g : Finset (Fin (q i))) (hg : g∈E' i) : g.card=3 :=
    (mem_chartTriangles (C i) g).mp (mem_inter.mp hg).2 |>.2
  have hb (i : Fin m) : (E' i).card≤(E i).card := card_le_card inter_subset_left
  obtain ⟨T,hT⟩ := lift_actual_lost_triangles lab L (fun f hf=>(hL f hf).1) hl (le_refl L.card)
  let A : MarkedSheetAtlas m 0 (univ.image lab).card n L.card q J (fun i=>(E i).card) :=
    (fun i => (C i,encodeTriangleErasures (E' i) (hE' i) (hb i)),⟨lab,rfl⟩,T)
  have hA : markedAtlasTriangles A = S := by
    unfold markedAtlasTriangles
    change (univ.biUnion fun i : Fin m => (chartTriangles (C i) \ ((encodeTriangleErasures (E' i)
      (hE' i) (hb i)).val.image Subtype.val)).image (fun f =>
      f.image (fun v => lab (atlasRoleIndex m 0 q (.inl ⟨i,v⟩)))))∪
        (T.val.image (fun f => f.val.image lab)) = S
    rw [hT,hDecode,union_comm]
    congr 1
    apply Finset.biUnion_congr rfl
    intro i _
    rw [encodeTriangleErasures_decode]
    have hdiff : chartTriangles (C i) \ E' i=chartTriangles (C i) \ E i := by
      ext g
      simp [E']
    rw [hdiff]
    congr 1
    funext f
    congr 1
    funext v
    exact flattenAtlasLabels_chart q labels additional i v
  have hm' : 0≤D := Nat.zero_le _
  have hR : L.card≤D := by omega
  have hr : (∑ i,q i)+0-(univ.image lab).card≤D := by rw [hW']; simpa using hrep
  let B := boundedMarkedOf (q:=q0) (D:=D) A.localCode hm hm' hR
    (by simpa using hsize) hr hmark herase h3
  rw [← hW']
  refine ⟨B,A.2.1.distinctLabels,?_,?_⟩
  · rw [ExactLabeling.distinctLabels_image]
    exact hlabel
  · rw [boundedMarkedOf_decode,MarkedSheetAtlas.localCode_decode,hA]

end
end RandomThresholds

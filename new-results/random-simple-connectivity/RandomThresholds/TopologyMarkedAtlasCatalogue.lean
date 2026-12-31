import RandomThresholds.PlanarEnumerationLostFaces
import RandomThresholds.PruningLeafMarkBudget
import RandomThresholds.PlanarEnumerationOrdinaryCatalogue

/-! Actual marked catalogue extraction from explicit marks and a literal
test support. No minimum-state hypothesis is needed for this step. -/
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ}

theorem marked_sheet_catalogue_of_marks
    (R : I→RootedSphere V)
    (lab : I×V→Fin n) (aux M : Finset (I×Finset V))
    (hMorig : ∀ jf∈M, jf.2∈(R jf.1).sphere ∧ jf.2.card=3)
    (hLeaves : ∀ i r T, Represents (R i).sphere r T → LeavesHit (sheetMarks M i) T)
    (support lost : Finset (Finset (Fin n))) (hLost : lost⊆support)
    (hcover : ∀ f∈support \ lost, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
        f.image (fun v=>lab (j,v))∈support) :
    let S := fun i => (R i).sphere
    let q := fun i => (S i).vertices.ncard
    ∃ J : I→ℕ, ∃ C : ∀ i, MarkedClass (Fin (q i)) (J i),
      ∃ labels : ∀ i, Fin (q i) → Fin n,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∑ i, J i) = M.card ∧
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : Fin n, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        support = lost ∪
            Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  let J := fun i => (sheetMarks M i).card
  have hC : ∀ i, ∃ e : Fin (q i)↪V, ∃ C : MarkedClass (Fin (q i)) (J i),
      ∃ p : Equiv.Perm (Fin (q i)), ((C.val.out.rooted.sphere.map p).map e)=S i := by
    intro i
    exact markedClass_restrict_fin (R i) (sheetMarks M i)
      (fun f hf => hMorig (i,f) ((mem_sheetMarks M i f).mp hf)) (hLeaves i)
  choose e C p he using hC
  let g (i : I) : Fin (q i)↪V := (p i).toEmbedding.trans (e i)
  have hg (i : I) : (C i).val.out.rooted.sphere.map (g i)=S i := by
    rw [← he i,PreAbstractSimplicialComplex.map_map]
    rfl
  let labels (i : I) (v : Fin (q i)) : Fin n := lab (i,g i v)
  let erasures (i : I) := (chartTriangles (C i)).filter (fun f => f.image (labels i)∉support)
  refine ⟨J,C,labels,erasures,by simp [J,sum_sheetMarks_card],?_,?_,?_⟩
  · intro i
    let em : Finset (Fin (q i))↪Finset V := ⟨Finset.map (g i),Finset.map_injective _⟩
    have hs : (erasures i).map em⊆sheetMarks aux i := by
      intro f hf
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨hu,hn⟩ := mem_filter.mp hu
      obtain ⟨hu,huc⟩ := (mem_chartTriangles (C i) u).mp hu
      have hm : u.map (g i)∈S i := by
        rw [← hg i,Finset.map_eq_image]
        exact mem_map_iff.mpr ⟨u,hu,rfl⟩
      apply (mem_sheetMarks aux i (u.map (g i))).mpr
      by_contra hno
      have hF := haux i _ hm (by rwa [card_map]) hno
      have hh : (u.map (g i)).image (fun v => lab (i,v))=u.image (labels i) := by
        rw [Finset.map_eq_image,image_image]
        rfl
      exact hn (hh ▸ hF)
    have hcard := card_le_card hs
    rwa [card_map] at hcard
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨i,v⟩,hv,heq⟩ := mem_image.mp hx
      have hv' := (mem_sheetVertices S (i,v)).mp hv
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,
        (C i).val.out.full_vertices] at hv'
      obtain ⟨u,_,hu⟩ := hv'
      exact ⟨i,u,by change lab (i,g i u)=x; rw [hu]; exact heq⟩
    · rintro ⟨i,u,rfl⟩
      refine mem_image.mpr ⟨(i,g i u),?_ ,rfl⟩
      apply (mem_sheetVertices S _).mpr
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,(C i).val.out.full_vertices]
      exact ⟨u,Set.mem_univ _,rfl⟩
  · ext f
    constructor
    · intro hf
      by_cases hl : f∈lost
      · exact mem_union.mpr (Or.inl hl)
      apply mem_union.mpr
      right
      obtain ⟨i,u,hu,huc,hEq⟩ := hcover f (mem_sdiff.mpr ⟨hf,hl⟩)
      change u∈S i at hu
      rw [← hg i] at hu
      obtain ⟨t,ht,hte⟩ := mem_map_iff.mp hu
      have htc : t.card=3 := by rw [← card_image_of_injective _ (g i).injective,hte,huc]
      have hh : t.image (labels i)=f := by
        change t.image ((fun v => lab (i,v)) ∘ g i)=_
        rw [← image_image,hte,hEq]
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨t,mem_sdiff.mpr
        ⟨(mem_chartTriangles (C i) t).mpr ⟨ht,htc⟩,?_⟩,hh⟩⟩
      intro her
      exact (mem_filter.mp her).2 (hh.symm ▸ hf)
    · intro hf
      rcases mem_union.mp hf with hf|hf
      · exact hLost hf
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
      by_contra hno
      exact hn (mem_filter.mpr ⟨ht,hno⟩)



/-- Choose the exact finite chart representatives first. Only then
mark the remaining clean leaves of those embedded canonical trees. -/
theorem marked_sheet_catalogue_of_leaf_budget
    (R : I→RootedSphere V)
    (lab : I×V→Fin n) (aux M : Finset (I×Finset V))
    (hMorig : ∀ jf∈M, jf.2∈(R jf.1).sphere ∧ jf.2.card=3)
    (G : ℕ) (hLeaves : ∀ T : I→BlockTree V, (∀ i, Represents (R i).sphere (R i).root (T i)) →
      (allCleanLeaves T M).card≤G)
    (support lost : Finset (Finset (Fin n))) (hLost : lost⊆support)
    (hcover : ∀ f∈support \ lost, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
        f.image (fun v=>lab (j,v))∈support) :
    let S := fun i => (R i).sphere
    let q := fun i => (S i).vertices.ncard
    ∃ J : I→ℕ, ∃ C : ∀ i, MarkedClass (Fin (q i)) (J i),
      ∃ labels : ∀ i, Fin (q i) → Fin n,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∑ i, J i) ≤ M.card+G ∧
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : Fin n, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        support = lost ∪
            Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  have hA : ∀ i, ∃ e : Fin (q i)↪V, ∃ A : OrderedSphere (Fin (q i)),
      A.rooted.sphere.map e=S i ∧ A.rooted.root.map e=(R i).root := by
    intro i
    let E : Fin (q i) ≃ (S i).vertices :=
      (Finite.equivFinOfCardEq (Nat.card_coe_set_eq (S i).vertices)).symm
    let e : Fin (q i)↪V := E.toEmbedding.trans (Function.Embedding.subtype _)
    have he : (S i).vertices=Set.range e := by
      ext v
      constructor
      · intro hv
        obtain ⟨x,hx⟩ := E.surjective ⟨v,hv⟩
        exact ⟨x,congrArg Subtype.val hx⟩
      · rintro ⟨x,rfl⟩
        exact (E x).property
    obtain ⟨A,hAs,hAr⟩ := sphereClass_restrict_support e (R i) he
    exact ⟨e,A,hAs,hAr⟩
  choose e A heS heR using hA
  let T (i : I) : BlockTree V := embedBlockTree (e i) (decompose (A i).rooted)
  have hT : ∀ i, Represents (R i).sphere (R i).root (T i) := by
    intro i
    have h := embedBlockTree_represents (e i) (decompose_represents (A i).rooted)
    rw [heS i,heR i] at h
    exact h
  let M' := allMarkedLeaves T M
  have hbudget : M'.card≤M.card+G := (allMarkedLeaves_budget T M).trans
    (Nat.add_le_add_left (hLeaves T hT) _)
  have hM' := allMarkedLeaves_actual T M S (fun i=>(R i).root) hT hMorig
  let J := fun i => (sheetMarks M' i).card
  have hC : ∀ i, ∃ C : MarkedClass (Fin (q i)) (J i),
      ∃ p : Equiv.Perm (Fin (q i)), ((C.val.out.rooted.sphere.map p).map (e i))=S i := by
    intro i
    let t := decompose (A i).rooted
    have ht := decompose_represents (A i).rooted
    have hm := embedBlockTree_leavesHit_reflect (e i) (sheetMarks M' i) t
      (allMarkedLeaves_hit T M i)
    have hMo : ∀ f∈pullbackMarks (e i) (sheetMarks M' i), f∈(A i).rooted.sphere ∧ f.card=3 := by
      intro f hf
      have hmem := (mem_pullbackMarks (e i) (sheetMarks M' i) f).mp hf
      obtain ⟨hF,hc⟩ := hM' (i,f.map (e i)) ((mem_sheetMarks M' i _).mp hmem)
      have hg : f.map (e i)∈(A i).rooted.sphere.map (e i) := by
        rw [heS i]; exact hF
      rw [card_map] at hc
      refine ⟨?_,hc⟩
      rw [Finset.map_eq_image] at hg
      obtain ⟨g,hg',hgEq⟩ := mem_map_iff.mp hg
      have heq : g.map (e i)=f.map (e i) := by simpa only [Finset.map_eq_image] using hgEq
      exact (Finset.map_injective (e i) heq) ▸ hg'
    let C := markedClass_of_ordered (A i) (J i) t
      (pullbackMarks (e i) (sheetMarks M' i)) ht hMo (pullbackMarks_card _ _) hm
    have hq : (⟦C.val.out⟧ : RootedSphereClass _) = ⟦A i⟧ := Quotient.out_eq C.val
    obtain ⟨p,hp,_⟩ := Quotient.exact hq
    exact ⟨C,p,by rw [hp,heS i]⟩
  choose C p he using hC
  let g (i : I) : Fin (q i)↪V := (p i).toEmbedding.trans (e i)
  have hg (i : I) : (C i).val.out.rooted.sphere.map (g i)=S i := by
    rw [← he i,PreAbstractSimplicialComplex.map_map]
    rfl
  let labels (i : I) (v : Fin (q i)) : Fin n := lab (i,g i v)
  let erasures (i : I) := (chartTriangles (C i)).filter (fun f => f.image (labels i)∉support)
  refine ⟨J,C,labels,erasures,by simpa [J,sum_sheetMarks_card] using hbudget,?_,?_,?_⟩
  · intro i
    let em : Finset (Fin (q i))↪Finset V := ⟨Finset.map (g i),Finset.map_injective _⟩
    have hs : (erasures i).map em⊆sheetMarks aux i := by
      intro f hf
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨hu,hn⟩ := mem_filter.mp hu
      obtain ⟨hu,huc⟩ := (mem_chartTriangles (C i) u).mp hu
      have hm : u.map (g i)∈S i := by
        rw [← hg i,Finset.map_eq_image]
        exact mem_map_iff.mpr ⟨u,hu,rfl⟩
      apply (mem_sheetMarks aux i (u.map (g i))).mpr
      by_contra hno
      have hF := haux i _ hm (by rwa [card_map]) hno
      have hh : (u.map (g i)).image (fun v => lab (i,v))=u.image (labels i) := by
        rw [Finset.map_eq_image,image_image]
        rfl
      exact hn (hh ▸ hF)
    have hcard := card_le_card hs
    rwa [card_map] at hcard
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨i,v⟩,hv,heq⟩ := mem_image.mp hx
      have hv' := (mem_sheetVertices S (i,v)).mp hv
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,
        (C i).val.out.full_vertices] at hv'
      obtain ⟨u,_,hu⟩ := hv'
      exact ⟨i,u,by change lab (i,g i u)=x; rw [hu]; exact heq⟩
    · rintro ⟨i,u,rfl⟩
      refine mem_image.mpr ⟨(i,g i u),?_ ,rfl⟩
      apply (mem_sheetVertices S _).mpr
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,(C i).val.out.full_vertices]
      exact ⟨u,Set.mem_univ _,rfl⟩
  · ext f
    constructor
    · intro hf
      by_cases hl : f∈lost
      · exact mem_union.mpr (Or.inl hl)
      apply mem_union.mpr
      right
      obtain ⟨i,u,hu,huc,hEq⟩ := hcover f (mem_sdiff.mpr ⟨hf,hl⟩)
      change u∈S i at hu
      rw [← hg i] at hu
      obtain ⟨t,ht,hte⟩ := mem_map_iff.mp hu
      have htc : t.card=3 := by rw [← card_image_of_injective _ (g i).injective,hte,huc]
      have hh : t.image (labels i)=f := by
        change t.image ((fun v => lab (i,v)) ∘ g i)=_
        rw [← image_image,hte,hEq]
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨t,mem_sdiff.mpr
        ⟨(mem_chartTriangles (C i) t).mpr ⟨ht,htc⟩,?_⟩,hh⟩⟩
      intro her
      exact (mem_filter.mp her).2 (hh.symm ▸ hf)
    · intro hf
      rcases mem_union.mp hf with hf|hf
      · exact hLost hf
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
      by_contra hno
      exact hn (mem_filter.mpr ⟨ht,hno⟩)




#print axioms marked_sheet_catalogue_of_marks
#print axioms marked_sheet_catalogue_of_leaf_budget
end RandomThresholds.PlanarEnumeration

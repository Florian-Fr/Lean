import RandomThresholds.PlanarEnumerationSheetCatalogue
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open RandomThresholds.IrredAmbientStability
variable {U V : Type} [LinearOrder U] [LinearOrder V] [Finite U]
theorem sphereClass_restrict_support (e : U↪V) (S : RootedSphere V)
    (hRange : S.sphere.vertices=Set.range e)
    :
    ∃ A : OrderedSphere U, A.rooted.sphere.map e=S.sphere ∧
      A.rooted.root.map e=S.root := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let K := S.sphere.comap e
  have hK : K.map e=S.sphere := map_comap_supported _ e hRange.le
  have hKS : K.IsCombinatorialSphere 2 :=
    (isCombinatorialSphere_map_iff e.injective).mp (hK.symm ▸ S.isSphere)
  have hV : K.vertices=Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    have hmem : e u∈(K.map e).vertices := by rw [hK,hRange]; exact ⟨u,rfl⟩
    rw [mapped_vertices] at hmem
    obtain ⟨v,hv,he⟩ := hmem
    exact e.injective he ▸ hv
  have hroot : S.root⊆univ.image e := by
    intro v hv
    have h := mem_vertices_of_mem S.root_mem hv
    rw [hRange] at h
    obtain ⟨u,rfl⟩ := h
    exact mem_image_of_mem e (mem_univ u)
  obtain ⟨r,hr⟩ := subset_univ_image_iff.mp hroot
  have hr' : r.map e=S.root := by rwa [Finset.map_eq_image]
  have hrm : r∈K := by rw [mem_comap,hr]; exact S.root_mem
  have hrc : r.card=3 := by rw [← card_map e,hr',S.root_card]
  let R : RootedSphere U := ⟨K,r,hKS,hrm,hrc⟩
  let A : OrderedSphere U := ⟨R,r.sort (·≤·),by simp [hrc],by simp [R],hV⟩
  exact ⟨A,hK,hr'⟩

theorem sphereClass_restrict_fin [Finite V] (S : RootedSphere V)
    :
    ∃ e : Fin S.sphere.vertices.ncard ↪ V,
      ∃ C : RootedSphereClass (Fin S.sphere.vertices.ncard),
        ∃ p : Equiv.Perm (Fin S.sphere.vertices.ncard),
          ((C.out.rooted.sphere.map p).map e)=S.sphere := by
  classical
  let E : Fin S.sphere.vertices.ncard ≃ S.sphere.vertices :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq S.sphere.vertices)).symm
  let e : Fin S.sphere.vertices.ncard ↪ V := E.toEmbedding.trans (Function.Embedding.subtype _)
  have he : S.sphere.vertices=Set.range e := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx⟩ := E.surjective ⟨v,hv⟩
      exact ⟨x,congrArg Subtype.val hx⟩
    · rintro ⟨x,rfl⟩
      exact (E x).property
  obtain ⟨A,hA,_⟩ := sphereClass_restrict_support e S he
  let C : RootedSphereClass _ := ⟦A⟧
  have hq : (⟦C.out⟧ : RootedSphereClass _) = ⟦A⟧ := Quotient.out_eq C
  obtain ⟨p,hp,_⟩ := Quotient.exact hq
  exact ⟨e,C,p,by rw [hp,hA]⟩


noncomputable def ordinaryChartTriangles {q : ℕ} (C : RootedSphereClass (Fin q)) :
    Finset (Finset (Fin q)) := by
  classical
  exact Finset.univ.filter (fun f => f∈C.out.rooted.sphere ∧ f.card=3)

theorem mem_ordinaryChartTriangles {q : ℕ} (C : RootedSphereClass (Fin q)) (f : Finset (Fin q)) :
    f∈ordinaryChartTriangles C ↔ f∈C.out.rooted.sphere ∧ f.card=3 := by
  classical
  simp [ordinaryChartTriangles]

#print axioms sphereClass_restrict_fin
/-- An actual ordinary spherical chart family reconstructs the exact
original triangle tests, without requiring injective labels on each
sheet or any flag-complex cap condition. This works for genuine LM
trigon labels after folding/normalization. Lost originals are supplied
separately. -/
theorem ordinary_sheet_catalogue_lost
    {I B : Type} [Fintype I] [DecidableEq I] [DecidableEq B] [Fintype V]
    (R : I→RootedSphere V) (lab : I×V→B) (aux : Finset (I×Finset V))
    (support lost : Finset (Finset B)) (hLost : lost⊆support)
    (hcover : ∀ f∈support \ lost, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
      f.image (fun v => lab (j,v))∈support) :
    let S := fun i => (R i).sphere
    let q := fun i => (S i).vertices.ncard
    ∃ C : ∀ i, RootedSphereClass (Fin (q i)),
      ∃ labels : ∀ i, Fin (q i) → B,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : B, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        support = lost ∪
            Finset.univ.biUnion (fun i => (ordinaryChartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  have hC : ∀ i, ∃ e : Fin (q i)↪V, ∃ C : RootedSphereClass (Fin (q i)),
      ∃ p : Equiv.Perm (Fin (q i)), ((C.out.rooted.sphere.map p).map e)=S i := by
    intro i
    exact sphereClass_restrict_fin (R i)
  choose e C p he using hC
  let g (i : I) : Fin (q i)↪V := (p i).toEmbedding.trans (e i)
  have hg (i : I) : (C i).out.rooted.sphere.map (g i)=S i := by
    rw [← he i,PreAbstractSimplicialComplex.map_map]
    rfl
  let labels (i : I) (v : Fin (q i)) : B := lab (i,g i v)
  let erasures (i : I) := (ordinaryChartTriangles (C i)).filter (fun f => f.image (labels i)∉support)
  refine ⟨C,labels,erasures,?_,?_,?_⟩
  · intro i
    let em : Finset (Fin (q i))↪Finset V := ⟨Finset.map (g i),Finset.map_injective _⟩
    have hs : (erasures i).map em⊆sheetMarks aux i := by
      intro f hf
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨hu,hn⟩ := mem_filter.mp hu
      obtain ⟨hu,huc⟩ := (mem_ordinaryChartTriangles (C i) u).mp hu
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
        (C i).out.full_vertices] at hv'
      obtain ⟨u,_,hu⟩ := hv'
      exact ⟨i,u,by change lab (i,g i u)=x; rw [hu]; exact heq⟩
    · rintro ⟨i,u,rfl⟩
      refine mem_image.mpr ⟨(i,g i u),?_ ,rfl⟩
      apply (mem_sheetVertices S _).mpr
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,(C i).out.full_vertices]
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
        ⟨(mem_ordinaryChartTriangles (C i) t).mpr ⟨ht,htc⟩,?_⟩,hh⟩⟩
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



#print axioms ordinary_sheet_catalogue_lost
end RandomThresholds.PlanarEnumeration

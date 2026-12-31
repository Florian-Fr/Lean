import RandomThresholds.PlanarEnumerationMarkedEmbedding
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ}

noncomputable def chartTriangles {q J : ℕ} (C : MarkedClass (Fin q) J) :
    Finset (Finset (Fin q)) := by
  classical
  exact Finset.univ.filter (fun f => f∈C.val.out.rooted.sphere ∧ f.card=3)

theorem mem_chartTriangles {q J : ℕ} (C : MarkedClass (Fin q) J) (f : Finset (Fin q)) :
    f∈chartTriangles C ↔ f∈C.val.out.rooted.sphere ∧ f.card=3 := by
  classical
  simp [chartTriangles]

/-- The actual labelled sphere chart of a minimum null support can be
replaced by rooted unlabelled marked catalogue entries on its exact
numbers of vertices, assigning an original label to every role. The
support itself is reconstructed by deleting at most the auxiliary
number of chart facets. -/
theorem minimum_marked_sheet_catalogue
    {G : SimpleGraph (Fin n)} {a : Fin n} {w : List (Dart (OriginalEdge G.cliqueComplex))}
    (N : MinimumNullState (actualFlagTriComplex G) a w)
    (R : I→RootedSphere V)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈(R jf.1).sphere ∧ jf.2.card=3)
    (hcover : ∀ f∈N.state.faces, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
      ∃ F∈N.state.faces, originalTriangleTest G.cliqueComplex F=f.image (fun v => lab (j,v))) :
    let S := fun i => (R i).sphere
    let q := fun i => (S i).vertices.ncard
    ∃ J : I→ℕ, ∃ C : ∀ i, MarkedClass (Fin (q i)) (J i),
      ∃ labels : ∀ i, Fin (q i) → Fin n,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∑ i, J i) ≤ aux.card + 2*((sheetVertices S).card - ((sheetVertices S).image lab).card) + 2*w.length ∧
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : Fin n, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        (N.state.faces.image (originalTriangleTest G.cliqueComplex)) =
          Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  obtain ⟨M,hM,hMorig,hLeaves,hbudget⟩ :=
    minimum_marked_sheet_family N S (fun i => (R i).isSphere) lab aux hOrig hcover haux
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
  let support := N.state.faces.image (originalTriangleTest G.cliqueComplex)
  let erasures (i : I) := (chartTriangles (C i)).filter (fun f => f.image (labels i)∉support)
  refine ⟨J,C,labels,erasures,hbudget,?_,?_,?_⟩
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
      obtain ⟨F,hF,hEq⟩ := haux i _ hm (by rwa [card_map]) hno
      have hh : (u.map (g i)).image (fun v => lab (i,v))=u.image (labels i) := by
        rw [Finset.map_eq_image,image_image]
        rfl
      exact hn (mem_image.mpr ⟨F,hF,hEq.trans hh⟩)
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
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
      obtain ⟨i,u,hu,huc,hEq⟩ := hcover F hF
      change u∈S i at hu
      rw [← hg i] at hu
      obtain ⟨t,ht,hte⟩ := mem_map_iff.mp hu
      have htc : t.card=3 := by rw [← card_image_of_injective _ (g i).injective,hte,huc]
      have hh : t.image (labels i)=originalTriangleTest G.cliqueComplex F := by
        change t.image ((fun v => lab (i,v)) ∘ g i)=_
        rw [← image_image,hte,hEq]
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨t,mem_sdiff.mpr
        ⟨(mem_chartTriangles (C i) t).mpr ⟨ht,htc⟩,?_⟩,hh⟩⟩
      intro her
      exact (mem_filter.mp her).2 (hh.symm ▸ mem_image.mpr ⟨F,hF,rfl⟩)
    · intro hf
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
      by_contra hno
      exact hn (mem_filter.mpr ⟨ht,hno⟩)

#print axioms minimum_marked_sheet_catalogue

/-- The sum of the actual sheet vertex counts is exactly the global
number of vertex roles, with no hidden ambient multiplier. -/
theorem sheetVertices_card_sum (S : I→PC V) :
    (sheetVertices S).card=∑ i, (S i).vertices.ncard := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  let F := (sheetVertices S).filter (fun iv => iv.1=i)
  have hEq : F.image Prod.snd=(Set.toFinite (S i).vertices).toFinset := by
    ext v
    constructor
    · intro hv
      obtain ⟨⟨j,w⟩,h,rfl⟩ := mem_image.mp hv
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      dsimp at h2; subst j
      simpa using ((mem_sheetVertices S (i,w)).mp h1)
    · intro hv
      exact mem_image.mpr ⟨(i,v),mem_filter.mpr
        ⟨(mem_sheetVertices S (i,v)).mpr (by simpa using hv),rfl⟩,rfl⟩
  have hI : Set.InjOn Prod.snd (↑F : Set (I×V)) := by
    intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  change F.card=_
  rw [← card_image_of_injOn hI,hEq,Set.ncard_eq_toFinset_card']
  simp

#print axioms sheetVertices_card_sum
end RandomThresholds.PlanarEnumeration

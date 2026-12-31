import RandomThresholds.LocalGlobalArcGlueWord

/-! Exact outer boundary and finite DiskDomain of a local arc gluing.
The area is exactly the sum of the two disk areas. There is no
perimeter-sized collar cost for this local operation. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace ArcGlue
variable {b c k : ℕ} {D : DiskDomain b} {E : DiskDomain c} {V : Type*}
  [DecidableEq V] [Fintype V] (G : ArcGlue D E V k)

def boundaryFamily : Finset (Finset V) :=
  (RimGluing.finiteFaces G.complex 2).filter (fun s => cofaceDegree G.complex s=1)

def leftComplementEdges : Finset (Finset V) :=
  (Ici (⟨k,G.kD⟩ : Fin (b+3))).image (fun i => (D.rim i).image G.left)
def rightComplementEdges : Finset (Finset V) :=
  (Ici (⟨k,G.kE⟩ : Fin (c+3))).image (fun i => (E.rim i).image G.right)

theorem boundaryFamily_eq : G.boundaryFamily=G.leftComplementEdges ∪ G.rightComplementEdges := by
  ext s
  rw [boundaryFamily,G.boundary_iff,mem_union]
  simp only [leftComplementEdges,rightComplementEdges,mem_image,mem_Ici,Fin.le_def]
  exact or_congr ⟨fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩,fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩⟩
    ⟨fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩,fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩⟩

omit [Fintype V] in
theorem complementEdges_disjoint : Disjoint G.leftComplementEdges G.rightComplementEdges := by
  rw [disjoint_left]
  intro s hl hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  obtain ⟨j,_,hj⟩ := mem_image.mp hr
  have hc : ((D.rim i).image G.left).card=2 := by
    rw [card_image_of_injective _ G.left.injective,((mem_sizeFaces _ _).mp (mem_filter.mp (D.rim_in_boundary i)).1).2]
  have hml : (D.rim i).image G.left∈G.leftPre :=
    PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,D.rim_face i,rfl⟩
  have hmr : (D.rim i).image G.left∈G.rightPre :=
    PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,E.rim_face j,hj⟩
  obtain ⟨q,hq⟩ := (G.common_edge_iff hc).mp ⟨hml,hmr⟩
  have he := D.boundarySide_inj (image_injective G.left.injective hq)
  have hv := congrArg Fin.val he
  change i.val=q.val at hv
  have hi' := mem_Ici.mp hi
  change k ≤ i.val at hi'
  omega

theorem boundaryFamily_card : G.boundaryFamily.card=outLength (b:=b) (c:=c) (k:=k) := by
  rw [G.boundaryFamily_eq,card_union_of_disjoint G.complementEdges_disjoint,leftComplementEdges,rightComplementEdges]
  have hl : Function.Injective (fun i : Fin (b+3) => (D.rim i).image G.left) :=
    (image_injective G.left.injective).comp D.boundarySide_inj
  have hr : Function.Injective (fun i : Fin (c+3) => (E.rim i).image G.right) :=
    (image_injective G.right.injective).comp E.boundarySide_inj
  rw [card_image_of_injective _ hl,card_image_of_injective _ hr,Fin.card_Ici,Fin.card_Ici]

omit [Fintype V] in
theorem outerWord_side_injective (hpatch : k+2≤c+3) :
    Function.Injective (fun i => ({G.outerWord hpatch i,G.outerWord hpatch (i+1)}:Finset V)) := by
  intro i j h
  apply cycle_pair_inj
  exact image_injective (G.outerWord_injective hpatch) (by simpa using h)

theorem boundaryFamily_outerWord (hpatch : k+2≤c+3) :
    G.boundaryFamily = univ.image fun i => ({G.outerWord hpatch i,G.outerWord hpatch (i+1)}:Finset V) := by
  apply eq_of_subset_of_card_le
  · intro s hs
    rcases (G.boundary_iff s).mp hs with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · obtain ⟨j,hj⟩ := G.left_boundary_word_edge hpatch i hi
      exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
    · obtain ⟨j,hj⟩ := G.right_boundary_word_edge hpatch i hi
      exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  · rw [card_image_of_injective _ (G.outerWord_side_injective hpatch),card_univ,Fintype.card_fin,
      G.outB_length hpatch,G.boundaryFamily_card]

/-- The actual locally glued disks form a genuine finite disk
domain, with the exact concatenated complementary cyclic word. -/
def diskDomain (hpatch : k+2≤c+3) : DiskDomain (outB (b:=b) (c:=c) (k:=k)) := by
  let C := FiniteRelabel.relabel G.complex
  let q := FiniteRelabel.equivFin (V:=V)
  let w := q.symm ∘ G.outerWord hpatch
  have hw : Function.Injective w := q.symm.injective.comp (G.outerWord_injective hpatch)
  have hside : Function.Injective (fun i => ({w i,w (i+1)}:Finset _)) := by
    intro i j h
    apply cycle_pair_inj
    exact image_injective hw (by simpa using h)
  have hface (s : Finset (Fin (Fintype.card V))) (n : ℕ) :
      s∈sizeFaces C n ↔ FiniteRelabel.faceLabel s∈RimGluing.finiteFaces G.complex n := by
    rw [mem_sizeFaces,RimGluing.mem_finiteFaces,FiniteRelabel.faceLabel_card]
    exact and_congr (FiniteRelabel.mem_relabel _) Iff.rfl
  have hdeg (s : Finset (Fin (Fintype.card V))) (hs : s∈sizeFaces C 2) :
      0 < ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card ∧
      ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card≤2 := by
    rw [FiniteRelabel.relabel_degree G.complex s ((mem_sizeFaces _ _).mp hs).2]
    exact G.degree_bounds ((hface s 2).mp hs)
  let I := simplexIncidence C (fun s hs => (hdeg s hs).2)
  have hb : I.boundary I.faces=univ.image fun i => ({w i,w (i+1)}:Finset _) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      change s∈sizeFaces C 2 at hs
      change ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card=1 at hd
      rw [FiniteRelabel.relabel_degree G.complex s ((mem_sizeFaces _ _).mp hs).2] at hd
      have hm : FiniteRelabel.faceLabel s∈G.boundaryFamily :=
        mem_filter.mpr ⟨(hface s 2).mp hs,hd⟩
      rw [G.boundaryFamily_outerWord hpatch] at hm
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨i,mem_univ _,FiniteRelabel.faceLabel_injective ?_⟩
      rw [← hi]
      simp [FiniteRelabel.faceLabel,w,q]
    · intro hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      have heq : FiniteRelabel.faceLabel ({w i,w (i+1)}:Finset _) =
          {G.outerWord hpatch i,G.outerWord hpatch (i+1)} := by simp [FiniteRelabel.faceLabel,w,q]
      have hm : FiniteRelabel.faceLabel ({w i,w (i+1)}:Finset _)∈G.boundaryFamily := by
        rw [G.boundaryFamily_outerWord hpatch,heq]
        exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨hm,hd⟩ := mem_filter.mp hm
      have hs := (hface _ 2).mpr hm
      refine mem_filter.mpr ⟨hs,?_⟩
      change ((sizeFaces C 3).filter fun t => ({w i,w (i+1)}:Finset _)∈t.powersetCard 2).card=1
      rwa [FiniteRelabel.relabel_degree G.complex _ ((mem_sizeFaces _ _).mp hs).2]
  exact ⟨Fintype.card V,C,FiniteRelabel.relabel_dimension G.complex G.dimension_two,
    ⟨(FiniteRelabel.realizationHomeo G.complex).trans G.diskHomeo⟩,fun s hs => (hdeg s hs).2,
    fun s hs => (hdeg s hs).1,w,hw,hside,hb⟩

theorem diskDomain_area (hpatch : k+2≤c+3) : (G.diskDomain hpatch).area=D.area+E.area :=
  (FiniteRelabel.relabel_area G.complex).trans G.triangle_count

theorem diskDomain_perimeter (hpatch : k+2≤c+3) : (G.diskDomain hpatch).perimeter=
    D.perimeter+E.perimeter-2*k := by
  change outB (b:=b) (c:=c) (k:=k)+3 = b+3+(c+3)-2*k
  rw [G.outB_length hpatch]
  unfold outLength leftLength rightLength
  have := G.kD
  have := G.kE
  omega

end ArcGlue
end
end RandomThresholds.LocalGlobal

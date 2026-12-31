import RandomThresholds.PlanarEnumerationTripleRelocate
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem sphere_eq_of_faceIndicator {S R : PC V}
    (hS : S.IsCombinatorialSphere 2) (hR : R.IsCombinatorialSphere 2)
    (h : ∀ f,faceIndicator S f=faceIndicator R f) : S=R := by
  have helper : ∀ P Q : PC V,P.IsCombinatorialSphere 2 → (∀ f,faceIndicator P f=faceIndicator Q f) → P≤Q := by
    intro P Q hP hh f hf
    obtain ⟨g,hg,hsub,hc⟩ := hP.isPure.exists_coface hf
    have hpos := (faceIndicator_pos_iff P g).mpr ⟨hg,hc⟩
    rw [hh] at hpos
    exact (Q.isRelLowerSet_faces ((faceIndicator_pos_iff Q g).mp hpos).1).2 hsub (P.isRelLowerSet_faces hf).1
  exact le_antisymm (helper S R hS h) (helper R S hR (fun f => (h f).symm))

/-- A direct child of a clean realized forest is the unique sphere cap
on the corresponding separating triangle's side away from the global root. -/
theorem actual_direct_child_cut (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    (hex : ∀ f,forestExitCount f ch≤1) (hr : forestExitCount b.root ch=0)
    {S : PC V} (hS : RealizesForest b ch S)
    {x : Finset V} {T : BlockTree V} (hd : DirectChild x T ch) :
    ∃ (ht : x.card=3) (P : CappedPair x),
      (graftTriangle ht P).sphere=S ∧ b.root∈P.first ∧ x≠b.root ∧ RealizesTree T P.second := by
  obtain ⟨tail,hord⟩ := bring_child_front b ch hv hd
  have hv' := hord.valid
  change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b tail at hv'
  obtain ⟨hx,hx3,hxr,hTx,hT,hch⟩ := hv'
  have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ (treeIntroduced T ++ forestIntroduced tail)).Nodup :=
    ((hord.introductions.append_left _).nodup_iff).mp hn
  have hnL := List.nodup_append'.mp hn'
  have hnR := List.nodup_append'.mp hnL.2.1
  have hsep : ∀ v∈treeIntroduced T,v∉b.sphere.vertices := by
    intro v ht hb
    exact (List.disjoint_left.mp hnL.2.2 ((mem_block_ledger b v).mpr hb)) (List.mem_append_left _ ht)
  have hnT : (introducedWithRoot T).Nodup := by
    unfold introducedWithRoot
    rw [hTx]
    apply List.nodup_append'.mpr
    refine ⟨Finset.sort_nodup _ _,hnR.1,?_⟩
    apply List.disjoint_left.mpr
    intro v hv hx'
    exact hsep v hx' (mem_vertices_of_mem hx (by simpa only [Finset.mem_sort] using hv))
  have hnch : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced tail).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hnL.1,hnR.2.1,?_⟩
    apply List.disjoint_left.mpr
    intro v hv hc
    exact (List.disjoint_left.mp hnL.2.2 hv) (List.mem_append_right _ hc)
  have hET (f : Finset V) : treeExitCount f T≤1 := by
    have hh := hex f
    rw [hord.exits] at hh
    change (if f=x then 1 else 0)+treeExitCount f T+forestExitCount f tail≤1 at hh
    omega
  have hEc (f : Finset V) : forestExitCount f tail≤1 := by
    have hh := hex f
    rw [hord.exits] at hh
    change (if f=x then 1 else 0)+treeExitCount f T+forestExitCount f tail≤1 at hh
    omega
  have he0 := hex x
  rw [hord.exits] at he0
  change (if x=x then 1 else 0)+treeExitCount x T+forestExitCount x tail≤1 at he0
  rw [ite_eq_left rfl] at he0
  have hrT0 : treeExitCount (treeRoot T) T=0 := by rw [hTx]; omega
  have hx0 : forestExitCount x tail=0 := by omega
  obtain ⟨A,hA⟩ := realize_forest b tail hch hnch hEc
  obtain ⟨B,hB⟩ := realize_tree T hT hnT hET hrT0
  have hAx : x∈A := by
    have hh := hA.facets x
    rw [hx0] at hh
    have hp : faceIndicator b.sphere x=1 := by simp [faceIndicator,hx,hx3]
    rw [hp] at hh
    exact ((faceIndicator_pos_iff A x).mp (by omega)).1
  have hBx : x∈B := hTx ▸ hB.root
  have hI : A.vertices∩B.vertices=↑x := by
    ext v
    rw [Set.mem_inter_iff,hA.vertices,hB.vertices,introducedWithRoot,hTx,List.mem_append,Finset.mem_sort]
    change (_ ∧ _) ↔ v∈x
    constructor
    · rintro ⟨ha,hb|hb⟩
      · exact hb
      · rcases ha with ha|ha
        · exact False.elim (hsep v hb ha)
        · exact False.elim ((List.disjoint_left.mp hnR.2.2 hb) ha)
    · intro hv
      exact ⟨Or.inl (mem_vertices_of_mem hx hv),Or.inl hv⟩
  let P : CappedPair x := ⟨A,B,hA.sphere,hB.sphere,intersection_of_vertex_overlap hI hAx hBx⟩
  refine ⟨hx3,P,?_,?_,hxr,hB⟩
  · apply sphere_eq_of_faceIndicator (graftTriangle hx3 P).sphere_isSphere hS.sphere
    intro f
    have hAf := hA.facets f
    have hBf := hB.facets f
    have hg := graft_facet_count hx3 P f
    change faceIndicator (graftTriangle hx3 P).sphere f+2*(if f=x then 1 else 0)=faceIndicator A f+faceIndicator B f at hg
    have hSf := hS.facets f
    rw [hord.facets,hord.exits] at hSf
    change faceIndicator S f+2*((if f=x then 1 else 0)+treeExitCount f T+forestExitCount f tail)=
      faceIndicator b.sphere f+(treeFacetCount f T+forestFacetCount f tail) at hSf
    omega
  · have h0 := hA.facets b.root
    rw [hord.exits] at hr
    change (if b.root=x then 1 else 0)+treeExitCount b.root T+forestExitCount b.root tail=0 at hr
    have hre : forestExitCount b.root tail=0 := by omega
    rw [hre] at h0
    have hp : faceIndicator b.sphere b.root=1 := by simp [faceIndicator,b.root_mem,b.root_card]
    rw [hp] at h0
    exact ((faceIndicator_pos_iff A b.root).mp (by omega)).1

#print axioms actual_direct_child_cut
end RandomThresholds.PlanarEnumeration

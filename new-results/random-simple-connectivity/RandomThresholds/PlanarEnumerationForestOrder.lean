import RandomThresholds.PlanarEnumerationChildCutUnique
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

def DirectChild (x : Finset V) (T : BlockTree V) : BlockForest V → Prop
  | .nil => False
  | .cons y U ch => (x=y ∧ T=U) ∨ DirectChild x T ch

structure ForestReorder (b : IrredBlock V) (original reordered : BlockForest V) : Prop where
  valid : ValidForest b reordered
  introductions : (forestIntroduced original).Perm (forestIntroduced reordered)
  facets : ∀ f,forestFacetCount f original=forestFacetCount f reordered
  exits : ∀ f,forestExitCount f original=forestExitCount f reordered

theorem bring_child_front (b : IrredBlock V) (ch : BlockForest V) (hv : ValidForest b ch)
    {x : Finset V} {T : BlockTree V} (h : DirectChild x T ch) :
    ∃ tail,ForestReorder b ch (.cons x T tail) := by
  cases ch with
  | nil => exact False.elim h
  | cons y U ch =>
    change (x=y ∧ T=U)∨DirectChild x T ch at h
    rcases h with ⟨rfl,rfl⟩|h
    · exact ⟨ch,⟨hv,List.Perm.refl _,fun _=>rfl,fun _=>rfl⟩⟩
    · obtain ⟨tail,ht⟩ := bring_child_front b ch hv.2.2.2.2.2 h
      have hv' := ht.valid
      change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b tail at hv'
      obtain ⟨hx,hx3,hxr,hTx,hT,hvt⟩ := hv'
      change y∈b.sphere ∧ y.card=3 ∧ y≠b.root ∧ treeRoot U=y ∧ ValidTree U ∧ ValidForest b ch at hv
      obtain ⟨hy,hy3,hyr,hUy,hU,_⟩ := hv
      refine ⟨.cons y U tail,⟨⟨hx,hx3,hxr,hTx,hT,hy,hy3,hyr,hUy,hU,hvt⟩,?_,?_,?_⟩⟩
      · change (treeIntroduced U++forestIntroduced ch).Perm (treeIntroduced T++(treeIntroduced U++forestIntroduced tail))
        have hp := ht.introductions
        change (forestIntroduced ch).Perm (treeIntroduced T++forestIntroduced tail) at hp
        apply (hp.append_left (treeIntroduced U)).trans
        rw [← List.append_assoc,← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      · intro f
        have hh := ht.facets f
        change forestFacetCount f ch=treeFacetCount f T+forestFacetCount f tail at hh
        simp only [forestFacetCount]
        omega
      · intro f
        have hh := ht.exits f
        change forestExitCount f ch=(if f=x then 1 else 0)+treeExitCount f T+forestExitCount f tail at hh
        simp only [forestExitCount]
        omega

omit [Finite V] in theorem root_vertex_tree (T : BlockTree V) (v : V) (h : v∈treeRoot T) :
    treeHasVertex v T := by
  cases T with
  | node b m ch => exact Or.inl (mem_vertices_of_mem b.root_mem h)

omit [Finite V] in
mutual
theorem exit_vertex_tree (f : Finset V) (T : BlockTree V) (hv : ValidTree T)
    (h : 0<treeExitCount f T) (v : V) (hf : v∈f) : treeHasVertex v T := by
  cases T with
  | node b m ch => exact Or.inr (exit_vertex_forest f b ch hv h v hf)
theorem exit_vertex_forest (f : Finset V) (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch) (h : 0<forestExitCount f ch) (v : V) (hf : v∈f) :
    forestHasVertex v ch := by
  cases ch with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨_,_,_,hTx,hT,hch⟩ := hv
    change 0<(if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch at h
    by_cases he : f=x
    · exact Or.inl (root_vertex_tree T v (by rwa [hTx,← he]))
    · rw [ite_eq_right he,zero_add] at h
      by_cases hn : 0<treeExitCount f T
      · exact Or.inl (exit_vertex_tree f T hT hn v hf)
      · exact Or.inr (exit_vertex_forest f b ch hch (by omega) v hf)
end

theorem root_facet_exit_direct (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    {f : Finset V} (hf : f∈b.sphere) (hf3 : f.card=3) (he : 0<forestExitCount f ch) :
    ∃ T,DirectChild f T ch := by
  cases ch with
  | nil => exact False.elim (Nat.not_lt_zero _ he)
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨hx,hx3,_,hTx,hT,hch⟩ := hv
    by_cases hfx : f=x
    · exact ⟨T,Or.inl ⟨hfx,rfl⟩⟩
    · change 0<(if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch at he
      rw [ite_eq_right hfx,zero_add] at he
      have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ (treeIntroduced T ++ forestIntroduced ch)).Nodup := hn
      have hnL := List.nodup_append'.mp hn'
      have hnR := List.nodup_append'.mp hnL.2.1
      have hsep : ∀ a∈treeIntroduced T,a∉b.sphere.vertices := by
        intro a ha hb
        exact (List.disjoint_left.mp hnL.2.2 ((mem_block_ledger b a).mpr hb)) (List.mem_append_left _ ha)
      have hnch : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
        apply List.nodup_append'.mpr
        refine ⟨hnL.1,hnR.2.1,?_⟩
        apply List.disjoint_left.mpr
        intro a ha hc
        exact (List.disjoint_left.mp hnL.2.2 ha) (List.mem_append_right _ hc)
      have hzero : treeExitCount f T=0 := by
        by_contra h
        have hsub : f⊆x := by
          intro v hv
          have hV := (treeHasVertex_iff v T hT).mp (exit_vertex_tree f T hT (by omega) v hv)
          rw [hTx] at hV
          exact hV.resolve_right (fun h => hsep v h (mem_vertices_of_mem hf hv))
        exact hfx (eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨U,hU⟩ := root_facet_exit_direct b ch hch hnch hf hf3 (by omega)
      exact ⟨U,Or.inr hU⟩

theorem root_facet_absent_direct (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    {S : PC V} (hS : RealizesForest b ch S)
    {f : Finset V} (hf : f∈b.sphere) (hf3 : f.card=3) (hN : f∉S) :
    ∃ T,DirectChild f T ch := by
  apply root_facet_exit_direct b ch hv hn hf hf3
  have hh := hS.facets f
  have hA : faceIndicator S f=0 := by simp [faceIndicator,hN]
  have hB : faceIndicator b.sphere f=1 := by simp [faceIndicator,hf,hf3]
  rw [hA,hB] at hh
  omega

#print axioms bring_child_front
#print axioms root_facet_absent_direct
end RandomThresholds.PlanarEnumeration

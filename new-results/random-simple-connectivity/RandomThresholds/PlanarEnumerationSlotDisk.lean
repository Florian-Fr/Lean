import RandomThresholds.PlanarEnumerationFamilyRelabel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem triple_sorted {t : Finset V} (ht : t.card=3) :
    ∃ x y z : V, t.sort (·≤·)=[x,y,z] ∧ t={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z := by
  have hlen : (t.sort (·≤·)).length=3 := by simpa using ht
  obtain ⟨x,y,z,h⟩ : ∃ x y z : V,t.sort (·≤·)=[x,y,z] := by
    generalize h' : t.sort (·≤·)=l at hlen
    cases l with
    | nil => simp at hlen
    | cons x l =>
      cases l with
      | nil => simp at hlen
      | cons y l =>
        cases l with
        | nil => simp at hlen
        | cons z l =>
          have hnil : l=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst l
          exact ⟨x,y,z,rfl⟩
  have hn : [x,y,z].Nodup := h ▸ Finset.sort_nodup _ _
  have hset := congrArg List.toFinset h
  simp at hset hn
  exact ⟨x,y,z,h,hset,hn.1.1,hn.1.2,hn.2⟩

omit [Finite V] in theorem order_list_eq {K : OrderedDisk V 0} {x y z : V}
    (h0 : K.order 0=x) (h1 : K.order 1=y) (h2 : K.order 2=z) :
    List.ofFn K.order=[x,y,z] := by
  apply List.ext_get (by simp)
  intro i hi hi'
  have hi3 : i<3 := by simpa using hi
  rw [List.get_ofFn]
  have he : (⟨i,hi3⟩:Fin 3)=0 ∨ (⟨i,hi3⟩:Fin 3)=1 ∨ (⟨i,hi3⟩:Fin 3)=2 := by
    interval_cases i <;> simp
  rcases he with he|he|he
  · have hval := congrArg Fin.val he
    change i=0 at hval
    subst i
    exact h0
  · have hval := congrArg Fin.val he
    change i=1 at hval
    subst i
    exact h1
  · have hval := congrArg Fin.val he
    change i=2 at hval
    subst i
    exact h2

omit [Finite V] in theorem order_list_root (K : OrderedDisk V 0) :
    (List.ofFn K.order).toFinset=triangleRoot K := by
  rw [order_list_eq (K:=K) rfl rfl rfl]
  simp [triangleRoot]

omit [Finite V] in theorem orderedDisk_order_eq_of_list {K L : OrderedDisk V 0}
    (h : List.ofFn K.order=List.ofFn L.order) : K.order=L.order := by
  funext i
  have h' := congrArg (fun l : List V => l[i.val]?) h
  fin_cases i <;> simpa using h'

omit [Finite V] in theorem bare_triangle_ordered {x y z : V}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ K : OrderedDisk V 0, K.disk=simplex {x,y,z} ∧ K.order 0=x ∧ K.order 1=y ∧ K.order 2=z := by
  have hball : (simplex ({x,y,z}:Finset V)).IsCombinatorialBall 2 :=
    isCombinatorialBall_simplex (by simp [hxy,hxz,hyz])
  have hB : boundaryEdges (simplex ({x,y,z}:Finset V))={{x,z},{z,y},{x,y}} := by
    ext e
    change (simplex ({x,y,z}:Finset V)).IsBoundaryRidge 2 e ↔ _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨hm,hc⟩ := isRidge_iff.mp h.1
      rcases triangle_pair_classification hc (mem_simplex.mp hm).2 with he|he|he
      · exact Or.inr (Or.inr he)
      · exact Or.inl he
      · exact Or.inr (Or.inl (he.trans (pair_comm _ _)))
    · rintro (rfl|rfl|rfl)
      · exact (triangle_two_edge_boundary hxy hxz hyz).1
      · rw [show ({z,y}:Finset V)={y,z} from pair_comm _ _]; exact (triangle_two_edge_boundary hxy hxz hyz).2
      · exact triangle_root_boundary hxy hxz hyz
  exact triangle_order_from_edges hball hxy hxz hyz hB

omit [Finite V] in theorem bare_slot_disk (t : Finset V) (ht : t.card=3) :
    ∃ K : OrderedDisk V 0, List.ofFn K.order=t.sort (·≤·) ∧ K.disk=simplex t ∧ K.interiorCount=0 := by
  obtain ⟨x,y,z,hList,hSet,hxy,hxz,hyz⟩ := triple_sorted ht
  obtain ⟨K,hK,h0,h1,h2⟩ := bare_triangle_ordered hxy hxz hyz
  have hL := order_list_eq h0 h1 h2
  refine ⟨K,hL.trans hList.symm,hK.trans (congrArg simplex hSet.symm),?_⟩
  unfold OrderedDisk.interiorCount
  rw [hK,vertices_simplex_eq,← hSet,Set.ncard_coe_finset,ht]

theorem sphere_slot_disk (S : PC V) (hS : S.IsCombinatorialSphere 2)
    (t : Finset V) (ht : t.card=3) (hm : t∈S) :
    ∃ K : OrderedDisk V 0, List.ofFn K.order=t.sort (·≤·) ∧ capTriangle K=S ∧
      K.interiorCount=S.vertices.ncard-3 ∧ 0<K.interiorCount := by
  obtain ⟨x,y,z,hList,hSet,hxy,hxz,hyz⟩ := triple_sorted ht
  obtain ⟨K,_,h0,h1,h2,hcap,hV⟩ := rootedSphere_ordered_puncture hS hxy hxz hyz (hSet ▸ hm)
  have hL := order_list_eq h0 h1 h2
  have hcount : K.interiorCount=S.vertices.ncard-3 := by unfold OrderedDisk.interiorCount; rw [hV]
  have hv : 4≤S.vertices.ncard := by
    have he : ({x,y}:Finset V)∈S :=
      (S.isRelLowerSet_faces (hSet ▸ hm)).2 (by simp [insert_subset]) (by simp)
    obtain ⟨F,G,hFG,hI⟩ := all_sphere_edges hS he (card_pair hxy)
    have hFI : F∈S.incidentFacets 2 {x,y} := by rw [hI]; simp
    have hGI : G∈S.incidentFacets 2 {x,y} := by rw [hI]; simp
    obtain ⟨hF,_,hFc⟩ := mem_incidentFacets_iff.mp hFI
    obtain ⟨hG,_,hGc⟩ := mem_incidentFacets_iff.mp hGI
    have hsub : (↑(F∪G):Set V)⊆S.vertices := by
      intro v hv
      rcases mem_union.mp hv with hv|hv
      · exact mem_vertices_of_mem hF hv
      · exact mem_vertices_of_mem hG hv
    have hlt : F.card<(F∪G).card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩
      intro he
      have hGF : G⊆F := he.symm ▸ subset_union_right
      exact hFG (eq_of_subset_of_card_le hGF (by omega)).symm
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hle
    omega
  exact ⟨K,hL.trans hList.symm,hcap,hcount,by omega⟩

/-- Any triangular 0-interior disk is literally its boundary triangle. -/
theorem zeroInterior_disk_simplex (K : OrderedDisk V 0) (hc : K.interiorCount=0) :
    K.disk=simplex (triangleRoot K) := by
  have hle := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
  rw [orderedDisk_boundary_card K] at hle
  unfold OrderedDisk.interiorCount at hc
  have hV : K.disk.vertices.ncard=3 := by omega
  have hsub : (↑(triangleRoot K):Set V)⊆K.disk.vertices := by
    intro v hv
    simp only [triangleRoot,Finset.mem_coe,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact orderedDisk_order_vertex K 0
    · exact orderedDisk_order_vertex K 1
    · exact orderedDisk_order_vertex K 2
  have hEq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset,triangleRoot_card,hV]) (Set.toFinite _)
  obtain ⟨f,hf,_,hfc⟩ := K.isBall.isPure.exists_coface (orderedDisk_order_vertex K 0)
  have hsub' : f⊆triangleRoot K := by
    intro v hv
    have hm := mem_vertices_of_mem hf hv
    rwa [← hEq] at hm
  have he := eq_of_subset_of_card_le hsub' (by rw [hfc,triangleRoot_card])
  have h : triangleRoot K∈K.disk := he ▸ hf
  exact triangular_root_is_simplex K h

#print axioms bare_slot_disk
#print axioms sphere_slot_disk
end RandomThresholds.PlanarEnumeration

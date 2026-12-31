import RandomThresholds.PlanarEnumerationChordPartition
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.Pseudomanifold
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem triangular_root_is_simplex (K : OrderedDisk V 0)
    (hf : ({K.order 0,K.order 1,K.order 2}:Finset V)∈K.disk) :
    K.disk=simplex {K.order 0,K.order 1,K.order 2} := by
  let x := K.order 0
  let y := K.order 1
  let z := K.order 2
  let F : Finset V := {x,y,z}
  have hxy : x≠y := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hxz : x≠z := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hyz : y≠z := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hFc : F.card=3 := by simp [F,hxy,hxz,hyz]
  refine le_antisymm ?_ (simplex_le_of_triangle hf)
  intro s hs
  obtain ⟨g,hg,hsg,hgc⟩ := K.isBall.isPure.exists_coface hs
  let F' : {t : Finset V // t∈K.disk ∧ t.card=3} := ⟨F,hf,hFc⟩
  let G' : {t : Finset V // t∈K.disk ∧ t.card=3} := ⟨g,hg,hgc⟩
  have hp := ball_dual_path K.isBall F' G'
  have hkey : ∀ U : {t : Finset V // t∈K.disk ∧ t.card=3},
      Relation.ReflTransGen (fun x y : {t : Finset V // t∈K.disk ∧ t.card=3} => RidgeAdjacent 2 x.1 y.1) F' U →
      U.1=F := by
    intro U hU
    induction hU with
    | refl => rfl
    | @tail R T hRT hadj ih =>
      have hr : (R.1∩T.1).card=2 := (ridgeAdjacent_iff_card_inter.mp hadj).2
      have hsub : R.1∩T.1⊆F := by rw [← ih]; exact inter_subset_left
      have hB : K.disk.IsBoundaryRidge 2 (R.1∩T.1) := by
        rcases triangle_pair_classification hr hsub with he|he|he
        · rw [he]; exact orderedDisk_boundary_edge K 0
        · rw [he,pair_comm]; exact orderedDisk_boundary_edge K 2
        · rw [he]; exact orderedDisk_boundary_edge K 1
      obtain ⟨W,_,hW⟩ := (boundary_iff_unique_incident hr).mp hB
      have hRI : R.1∈K.disk.incidentFacets 2 (R.1∩T.1) :=
        mem_incidentFacets_iff.mpr ⟨R.2.1,inter_subset_left,R.2.2⟩
      have hTI : T.1∈K.disk.incidentFacets 2 (R.1∩T.1) :=
        mem_incidentFacets_iff.mpr ⟨T.2.1,inter_subset_right,T.2.2⟩
      exact (hW T.1 hTI).trans ((hW R.1 hRI).symm.trans ih)
  have hEq := hkey G' hp
  change g=F at hEq
  refine mem_simplex.mpr ⟨(K.disk.isRelLowerSet_faces hs).1,?_⟩
  change s⊆F
  rw [← hEq]; exact hsg

omit [Finite V] in theorem triangle_position_simplex (K : OrderedDisk V 0)
    (h : rootPosition K=some 2) :
    K.disk=simplex {K.order 0,K.order 1,K.order 2} := by
  apply triangular_root_is_simplex
  exact (rootPosition_some_recognize K 2 (by decide) (by decide)).mp h

omit [Finite V] in theorem triangular_position_count_zero {n : ℕ} (hn : n≠0) :
    Nat.card (RootPositionClass V 0 n (some 2))=0 := by
  apply Nat.card_eq_zero.mpr
  apply Or.inl
  constructor
  intro q
  let K := q.val.out
  have hK : diskShape K=q.val := Quotient.out_eq _
  have hp := q.property.2
  rw [← hK,diskShape_rootPosition] at hp
  have hS := triangle_position_simplex K hp
  have hc := q.property.1
  rw [← hK] at hc
  change K.interiorCount=n at hc
  unfold OrderedDisk.interiorCount at hc
  rw [hS,vertices_simplex_eq,Set.ncard_coe_finset] at hc
  have hxy : K.order 0≠K.order 1 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hxz : K.order 0≠K.order 2 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hyz : K.order 1≠K.order 2 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  simp [hxy,hxz,hyz] at hc
  exact hn hc.symm

omit [Finite V] in theorem triangular_position_subsingleton (n : ℕ) : Subsingleton (RootPositionClass V 0 n (some 2)) := by
  constructor
  intro a b
  let K := a.val.out
  let L := b.val.out
  have hK : diskShape K=a.val := Quotient.out_eq _
  have hL : diskShape L=b.val := Quotient.out_eq _
  have hp := a.property.2
  have hq := b.property.2
  rw [← hK,diskShape_rootPosition] at hp
  rw [← hL,diskShape_rootPosition] at hq
  obtain ⟨p,hp'⟩ := Equiv.Perm.exists_extending_pair K.order L.order K.injective L.injective
  have hrel : OrderedDisk.Rel K L := by
    refine ⟨p,?_,hp'⟩
    rw [triangle_position_simplex K hp,triangle_position_simplex L hq,map_simplex]
    simp [hp']
  apply Subtype.ext
  rw [← hK,← hL]
  exact Quotient.sound hrel

theorem triangular_position_count_one (hsize : 3 ≤ Nat.card V) :
    Nat.card (RootPositionClass V 0 0 (some 2))=1 := by
  let : Fintype V := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 3)≤Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    simpa using hsize
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hcard
  let x := c 0
  let y := c 1
  let z := c 2
  have hxy : x≠y := fun h => by have hh := congrArg Fin.val (c.injective h); simp at hh
  have hxz : x≠z := fun h => by have hh := congrArg Fin.val (c.injective h); simp at hh
  have hyz : y≠z := fun h => by have hh := congrArg Fin.val (c.injective h); simp at hh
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
  obtain ⟨K,hK,h0,h1,h2⟩ := triangle_order_from_edges hball hxy hxz hyz hB
  have hC : K.interiorCount=0 := by
    unfold OrderedDisk.interiorCount
    rw [hK,vertices_simplex_eq,Set.ncard_coe_finset]
    simp [hxy,hxz,hyz]
  have hpos : rootPosition K=some 2 := by
    apply (rootPosition_some_recognize K 2 (by decide) (by decide)).mpr
    rw [hK,h0,h1,h2]
    exact mem_simplex.mpr ⟨by simp,Subset.rfl⟩
  let : Nonempty (RootPositionClass V 0 0 (some 2)) := ⟨⟨diskShape K,hC,hpos⟩⟩
  let : Subsingleton (RootPositionClass V 0 0 (some 2)) := triangular_position_subsingleton 0
  exact Nat.card_unique

#print axioms triangular_root_is_simplex
#print axioms triangular_position_count_one
end RandomThresholds.PlanarEnumeration

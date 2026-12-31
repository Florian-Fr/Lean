import RandomThresholds.ActualCanonicalRoles
import TopComb.Simplicial.Pullback
import Mathlib.Logic.Equiv.Fintype

open Finset Set Function PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section

namespace RandomThresholds.IrredAmbientStability
open PlanarEnumeration ActualCanonicalRoles

variable {U V : Type} [LinearOrder U] [LinearOrder V] [Finite U] [Finite V]

omit [LinearOrder U] [Finite U] [Finite V] in theorem mapped_vertices (K : PreAbstractSimplicialComplex U) (f : U→V) :
    (K.map f).vertices = f '' K.vertices := by
  ext x
  exact singleton_mem_map_iff

omit [LinearOrder U] [Finite U] [Finite V] in
theorem reflected_missing (K : PreAbstractSimplicialComplex U) (e : U ↪ V)
    (s : Finset U) : MissingTriangle (K.map e) (s.map e) ↔ MissingTriangle K s := by
  unfold MissingTriangle
  rw [Finset.card_map]
  have hB : simplexBoundary (s.map e) ≤ K.map e ↔ simplexBoundary s ≤ K := by
    rw [Finset.map_eq_image,← map_simplexBoundary]
    constructor
    · intro h t ht
      have hm := h (mem_map_iff.mpr ⟨t,ht,rfl⟩)
      exact (image_mem_map_iff e.injective).mp hm
    · intro h t ht
      obtain ⟨a,ha,rfl⟩ := mem_map_iff.mp ht
      exact mem_map_iff.mpr ⟨a,h ha,rfl⟩
  rw [hB]
  have h : s.map e ∈ K.map e ↔ s∈K := by
    rw [Finset.map_eq_image,image_mem_map_iff e.injective]
  rw [h]

omit [Finite V] in theorem irreducible_map (B : IrredBlock U) (e : U ↪ V) :
    ∀ t,¬MissingTriangle (B.sphere.map e) t := by
  intro t ht
  let : Fintype U := Fintype.ofFinite U
  have hsub : t⊆univ.image e := by
    intro v hv
    have hmem : ({v}:Finset V) ∈ simplexBoundary t := by
      apply mem_simplexBoundary.mpr
      refine ⟨by simp,?_⟩
      have hs : ({v}:Finset V)⊆t := singleton_subset_iff.mpr hv
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hs,by intro h; have := ht.1; rw [← h] at this; simp at this⟩
    obtain ⟨u,_,rfl⟩ := singleton_mem_map_iff.mp (ht.2.1 hmem)
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨s,hs⟩ := subset_univ_image_iff.mp hsub
  have hs' : s.map e=t := by rwa [Finset.map_eq_image]
  exact B.irreducible s ((reflected_missing B.sphere e s).mp (hs'.symm ▸ ht))

def mapOrdered (B : OrderedBlock U) (e : U ↪ V) : OrderedBlock V where
  block := ⟨B.block.sphere.map e,B.block.root.map e,B.block.sphere_isSphere.map e e.injective,
    mem_map_iff.mpr ⟨B.block.root,B.block.root_mem,by rw [Finset.map_eq_image]⟩,
    by rw [Finset.card_map,B.block.root_card],irreducible_map B.block e⟩
  order := B.order.map e
  order_length := by simp [B.order_length]
  order_set := by
    change (B.order.map e).toFinset=B.block.root.map e
    ext v
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_map]
    simp only [← B.order_set,List.mem_toFinset]

omit [Finite V] in theorem mapOrdered_weight (B : OrderedBlock U) (e : U ↪ V) :
    (mapOrdered B e).block.weight=B.block.weight := by
  unfold IrredBlock.weight
  change ((B.block.sphere.map e).vertices.ncard-3) = _
  rw [mapped_vertices,Set.ncard_image_of_injective _ e.injective]


omit [Finite U] in theorem shapeOf_weight (B : OrderedBlock U) : shapeWeight (shapeOf B)=B.block.weight := by
  obtain ⟨e,he,_⟩ := shape_has_chart B
  unfold shapeWeight IrredBlock.weight
  rw [← he,mapped_vertices,Set.ncard_image_of_injective _ e.injective]

omit [LinearOrder U] [Finite V] in
theorem map_comap_supported (K : PreAbstractSimplicialComplex V) (e : U ↪ V)
    (h : K.vertices⊆Set.range e) : (K.comap e).map e=K := by
  let : Fintype U := Fintype.ofFinite U
  apply le_antisymm
  · exact map_le_iff_le_comap.mpr le_rfl
  · intro F hF
    have hs : F⊆univ.image e := by
      intro x hx
      obtain ⟨u,rfl⟩ := h (singleton_mem_of_mem hF hx)
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨s,hs⟩ := Finset.subset_univ_image_iff.mp hs
    refine mem_map_iff.mpr ⟨s,?_,hs⟩
    rw [mem_comap,hs]
    exact hF

section Pullback
variable [Nonempty U]

omit [LinearOrder U] [Finite U] [Finite V] in theorem liftOrder_map (B : OrderedBlock V) (e : U ↪ V)
    (h : B.block.sphere.vertices=Set.range e) :
    (B.order.map (Function.invFun e)).map e=B.order := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id B.order]
  apply List.map_congr_left
  intro x hx
  have hx' : x∈B.block.root := by rw [← B.order_set,List.mem_toFinset]; exact hx
  have hv : x∈B.block.sphere.vertices := singleton_mem_of_mem B.block.root_mem hx'
  rw [h] at hv
  obtain ⟨u,rfl⟩ := hv
  exact congrArg e (Function.leftInverse_invFun e.injective u)

def pullbackOrdered (B : OrderedBlock V) (e : U ↪ V)
    (h : B.block.sphere.vertices=Set.range e) : OrderedBlock U := by
  let K := B.block.sphere.comap e
  let l := B.order.map (Function.invFun e)
  have hm : K.map e=B.block.sphere := map_comap_supported _ e h.le
  have ho : l.map e=B.order := liftOrder_map B e h
  have hr : l.toFinset.image e=B.block.root := by
    ext x
    rw [← B.order_set,← ho]
    simp [List.mem_toFinset,List.mem_map,Finset.mem_image]
  have hroot : l.toFinset∈K := by rw [mem_comap,hr]; exact B.block.root_mem
  have hc : l.toFinset.card=3 := by
    rw [← Finset.card_image_of_injective _ e.injective,hr,B.block.root_card]
  have hS : K.IsCombinatorialSphere 2 := (isCombinatorialSphere_map_iff e.injective).mp (hm.symm ▸ B.block.sphere_isSphere)
  have hir : ∀ t,¬MissingTriangle K t := by
    intro t ht
    have he := (reflected_missing K e t).mpr ht
    rw [hm] at he
    exact B.block.irreducible _ he
  exact ⟨⟨K,l.toFinset,hS,hroot,hc,hir⟩,l,by simp [l,B.order_length],rfl⟩

omit [Finite V] in theorem map_pullback_eq (B : OrderedBlock V) (e : U ↪ V)
    (h : B.block.sphere.vertices=Set.range e) : mapOrdered (pullbackOrdered B e h) e = B := by
  let A := mapOrdered (pullbackOrdered B e h) e
  change A=B
  have he : A.block.sphere=B.block.sphere := map_comap_supported _ e h.le
  have ho : A.order=B.order := liftOrder_map B e h
  have hr : A.block.root=B.block.root := by rw [← A.order_set,← B.order_set,ho]
  clear_value A
  cases A with
  | mk a oa ola osa =>
    cases B with
    | mk b ob olb osb =>
      cases a
      cases b
      cases he
      cases hr
      cases ho
      rfl

end Pullback

variable {n : ℕ}

def ambientMap (e : Fin (n+4) ↪ V) (q : FullIrredClass n) :
    {q : OrderedShape V // shapeWeight q=n+1} :=
  ⟨shapeOf (mapOrdered (chosenBlock q) e),by
    rw [shapeOf_weight,mapOrdered_weight]
    exact q.property⟩

omit [Finite V] in theorem ambientMap_injective (e : Fin (n+4) ↪ V) : Injective (ambientMap e) := by
  intro q q' h
  have h' := congrArg Subtype.val h
  obtain ⟨p,hmap,ho⟩ := Quotient.exact h'
  change ((K q).map e).map p = (K q').map e at hmap
  change ((chosenBlock q).order.map e).map p = (chosenBlock q').order.map e at ho
  have hRange : ∀ u,p (e u)∈Set.range e := by
    intro u
    have hu : p (e u)∈(((K q).map e).map p).vertices := by
      rw [mapped_vertices,mapped_vertices,chosen_full_vertices]
      exact ⟨e u,⟨u,trivial,rfl⟩,rfl⟩
    rw [hmap,mapped_vertices,chosen_full_vertices] at hu
    simpa only [Set.image_univ] using hu
  let f : Fin (n+4) → Fin (n+4) := fun u => Function.invFun e (p (e u))
  have hef (u : Fin (n+4)) : e (f u)=p (e u) := by
    obtain ⟨v,hv⟩ := hRange u
    change e (Function.invFun e (p (e u)))=_
    rw [← hv,Function.leftInverse_invFun e.injective v]
  have hf : Injective f := by
    intro u v h
    apply e.injective
    apply p.injective
    rw [← hef,← hef,h]
  let g : Equiv.Perm (Fin (n+4)) := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hmap' : ((K q).map g).map e=(K q').map e := by
    rw [PreAbstractSimplicialComplex.map_map,← hmap,PreAbstractSimplicialComplex.map_map]
    congr 1
    funext u
    exact hef u
  have hmap'' := congrArg (fun L : PreAbstractSimplicialComplex V => L.comap e) hmap'
  rw [comap_map_of_injective e.injective,comap_map_of_injective e.injective] at hmap''
  have ho' : ((chosenBlock q).order.map g).map e=(chosenBlock q').order.map e := by
    rw [List.map_map,← ho,List.map_map]
    congr 1
    funext u
    exact hef u
  have ho'' := congrArg (List.map (Function.invFun e)) ho'
  simp only [List.map_map] at ho''
  have hg : Function.invFun e ∘ e ∘ g=g := by funext u; exact Function.leftInverse_invFun e.injective (g u)
  have he : Function.invFun e ∘ e=id := Function.leftInverse_invFun e.injective |>.comp_eq_id
  rw [hg,he,List.map_id] at ho''
  apply Subtype.ext
  rw [← Quotient.out_eq q.val,← Quotient.out_eq q'.val]
  exact Quotient.sound ⟨g,hmap'',ho''⟩

theorem ambientMap_surjective (e : Fin (n+4) ↪ V) : Surjective (ambientMap e) := by
  intro q
  let B := shapeRepresentative q.val
  have hw : B.block.sphere.vertices.ncard=n+4 := by
    have hh := q.property
    change B.block.sphere.vertices.ncard-3=n+1 at hh
    omega
  have hcard : Nat.card B.block.sphere.vertices=Nat.card (Fin (n+4)) := by
    rw [Nat.card_coe_set_eq,hw,Nat.card_fin]
  let E : Fin (n+4) ≃ B.block.sphere.vertices := (Finite.equivFinOfCardEq (by simpa using hcard)).symm
  let g : Fin (n+4) ↪ V := E.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : B.block.sphere.vertices=Set.range g := by
    ext u
    constructor
    · intro hu
      obtain ⟨v,hv⟩ := E.surjective ⟨u,hu⟩
      exact ⟨v,congrArg Subtype.val hv⟩
    · rintro ⟨v,rfl⟩
      exact (E v).property
  let A := pullbackOrdered B g hg
  have hA : A.block.weight=n+1 := by
    rw [← mapOrdered_weight A g,map_pullback_eq]
    exact q.property
  let q0 : FullIrredClass n := ⟨shapeOf A,by rw [shapeOf_weight]; exact hA⟩
  refine ⟨q0,?_⟩
  apply Subtype.ext
  change shapeOf (mapOrdered (chosenBlock q0) e)=q.val
  rw [← Quotient.out_eq q.val]
  obtain ⟨c,hc,hco⟩ := shape_has_chart A
  change (chosenBlock q0).block.sphere.map c = A.block.sphere at hc
  change (chosenBlock q0).order.map c = A.order at hco
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair e (g ∘ c) e.injective (g.injective.comp c.injective)
  apply Quotient.sound
  refine ⟨p,?_,?_⟩
  · change (((chosenBlock q0).block.sphere.map e).map p)=B.block.sphere
    rw [PreAbstractSimplicialComplex.map_map,show (p ∘ e : Fin (n+4)→V)=g ∘ c from funext hp,
      ← PreAbstractSimplicialComplex.map_map,hc]
    exact map_comap_supported _ g hg.le
  · change ((chosenBlock q0).order.map e).map p=B.order
    rw [List.map_map,show (p ∘ e : Fin (n+4)→V)=g ∘ c from funext hp,← List.map_map,hco]
    exact liftOrder_map B g hg

theorem stable_count (k : ℕ) (hk : 0<k) (hV : k+3≤Nat.card V) :
    Nat.card {q : OrderedShape V // shapeWeight q=k} = Nat.card (FullIrredClass (k-1)) := by
  let : Fintype V := Fintype.ofFinite V
  have hh : Fintype.card (Fin (k-1+4))≤Fintype.card V := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    omega
  let e : Fin (k-1+4) ↪ V := Classical.choice (Function.Embedding.nonempty_of_card_le hh)
  have h := Nat.card_congr (Equiv.ofBijective (ambientMap e)
    ⟨ambientMap_injective e,ambientMap_surjective e⟩)
  have hk' : k-1+1=k := by omega
  simpa only [hk'] using h.symm

end RandomThresholds.IrredAmbientStability

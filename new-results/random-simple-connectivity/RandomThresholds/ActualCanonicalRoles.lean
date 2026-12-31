import RandomThresholds.SpherePlanarity
import RandomThresholds.CanonicalWitnessTypes
import RandomThresholds.ActualCatalogueRoles
import RandomThresholds.PlanarEnumerationRigid
import RandomThresholds.PlanarEnumerationShape
import RandomThresholds.FusySupercritical

open Finset Set Function TopComb PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.ActualCanonicalRoles
open ActualWitnessPaths WitnessTransport WitnessCounting AugmentedWitness CanonicalWitnessTypes
open ActualSphereGraph PlanarEnumeration

theorem poleAdj_of_color {D D' : DiskType} (b : Bool) (u : Role D) (v : Role D')
    (h : roleColor u = roleColor v) : poleAdj b u ↔ poleAdj b v := by
  rcases u with u|(u|(u|u)) <;> rcases v with v|(v|(v|v)) <;>
    simp_all [roleColor,poleAdj]

def augmentColorIso {D D' : DiskType} {J : SimpleGraph (Role D)} {J' : SimpleGraph (Role D')}
    (e : Role D ≃ Role D') (h : ∀ x y,J'.Adj (e x) (e y) ↔ J.Adj x y)
    (hc : ∀ x,roleColor (e x)=roleColor x) : augmented J ≃g augmented J' where
  toEquiv := Equiv.sumCongr (Equiv.refl Bool) e
  map_rel_iff' := by
    intro u v
    rcases u with u|u <;> rcases v with v|v
    · rfl
    · exact poleAdj_of_color _ _ _ (hc v)
    · exact poleAdj_of_color _ _ _ (hc u)
    · exact h u v

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

omit [Fintype U] [Fintype V] in
/-- An isomorphism of sphere graphs transports every face when the
    target sphere has no missing triangle. -/
theorem graphIso_map_faces {K : PreAbstractSimplicialComplex U}
    {L : PreAbstractSimplicialComplex V} (hK : K.IsPure 2)
    (htri : ∀ T : Finset V,T.card=3 →
      (∀ a∈T,∀ b∈T,({a,b}:Finset V)∈L) → T∈L)
    (e : sphereGraph K ≃g sphereGraph L) (F : Finset U) (hF : F∈K) :
    F.map e.toEquiv.toEmbedding ∈ L := by
  obtain ⟨T,hT,hsub,hTc⟩ := isPure_iff.mp hK _ hF
  have ht : T.map e.toEquiv.toEmbedding ∈ L := by
    apply htri _ (by simpa using hTc)
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
    by_cases huv : u=v
    · subst v
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(T.erase u).card by rw [Finset.card_erase_of_mem hu,hTc]; norm_num)
      have hwp := Finset.mem_erase.mp hw
      have hp : ({u,w}:Finset U)∈K :=
        (K.isRelLowerSet_faces hT).2 (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hwp.2)) (by simp)
      have he := oneSkeleton_adj.mp (e.map_rel_iff.mpr (oneSkeleton_adj.mpr ⟨hwp.1.symm,hp⟩))
      exact (L.isRelLowerSet_faces he.2).2 (by simp) (by simp)
    · have hp : ({u,v}:Finset U)∈K :=
        (K.isRelLowerSet_faces hT).2 (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (by simp)
      exact (oneSkeleton_adj.mp (e.map_rel_iff.mpr (oneSkeleton_adj.mpr ⟨huv,hp⟩))).2
  exact (L.isRelLowerSet_faces ht).2 (Finset.map_subset_map.mpr hsub) (by
    exact (K.isRelLowerSet_faces hF).1.map)


omit [Fintype U] [Fintype V] in theorem graphIso_map_eq {K : PreAbstractSimplicialComplex U}
    {L : PreAbstractSimplicialComplex V} (hK : K.IsPure 2) (hL : L.IsPure 2)
    (hKtri : ∀ T : Finset U,T.card=3 →
      (∀ a∈T,∀ b∈T,({a,b}:Finset U)∈K) → T∈K)
    (hLtri : ∀ T : Finset V,T.card=3 →
      (∀ a∈T,∀ b∈T,({a,b}:Finset V)∈L) → T∈L)
    (e : sphereGraph K ≃g sphereGraph L) : K.map e = L := by
  apply le_antisymm
  · intro F hF
    obtain ⟨T,hT,he⟩ := mem_map_iff.mp hF
    rw [← he]
    change Finset.image (fun u => e.toEmbedding u) T ∈ L
    have heq : Finset.image (fun u => e.toEmbedding u) T = T.map e.toEquiv.toEmbedding := by
      ext x
      simp only [Finset.mem_image,Finset.mem_map]
      rfl
    rw [heq]
    exact graphIso_map_faces hK hLtri e T hT
  · intro F hF
    apply mem_map_iff.mpr
    refine ⟨F.map e.symm.toEquiv.toEmbedding,graphIso_map_faces hL hKtri e.symm F hF,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      change e (e.symm z) ∈ F
      simpa only [e.apply_symm_apply] using hz
    · intro hx
      exact Finset.mem_image.mpr ⟨e.symm x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,e.apply_symm_apply x⟩


/-- Actual irreducible sphere classes, with ordered root triangle and
exactly n+4 vertices. Their coefficient index in the irreducible
series is n+1. -/
abbrev FullIrredClass (n : ℕ) :=
  {q : OrderedShape (Fin (n+4)) // shapeWeight q = n+1}

def chosenBlock {n : ℕ} (q : FullIrredClass n) := shapeRepresentative q.val

theorem chosen_full_vertices {n : ℕ} (q : FullIrredClass n) :
    (chosenBlock q).block.sphere.vertices = Set.univ := by
  have hw := q.property
  change (chosenBlock q).block.sphere.vertices.ncard - 3 = n+1 at hw
  have hn : (chosenBlock q).block.sphere.vertices.ncard=n+4 := by omega
  exact (Set.eq_univ_iff_ncard _).2 (by simpa using hn)

def rootOrder {n : ℕ} (q : FullIrredClass n) (i : Fin 3) : Fin (n+4) :=
  (chosenBlock q).order.get (Fin.cast (chosenBlock q).order_length.symm i)

theorem rootOrder_injective {n : ℕ} (q : FullIrredClass n) : Injective (rootOrder q) := by
  have hB := (chosenBlock q).order_length
  have hcard := (chosenBlock q).block.root_card
  have hn : (chosenBlock q).order.Nodup := List.nodup_iff_length_dedup_eq.mpr
    (by rw [← List.card_toFinset,(chosenBlock q).order_set,hcard,hB])
  intro i j h
  have he := (List.Nodup.get_inj_iff hn).mp h
  exact Fin.cast_injective _ he

theorem rootOrder_finset {n : ℕ} (q : FullIrredClass n) :
    ({rootOrder q 0,rootOrder q 1,rootOrder q 2}:Finset _) = (chosenBlock q).block.root := by
  rw [← (chosenBlock q).order_set]
  ext x
  constructor
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
  · intro hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    let j : Fin 3 := Fin.cast (chosenBlock q).order_length i
    have hj : rootOrder q j=x := hi
    have hjc : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hjc with h|h|h <;> simp [h,← hj]

theorem noMissing_triangle {V : Type} [LinearOrder V]
    (K : IrredBlock V) (T : Finset V) (hTc : T.card=3)
    (hpair : ∀ a∈T,∀ b∈T,({a,b}:Finset V)∈K.sphere) : T∈K.sphere := by
  by_contra h
  apply K.irreducible T
  refine ⟨hTc,?_,h⟩
  intro F hF
  obtain ⟨hne,hsub⟩ := mem_simplexBoundary.mp hF
  have hcard := Finset.card_lt_card hsub
  have hFpos := hne.card_pos
  have hF2 : F.card=1 ∨ F.card=2 := by omega
  rcases hF2 with h1|h2
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
    change ({a}:Finset V) ∈ K.sphere
    simpa using hpair a (hsub.subset (by simp)) a (hsub.subset (by simp))
  · obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp h2
    subst F
    exact hpair a (hsub.subset (by simp)) b (hsub.subset (by simp))


open TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

theorem root_common_count {V : Type} [LinearOrder V] [Finite V]
    (B : IrredBlock V) {r x z : V} (hrx : r≠x) (hrz : r≠z) (hxz : x≠z)
    (hroot : ({r,x,z}:Finset V)∈B.sphere) :
    ∃ w, Distinct4 r x z w ∧ ({r,x,w}:Finset V)∈B.sphere ∧
      ∀ u, (sphereGraph B.sphere).Adj r u → (sphereGraph B.sphere).Adj x u → u=z ∨ u=w := by
  let K := B.sphere
  have hridge : ({r,x}:Finset V)∈K := (K.isRelLowerSet_faces hroot).2 (by simp) (by simp)
  have hL : ({r,x,z}:Finset V)∈K.incidentFacets 2 {r,x} :=
    mem_incidentFacets_iff.mpr ⟨hroot,by simp,by simp [hrx,hrz,hxz]⟩
  have hinc := (isClosedWeakPseudomanifold_iff_encard.mp B.sphere_isSphere.isClosedWeakPseudomanifold).2
    {r,x} (isRidge_iff.mpr ⟨hridge,Finset.card_pair hrx⟩)
  obtain ⟨A,C,hAC,hEq⟩ := Set.encard_eq_two.mp hinc
  change K.incidentFacets 2 {r,x} = {A,C} at hEq
  have hL' : ({r,x,z}:Finset V)=A ∨ ({r,x,z}:Finset V)=C := by rw [hEq] at hL; exact Set.mem_insert_iff.mp hL |>.imp_right Set.mem_singleton_iff.mp
  have hother : ∃ F∈K.incidentFacets 2 {r,x}, F≠{r,x,z} ∧
      K.incidentFacets 2 {r,x} = {({r,x,z}:Finset V),F} := by
    rcases hL' with h|h
    · refine ⟨C,by rw [hEq]; exact Set.mem_insert_of_mem _ rfl,by rw [h]; exact hAC.symm,?_⟩
      rw [h,hEq]
    · refine ⟨A,by rw [hEq]; exact Set.mem_insert _ _,by rwa [h],?_⟩
      rw [h,hEq,Set.pair_comm]
  obtain ⟨F,hF,hFne,hFinc⟩ := hother
  obtain ⟨hFK,hsub,hFc⟩ := mem_incidentFacets_iff.mp hF
  have hd : (F \ {r,x}).card=1 := by
    rw [card_sdiff_of_subset hsub,card_pair hrx,hFc]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hd
  have hwF : w∈F := (Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
  have hwrx : w∉({r,x}:Finset V) := (Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
  have hwr : w≠r := fun h => hwrx (by simp [h])
  have hwx : w≠x := fun h => hwrx (by simp [h])
  have hFEq : ({r,x,w}:Finset V)=F := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (hsub (by simp))
        (Finset.insert_subset (hsub (by simp)) (Finset.singleton_subset_iff.mpr hwF))
    · rw [hFc]
      simp [hrx,hwr.symm,hwx.symm]
  have hwz : w≠z := fun h => hFne (hFEq.symm.trans (by rw [h]))
  refine ⟨w,⟨hrx,hrz,hwr.symm,hxz,hwx.symm,hwz.symm⟩,hFEq.symm ▸ hFK,?_⟩
  intro u hu hv
  have hur := hu.ne.symm
  have hux := hv.ne.symm
  have huT : ({r,x,u}:Finset V)∈K := by
    apply noMissing_triangle B _ (by simp [hrx,hur.symm,hux.symm])
    intro a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    have hru := (oneSkeleton_adj.mp hu).2
    have hxu := (oneSkeleton_adj.mp hv).2
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact (K.isRelLowerSet_faces hridge).2 (by simp) (by simp)
    · exact hridge
    · exact hru
    · simpa [Finset.pair_comm] using hridge
    · exact (K.isRelLowerSet_faces hridge).2 (by simp) (by simp)
    · exact hxu
    · simpa [Finset.pair_comm] using hru
    · simpa [Finset.pair_comm] using hxu
    · exact (K.isRelLowerSet_faces hru).2 (by simp) (by simp)
  have huI : ({r,x,u}:Finset V)∈K.incidentFacets 2 {r,x} :=
    mem_incidentFacets_iff.mpr ⟨huT,by simp,by simp [hrx,hur.symm,hux.symm]⟩
  rw [hFinc,← hFEq] at huI
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at huI
  rcases huI with h|h
  · left
    have hm : u∈({r,x,z}:Finset V) := h ▸ (by simp)
    simpa [hur,hux] using hm
  · right
    have hm : u∈({r,x,w}:Finset V) := h ▸ (by simp)
    simpa [hur,hux] using hm


section ActualBlock
variable {n : ℕ} (q : FullIrredClass n)

abbrev r := rootOrder q 0
abbrev x := rootOrder q 1
abbrev z := rootOrder q 2
abbrev K := (chosenBlock q).block.sphere
abbrev P := sphereGraph (K q)

theorem chosenRootFace : ({r q,x q,z q}:Finset _)∈K q := by
  rw [rootOrder_finset]
  exact (chosenBlock q).block.root_mem

theorem rootCommonExists : ∃ w, Distinct4 (r q) (x q) (z q) w ∧
    ({r q,x q,w}:Finset _)∈K q ∧
    ∀ u, (P q).Adj (r q) u → (P q).Adj (x q) u → u=z q ∨ u=w :=
  root_common_count (chosenBlock q).block
    (fun h => by have := rootOrder_injective q h; omega)
    (fun h => by have := rootOrder_injective q h; omega)
    (fun h => by have := rootOrder_injective q h; omega)
    (chosenRootFace q)

def w := Classical.choose (rootCommonExists q)

theorem distinctRoots : Distinct4 (r q) (x q) (z q) (w q) :=
  (Classical.choose_spec (rootCommonExists q)).1

theorem chosenOtherFace : ({r q,x q,w q}:Finset _)∈K q :=
  (Classical.choose_spec (rootCommonExists q)).2.1

theorem actualPoleData : PoleRoleData (P q) (r q) (x q) (z q) (w q) := by
  have h4 := distinctRoots q
  refine ⟨?_,?_,?_,?_,?_,h4.zw,(Classical.choose_spec (rootCommonExists q)).2.2⟩
  · exact oneSkeleton_adj.mpr ⟨h4.vx,((K q).isRelLowerSet_faces (chosenRootFace q)).2 (by simp) (by simp)⟩
  · exact oneSkeleton_adj.mpr ⟨h4.vz,((K q).isRelLowerSet_faces (chosenRootFace q)).2 (by simp) (by simp)⟩
  · exact oneSkeleton_adj.mpr ⟨h4.xz,((K q).isRelLowerSet_faces (chosenRootFace q)).2 (by simp) (by simp)⟩
  · exact oneSkeleton_adj.mpr ⟨h4.vw,((K q).isRelLowerSet_faces (chosenOtherFace q)).2 (by simp) (by simp)⟩
  · exact oneSkeleton_adj.mpr ⟨h4.xw,((K q).isRelLowerSet_faces (chosenOtherFace q)).2 (by simp) (by simp)⟩

def actualCap : DiagonalSphere (r q) (x q) (z q) (w q) :=
  ⟨K q,(chosenBlock q).block.sphere_isSphere,chosenRootFace q,chosenOtherFace q⟩

abbrev actualType := graphDiskType (P q) (r q) (x q)

theorem actualType_interior : (actualType q).interior=n := by
  have hc := Fintype.card_congr (actualAugmentedEquiv (actualPoleData q))
  change Fintype.card (Bool ⊕ Role (actualType q))=Fintype.card (Fin (n+4)) at hc
  simp [Role] at hc
  unfold DiskType.interior
  omega

theorem chosenSingleton (v : Fin (n+4)) : ({v}:Finset _)∈K q := by
  have h : v∈(K q).vertices := by rw [chosen_full_vertices]; trivial
  exact h

theorem augmented_planar : IsPlanarGraph (augmented (actualRoleGraph (actualPoleData q))) :=
  (SpherePlanarity.sphereGraph_planar (K q) (chosenSingleton q)
    (chosenBlock q).block.sphere_isSphere _ (chosenRootFace q) (left_card (distinctRoots q))).of_hom
      (actualAugmentedIso (actualPoleData q)).toHom (actualAugmentedIso (actualPoleData q)).injective

theorem augmented_four_connected (hn : 0<n) :
    (augmented (actualRoleGraph (actualPoleData q))).IsVertexConnected 4 :=
  (actualAugmentedIso (actualPoleData q)).isVertexConnected_iff.mp
    (sphereGraph_four_connected (K q) (chosenSingleton q) (chosenBlock q).block.sphere_isSphere
      (by simp; omega) (noMissing_triangle (chosenBlock q).block))

theorem augmented_Euler :
    (augmented (actualRoleGraph (actualPoleData q))).edgeSet.ncard+6 =
      3*Fintype.card (Bool ⊕ Role (actualType q)) := by
  rw [iso_edge_ncard (actualAugmentedIso (actualPoleData q)),
    Fintype.card_congr (actualAugmentedEquiv (actualPoleData q))]
  exact sphereGraph_Euler (K q) (chosenSingleton q) (chosenBlock q).block.sphere_isSphere

def actualBalanced (hn : 0<n) : BalancedTemplate (actualType q) :=
  balancedOfCap (actualRoleGraph (actualPoleData q)) (augmented_planar q)
    (augmented_four_connected q hn) (augmented_Euler q) (by
      have hh := actualType_interior q
      unfold DiskType.interior at hh
      have hh' : 0<(actualType q).a ∨ 0<(actualType q).b ∨ 0<(actualType q).d := by omega
      rcases hh' with h|h|h
      · exact ⟨Sum.inr (Sum.inl ⟨0,h⟩),⟨Sum.inl ⟨0,h⟩,rfl⟩⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨0,h⟩)),⟨Sum.inr (Sum.inl ⟨0,h⟩),rfl⟩⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨0,h⟩)),⟨Sum.inr (Sum.inr ⟨0,h⟩),rfl⟩⟩)


theorem actualBalanced_graph (hn : 0<n) :
    (actualBalanced q hn).block.graph = actualRoleGraph (actualPoleData q) := rfl

theorem actualBalanced_sound (hn : 0<n) :
    DiskTemplateSound (actualBalanced q hn).toTemplate := by
  let D := deleteDiagonal (distinctRoots q) (actualCap q)
  have heP : ∀ a b : Fin (n+4),a≠b → ({a,b}:Finset _)∈D.disk → (P q).Adj a b := by
    intro a b hab he
    obtain ⟨hne,F,hF,_,_,hsub⟩ := mem_sdiffFacets_iff.mp he
    exact oneSkeleton_adj.mpr ⟨hab,((K q).isRelLowerSet_faces hF).2 hsub hne⟩
  intro m G R X f hne hf hs hl hr ht
  exact balanced_actual_quadrangle_sound (actualPoleData q) D (distinctRoots q)
    heP (actualBalanced q hn) (actualBalanced_graph q hn) G R X f hne hf hs hl hr ht


end ActualBlock

abbrev PrefixClasses (N : ℕ) := Σ i : Fin N,FullIrredClass (i.val+1)

def prefixType {N : ℕ} (h : PrefixClasses N) : DiskType := actualType h.2

def prefixBalanced {N : ℕ} (h : PrefixClasses N) : BalancedTemplate (prefixType h) :=
  actualBalanced h.2 (by omega)

theorem prefixSound {N : ℕ} (h : PrefixClasses N) :
    DiskTemplateSound (prefixBalanced h).toTemplate := by
  intro m G R X f hne hf hs hl hr ht
  exact actualBalanced_sound h.2 (by omega) G R X f hne hf hs hl hr ht

theorem prefixCanonical (N : ℕ) : CanonicalTypes (@prefixType N) (@prefixBalanced N) := by
  rintro ⟨i,q⟩ ⟨j,q'⟩ e he hstate hcolor
  have hc := Fintype.card_congr e
  change Fintype.card (Role (actualType q)) = Fintype.card (Role (actualType q')) at hc
  simp [Role] at hc
  have hsize := actualType_interior q
  have hsize' := actualType_interior q'
  unfold DiskType.interior at hsize hsize'
  have hij : i=j := Fin.ext (by omega)
  subst j
  let f := (actualAugmentedIso (actualPoleData q)).symm.trans
      ((augmentColorIso e he hcolor).trans (actualAugmentedIso (actualPoleData q')))
  have hF (u : Bool ⊕ Role (actualType q)) :
      f (actualAugmentedEquiv (actualPoleData q) u) =
        actualAugmentedEquiv (actualPoleData q') (Equiv.sumCongr (Equiv.refl Bool) e u) := by
    change actualAugmentedEquiv (actualPoleData q')
      (Equiv.sumCongr (Equiv.refl Bool) e
      ((actualAugmentedEquiv (actualPoleData q)).symm
        (actualAugmentedEquiv (actualPoleData q) u))) = _
    rw [Equiv.symm_apply_apply]
  have hr : f (r q) = r q' := hF (Sum.inl false)
  have hx : f (x q) = x q' := hF (Sum.inl true)
  have hz : f (z q) = z q' := by
    have hh := hF (Sum.inr (Sum.inl 0))
    change f (z q) = actualAugmentedEquiv (actualPoleData q') (Sum.inr (e (Sum.inl 0))) at hh
    rw [hstate 0] at hh
    exact hh
  have hmap : (K q).map f = K q' :=
    graphIso_map_eq (chosenBlock q).block.sphere_isSphere.isPure
      (chosenBlock q').block.sphere_isSphere.isPure
      (noMissing_triangle (chosenBlock q).block) (noMissing_triangle (chosenBlock q').block) f
  have hOrder : (chosenBlock q).order.map f = (chosenBlock q').order := by
    apply List.ext_get (by simp [(chosenBlock q).order_length,(chosenBlock q').order_length])
    intro t ht ht'
    have ht3 : t<3 := by simpa [(chosenBlock q').order_length] using ht'
    let k : Fin 3 := ⟨t,ht3⟩
    have hroot : f (rootOrder q k) = rootOrder q' k := by
      have hk : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases hk with h|h|h
      · rw [h]; exact hr
      · rw [h]; exact hx
      · rw [h]; exact hz
    change (List.map (⇑f) (chosenBlock q).order)[t] = (chosenBlock q').order[t]
    rw [List.getElem_map]
    exact hroot
  have hq : q=q' := by
    apply Subtype.ext
    rw [← Quotient.out_eq q.val,← Quotient.out_eq q'.val]
    exact Quotient.sound ⟨f.toEquiv,hmap,hOrder⟩
  subst q'
  refine ⟨rfl,?_⟩
  intro u
  have hfix : ∀ v ∈ (chosenBlock q).block.root,f v=v := by
    rw [← rootOrder_finset]
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact hr
    · exact hx
    · exact hz
  have hf := sphere_aut_rigid_root_triangle (chosenBlock q).block.sphere_isSphere f.toEquiv
    (graphIso_map_faces (chosenBlock q).block.sphere_isSphere.isPure
      (noMissing_triangle (chosenBlock q).block) f)
    ⟨(chosenBlock q).block.root_mem,(chosenBlock q).block.root_card⟩ hfix
  have hfu := hf (actualAugmentedEquiv (actualPoleData q) (Sum.inr u))
    (by rw [chosen_full_vertices]; trivial)
  have hfu' := hF (Sum.inr u)
  change f (actualAugmentedEquiv (actualPoleData q) (Sum.inr u)) =
    actualAugmentedEquiv (actualPoleData q) (Sum.inr (e u)) at hfu'
  exact Sum.inr.inj ((actualAugmentedEquiv (actualPoleData q)).injective (hfu'.symm.trans hfu))


/-- The sharp flag upper bound now requires only the exact generating
series identity for the actual finite irreducible rooted sphere classes. -/
theorem catalogue_of_exact_series
    (hformula : ∀ t : ℝ,0<t → t<1/2 →
      Pruning.rootSeries (fun n => (Nat.card (FullIrredClass n):ℝ)) (Pruning.fuseZ t) =
        Pruning.fuseC t) : FlagSupercriticalCatalogue := by
  let : ∀ n,Fintype (FullIrredClass n) := fun _ => Fintype.ofFinite _
  intro c hc hc1
  have hr : 4/27<c^3 := by
    rw [← flagCritical_cube]
    exact pow_lt_pow_left₀ hc flagCritical_pos.le (by decide)
  have hF : ∀ t : ℝ,0<t → t<1/2 →
      Pruning.rootSeries (fun n => (Fintype.card (FullIrredClass n):ℝ)) (Pruning.fuseZ t) =
        Pruning.fuseC t := by
    intro t h0 h1
    simpa only [Nat.card_eq_fintype_card] using hformula t h0 h1
  obtain ⟨N,hN⟩ := FusySupercritical.finite_typed_lambda_gt_one FullIrredClass
    (fun _ q => actualType q) (fun _ q => actualType_interior q) hF hr
  refine ⟨PrefixClasses N,inferInstance,prefixType,prefixBalanced,prefixCanonical N,?_,hN⟩
  intro q m G R X f hne hf hs hl hr ht
  exact prefixSound q G R X f hne hf hs hl hr ht

end RandomThresholds.ActualCanonicalRoles

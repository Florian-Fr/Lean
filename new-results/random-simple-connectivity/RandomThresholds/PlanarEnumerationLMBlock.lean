import RandomThresholds.PlanarEnumerationLMClassBalance
import RandomThresholds.LMWitnessForest
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section

variable {k : ℕ} (t : LMType k)
def lmRoleRoot : Set (Option (Fin (k+3))) := {some ((lmTypeDisk t).order 1),some ((lmTypeDisk t).order 2)}
def lmRoleInterior : Set (Option (Fin (k+3))) :=
  some '' {v | v∉triangleRoot (lmTypeDisk t)}
def lmRolePole : Option (Fin (k+3)) := some ((lmTypeDisk t).order 0)
def lmRoleTests : Set (Finset (Option (Fin (k+3)))) := ↑(lmDiskFaces (lmTypeDisk t))

theorem lmRole_root_card : (lmRoleRoot t).ncard=2 := by
  rw [lmRoleRoot,Set.ncard_pair]
  exact fun h => (lmTypeDisk t).injective.ne (by decide : (1:Fin 3)≠2) (Option.some.inj h)

theorem lmRole_root_poles : none∉lmRoleRoot t ∧ lmRolePole t∉lmRoleRoot t := by
  simp [lmRoleRoot,lmRolePole,(lmTypeDisk t).injective.ne (by decide : (0:Fin 3)≠1),
    (lmTypeDisk t).injective.ne (by decide : (0:Fin 3)≠2)]

theorem lmRole_interior_poles : none∉lmRoleInterior t ∧ lmRolePole t∉lmRoleInterior t := by
  simp [lmRoleInterior,lmRolePole,triangleRoot]

theorem lmRole_disjoint : Disjoint (lmRoleInterior t) (lmRoleRoot t) := by
  apply Set.disjoint_left.mpr
  rintro a ⟨v,hv,rfl⟩ ha
  have hv' := hv
  change v∉triangleRoot (lmTypeDisk t) at hv'
  apply hv'
  simp only [lmRoleRoot,Set.mem_insert_iff,Set.mem_singleton_iff,Option.some.injEq] at ha
  rcases ha with rfl|rfl <;> simp [triangleRoot]

theorem lmRole_coverage (a : Option (Fin (k+3))) :
    a∈lmRoleRoot t∪lmRoleInterior t ↔ a≠none ∧ a≠lmRolePole t := by
  constructor
  · rintro (hr|hi)
    · exact ⟨fun h => (lmRole_root_poles t).1 (h ▸ hr),fun h => (lmRole_root_poles t).2 (h ▸ hr)⟩
    · exact ⟨fun h => (lmRole_interior_poles t).1 (h ▸ hi),fun h => (lmRole_interior_poles t).2 (h ▸ hi)⟩
  · intro h
    cases a with
    | none => exact (h.1 rfl).elim
    | some v =>
      by_cases hv : v∈triangleRoot (lmTypeDisk t)
      · left
        simp only [triangleRoot,mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl|rfl
        · exact (h.2 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inr ⟨v,hv,rfl⟩

theorem lmRole_interior_card : (lmRoleInterior t).ncard=k := by
  rw [lmRoleInterior,Set.ncard_image_of_injective _ (Option.some_injective _)]
  have h : {v : Fin (k+3) | v∉triangleRoot (lmTypeDisk t)}=(↑(triangleRoot (lmTypeDisk t)):Set (Fin (k+3)))ᶜ := rfl
  rw [h,Set.ncard_compl,Set.ncard_coe_finset,triangleRoot_card,Nat.card_fin]
  omega

theorem lmRole_total_card : (lmRoleRoot t∪lmRoleInterior t).ncard=k+2 := by
  rw [Set.ncard_union_eq (lmRole_disjoint t).symm,lmRole_root_card,lmRole_interior_card]
  omega

theorem lmRole_test_card (f : Finset (Option (Fin (k+3)))) (hf : f∈lmRoleTests t) : f.card=3 := by
  change f∈lmDiskFaces (lmTypeDisk t) at hf
  rcases mem_insert.mp hf with rfl|hf
  · exact lmPoleFace_card ((lmTypeDisk t).injective.ne (by decide : (1:Fin 3)≠2))
  · obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    rw [card_image_of_injective _ (Option.some_injective _)]
    exact ((mem_sphereTriangles _ _).mp hg).2

theorem lmRole_pole_test :
    (↑(lmPoleFace ((lmTypeDisk t).order 1) ((lmTypeDisk t).order 2)):Set (Option (Fin (k+3))))=
      insert none (lmRoleRoot t) := by simp [lmPoleFace,lmRoleRoot]

theorem lmRole_only_pole (f : Finset (Option (Fin (k+3)))) (hf : f∈lmRoleTests t) (hn : none∈f) :
    (↑f:Set (Option (Fin (k+3))))=insert none (lmRoleRoot t) := by
  change f∈lmDiskFaces (lmTypeDisk t) at hf
  rcases mem_insert.mp hf with rfl|hf
  · exact lmRole_pole_test t
  · obtain ⟨g,_,rfl⟩ := mem_image.mp hf
    obtain ⟨v,_,he⟩:=mem_image.mp hn
    cases he


theorem lmRole_tests_card : (lmRoleTests t).ncard=2*((lmRoleRoot t∪lmRoleInterior t).ncard-1) := by
  rw [lmRoleTests,Set.ncard_coe_finset,lmType_test_card,lmRole_total_card]
  omega

theorem lmRole_other_test (f : Finset (Option (Fin (k+3)))) (hf : f∈lmRoleTests t) (hn : none∉f) :
    (∃ a∈lmRoleInterior t,a∈f) ∨
    (lmRoleInterior t=∅ ∧ (↑f:Set (Option (Fin (k+3))))=insert (lmRolePole t) (lmRoleRoot t)) := by
  change f∈lmDiskFaces (lmTypeDisk t) at hf
  obtain ⟨g,hg,rfl⟩:=mem_image.mp ((mem_insert.mp hf).resolve_left (fun h=>hn (h.symm ▸ (by simp [lmPoleFace]))))
  have hG := (mem_sphereTriangles _ _).mp hg
  by_cases hk : k=0
  · subst k
    right
    have he := lmRole_interior_card t
    rw [Set.ncard_eq_zero] at he
    refine ⟨he,?_⟩
    rw [lmType_zero_facets] at hg
    obtain rfl := mem_singleton.mp hg
    simp [triangleRoot,lmRolePole,lmRoleRoot]
  · left
    have hnG : g≠triangleRoot (lmTypeDisk t) :=
      fun h => triangle_root_absent _ (by rw [lmTypeDisk_weight];omega) (h ▸ hG.1)
    obtain ⟨v,hv,hvr⟩ := noncap_has_interior (triangleRoot_card _) hG.2 hnG
    exact ⟨some v,⟨v,hvr,rfl⟩,mem_image_of_mem _ hv⟩

theorem lmRole_strict (u : Option (Fin (k+3))) (hu : u∈lmRoleRoot t)
    (L : Set (Option (Fin (k+3)))) (hL : L⊆lmRoleRoot t∪lmRoleInterior t) (huL : u∈L)
    (T : Set (Finset (Option (Fin (k+3))))) (hT : T⊆lmRoleTests t)
    (hTL : ∀ f∈T,∀ a∈f,a≠none→a≠lmRolePole t→a∈L) :
    T.ncard≤2*(L.ncard-1) ∧
      (T.ncard=2*(L.ncard-1) → (L={u} ∧ T=∅) ∨ (L=lmRoleRoot t∪lmRoleInterior t ∧ T=lmRoleTests t)) := by
  let D := lmTypeDisk t
  let W : Finset (Option (Fin (k+3))) := insert none (insert (lmRolePole t) L.toFinset)
  have hn : none∉L.toFinset := fun h => ((lmRole_coverage t none).mp (hL (Set.mem_toFinset.mp h))).1 rfl
  have hp : lmRolePole t∉L.toFinset := fun h => ((lmRole_coverage t _).mp (hL (Set.mem_toFinset.mp h))).2 rfl
  have hpn : none≠lmRolePole t := by simp [lmRolePole]
  have hW : W.card=L.ncard+2 := by
    unfold W
    rw [card_insert_of_notMem (by simp [hpn,hn]),card_insert_of_notMem hp,Set.ncard_eq_toFinset_card']
  have htest : T.toFinset⊆lmDiskFaces D := fun f hf=>hT (Set.mem_toFinset.mp hf)
  have hsub (f : Finset (Option (Fin (k+3)))) (hf : f∈T.toFinset) : f⊆W := by
    intro a ha
    by_cases ha' : a=none
    · exact mem_insert.mpr (Or.inl ha')
    by_cases ha'' : a=lmRolePole t
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl ha'')))
    exact mem_insert_of_mem (mem_insert_of_mem (Set.mem_toFinset.mpr (hTL f (Set.mem_toFinset.mp hf) a ha ha' ha'')))
  have huW : u∈W := mem_insert_of_mem (mem_insert_of_mem (Set.mem_toFinset.mpr huL))
  have hb : T.toFinset.card≤2*(W.card-3) ∧ (T.toFinset.card=2*(W.card-3)→
    (W={lmRolePole t,none,u}∧T.toFinset=∅) ∨ (W=univ∧T.toFinset=lmDiskFaces D)) := by
    rcases hu with rfl|rfl
    · exact lmType_test_strict t W (by simp [W,lmRolePole]) (by simp [W]) huW _ htest hsub
    · by_cases hk : k=0
      · subst k
        -- Every one of the two bare tests contains both ordered states.
        by_cases hz : some (D.order 1)∈W
        · have hfull : W=univ := by
            apply eq_of_subset_of_card_le (subset_univ _)
            have hR : ({some (D.order 0),none,some (D.order 1),some (D.order 2)}:Finset _)⊆W :=
              insert_subset_iff.mpr ⟨by simp [W,lmRolePole,D],insert_subset_iff.mpr ⟨by simp [W],insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr huW⟩⟩⟩
            have hh := card_le_card hR
            simp [(D.injective.ne (by decide : (0:Fin 3)≠1)),(D.injective.ne (by decide : (0:Fin 3)≠2)),(D.injective.ne (by decide : (1:Fin 3)≠2))] at hh
            simp
            omega
          have hh := card_le_card htest
          rw [lmType_test_card] at hh
          refine ⟨by rw [hfull,card_univ];simpa using hh,fun he=>Or.inr ⟨hfull,eq_of_subset_of_card_le htest ?_⟩⟩
          rw [hfull,card_univ] at he
          rw [lmType_test_card]
          simpa using he.ge
        · have hT0 : T.toFinset=∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro f hf
            have hm := htest hf
            rw [lmType_zero_tests] at hm
            apply hz (hsub f hf ?_)
            rcases mem_insert.mp hm with rfl|hm
            · simp [lmPoleFace,D]
            · obtain rfl := mem_singleton.mp hm
              simp [triangleRoot,D]
          have he : W={lmRolePole t,none,some (D.order 2)} := by
            symm
            apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨by simp [W],insert_subset_iff.mpr ⟨by simp [W],singleton_subset_iff.mpr huW⟩⟩)
            have hh := card_le_card (subset_erase.mpr ⟨subset_univ W,hz⟩ : W⊆(univ:Finset (Option (Fin 3))).erase (some (D.order 1)))
            rw [card_erase_of_mem (mem_univ _),card_univ] at hh
            simpa [lmRolePole,D,D.injective.ne (by decide : (0:Fin 3)≠2)] using hh
          exact ⟨by simp [hT0],fun _=>Or.inl ⟨he,hT0⟩⟩
      · have hd : 0<D.interiorCount := by rw [lmTypeDisk_weight];omega
        have hfull : ∀ v, ({v}:Finset (Fin (k+3)))∈capTriangle D := by
          intro v
          change v∈(capTriangle D).vertices
          rw [capTriangle_vertices,lmTypeDisk_full]; trivial
        have hr : triangleRoot D∈capTriangle D :=
          (show simplex (triangleRoot D)≤capTriangle D from le_sup_right)
            (mem_simplex.mpr ⟨card_pos.mp (by rw [triangleRoot_card];omega),Subset.rfl⟩)
        have hswap : ({D.order 0,D.order 2,D.order 1}:Finset _) = triangleRoot D := by simp [triangleRoot,pair_comm]
        have hsw : lmDiskTwoPoleFaces (capTriangle D) {D.order 0,D.order 2,D.order 1} (D.order 2) (D.order 1)=lmDiskFaces D := by
          rw [lmDiskFaces_cap_eq D hd,hswap]
          simp [lmDiskTwoPoleFaces,lmPoleFace,pair_comm]
        rw [← hsw] at htest ⊢
        exact lmDiskTwoPoleFaces_strict (capTriangle D) (capTriangle_sphere D hd) hfull
          (D.injective.ne (by decide : (0:Fin 3)≠2)) (D.injective.ne (by decide : (0:Fin 3)≠1))
          (D.injective.ne (by decide : (2:Fin 3)≠1)) (hswap.symm ▸ hr) W
          (by simp [W,lmRolePole,D]) (by simp [W]) huW _ htest hsub
  rw [hW,← Set.ncard_eq_toFinset_card'] at hb
  refine ⟨by omega,fun he=>?_⟩
  rcases hb.2 (by omega) with ⟨hw,ht⟩|⟨hw,ht⟩
  · left
    refine ⟨?_,by simpa using ht⟩
    ext a
    constructor
    · intro ha
      have ha' : a∈W := mem_insert_of_mem (mem_insert_of_mem (Set.mem_toFinset.mpr ha))
      rw [hw] at ha'
      rcases mem_insert.mp ha' with h|hh
      · exact False.elim (((lmRole_coverage t a).mp (hL ha)).2 h)
      · rcases mem_insert.mp hh with h|h
        · exact False.elim (((lmRole_coverage t a).mp (hL ha)).1 h)
        · exact mem_singleton.mp h ▸ Set.mem_singleton _
    · intro ha
      exact (Set.mem_singleton_iff.mp ha).symm ▸ huL
  · right
    refine ⟨Set.Subset.antisymm hL ?_,?_⟩
    · intro a ha
      have ha' : a∈W := hw.symm ▸ mem_univ a
      change a∈insert none (insert (lmRolePole t) L.toFinset) at ha'
      rcases mem_insert.mp ha' with h|hh
      · exact (((lmRole_coverage t a).mp ha).1 h).elim
      · rcases mem_insert.mp hh with h|h
        · exact (((lmRole_coverage t a).mp ha).2 h).elim
        · exact Set.mem_toFinset.mp h
    · simpa [lmRoleTests,D] using congrArg (fun f : Finset (Finset (Option (Fin (k+3)))) => (↑f:Set (Finset (Option (Fin (k+3)))))) ht


open RandomThresholds.ActualSphereGraph LMWitnessForest

theorem lmRole_cap_full (v : Fin (k+3)) : ({v}:Finset _)∈capTriangle (lmTypeDisk t) := by
  change v∈(capTriangle (lmTypeDisk t)).vertices
  rw [capTriangle_vertices,lmTypeDisk_full]; trivial

theorem lmRole_cap_root : triangleRoot (lmTypeDisk t)∈capTriangle (lmTypeDisk t) :=
  (show simplex (triangleRoot (lmTypeDisk t))≤capTriangle (lmTypeDisk t) from le_sup_right)
    (mem_simplex.mpr ⟨card_pos.mp (by rw [triangleRoot_card];omega),Subset.rfl⟩)

theorem lmRole_pair_test (hk : 0<k) {a b : Fin (k+3)}
    (hb : b∉triangleRoot (lmTypeDisk t))
    (he : (sphereGraph (capTriangle (lmTypeDisk t))).Adj a b) :
    ∃ f∈lmRoleTests t,some a∈f ∧ some b∈f := by
  let D := lmTypeDisk t
  have hd : 0<D.interiorCount := by rw [lmTypeDisk_weight]; exact hk
  have hEdge := (oneSkeleton_adj.mp he).2
  obtain ⟨f,hf,hsub,hfc⟩ := (capTriangle_sphere D hd).isPseudomanifold.isWeakPseudomanifold.isPure.exists_coface hEdge
  have hfa : a∈f := hsub (by simp)
  have hfb : b∈f := hsub (by simp)
  have hfn : f≠triangleRoot D := fun h=>hb (h ▸ hfb)
  have htest : f.image some∈lmRoleTests t := by
    change f.image some∈lmDiskFaces D
    rw [lmDiskFaces_cap_eq D hd]
    exact (lm_old_test_iff _ _ _ _ _).mpr ⟨hf,hfc,hfn⟩
  exact ⟨f.image some,htest,mem_image_of_mem _ hfa,mem_image_of_mem _ hfb⟩

theorem lmRole_connectivity :
    ∀ a b : lmRoleInterior t,(interiorShadow (lmRoleInterior t) (lmRoleTests t)).Reachable a b := by
  intro a b
  by_cases hk : k=0
  · have h := lmRole_interior_card t
    have hh := h.trans hk
    rw [Set.ncard_eq_zero] at hh
    exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hh) _ a.property)
  · have hd : 0<(lmTypeDisk t).interiorCount := by rw [lmTypeDisk_weight];omega
    let D := lmTypeDisk t
    let P : Set (Fin (k+3)) := {v | v∉triangleRoot D}
    let φ : P→lmRoleInterior t := fun v=>⟨some v.val,⟨v.val,v.property,rfl⟩⟩
    obtain ⟨u,hu,ha⟩:=a.property
    obtain ⟨v,hv,hb⟩:=b.property
    have hea : φ ⟨u,hu⟩=a := Subtype.ext ha
    have heb : φ ⟨v,hv⟩=b := Subtype.ext hb
    rw [← hea,← heb]
    have hreach := triangular_disk_interior_reachable (capTriangle D) (capTriangle_sphere D hd)
      (lmRole_cap_full t) (triangleRoot D) (lmRole_cap_root t) (triangleRoot_card D) ⟨u,hu⟩ ⟨v,hv⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    have hmap : ∀ c : P, Relation.ReflTransGen ((sphereGraph (capTriangle D)).induce P).Adj ⟨u,hu⟩ c →
        (interiorShadow (lmRoleInterior t) (lmRoleTests t)).Reachable (φ ⟨u,hu⟩) (φ c) := by
      intro c hc
      induction hc with
      | refl => exact .refl _
      | @tail c d hcd hadj ih =>
        apply ih.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨fun h=>(oneSkeleton_adj.mp hadj).1 (Option.some.inj (congrArg Subtype.val h)),
          ?_⟩
        obtain ⟨f,hf,hc,hd'⟩ := lmRole_pair_test t (by omega) d.property hadj
        exact ⟨f,hf,hc,hd'⟩
    exact hmap _ hreach

theorem lmRole_neighbor (a : Option (Fin (k+3))) (ha : a∈lmRoleRoot t)
    (hi : (lmRoleInterior t).Nonempty) : ∃ b∈lmRoleInterior t,∃ f∈lmRoleTests t,a∈f ∧ b∈f := by
  have hk : 0<k := by rw [←lmRole_interior_card t]; exact (Set.ncard_pos (Set.toFinite _)).mpr hi
  let D := lmTypeDisk t
  have hd : 0<D.interiorCount := by rw [lmTypeDisk_weight];exact hk
  have hA : ∃ v∈triangleRoot D,a=some v := by
    rcases ha with rfl|rfl <;> exact ⟨_,by simp [triangleRoot,D],rfl⟩
  obtain ⟨v,hv,rfl⟩ := hA
  obtain ⟨u,hu,he⟩ := triangular_disk_boundary_interior_neighbor (capTriangle D) (capTriangle_sphere D hd)
     (triangleRoot D) (lmRole_cap_root t) (triangleRoot_card D) hv
  obtain ⟨f,hf,hv',hu'⟩ := lmRole_pair_test t hk hu he
  exact ⟨some u,⟨u,hu,rfl⟩,f,hf,hv',hu'⟩

/-- All exact geometric and combinatorial hypotheses of the probabilistic
witness forest hold for every actual Brown--Tutte rooted disk class. -/
def lmCanonicalBlock : Block (lmRoleRoot t) none (lmRolePole t) where
  roots := lmRoleRoot t
  interior := lmRoleInterior t
  tests := lmRoleTests t
  roots_card := lmRole_root_card t
  roots_type := Set.Subset.rfl
  interior_type := lmRole_disjoint t
  roots_poles := lmRole_root_poles t
  interior_poles := lmRole_interior_poles t
  test_card := lmRole_test_card t
  support := fun _ _ a _ hn hx => (lmRole_coverage t a).mpr ⟨hn,hx⟩
  fresh_pole_test := ⟨_,mem_insert_self _ _,lmRole_pole_test t⟩
  only_fresh_pole := lmRole_only_pole t
  other_test := lmRole_other_test t
  interior_connected := lmRole_connectivity t
  root_neighbor := lmRole_neighbor t
  balanced := lmRole_tests_card t
  strict := lmRole_strict t

#print axioms lmRole_total_card
#print axioms lmRole_only_pole
#print axioms lmRole_strict
#print axioms lmCanonicalBlock
end
end RandomThresholds.PlanarEnumeration

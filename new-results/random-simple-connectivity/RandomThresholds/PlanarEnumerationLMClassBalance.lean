import RandomThresholds.PlanarEnumerationLMClassRigid
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section

theorem lmType_zero_facets (t : LMType 0) :
    sphereTriangles (lmTypeDisk t).disk={triangleRoot (lmTypeDisk t)} := by
  let D := lmTypeDisk t
  have hr : triangleRoot D=(univ:Finset (Fin 3)) := by
    apply eq_of_subset_of_card_le (subset_univ _) 
    rw [triangleRoot_card]
    simp
  have hroot : triangleRoot D∈D.disk := by
    obtain ⟨f,hf,_,hfc⟩ := D.isBall.isPure.exists_coface (orderedDisk_order_vertex D 0)
    have he : f=(univ:Finset (Fin 3)) := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [hfc]; simp
    rw [hr,←he]
    exact hf
  ext f
  rw [mem_sphereTriangles,mem_singleton]
  constructor
  · rintro ⟨_,hc⟩
    rw [hr]
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [hc]; simp
  · rintro rfl
    exact ⟨hroot,triangleRoot_card D⟩

theorem lmType_zero_tests (t : LMType 0) :
    lmDiskFaces (lmTypeDisk t)=
      {lmPoleFace ((lmTypeDisk t).order 1) ((lmTypeDisk t).order 2),
       (triangleRoot (lmTypeDisk t)).image some} := by
  rw [lmDiskFaces,lmType_zero_facets]
  simp

theorem lmType_test_card {k : ℕ} (t : LMType k) :
    (lmDiskFaces (lmTypeDisk t)).card=2*(k+1) := by
  cases k with
  | zero =>
    rw [lmType_zero_tests,card_pair]
    exact lmPoleFace_not_old ({triangleRoot (lmTypeDisk t)}:Finset (Finset (Fin 3))) _ _ |> fun h he=>h (mem_image.mpr ⟨_,by simp,he.symm⟩)
  | succ k =>
    let D := lmTypeDisk t
    have hd : 0<D.interiorCount := by rw [lmTypeDisk_weight]; omega
    rw [lmDiskFaces_cap_eq D hd]
    have hfull : ∀ v, ({v}:Finset (Fin (k+1+3)))∈capTriangle D := by
      intro v
      change v∈(capTriangle D).vertices
      rw [capTriangle_vertices,lmTypeDisk_full]
      trivial
    have he := lmDiskTwoPoleFaces_card (capTriangle D) (triangleRoot D) (D.order 1) (D.order 2)
      (capTriangle_sphere D hd) hfull (show triangleRoot D∈capTriangle D from
        (show simplex (triangleRoot D)≤capTriangle D from le_sup_right) (mem_simplex.mpr ⟨card_pos.mp (by rw [triangleRoot_card];omega),Subset.rfl⟩))
      (triangleRoot_card D)
    simp only [Fintype.card_fin] at he
    omega

theorem lmType_test_strict {k : ℕ} (t : LMType k)
    (W : Finset (Option (Fin (k+3)))) (hx : some ((lmTypeDisk t).order 0)∈W)
    (hy : none∈W) (hz : some ((lmTypeDisk t).order 1)∈W)
    (T : Finset (Finset (Option (Fin (k+3)))))
    (hT : T⊆lmDiskFaces (lmTypeDisk t)) (hTW : ∀ f∈T,f⊆W) :
    T.card≤2*(W.card-3) ∧ (T.card=2*(W.card-3) →
      (W={some ((lmTypeDisk t).order 0),none,some ((lmTypeDisk t).order 1)} ∧ T=∅) ∨
      (W=univ ∧ T=lmDiskFaces (lmTypeDisk t))) := by
  cases k with
  | zero =>
    let D := lmTypeDisk t
    let R : Finset (Option (Fin 3)) := {some (D.order 0),none,some (D.order 1)}
    have hR : R⊆W := insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩
    have hRc : R.card=3 := by simp [R,D.injective.ne (by decide : (0:Fin 3)≠1)]
    have hWc := card_le_card hR
    have hWle : W.card≤4 := by simpa using card_le_univ W
    by_cases h : some (D.order 2)∈W
    · have hw : W=univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        have hsub : insert (some (D.order 2)) R⊆W := insert_subset h hR
        have hcd := card_le_card hsub
        rw [card_insert_of_notMem (by simp [R,D.injective.ne (by decide : (2:Fin 3)≠0),D.injective.ne (by decide : (2:Fin 3)≠1)]),hRc] at hcd
        simp; omega
      rw [hw,card_univ]
      have hct := card_le_card hT
      rw [lmType_test_card] at hct
      refine ⟨by simpa using hct,fun he=>Or.inr ⟨rfl,eq_of_subset_of_card_le hT ?_⟩⟩
      rw [lmType_test_card]
      simpa using he.ge
    · have hE : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro f hf
        have hm := hT hf
        rw [lmType_zero_tests] at hm
        apply h
        apply hTW f hf
        rcases mem_insert.mp hm with rfl|hm
        · simp [lmPoleFace,D]
        · obtain rfl := mem_singleton.mp hm
          simp [triangleRoot,D]
      have hw : W=R := by
        symm
        apply eq_of_subset_of_card_le hR
        have hl := card_le_card (subset_erase.mpr ⟨subset_univ W,h⟩ : W⊆(univ:Finset (Option (Fin 3))).erase (some (D.order 2)))
        rw [card_erase_of_mem (mem_univ _),card_univ] at hl
        rw [hRc]
        simpa using hl
      exact ⟨by simp [hE],fun _=>Or.inl ⟨hw,hE⟩⟩
  | succ k =>
    let D := lmTypeDisk t
    have hd : 0<D.interiorCount := by rw [lmTypeDisk_weight];omega
    have hfull : ∀ v, ({v}:Finset (Fin (k+1+3)))∈capTriangle D := by
      intro v
      change v∈(capTriangle D).vertices
      rw [capTriangle_vertices,lmTypeDisk_full]
      trivial
    have hr : triangleRoot D∈capTriangle D :=
      (show simplex (triangleRoot D)≤capTriangle D from le_sup_right)
        (mem_simplex.mpr ⟨card_pos.mp (by rw [triangleRoot_card];omega),Subset.rfl⟩)
    rw [lmDiskFaces_cap_eq D hd] at hT ⊢
    exact lmDiskTwoPoleFaces_strict (capTriangle D) (capTriangle_sphere D hd) hfull
      (D.injective.ne (by decide : (0:Fin 3)≠1)) (D.injective.ne (by decide : (0:Fin 3)≠2))
      (D.injective.ne (by decide : (1:Fin 3)≠2)) hr W hx hy hz T hT hTW

#print axioms lmType_zero_tests
#print axioms lmType_test_card
#print axioms lmType_test_strict
end
end RandomThresholds.PlanarEnumeration

import RandomThresholds.TopologyLiteralBoundedCatalogue

/-! Actual flag support: exact old lift labels and sharp bounded
marked catalogue from safe atlas, with explicit sheet bound. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance flagCodeFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagCodeEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagCodeVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flag_lift_test_three (a : (↑S : Set (FlagQFace G P))) :
    (flagLiftFaceTest G P a.val).card=3 ∧ flagLiftFaceTest G P a.val⊆flagTestLabels G P S := by
  constructor
  · have h : ((flagLiftFaceTest G P a.val).image P.classLabel).card=3 := by
      rw [flagLiftFaceTest_projection,originalTriangleTest_card]
    have hlo : 3≤(flagLiftFaceTest G P a.val).card := h ▸ card_image_le
    have hhi : (flagLiftFaceTest G P a.val).card≤3 := by
      unfold flagLiftFaceTest
      calc
        _ ≤ ({(flagFaceLift G P a.val).b,(flagFaceLift G P a.val).c}:Finset (Fin n)).card+1 := card_insert_le _ _
        _ ≤ 3 := by have h := card_insert_le (s:={(flagFaceLift G P a.val).c}) (a:=(flagFaceLift G P a.val).b); simp at h; omega
    omega
  · intro v hv
    let L := flagFaceLift G P a.val
    change v∈({L.a,L.b,L.c}:Finset (Fin n)) at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact mem_biUnion.mpr ⟨s(L.a,L.b),mem_biUnion.mpr ⟨a.val,a.property,by simp [FlagFaceLift.tests,L]⟩,by simp [Sym2.toFinset_mk_eq]⟩
    · exact mem_biUnion.mpr ⟨s(L.a,L.b),mem_biUnion.mpr ⟨a.val,a.property,by simp [FlagFaceLift.tests,L]⟩,by simp [Sym2.toFinset_mk_eq]⟩
    · exact mem_biUnion.mpr ⟨s(L.a,L.c),mem_biUnion.mpr ⟨a.val,a.property,by simp [FlagFaceLift.tests,L]⟩,by simp [Sym2.toFinset_mk_eq]⟩

theorem flag_support_face_lower (j : ℕ)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j) :
    2*flagSupportQ G P S≤S.card+j+4 := by
  have h := ((FlagSupport G P S).normalized_edge_face_defect_identities (flag_support_pure_degree G P S)).2
  have hk := flag_support_label_le G P S
  have hc : Nat.card (↑S : Set (FlagQFace G P))=S.card := by simp
  change (Nat.card (↑S : Set (FlagQFace G P)) : ℤ)=_ at h
  rw [hc] at h
  omega

theorem FlagSafeAtlasWitness.index_bound {R : ℕ} (U : FlagSafeAtlasWitness G P S R)
    (hR : 1≤R) (j : ℕ) (hj : j≤R)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j) :
    Nat.card U.atlas.Index≤126000*nearSurfaceRoleBound (flagSupportQ G P S) R := by
  have hE := U.atlas.sphere_atlas_euler _
  have hA := U.atlas.auxCount_bound _
  have hF := flag_support_face_lower G P S j hχ hd
  have hV := U.vertex_bound
  have hLost := U.lost_bound
  have hc : Nat.card (↑S : Set (FlagQFace G P))=S.card := by simp
  rw [hc] at hA
  have hT : R≤nearSurfaceRoleBound (flagSupportQ G P S) R := by unfold nearSurfaceRoleBound; omega
  have hPos : 1≤nearSurfaceRoleBound (flagSupportQ G P S) R := hR.trans hT
  omega

variable {R : ℕ} (U : FlagSafeAtlasWitness G P S R)
noncomputable local instance flagCodeAtlasIndex : Fintype U.atlas.Index := @Fintype.ofFinite _ U.atlas.finiteIndex
noncomputable local instance flagCodeAtlasVertex : ∀ i,Fintype (U.atlas.Vertex i) := fun i=>@Fintype.ofFinite _ (U.atlas.finiteVertex i)
noncomputable local instance flagCodeAtlasIndexEq : DecidableEq U.atlas.Index := Classical.decEq _
noncomputable local instance flagCodeAtlasOrder : LinearOrder (Sigma U.atlas.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- Exact local code given a protected mark set and a bound on all
remaining clean leaves. No enumeration hypothesis or new original
labels is introduced. -/
theorem FlagSafeAtlasWitness.bounded_marked_code
    (hR : 1≤R) (j : ℕ) (hj : j≤R)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (M : Finset (U.atlas.Index×Finset (Sigma U.atlas.Vertex)))
    (hOrig : ∀ p∈M,p.2∈literalSheet _ U.atlas p.1 ∧ p.2.card=3)
    (hM : M.card≤126000*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (g : ℕ) (hLeaves : ∀ (r : U.atlas.Index→Finset (Sigma U.atlas.Vertex))
      (trees : U.atlas.Index→BlockTree (Sigma U.atlas.Vertex)),
      (∀ i,Represents (literalSheet _ U.atlas i) (r i) (trees i)) → (allCleanLeaves trees M).card≤g) :
    ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card
      (126000*nearSurfaceRoleBound (flagSupportQ G P S) R+g),
    ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val) := by
  have hV := U.vertex_bound
  have hL := U.lost_bound
  have hA := U.aux_bound
  have hqW : flagSupportQ G P S≤(flagTestLabels G P S).card := by
    change ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card≤_
    rw [← flagTestLabels_projected G P S]
    exact card_image_le
  exact literal_bounded_marked_atlas _ U.atlas M hOrig g hLeaves (flagTestLabels G P S)
    U.label_range (flag_lift_test_three G P S) (flagSupportQ G P S) _
    (by have h := U.index_bound G P S hR j hj hχ hd; omega)
    (by omega) (by omega) (by omega) (by omega)

end
end RandomThresholds

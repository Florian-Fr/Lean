import RandomThresholds.IrredAmbientStability
import RandomThresholds.PlanarEnumerationLMCanonical
import RandomThresholds.PlanarEnumerationLMWitnessSound
import RandomThresholds.PlanarEnumerationTriangleCap
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

/-- The actual old disk faces together with the fresh pole face, including
the zero-interior bare triangular disk. -/
def lmDiskFaces (D : OrderedDisk V 0) : Finset (Finset (Option V)) :=
  insert (lmPoleFace (D.order 1) (D.order 2))
    ((sphereTriangles D.disk).image (fun f=>f.image some))

theorem lmDiskFaces_old_iff (D : OrderedDisk V 0) (f : Finset V) :
    f.image some∈lmDiskFaces D ↔ f∈D.disk ∧ f.card=3 := by
  constructor
  · intro h
    rcases mem_insert.mp h with h|h
    · exact False.elim (lmPoleFace_not_old ({f}:Finset (Finset V)) _ _
        (mem_image.mpr ⟨f,by simp,h⟩))
    · obtain ⟨g,hg,he⟩ := mem_image.mp h
      have he' := Finset.image_injective (Option.some_injective V) he
      subst g
      exact (mem_sphereTriangles _ _).mp hg
  · intro hf
    exact mem_insert_of_mem (mem_image.mpr ⟨f,(mem_sphereTriangles _ _).mpr hf,rfl⟩)

theorem lmDiskFaces_cap_eq (D : OrderedDisk V 0) (hd : 0<D.interiorCount) :
    lmDiskFaces D=lmDiskTwoPoleFaces (capTriangle D) (triangleRoot D) (D.order 1) (D.order 2) := by
  have he : sphereTriangles D.disk=(sphereTriangles (capTriangle D)).erase (triangleRoot D) := by
    ext f
    rw [mem_sphereTriangles,mem_erase,mem_sphereTriangles]
    constructor
    · rintro ⟨hf,hc⟩
      exact ⟨fun h=>triangle_root_absent D hd (h ▸ hf),⟨(show D.disk≤capTriangle D from le_sup_left) hf,hc⟩⟩
    · rintro ⟨hn,hf,hc⟩
      refine ⟨?_,hc⟩
      rcases (mem_sup.mp hf) with h|h
      · exact h
      · exact False.elim (hn (eq_of_subset_of_card_le (mem_simplex.mp h).2 (by rw [hc,triangleRoot_card])))
  simp only [lmDiskFaces,lmDiskTwoPoleFaces,he]

theorem lmDiskFaces_sound {n : ℕ} (Y : Finset (Finset (Fin n))) (D : OrderedDisk V 0)
    (φ : Option V→Fin n) (hφ : Function.Injective φ)
    (h : ∀ f∈lmDiskFaces D, f.image φ∈Y) :
    LMSprinkleGraph.twoEdge Y (φ none) (φ (some (D.order 1))) (φ (some (D.order 0))) =
    LMSprinkleGraph.twoEdge Y (φ none) (φ (some (D.order 2))) (φ (some (D.order 0))) := by
  apply lmDisk_twoPole_sound Y D φ hφ
  · intro f hf hc
    simpa [Finset.image_image,Function.comp_def] using
      h (f.image some) ((lmDiskFaces_old_iff D f).mpr ⟨hf,hc⟩)
  · simpa [lmPoleFace] using h (lmPoleFace (D.order 1) (D.order 2)) (mem_insert_self _ _)


/-- Actual disk catalogue with exact Brown count in a spare-label ambient;
each representative below is restricted to exactly its used vertices. -/
abbrev LMType (k : ℕ) := RootedDiskSizeClass (Fin (k+5)) 0 k

theorem lmType_count (k : ℕ) : (Nat.card (LMType k):ℚ)=brownCoeff 0 k := by
  exact rootedDisk_count_brown 0 k (by simp)

def lmTypeDiskLarge {k : ℕ} (t : LMType k) : OrderedDisk (Fin (k+5)) 0 := t.val.out

theorem lmTypeDiskLarge_weight {k : ℕ} (t : LMType k) :
    (lmTypeDiskLarge t).interiorCount=k := by
  have h := t.property
  rw [← Quotient.out_eq t.val] at h
  exact h

theorem lmTypeDiskLarge_vertices {k : ℕ} (t : LMType k) :
    (lmTypeDiskLarge t).disk.vertices.ncard=k+3 := by
  have h := lmTypeDiskLarge_weight t
  have hh := orderedDisk_boundary_card (lmTypeDiskLarge t)
  have hle := Set.ncard_le_ncard (show ((lmTypeDiskLarge t).disk.pseudomanifoldBoundary 2).vertices⊆
    (lmTypeDiskLarge t).disk.vertices from fun _ h=>pseudomanifoldBoundary_le _ _ h)
  unfold OrderedDisk.interiorCount at h
  omega

def lmTypeEmbed {k : ℕ} (t : LMType k) : Fin (k+3) ↪ Fin (k+5) := by
  let A := (lmTypeDiskLarge t).disk.vertices
  let j : Fin (k+3) ≃ A := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (lmTypeDiskLarge_vertices t).symm)
  exact j.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem lmTypeEmbed_range {k : ℕ} (t : LMType k) :
    Set.range (lmTypeEmbed t)=(lmTypeDiskLarge t).disk.vertices := by
  unfold lmTypeEmbed
  simp
  rfl


def lmTypeDisk {k : ℕ} (t : LMType k) : OrderedDisk (Fin (k+3)) 0 := by
  let A := lmTypeDiskLarge t
  let e := lmTypeEmbed t
  let D := A.disk.comap e
  have hm : D.map e=A.disk := IrredAmbientStability.map_comap_supported _ _ (lmTypeEmbed_range t).symm.le
  let o : Fin 3→Fin (k+3) := fun i=>Function.invFun e (A.order i)
  have ho (i : Fin 3) : e (o i)=A.order i := by
    have hh := orderedDisk_order_vertex A i
    rw [← lmTypeEmbed_range t] at hh
    obtain ⟨v,hv⟩ := hh
    change e (Function.invFun e (A.order i))=_
    rw [← hv,Function.leftInverse_invFun e.injective]
  refine ⟨D,(PreAbstractSimplicialComplex.isCombinatorialBall_map_iff e.injective).mp (hm.symm ▸ A.isBall),o,?_,?_⟩
  · intro i j he
    exact A.injective ((ho i).symm.trans ((congrArg e he).trans (ho j)))
  · intro f
    rw [← image_mem_map_iff (K:=D.pseudomanifoldBoundary 2) (σ:=f) e.injective,
      map_pseudomanifoldBoundary _ _ e.injective,hm,A.boundary]
    constructor
    · rintro ⟨hn,i,hi⟩
      refine ⟨by simpa using hn,i,?_⟩
      apply (Finset.image_subset_image_iff e.injective).mp
      simpa [ho] using hi
    · rintro ⟨hn,i,hi⟩
      exact ⟨hn.image _,i,by simpa [ho] using (Finset.image_subset_image (f:=e) hi)⟩

theorem lmTypeDisk_map {k : ℕ} (t : LMType k) :
    (lmTypeDisk t).disk.map (lmTypeEmbed t)=(lmTypeDiskLarge t).disk :=
  IrredAmbientStability.map_comap_supported _ _ (lmTypeEmbed_range t).symm.le

theorem lmTypeDisk_order {k : ℕ} (t : LMType k) (i : Fin 3) :
    lmTypeEmbed t ((lmTypeDisk t).order i)=(lmTypeDiskLarge t).order i := by
  change lmTypeEmbed t (Function.invFun (lmTypeEmbed t) ((lmTypeDiskLarge t).order i))=_
  have hh := orderedDisk_order_vertex (lmTypeDiskLarge t) i
  rw [← lmTypeEmbed_range t] at hh
  obtain ⟨v,hv⟩ := hh
  rw [← hv,Function.leftInverse_invFun (lmTypeEmbed t).injective]

theorem lmTypeDisk_full {k : ℕ} (t : LMType k) :
    (lmTypeDisk t).disk.vertices=Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  have h : lmTypeEmbed t v∈(lmTypeDiskLarge t).disk.vertices := by
    rw [← lmTypeEmbed_range t]
    exact ⟨_,rfl⟩
  rw [← lmTypeDisk_map t,IrredAmbientStability.mapped_vertices] at h
  obtain ⟨u,hu,he⟩:=h
  exact (lmTypeEmbed t).injective he ▸ hu

theorem lmTypeDisk_weight {k : ℕ} (t : LMType k) : (lmTypeDisk t).interiorCount=k := by
  unfold OrderedDisk.interiorCount
  rw [lmTypeDisk_full,Set.ncard_univ,Nat.card_fin]
  omega

#print axioms lmTypeDisk_map
#print axioms lmTypeDisk_full
#print axioms lmTypeDisk_weight
#print axioms lmDiskFaces_old_iff
#print axioms lmDiskFaces_cap_eq
#print axioms lmDiskFaces_sound
#print axioms lmType_count
#print axioms lmTypeEmbed_range
end
end RandomThresholds.PlanarEnumeration

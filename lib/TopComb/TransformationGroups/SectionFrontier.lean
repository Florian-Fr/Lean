module

public import TopComb.TransformationGroups.DenseSection
public import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Dense sections with small boundary

For Theorem 1.1(d) of Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, glue local sections on disjoint open subsets of the base.
If each section extends over the closure of its piece, local finiteness controls
the dimension of the closure of the section image and of its remainder.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

variable {X B ι : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}
  {U V : ι → Set B}

/-- Sections on pairwise disjoint open sets glue to a section on their union. -/
theorem isOpenSectionImage_iUnion_of_disjoint (s : ∀ i, V i → X)
    (hs : ∀ i, Continuous (s i)) (he : ∀ i u, p (s i u) = u)
    (ho : ∀ i, IsOpen (V i)) (hdis : Pairwise fun i j => Disjoint (V i) (V j)) :
    IsOpenSectionImage p (⋃ i, range (s i)) ∧ p '' (⋃ i, range (s i)) = ⋃ i, V i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, u, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j, v, rfl⟩ := mem_iUnion.mp hy
    have huv : (u : B) = v := (he i u).symm.trans (hxy.trans (he j v))
    by_cases h : i = j
    · subst j
      exact congrArg (s i) (Subtype.ext huv)
    exact (disjoint_left.mp (hdis h) u.2 (huv.symm ▸ v.2)).elim
  · intro W hw
    rw [iUnion_inter, image_iUnion]
    refine isOpen_iUnion fun i => ?_
    rw [← image_univ, ← image_inter_preimage, image_image,
      show (fun u => p (s i u)) = Subtype.val from funext (he i)]
    exact (ho i).isOpenMap_subtype_val _ (isOpen_univ.inter (hw.preimage (hs i)))
  · rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp, show p ∘ s i = Subtype.val from funext (he i), Subtype.range_coe]

/-- A disjoint open refinement of a cover by section domains gives a global
section. This includes the case of a zero-dimensional base. -/
theorem exists_global_section_of_disjoint (s : ∀ i, U i → X)
    (hs : ∀ i, Continuous (s i)) (he : ∀ i u, p (s i u) = u)
    (ho : ∀ i, IsOpen (V i)) (hsub : ∀ i, V i ⊆ U i)
    (hdis : Pairwise fun i j => Disjoint (V i) (V j)) (hcov : ⋃ i, V i = univ) :
    ∃ D : Set X, IsOpenSectionImage p D ∧ p '' D = univ := by
  obtain ⟨hD, hproj⟩ := isOpenSectionImage_iUnion_of_disjoint
    (fun i => s i ∘ inclusion (hsub i)) (fun i => (hs i).comp (continuous_inclusion _))
    (fun i u => he i _) ho hdis
  exact ⟨_, hD, hproj.trans hcov⟩

/-- On a locally finite union of images of sections over closed sets, every
subspace has dimension at most that of its projection. -/
theorem hasCoveringDimLE_of_subset_section_ranges [T2Space X] [MetrizableSpace B]
    (hp : Continuous p) (s : ∀ i, U i → X) (hs : ∀ i, Continuous (s i))
    (he : ∀ i u, p (s i u) = u) (hl : LocallyFinite U) (hc : ∀ i, IsClosed (U i))
    {A : Set X} (ha : A ⊆ closure (⋃ i, range (s i))) {n : ℕ}
    (hd : HasCoveringDimLE (p '' A : Set B) n) : HasCoveringDimLE A n := by
  have hr (i) : IsClosed (range (s i)) := by
    have h : IsProperMap (p ∘ s i) := by
      rw [show p ∘ s i = Subtype.val from funext (he i)]
      exact (hc i).isClosedEmbedding_subtypeVal.isProperMap
    exact (isProperMap_of_comp_of_t2 (hs i) hp h).isClosedMap.isClosed_range
  have hmem (i) : range (s i) ⊆ p ⁻¹' U i := by
    rintro _ ⟨u, rfl⟩
    exact show p (s i u) ∈ U i from (he i u).symm ▸ u.2
  have hlf := (hl.preimage_continuous hp).subset hmem
  rw [(hlf.isClosed_iUnion hr).closure_eq] at ha
  let W (i) : Set A := Subtype.val ⁻¹' range (s i)
  have hcov : (⋃ i, W i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ha x.2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  refine (hlf.preimage_continuous continuous_subtype_val).hasCoveringDimLE_of_isClosed_cover
    (fun i => (hr i).preimage continuous_subtype_val) hcov fun i => ?_
  let f : W i → U i := fun x => ⟨p x.val, hmem i x.2⟩
  have hf : IsEmbedding f := by
    refine IsEmbedding.of_comp ((hp.comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _) (hs i) ?_
    have heq : s i ∘ f = Subtype.val ∘ Subtype.val := by
      ext x
      obtain ⟨u, hu⟩ : (x.val : X) ∈ range (s i) := x.2
      have : f x = u := Subtype.ext (by change p x.val = _; rw [← hu, he i])
      exact (congrArg (s i) this).trans hu
    rw [heq]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact ((IsEmbedding.subtypeVal.comp hf).codRestrict (p '' A)
    (fun x => mem_image_of_mem p x.val.2)).hasCoveringDimLE hd

/-- **Dense open section with small boundary** (Kushkuley and Balanov, Theorem
1.1(d), section construction). The closures of the disjoint pieces cover the base.
The remainder of the section image in its closure lies over the omitted set. -/
theorem exists_dense_section_small_frontier [MetrizableSpace X] [MetrizableSpace B]
    (hp : Continuous p) {n : ℕ} (hd : HasCoveringDimLE B (n + 1))
    (s : ∀ i, U i → X) (hs : ∀ i, Continuous (s i)) (he : ∀ i u, p (s i u) = u)
    (hl : LocallyFinite V) (ho : ∀ i, IsOpen (V i)) (hcl : ∀ i, closure (V i) ⊆ U i)
    (hdis : Pairwise fun i j => Disjoint (V i) (V j)) (hcov : ⋃ i, closure (V i) = univ)
    (hdim : HasCoveringDimLE ((⋃ i, V i)ᶜ : Set B) n) :
    ∃ D : Set X, IsOpenSectionImage p D ∧ Dense (p '' D) ∧
      HasCoveringDimLE (closure D) (n + 1) ∧ HasCoveringDimLE (closure D \ D : Set X) n ∧
      HasCoveringDimLE ((p '' D)ᶜ : Set B) n := by
  let t (i) := s i ∘ inclusion (hcl i)
  have ht (i) : Continuous (t i) := (hs i).comp (continuous_inclusion _)
  let r (i) := t i ∘ inclusion (subset_closure (s := V i))
  let D := ⋃ i, range (r i)
  obtain ⟨hD, hproj⟩ := isOpenSectionImage_iUnion_of_disjoint r
    (fun i => (ht i).comp (continuous_inclusion _)) (fun i u => he i _) ho hdis
  have hsub : closure D ⊆ closure (⋃ i, range (t i)) :=
    closure_mono (iUnion_mono fun i => range_comp_subset_range _ _)
  have hbase : HasCoveringDimLE ((p '' D)ᶜ : Set B) n := hproj.symm ▸ hdim
  refine ⟨D, hD, dense_iff_closure_eq.mpr ?_, ?_, ?_, hbase⟩
  · rw [hproj, hl.closure_iUnion, hcov]
  · exact hasCoveringDimLE_of_subset_section_ranges hp t ht (fun i u => he i _) hl.closure
      (fun _ => isClosed_closure) hsub (IsEmbedding.subtypeVal.hasCoveringDimLE hd)
  · have hrem : p '' (closure D \ D) ⊆ (p '' D)ᶜ := by
      rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩ h
      exact hn ((hD.closure_inter_preimage hp).subset ⟨hx, h⟩)
    exact hasCoveringDimLE_of_subset_section_ranges hp t ht (fun i u => he i _) hl.closure
      (fun _ => isClosed_closure) (sdiff_subset.trans hsub)
      ((IsEmbedding.inclusion hrem).hasCoveringDimLE hbase)

end TopComb

module

public import TopComb.Cohomology.Dimension.Brown
public import TauCeti.AlgebraicTopology.Cellular.Resolution
public import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import all TauCeti.AlgebraicTopology.Cellular.Covering
import all TauCeti.Topology.CWComplex.Classical.Covering
import all TauCeti.AlgebraicTopology.Cellular.Resolution
import all TauCeti.AlgebraicTopology.Cellular.Equivariant

public section

/-!
# Cellular maps of covers

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CellularCoverMaps.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open Set Topology Topology.RelCWComplex TauCeti CategoryTheory Limits ConnectedCover

variable {B E D U G : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [TopologicalSpace D] [T2Space D] [TopologicalSpace U] [Group G] [MulAction G E] [MulAction G U]

/-- A skeleton of the lifted CW structure is the inverse image of the same skeleton downstairs. -/
theorem cover_mem_skeleton {p : E → B} (hp : IsQuotientCoveringMap p G)
    (C : Set B) [CWComplex C] (n : ℕ) (x : E) :
    letI := cwComplexPreimage C hp.isCoveringMap
    haveI := hp.isCoveringMap.t2Space
    x ∈ skeletonLT (p ⁻¹' C) (n : ℕ∞) ↔ p x ∈ skeletonLT C (n : ℕ∞) := by
  let := cwComplexPreimage C hp.isCoveringMap
  have := hp.isCoveringMap.t2Space
  constructor
  · intro hx
    exact isCellular_restrictPreimage C hp.isCoveringMap n (x := ⟨x,(skeletonLT (p ⁻¹' C) n).subset_complex hx⟩) hx
  · intro hx
    obtain ⟨m,hm,i,y,hy,he⟩ := CWComplex.mem_skeletonLT_iff.mp hx
    obtain ⟨z,hz⟩ := hp.surjective (map m i 0)
    let c := (cellPreimageEquiv C hp.isCoveringMap m).symm ⟨i,⟨z,hz⟩⟩
    have proj : p (map m c y) = p x :=
      (apply_map_cellPreimageEquiv_symm C hp.isCoveringMap _ (Metric.ball_subset_closedBall hy)).trans he
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp proj.symm
    have hy' : map m c y ∈ skeletonLT (p ⁻¹' C) (n : ℕ∞) := CWComplex.mem_skeletonLT_iff.mpr ⟨m,hm,c,y,hy,rfl⟩
    have hz' := isCellular_preimageSMul C hp g n
      (x := ⟨map m c y,(skeletonLT (p ⁻¹' C) n).subset_complex hy'⟩) hy'
    change g • map m c y ∈ skeletonLT (p ⁻¹' C) (n : ℕ∞) at hz'
    change g • map m c y = x at hg
    rwa [hg] at hz'

/-- The chain map induced on lifted cellular chains by a same-group equivariant cellular map. -/
def coverChainMap {p : E → B} {q : U → D} (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q G)
    (C : Set B) [CWComplex C] (S : Set D) [CWComplex S]
    (F : C(↥(p ⁻¹' C),↥(q ⁻¹' S)))
    (hf : letI := cwComplexPreimage C hp.isCoveringMap; letI := cwComplexPreimage S hq.isCoveringMap
          haveI := hp.isCoveringMap.t2Space; haveI := hq.isCoveringMap.t2Space
          IsCellular _ _ (TopCat.ofHom F))
    (he : ∀ g, preimageSMul C hp g ≫ TopCat.ofHom F = TopCat.ofHom F ≫ preimageSMul S hq g) :
    cellularChainComplexRep C hp ℤ ⟶ cellularChainComplexRep S hq ℤ := by
  let := cwComplexPreimage C hp.isCoveringMap
  let := cwComplexPreimage S hq.isCoveringMap
  have := hp.isCoveringMap.t2Space
  have := hq.isCoveringMap.t2Space
  unfold cellularChainComplexRep
  exact cellularActionComplexMap _ _ (isCellular_preimageSMul C hp) (preimageSMul_one C hp)
    (preimageSMul_mul C hp) ℤ _ _ (isCellular_preimageSMul S hq) (preimageSMul_one S hq)
    (preimageSMul_mul S hq) (MonoidHom.id G) hf he

/-- Equivariant cellular maps of covers preserve the augmentation. -/
theorem coverChainMap_augmentation {p : E → B} {q : U → D} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q G) (C : Set B) [CWComplex C] (S : Set D) [CWComplex S]
    (F : C(↥(p ⁻¹' C),↥(q ⁻¹' S)))
    (hf : letI := cwComplexPreimage C hp.isCoveringMap; letI := cwComplexPreimage S hq.isCoveringMap
          haveI := hp.isCoveringMap.t2Space; haveI := hq.isCoveringMap.t2Space
          IsCellular _ _ (TopCat.ofHom F))
    (he : ∀ g, preimageSMul C hp g ≫ TopCat.ofHom F = TopCat.ofHom F ≫ preimageSMul S hq g) :
    coverChainMap hp hq C S F hf he ≫ cellularChainComplexRepAugmentation S hq ℤ =
      cellularChainComplexRepAugmentation C hp ℤ := by
  let := cwComplexPreimage C hp.isCoveringMap
  let := cwComplexPreimage S hq.isCoveringMap
  have := hp.isCoveringMap.t2Space
  have := hq.isCoveringMap.t2Space
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (coverChainMap hp hq C S F hf he).f 0 ≫ (cellularChainComplexRepAugmentation S hq ℤ).f 0 =
    (cellularChainComplexRepAugmentation C hp ℤ).f 0
  rw [cellularChainComplexRepAugmentation_f_zero,cellularChainComplexRepAugmentation_f_zero]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  exact congrArg ModuleCat.Hom.hom (cellularChainGroupMap_comp_cellularAugmentation _ _ hf (ModuleCat.of ℤ ℤ))

/-- A missing cell dimension downstairs also gives a zero equivariant cellular chain group upstairs. -/
theorem coverChain_isZero {p : E → B} (hp : IsQuotientCoveringMap p G) (C : Set B) [CWComplex C]
    (n : ℕ) [IsEmpty (cell C n)] : IsZero ((cellularChainComplexRep C hp ℤ).X n) := by
  let := cwComplexPreimage C hp.isCoveringMap
  have := hp.isCoveringMap.t2Space
  have : IsEmpty (cell (p ⁻¹' C) n) := (cellPreimageEquiv C hp.isCoveringMap n).isEmpty_congr.2 inferInstance
  rw [cellularChainComplexRep_X, Rep.isZero_iff]
  exact ModuleCat.subsingleton_of_isZero (isZero_cellularChainGroup (p ⁻¹' C) n (ModuleCat.of ℤ ℤ))

end TopComb.Geometry

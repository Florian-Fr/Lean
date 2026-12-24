module

public import TopComb.EquivariantHomotopy.StableSplitting.WeylSplitting
public import TopComb.KTheory.EquivariantDegrees.ClopenDecomposition
public import TopComb.KTheory.EquivariantDegrees.DegreeGroups

/-!
# The groups `K_G^{-n}(X, A)` in degree zero

The groups `K_G^{-n}(X, A) = K̃_G(Sⁿ ∧ X/A)` of
`TopComb.KTheory.EquivariantDegrees.DegreeGroups` are compared for `n = 0` with the groups of
bundles:

* `degreeZeroPairEquiv`: `K_G^0(X, A) ≅ K̃_G(X/A)`;
* `degreeZeroEquiv`: `K_G^0(X) ≅ K_G(X)`, for all `G`-spaces `X`. The isomorphism is the restriction
  along the map `X → S⁰ ∧ X/∅`, `x ↦ 0 ∧ x`, and it is natural in `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology

universe u v

namespace TopComb

open BurnsideRing PointedGSpace

variable {G : Type u} [Group G]

/-- An isomorphism of pointed `G`-spaces induces an isomorphism of the reduced groups. -/
def reducedKEquiv {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') (g : Y' ⟶ Y) (h : f ≫ g = 𝟙 Y)
    (h' : g ≫ f = 𝟙 Y') : reducedContinuousK Y' ≃ₗ[repRing ℂ G] reducedContinuousK Y :=
  .ofLinearMap (reducedKMap f) (reducedKMap g) (by rw [← reducedKMap_comp, h, reducedKMap_id])
    (by rw [← reducedKMap_comp, h', reducedKMap_id])

variable [TopologicalSpace G]

/-- `K_G^0(X, A) ≅ K̃_G(X/A)`. -/
def degreeZeroPairEquiv (P : GTopPair G) :
    degreeK 0 P ≃ₗ[repRing ℂ G] reducedContinuousK P.quotSpace :=
  reducedKEquiv (insertZeroSphere P.quotSpace.smul_pt) (deleteZeroSphere P.quotSpace.smul_pt)
    (deleteZeroSphere_insertZeroSphere _) (insertZeroSphere_deleteZeroSphere _)

section Space

variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The inclusion of `X` into `X/∅`. -/
def inclQuot : X →[G] (GTopPair.ofSpace X : GTopPair G).quotSpace :=
  ⟨fun x ↦ Collapse.mk _ x, fun _ _ ↦ rfl⟩

/-- `X/∅` is the disjoint union of `X` and the base point. -/
theorem isClopenDecomposition_quotSpace : IsClopenDecomposition (inclQuot (G := G) X)
    (baseMap (GTopPair.ofSpace X : GTopPair G).quotSpace) := by
  have hne (x : X) : inclQuot (G := G) X x ≠ (GTopPair.ofSpace X : GTopPair G).quotSpace.pt :=
    fun h ↦ Collapse.mk_eq_pt_iff.1 h
  have hinj : Function.Injective (inclQuot (G := G) X) :=
    fun x x' h ↦ (Collapse.mk_eq_mk_iff fun h ↦ h).1 h
  have hopen {O : Set (GTopPair.ofSpace X : GTopPair G).quotSpace}
      (h : IsOpen (inclQuot (G := G) X ⁻¹' O)) : IsOpen O := by
    rw [← isClosed_compl_iff]
    exact Collapse.isClosed_iff.2 (isClosed_compl_iff.2 h)
  refine ⟨.of_continuous_injective_isOpenMap Collapse.continuous_mk hinj fun O hO ↦ hopen ?_,
    .of_continuous_injective_isOpenMap continuous_const (Function.injective_of_subsingleton _)
      fun O _ ↦ hopen ?_, ?_⟩
  · rwa [Set.preimage_image_eq _ hinj]
  · convert isOpen_empty
    ext x
    exact ⟨fun ⟨_, _, h⟩ ↦ hne x h.symm, fun h ↦ h.elim⟩
  · refine isCompl_iff.2 ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨_, h⟩
      exact hne x h.symm
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [.inl ⟨x, rfl⟩, .inr ⟨PUnit.unit, rfl⟩]

/-- `K̃_G(X/∅) ≅ K_G(X)`, the restriction to `X`. -/
def reducedQuotEquiv : reducedContinuousK (GTopPair.ofSpace X : GTopPair G).quotSpace ≃ₗ[
    repRing ℂ G] ContinuousK G X :=
  .ofBijective ((pullContinuousKAlg (inclQuot (G := G) X)
      (isClopenDecomposition_quotSpace X).left.continuous).toLinearMap ∘ₗ Submodule.subtype _) <| by
    have h := isClopenDecomposition_quotSpace (G := G) X
    refine ⟨fun y z hyz ↦ Subtype.ext (eq_of_pull_eq h hyz ?_), fun x ↦ ?_⟩
    · exact (mem_reducedContinuousK.1 y.2).trans (mem_reducedContinuousK.1 z.2).symm
    · obtain ⟨y, hy, hy'⟩ := exists_extension_by_zero h x
      exact ⟨⟨y, mem_reducedContinuousK.2 hy'⟩, hy⟩

/-- **`K_G^0(X) ≅ K_G(X)`.** -/
def degreeZeroEquiv : degreeK 0 (GTopPair.ofSpace X : GTopPair G) ≃ₗ[repRing ℂ G]
    ContinuousK G X :=
  (degreeZeroPairEquiv _).trans (reducedQuotEquiv X)

/-- The map `X → S⁰ ∧ X/∅`, `x ↦ 0 ∧ x`. -/
def zeroIncl : X →[G] suspendedPair 0 (GTopPair.ofSpace X : GTopPair G) :=
  (underlyingHom (insertZeroSphere (GTopPair.ofSpace X : GTopPair G).quotSpace.smul_pt :
    (GTopPair.ofSpace X : GTopPair G).quotSpace ⟶ suspendedPair 0 (GTopPair.ofSpace X))).comp
      (inclQuot X)

theorem continuous_zeroIncl : Continuous (zeroIncl (G := G) X) :=
  (continuous_underlyingHom _).comp (isClopenDecomposition_quotSpace X).left.continuous

/-- The isomorphism `K_G^0(X) ≅ K_G(X)` is the restriction along `X → S⁰ ∧ X/∅`. -/
theorem degreeZeroEquiv_apply (y : degreeK 0 (GTopPair.ofSpace X : GTopPair G)) :
    degreeZeroEquiv X y = pullContinuousK (zeroIncl X) (continuous_zeroIncl X) y.1 :=
  (pullContinuousK_comp (inclQuot X) (isClopenDecomposition_quotSpace X).left.continuous _
    (continuous_underlyingHom _) y.1).symm

variable {X} {X' : Type u} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']

/-- The isomorphisms `K_G^0(X) ≅ K_G(X)` are natural. -/
theorem degreeZeroEquiv_natural (f : EquivariantMap G X X')
    (y : degreeK 0 (GTopPair.ofSpace X' : GTopPair G)) :
    degreeZeroEquiv X (degreeKMap 0 (GTopPair.ofMap f) y) =
      pullContinuousK ⟨f, f.map_smul⟩ f.continuous (degreeZeroEquiv X' y) := by
  let P : GTopPair G := GTopPair.ofSpace X
  let P' : GTopPair G := GTopPair.ofSpace X'
  let i : P.quotSpace ⟶ suspendedPair 0 P := insertZeroSphere P.quotSpace.smul_pt
  let i' : P'.quotSpace ⟶ suspendedPair 0 P' := insertZeroSphere P'.quotSpace.smul_pt
  have h : i ≫ suspendedPairMap 0 (GTopPair.ofMap f) = GTopPair.quotSpaceMap (GTopPair.ofMap f) ≫
      i' := hom_ext_apply fun _ ↦ rfl
  have h1 : reducedKMap i (degreeKMap 0 (GTopPair.ofMap f) y) =
      reducedKMap (GTopPair.quotSpaceMap (GTopPair.ofMap f)) (reducedKMap i' y) := by
    refine (LinearMap.congr_fun (reducedKMap_comp i _) y).symm.trans ?_
    rw [h, reducedKMap_comp]
    rfl
  refine (congrArg (fun z : reducedContinuousK P.quotSpace ↦ pullContinuousK (inclQuot (G := G) X)
    (isClopenDecomposition_quotSpace X).left.continuous z.1) h1).trans ?_
  refine (pullContinuousK_comp (inclQuot (G := G) X)
    (isClopenDecomposition_quotSpace X).left.continuous _ (continuous_underlyingHom
      (GTopPair.quotSpaceMap (GTopPair.ofMap f))) _).symm.trans ?_
  exact pullContinuousK_comp (⟨f, f.map_smul⟩ : X →[G] X') f.continuous (inclQuot (G := G) X')
    (isClopenDecomposition_quotSpace X').left.continuous _

end Space

end TopComb

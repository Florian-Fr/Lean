module

public import TopComb.EquivariantHopf.SimpleDifferences.SphereSuspension
public import PaperLib.AlgebraicTopology.Sphere.Degree

/-!
# The boundary of the prism over a disk

T. tom Dieck, *Transformation Groups*, pp. 116–117. The value of a difference cochain on an `n`-cell
is the class of a map on `∂(I × Dⁿ) = ∂I × Dⁿ ∪ I × Sⁿ⁻¹`, which is a sphere of dimension `n`. We
fix, for `n = d + 2`, a homeomorphism of pairs
`(Dⁿ⁺¹, Sⁿ) ≅ (I × Dⁿ, ∂(I × Dⁿ))` which sends the generator of `Hₙ₊₁(Dⁿ⁺¹, Sⁿ)` to minus the
suspension `σ_z` of the generator of `Hₙ(Dⁿ, Sⁿ⁻¹)` (`TopComb.SimpleTarget.prismIso`). With this
orientation of `∂(I × Dⁿ)` the coboundary formula II(3.14) holds with the signs of the book.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti unitInterval CategoryTheory Limits
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

/-- A homeomorphism which carries one subspace onto another is an isomorphism of pairs. -/
def subsetIso {X Y : TopCat.{0}} (h : X ≃ₜ Y) {S : Set X} {T : Set Y} (hh : ∀ x, h x ∈ T ↔ x ∈ S) :
    TopPair.ofSubset S ≅ TopPair.ofSubset T where
  hom := RelativeSuspension.subsetMap (TopCat.ofHom h) fun x hx ↦ (hh x).2 hx
  inv := RelativeSuspension.subsetMap (TopCat.ofHom h.symm) fun y hy ↦
    (hh _).1 ((congrArg (· ∈ T) (h.apply_symm_apply y)).mpr hy)
  hom_inv_id := TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext h.symm_apply_apply))
  inv_hom_id := TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext h.apply_symm_apply))

variable (d : ℕ)

/-- The boundary sphere `Sⁿ⁻¹` as a subset of the disk `Dⁿ`, `n = d + 2`. -/
abbrev diskRim : Set (TopCat.disk.{0} (d + 2)) := range (diskBoundaryPair.{0} (d + 2)).map

/-- A homeomorphism `Dⁿ⁺¹ ≅ I × Dⁿ`. -/
def diskPrismHomeomorph : TopCat.disk.{0} (d + 3) ≃ₜ TopCat.of (I × TopCat.disk.{0} (d + 2)) :=
  ((diskHomeomorphCube (d + 3)).trans (cubeSplitHomeomorph (d + 2))).trans
    ((Homeomorph.refl I).prodCongr (diskHomeomorphCube (d + 2)).symm)

theorem diskPrismHomeomorph_mem_base (z : TopCat.disk.{0} (d + 3)) :
    diskPrismHomeomorph d z ∈ RelativeSuspension.base (diskRim d) ↔
      z ∈ range (diskBoundaryPair.{0} (d + 3)).map := by
  let c := diskHomeomorphCube (d + 3) z
  have h : diskPrismHomeomorph d z = (c 0, (diskHomeomorphCube (d + 2)).symm (Fin.tail c)) :=
    congrArg ((Homeomorph.refl I).prodCongr (diskHomeomorphCube (d + 2)).symm)
      (cubeSplitHomeomorph_apply c)
  refine Iff.trans ?_ (diskHomeomorphCube_mem_boundary_iff z)
  rw [Cube.boundary_fin_succ_iff, RelativeSuspension.mem_base, h]
  refine or_assoc.symm.trans (or_congr Iff.rfl ?_)
  refine (diskHomeomorphCube_mem_boundary_iff _).symm.trans ?_
  rw [Homeomorph.apply_symm_apply]

/-- The class of the disk `Dⁿ`, `n = d + 2`, in `Hₙ(Dⁿ, Sⁿ⁻¹)`. -/
def diskClass (m : ℕ) : ((diskBoundaryPair.{0} m).singularHomology (ModuleCat.of ℤ ℤ) m :
    ModuleCat ℤ) := (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) m).inv 1

/-- The suspension of the class of the disk in `Hₙ₊₁(I × Dⁿ, ∂(I × Dⁿ))`. -/
def prismClass : ((RelativeSuspension.pair (diskRim d)).singularHomology (ModuleCat.of ℤ ℤ)
    (d + 3) : ModuleCat ℤ) :=
  RelativeSuspension.suspension (diskRim d) (ModuleCat.of ℤ ℤ) (d + 2)
    (TopPair.singularHomologyMap (diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange.hom
      (ModuleCat.of ℤ ℤ) (d + 2) (diskClass (d + 2)))

/-- The isomorphism of `(Dᵐ, Sᵐ⁻¹)` induced by a linear isometry. -/
def isometryDiskIso {m : ℕ} (g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    diskBoundaryPair.{0} m ≅ diskBoundaryPair.{0} m where
  hom := TopPair.ofHom g.diskMap g.diskBoundaryMap g.diskBoundaryMap_comp_diskBoundaryInclusion
  inv := TopPair.ofHom g.symm.diskMap g.symm.diskBoundaryMap
    g.symm.diskBoundaryMap_comp_diskBoundaryInclusion
  hom_inv_id := TopPair.hom_ext_of_fst _ (by
    refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ ULift.ext (Subtype.ext ?_))
    exact (g.symm.coe_diskMap_apply_down _).trans ((congrArg g.symm
      (g.coe_diskMap_apply_down x)).trans (g.symm_apply_apply _)))
  inv_hom_id := TopPair.hom_ext_of_fst _ (by
    refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ ULift.ext (Subtype.ext ?_))
    exact (g.coe_diskMap_apply_down _).trans ((congrArg g
      (g.symm.coe_diskMap_apply_down x)).trans (g.apply_symm_apply _)))

/-- There is an isometry which changes the sign of the class of the disk. -/
theorem exists_isometry_neg_diskClass (m : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      TopPair.singularHomologyMap (isometryDiskIso g).hom (ModuleCat.of ℤ ℤ) (m + 1)
        (diskClass (m + 1)) = -diskClass (m + 1) := by
  let R := ModuleCat.of ℤ ℤ
  let v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by simp [v]
  let g := (ℝ ∙ v)ᗮ.reflection
  have hg : LinearMap.det g.toLinearMap = -1 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  have h1 := reducedSingularHomologyFunctor_map_diskBoundaryMap R g
  rw [hg, show SignType.sign (-1 : ℝ) = -1 by simp, SignType.coe_neg_one, neg_one_smul] at h1
  have := TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace (diskBoundaryPair (m + 1)) R m
  have h2 := TopPair.reducedSingularHomologyδ_naturality R (isometryDiskIso g).hom m
  have h3 : (reducedSingularHomologyFunctor R m).map (TopPair.Hom.snd (isometryDiskIso g).hom) =
      -𝟙 _ := h1
  rw [h3, Preadditive.comp_neg, Category.comp_id, ← Category.id_comp
    ((diskBoundaryPair (m + 1)).reducedSingularHomologyδ R m), ← Preadditive.neg_comp,
    Category.id_comp, cancel_mono] at h2
  refine ⟨g, ?_⟩
  exact (ConcreteCategory.congr_hom h2 (diskClass (m + 1))).symm

theorem exists_prismIso : ∃ Θ : diskBoundaryPair.{0} (d + 3) ≅ RelativeSuspension.pair (diskRim d),
    TopPair.singularHomologyMap Θ.hom (ModuleCat.of ℤ ℤ) (d + 3) (diskClass (d + 3)) =
      -prismClass d := by
  let R := ModuleCat.of ℤ ℤ
  let Θ₀ : diskBoundaryPair.{0} (d + 3) ≅ RelativeSuspension.pair (diskRim d) :=
    (diskBoundaryPair.{0} (d + 3)).isoOfSubsetRange ≪≫
      subsetIso (diskPrismHomeomorph d) (diskPrismHomeomorph_mem_base d)
  let e : ModuleCat.of ℤ ℤ ≅ (RelativeSuspension.pair (diskRim d)).singularHomology R (d + 3) :=
    (singularHomologyDiskBoundaryPairIso R (d + 3)).symm ≪≫
      TopPair.singularHomologyMapIso R Θ₀ (d + 3)
  have := RelativeSuspension.isIso_suspension (diskRim d) R (d + 2)
  let f : ModuleCat.of ℤ ℤ ≅ (RelativeSuspension.pair (diskRim d)).singularHomology R (d + 3) :=
    (singularHomologyDiskBoundaryPairIso R (d + 2)).symm ≪≫
      TopPair.singularHomologyMapIso R (diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange (d + 2) ≪≫
        @asIso _ _ _ _ (RelativeSuspension.suspension (diskRim d) R (d + 2)) this
  have he : e.hom (1 : ℤ) = TopPair.singularHomologyMap Θ₀.hom R (d + 3) (diskClass (d + 3)) := rfl
  have hf : f.hom (1 : ℤ) = prismClass d := rfl
  have hu : IsUnit (e.inv (f.hom (1 : ℤ)) : ℤ) := by
    let a := (f ≪≫ e.symm).toLinearEquiv
    refine IsUnit.of_mul_eq_one (a.symm (1 : ℤ)) ?_
    have h1 : a.symm ((a (1 : ℤ) : ℤ) • (1 : ℤ)) = (1 : ℤ) := by
      rw [smul_eq_mul, mul_one]
      exact a.symm_apply_apply (1 : ℤ)
    rw [map_smul] at h1
    exact h1
  rcases Int.isUnit_iff.1 hu with h | h
  · obtain ⟨g, hg⟩ := exists_isometry_neg_diskClass (d + 2)
    refine ⟨isometryDiskIso g ≪≫ Θ₀, ?_⟩
    have h1 := congrArg e.hom h
    rw [← ModuleCat.comp_apply, e.inv_hom_id] at h1
    rw [Iso.trans_hom, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, hg, map_neg, ← he,
      ← hf, ← h1]
    rfl
  · refine ⟨Θ₀, ?_⟩
    have h1 := congrArg e.hom h
    rw [← ModuleCat.comp_apply, e.inv_hom_id, map_neg, he, hf] at h1
    exact (neg_eq_iff_eq_neg.1 h1.symm)

/-- **The boundary of the prism.** A homeomorphism of pairs `(Dⁿ⁺¹, Sⁿ) ≅ (I × Dⁿ, ∂(I × Dⁿ))`,
`n = d + 2`, which sends the class of `Dⁿ⁺¹` to minus the suspension of the class of `Dⁿ`. -/
def prismIso : diskBoundaryPair.{0} (d + 3) ≅ RelativeSuspension.pair (diskRim d) :=
  (exists_prismIso d).choose

theorem prismIso_diskClass :
    TopPair.singularHomologyMap (prismIso d).hom (ModuleCat.of ℤ ℤ) (d + 3) (diskClass (d + 3)) =
      -prismClass d := (exists_prismIso d).choose_spec

/-- The homeomorphism `Sⁿ ≅ ∂(I × Dⁿ)`, `n = d + 2`, underlying `TopComb.SimpleTarget.prismIso`. -/
def prismSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1 ≃ₜ
    (RelativeSuspension.pair (diskRim d)).snd :=
  (Homeomorph.ulift.symm : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1 ≃ₜ
      TopCat.diskBoundary.{0} (d + 3)).trans
    (TopCat.homeoOfIso (asIso (TopPair.Hom.snd (prismIso d).hom)))

/-- `TopComb.SimpleTarget.prismSphere` as a continuous map. -/
def prismSphereMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1,
    (RelativeSuspension.pair (diskRim d)).snd) := prismSphere d

theorem prismSphere_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1) :
    prismSphere d x = TopPair.Hom.snd (prismIso d).hom (sphereUp (d + 2) x) := rfl

/-- **Values on suspensions of disks.** Let `φ : Hₙ₊₁(I × W, V) → πₙ(Z)`, `V = ∂I × W ∪ I × Q`, be
a homomorphism whose value on a map of pairs `ς` from `(Dⁿ⁺¹, Sⁿ)` is the class of `h ∘ ς`, where
`h : V → Z`. On the suspension of the class of a map `τ : (Dⁿ, Sⁿ⁻¹) → (W, Q)` it is minus the class
of `h ∘ (id × τ)` on the sphere `∂(I × Dⁿ)`. -/
theorem pairValue_suspension_disk {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
    (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) {W : TopCat.{0}} {Q : Set W}
    (h : C((RelativeSuspension.pair Q).snd, Z))
    (φ : ((RelativeSuspension.pair Q).singularHomology (ModuleCat.of ℤ ℤ) (d + 3) :
      ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Z z₀))
    (hφ : ∀ ς : diskBoundaryPair.{0} (d + 3) ⟶ RelativeSuspension.pair Q,
      φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3)
        ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
      .ofMul (sphereValue hZ z₀ (.mk (h.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2)))))))
    (τ : TopCat.disk.{0} (d + 2) ⟶ W) (hτ : MapsTo τ (diskRim d) Q) :
    φ (RelativeSuspension.suspension Q (ModuleCat.of ℤ ℤ) (d + 2)
      (TopPair.singularHomologyMap ((diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange.hom ≫
        RelativeSuspension.subsetMap τ hτ) (ModuleCat.of ℤ ℤ) (d + 2) (diskClass (d + 2)))) =
      -.ofMul (sphereValue hZ z₀ (.mk (h.comp
        ((TopPair.Hom.snd (RelativeSuspension.pairMap τ hτ)).hom.comp (prismSphereMap d))))) := by
  let R := ModuleCat.of ℤ ℤ
  let A := RelativeSuspension.pairMap τ hτ
  have h1 := ConcreteCategory.congr_hom (RelativeSuspension.suspension_naturality R τ hτ (d + 2))
    (TopPair.singularHomologyMap (diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange.hom R (d + 2)
      (diskClass (d + 2)))
  have h2 : φ (TopPair.singularHomologyMap A R (d + 3) (TopPair.singularHomologyMap
      (prismIso d).hom R (d + 3) (diskClass (d + 3)))) =
      .ofMul (sphereValue hZ z₀ (.mk (h.comp
        ((TopPair.Hom.snd A).hom.comp (prismSphereMap d))))) := by
    have h3 := hφ ((prismIso d).hom ≫ A)
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h3
    exact h3
  rw [prismIso_diskClass, map_neg, map_neg] at h2
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  refine (congrArg φ h1).trans (neg_eq_iff_eq_neg.1 h2)

end TopComb.SimpleTarget

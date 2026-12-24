module

public import TopComb.EquivariantHomotopy.DegreeCongruences.BottNaturality
public import TopComb.KTheory.EquivariantThom.ComplexRepresentations
public import TopComb.KTheory.IsolatedFixedPoints.DiskLines

/-!
# Restriction to the fixed sphere

Let `V` be a complex representation of a finite group `G`, let `S^V` be its one-point
compactification, and let `G` act trivially on `S²`. If a class of `K_G(S² × S^V)` has restriction
zero to `S² × ∞` and to `N × S^V`, then its restriction to `S² × 0` is the product of the Euler
class `λ₋₁(V) = ∑ (-1)ⁱ [Λⁱ V]`, an element of `R(G)`, and the Bott class
(`TopComb.exists_pull_sphereZeroIncl_eq`). This is a consequence of the Thom isomorphism and the
periodicity theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology

universe u

namespace TopComb

open BurnsideRing PointedGSpace EquivariantThom
open KTheory (Sphere2)

variable (G : Type u) [Group G]

/-- The one-point space with the trivial action. -/
abbrev OnePt : Type := TrivialGSpace G PUnit.{1}

/-- The 2-sphere with the trivial action, as a pointed `G`-space. -/
def pointedSphere : PointedGSpace.{0} G where
  carrier := SphereProd G (OnePt G)
  pt := (PUnit.unit, northPole)
  smul_pt _ := rfl

theorem isCompactT2_pointedSphere : IsCompactT2 (pointedSphere G) where
  compactSpace := inferInstanceAs (CompactSpace (SphereProd G (OnePt G)))
  t2Space := inferInstanceAs (T2Space (SphereProd G (OnePt G)))
  continuousConstSMul := ⟨fun _ ↦ continuous_id⟩

variable {G}

/-- The inclusion of `X` in `X × S²` at a point of the 2-sphere. -/
def sphereSlice {X : Type*} [MulAction G X] (y : TrivialGSpace G Sphere2) :
    X →[G] SphereProd G X := ⟨fun x ↦ (x, y), fun _ _ ↦ rfl⟩

/-- The restriction to `X × y` does not depend on the point `y` of the 2-sphere. -/
theorem pull_sphereSlice {X : Type*} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    (y y' : TrivialGSpace G Sphere2) (u : ContinuousK G (SphereProd G X)) :
    pullContinuousK (sphereSlice y) (continuous_id.prodMk continuous_const) u =
      pullContinuousK (sphereSlice y') (continuous_id.prodMk continuous_const) u := by
  let _ : PreconnectedSpace (TrivialGSpace G Sphere2) := inferInstanceAs (PreconnectedSpace Sphere2)
  exact DFunLike.congr_fun (pullContinuousK_homotopy (T := TrivialGSpace G Sphere2)
    (fun y ↦ sphereSlice (X := X) y) (continuous_snd.prodMk continuous_fst) y y') u

variable (V : ComplexRep G)

/-- The inclusion of `S² × 0` in `S² × S^V`. -/
def sphereZeroIncl : SphereProd G (OnePt G) →[G] SphereProd G (OnePt G) × OnePoint V :=
  ⟨fun p ↦ (p, ((0 : V) : OnePoint V)), fun g _ ↦
    congrArg (Prod.mk _) (congrArg (fun v : V ↦ (v : OnePoint V)) (smul_zero g).symm)⟩

/-- **The restriction to the fixed sphere is divisible by the Euler class.** -/
theorem exists_pull_sphereZeroIncl_eq [Finite G]
    (u : ContinuousK G (SphereProd G (OnePt G) × OnePoint V))
    (h1 : pullContinuousK (inftyIncl V (SphereProd G (OnePt G)))
      (continuous_inftyIncl V (SphereProd G (OnePt G))) u = 0)
    (h2 : pullContinuousK (prodMap (OnePoint V) (baseMap (pointedSphere G)))
      (continuous_prodMap (baseMap (pointedSphere G)) continuous_const) u = 0) :
    ∃ r : repRing ℂ G,
      pullContinuousK (sphereZeroIncl V) (continuous_id.prodMk continuous_const) u =
        productBundleK G _ (ExteriorCharacters.lambda
        (FDRep.of (Representation.ofDistribMulAction ℂ G V)) * r) * bottClass G (OnePt G) := by
  have hY := isCompactT2_pointedSphere G
  have : ContinuousConstSMul G (OnePt G) := ⟨fun _ ↦ continuous_id⟩
  obtain ⟨z, hz⟩ := exists_pull_repQuot_eq (Y := pointedSphere G) hY h1 h2
  obtain ⟨y, rfl⟩ := (complexThom V hY).surjective z
  have h3 := reducedKMap_zeroSection_complexThom V hY y
  have h4 : pullContinuousK (poleIncl (OnePt G)) (continuous_poleIncl (OnePt G)) y.1 = 0 :=
    (pull_sphereSlice _ northPole y.1).trans y.2
  obtain ⟨a, ha⟩ := exists_bottProd_eq h4
  obtain ⟨r, rfl⟩ := exists_productBundleK_punit_eq a
  refine ⟨r, ?_⟩
  have h5 : pullContinuousK (sphereZeroIncl V) (continuous_id.prodMk continuous_const) u =
      (reducedKMap (zeroSection V (pointedSphere G)) (complexThom V hY y)).1 := by
    rw [← hz]
    exact (pullContinuousK_comp _ _ _ _ _).symm
  have h6 : y.1 = productBundleK G (SphereProd G (OnePt G)) r * bottClass G (OnePt G) := by
    refine ha.symm.trans ((bottProd_apply _).trans (congrArg (· * _) ?_))
    exact pullContinuousK_productBundleK _ _ r
  rw [h5, h3, map_mul, mul_assoc]
  exact congrArg (productBundleK G (SphereProd G (OnePt G)) _ * ·) h6

end TopComb

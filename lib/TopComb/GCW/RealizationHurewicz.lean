module

public import TopComb.GCW.DifferenceTransport
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

/-!
# Realizing disk differences with constant boundary values

The relative chain difference between a map of a disk with constant boundary value
and the corresponding constant map represents its Hurewicz class. The identification
of the disk generator with the cube generator fixes the orientation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped Topology.Homotopy

namespace TopComb.RelGCWComplex.PairDifference

variable {Y : Type} [TopologicalSpace Y] {P : TopPair.{0}} {n : ℕ}

/-- The constant map from a space to a chosen point of the target. -/
def point (T : TopCat.{0}) (y : Y) : T ⟶ TopCat.of Y :=
  TopCat.ofHom (ContinuousMap.const _ y)

/-- For a based map of pairs, the underlying map agrees on the subspace with the
constant map. -/
theorem based_eq {y : Y} (φ : P ⟶ TopPair.ofSubset ({y} : Set (TopCat.of Y))) :
    P.map ≫ TopPair.Hom.fst φ = P.map ≫ point P.fst y := by
  rw [← TopPair.Hom.w]
  ext x
  exact (TopPair.Hom.snd φ x).2

/-- After projection to relative chains of the target, subtracting the constant
map just gives the relative chain map of the based map. -/
theorem chains_comp_point_π {y : Y} (φ : P ⟶ TopPair.ofSubset ({y} : Set (TopCat.of Y))) :
    chains ℤ P (TopPair.Hom.fst φ) (point P.fst y) (based_eq φ) ≫
        (TopPair.ofSubset ({y} : Set (TopCat.of Y))).singularChainComplexπ (ModuleCat.of ℤ ℤ) =
      TopPair.singularChainComplexMap φ (ModuleCat.of ℤ ℤ) := by
  let Q := TopPair.ofSubset ({y} : Set (TopCat.of Y))
  let g : P.fst ⟶ Q.snd := TopCat.ofHom (ContinuousMap.const _ ⟨y, rfl⟩)
  have h : SSet.chainComplexMap (TopCat.toSSet.map Q.map) (ModuleCat.of ℤ ℤ) ≫
      Q.singularChainComplexπ (ModuleCat.of ℤ ℤ) = 0 :=
    SSetPair.chainComplex_condition (TopPair.toSSetPair.obj Q) _
  have hz : SSet.chainComplexMap (TopCat.toSSet.map (point P.fst y)) (ModuleCat.of ℤ ℤ) ≫
      Q.singularChainComplexπ (ModuleCat.of ℤ ℤ) = 0 := by
    have e : point P.fst y = g ≫ Q.map := rfl
    erw [e, ← chainComplexMap_comp_chainComplexMap, Category.assoc, h, comp_zero]
  erw [← cancel_epi (P.singularChainComplexπ (ModuleCat.of ℤ ℤ)), ← Category.assoc,
    π_chains, Preadditive.sub_comp, hz, sub_zero, TopPair.singularChainComplexπ_pair_naturality]

/-- The homology of the relative difference followed by the quotient to the pointed
pair agrees with the induced relative homology map. -/
theorem homology_comp_point_π {y : Y} (φ : P ⟶ TopPair.ofSubset ({y} : Set (TopCat.of Y)))
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (chains ℤ P (TopPair.Hom.fst φ) (point P.fst y) (based_eq φ)) (n + 1) ≫
      (singularHomologyIsoOfSubsetSingleton (ModuleCat.of ℤ ℤ) n y).hom =
        TopPair.singularHomologyMap φ (ModuleCat.of ℤ ℤ) (n + 1) := by
  rw [singularHomologyIsoOfSubsetSingleton_hom]
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
  exact congrArg (HomologicalComplex.homologyMap · (n + 1)) (chains_comp_point_π φ)

/-- The value of a relative difference on the oriented disk generator. -/
def diskValue {n : ℕ} (f g : TopCat.disk.{0} n ⟶ TopCat.of Y)
    (h : TopCat.diskBoundaryInclusion n ≫ f = TopCat.diskBoundaryInclusion n ≫ g) :
    ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n : ModuleCat ℤ) :=
  ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) n).inv ≫
    HomologicalComplex.homologyMap (chains ℤ (diskBoundaryPair n) f g h) n).hom 1

/-- The disk pair map of a generalized loop, using the same disk-to-cube
homeomorphism that identifies the relative fundamental classes. -/
def loopDisk {y : Y} (p : Ω^ (Fin n) Y y) :
    diskBoundaryPair.{0} n ⟶ TopPair.ofSubset ({y} : Set (TopCat.of Y)) :=
  diskBoundaryPairToCube n ≫ GenLoop.toCubeBoundaryPairHom p

/-- The difference with the constant map is the integral Hurewicz class. -/
theorem diskValue_loopDisk {y : Y} (p : Ω^ (Fin (n + 1)) Y y) :
    diskValue (n := n + 1) (TopPair.Hom.fst (loopDisk p)) (point _ y) (based_eq _) =
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
  have h : (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (n + 1)).inv ≫
      HomologicalComplex.homologyMap
        (chains ℤ _ _ _ (based_eq (loopDisk p))) (n + 1) =
      GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p := by
    erw [← cancel_mono (singularHomologyIsoOfSubsetSingleton (ModuleCat.of ℤ ℤ) n y).hom,
      Category.assoc, homology_comp_point_π,
      GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom,
      singularHomologyCubeBoundaryPairIso_inv, Category.assoc,
      ← TopPair.singularHomologyMap_comp]
    rfl
  exact congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : ℤ)) h

/-- Every homology class of an (n−1)-connected target, n at least two, occurs
as a relative difference on a disk with constant boundary value. -/
theorem exists_diskValue_point {y : Y}
    (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y))
    (v : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) (n + 2) : ModuleCat ℤ)) :
    ∃ f : TopCat.disk.{0} (n + 2) ⟶ TopCat.of Y,
      ∃ h : TopCat.diskBoundaryInclusion (n + 2) ≫ f =
        TopCat.diskBoundaryInclusion (n + 2) ≫ point _ y,
        diskValue f (point _ y) h = v := by
  obtain ⟨a, ha⟩ := (HomotopyGroup.bijective_hurewicz hY).2 v
  induction a using Quotient.inductionOn with
  | _ p =>
    dsimp only at ha
    erw [HomotopyGroup.hurewicz_mk] at ha
    exact ⟨TopPair.Hom.fst (loopDisk p), based_eq (loopDisk p), (diskValue_loopDisk p).trans ha⟩

end TopComb.RelGCWComplex.PairDifference

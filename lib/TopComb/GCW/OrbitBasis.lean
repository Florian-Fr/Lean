module

public import TopComb.GCW.OrbitGenerators

/-!
# The cellular generators before taking orbits

A translated characteristic disk gives its own generator of the cellular
chain group on the original space. Its orientation is the iterated interval
suspension of the point class. Two labels from the same component give the
same vector. The resulting vectors are a basis, indexed by the orbits of the
labels under the identity component.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb

open OrbitProjection

attribute [local instance] OrbitProjection.continuousSMul

namespace DiskFamily

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]

/-- Inclusion of one disk. -/
def atLabel (x : T) (n : ℕ) : pair Unit n ⟶ pair T n :=
  map (ContinuousMap.const Unit x) n

theorem atLabel_map (q : C(T, U)) (n : ℕ) (x : T) :
    atLabel x n ≫ map q n = atLabel (q x) n :=
  TopPair.hom_ext_of_fst _ rfl

variable (R : Type) [CommRing R] (q : C(T, U)) [DiscreteTopology U]
  (hq : Function.Surjective q) (hj : ∀ x y, q x = q y → Joined x y)

/-- The free module on the discrete quotient of the parameter space
identifies with homology in the dimension of the disks. -/
def labelledIso (n : ℕ) : ModuleCat.of R (U →₀ R) ≅ group R T n :=
  have := map_isIso (ModuleCat.of R R) q hq hj n
  generators R U n ≪≫ (asIso (TopPair.singularHomologyMap (map q n)
    (ModuleCat.of R R) n)).symm

theorem labelledIso_apply (n : ℕ) (x : T) :
    (labelledIso R q hq hj n).hom (Finsupp.single (q x) 1) =
      TopPair.singularHomologyMap (atLabel x n) (ModuleCat.of R R) n (gen R Unit n ()) := by
  have := map_isIso (ModuleCat.of R R) q hq hj n
  apply (ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap (map q n) (ModuleCat.of R R) n)).1
  unfold labelledIso
  dsimp only
  erw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply (TopPair.singularHomologyMap (atLabel x n) (ModuleCat.of R R) n), ← TopPair.singularHomologyMap_comp,
    atLabel_map, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  exact (map_gen R (ContinuousMap.const Unit (q x)) n ()).symm

end DiskFamily

namespace GCellAttachment

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A B : Set X}
  {n : ℕ} (c : GCellAttachment.{0, 0, 0} G A B n)
  (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]
  (R : Type) [CommRing R] (hA : IsClosed A)

/-- Free module isomorphism from the set of N-orbits of disk labels. -/
def labelledIso :
    ModuleCat.of R ((c.orbitAttachment N).Labels →₀ R) ≅
      (TopPair.ofInclusion (X := TopCat.of X) c.subset).singularHomology (ModuleCat.of R R) n :=
  have := c.orbitLabels_discrete N
  have := c.characteristic_isIso (ModuleCat.of R R) hA n
  DiskFamily.labelledIso R (c.orbitLabels N) (c.orbitLabels_surjective N)
    (c.orbitLabels_joined N) n ≪≫
      asIso (TopPair.singularHomologyMap c.characteristic (ModuleCat.of R R) n)

/-- The basis indexed by orbits of labels. -/
def labelBasis :
    Module.Basis (c.orbitAttachment N).Labels R
      ((TopPair.ofInclusion (X := TopCat.of X) c.subset).singularHomology (ModuleCat.of R R) n : ModuleCat R) :=
  Module.Basis.ofRepr (c.labelledIso N R hA).toLinearEquiv.symm

/-- Evaluation of the basis by the characteristic disk of *any* lift of a label. -/
theorem labelBasis_apply (x : c.Labels) :
    c.labelBasis N R hA (c.orbitLabels N x) =
      TopPair.singularHomologyMap (DiskFamily.atLabel x n ≫ c.characteristic)
        (ModuleCat.of R R) n (DiskFamily.gen R Unit n ()) := by
  have := c.orbitLabels_discrete N
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  exact congrArg (TopPair.singularHomologyMap c.characteristic (ModuleCat.of R R) n)
    (DiskFamily.labelledIso_apply R (c.orbitLabels N) (c.orbitLabels_surjective N)
      (c.orbitLabels_joined N) n x)

end GCellAttachment

end TopComb

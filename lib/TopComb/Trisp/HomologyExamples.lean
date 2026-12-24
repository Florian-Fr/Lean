module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Singular.Torus.Basic
public import TopComb.Trisp.OfComplex
public import TopComb.Trisp.ReducedHomology

/-!
# The homology of trisps with a known space

By the comparison with singular homology, the homology of a trisp depends only on its space.

## Main statements

* `TopComb.GluingData.homologyZeroIso`: in degree `0` the homology is a coproduct of copies of the
  coefficients, one for every path component of the space;
  `TopComb.GluingData.homologyZeroLinearEquiv` and `TopComb.GluingData.finrank_homology_zero`: with
  coefficients in a ring it is the free module on the connected components;
* `TopComb.GluingData.reducedHomologyIsoOfSphere`,
  `TopComb.GluingData.isZero_reducedHomology_of_ne`:
  the reduced homology of a trisp whose space is homeomorphic to a sphere;
* `TopComb.GluingData.nonempty_homology_linearEquiv_of_torus`: the homology of a trisp whose space
  is homeomorphic to a product of circles is free and its ranks are the binomial coefficients;
* `TopComb.simplexBoundaryReducedHomologyIso`, `TopComb.isZero_reducedHomology_simplexBoundary`:
  the homology of the boundary of a simplex.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 3.2.
-/

@[expose] public noncomputable section

universe v u u'

open CategoryTheory Limits Opposite SSet TauCeti Convexity

open scoped Simplicial

namespace TopComb

namespace GluingData

variable {S : GluingData.{u}}

variable (S) in
/-- The homology of a trisp with coefficients in a commutative ring `k`, as a `k`-module. -/
abbrev homologyModule (k : Type u) [CommRing k] (n : ℕ) : ModuleCat.{u} k :=
  S.homology (ModuleCat.of k k) n

/-! ### Components -/

/-- The path components of the space of a trisp are open. -/
theorem isOpen_pathComponent (z : S.Space) : IsOpen (pathComponent z) := by
  rw [← isClosed_compl_iff, space_isClosed_iff]
  intro n s
  by_cases h : ∃ t, point s t ∈ pathComponent z
  · obtain ⟨t, ht⟩ := h
    convert isClosed_empty
    refine Set.eq_empty_of_forall_notMem fun t' ht' => ht' ?_
    have hj : Joined (point s t) (point s t') :=
      (PathConnectedSpace.joined t t').map (continuous_point s)
    exact Joined.trans ht hj
  · convert isClosed_univ
    exact Set.eq_univ_of_forall fun t ht => h ⟨t, ht⟩

/-- The path components of the space of a trisp are its connected components. -/
theorem pathComponent_eq_connectedComponent (z : S.Space) :
    pathComponent z = connectedComponent z := by
  refine (pathComponent_subset_component z).antisymm ?_
  have h : IsClopen (pathComponent z) := by
    refine ⟨?_, isOpen_pathComponent z⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [(isOpen_pathComponent y).mem_nhds (mem_pathComponent_self y)] with w hw hw'
    exact hy (Joined.trans hw' (Joined.symm hw))
  exact h.connectedComponent_subset (mem_pathComponent_self z)

variable (S) in
/-- The path components of the space of a trisp correspond to its connected components. -/
def pathComponentsEquiv : ZerothHomotopy S.Space ≃ ConnectedComponents S.Space :=
  Equiv.ofBijective ZerothHomotopy.toConnectedComponents ⟨by
    rintro ⟨a⟩ ⟨b⟩ h
    refine Quotient.sound (s := pathSetoid S.Space) ?_
    have h' : connectedComponent a = connectedComponent b := Quotient.exact h
    change b ∈ pathComponent a
    rw [pathComponent_eq_connectedComponent, h']
    exact mem_connectedComponent, ZerothHomotopy.toConnectedComponents_surjective⟩

section Zero

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] [AB4OfSize.{u} A]
  [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] (R : A)

variable (S) in
/-- **Homology in degree `0`** is a coproduct of copies of the coefficients, one for every path
component of the space. -/
def homologyZeroIso : S.homology R 0 ≅ ∐ fun _ : ZerothHomotopy S.Space => R :=
  S.homologyIso R 0 ≪≫ TopCat.singularHomology₀Iso S.Space R

variable (S) in
/-- If the space of a trisp is path connected, then its homology in degree `0` is the coefficient
object. -/
def homologyZeroIsoOfPathConnected [PathConnectedSpace S.Space] : S.homology R 0 ≅ R :=
  S.homologyIso R 0 ≪≫ asIso (S.Space.singularHomology₀ε R)

end Zero

section ZeroRing

variable (k : Type u) [CommRing k]

variable (S) in
/-- **The homology of a trisp in degree `0`** with coefficients in a ring is the free module on the
connected components. -/
def homologyZeroLinearEquiv :
    S.homologyModule k 0 ≃ₗ[k] (ConnectedComponents S.Space →₀ k) :=
  (S.homologyZeroIso (ModuleCat.of k k) ≪≫
    (coproductIsCoproduct fun _ : ZerothHomotopy S.Space =>
      ModuleCat.of k k).coconePointUniqueUpToIso
        (isColimitFinsuppCofan k (ZerothHomotopy S.Space))).toLinearEquiv ≪≫ₗ
    Finsupp.domLCongr S.pathComponentsEquiv

variable (S) in
/-- The rank of the homology in degree `0` is the number of connected components. -/
theorem finrank_homology_zero [Nontrivial k] [Finite (ConnectedComponents S.Space)] :
    Module.finrank k (S.homologyModule k 0) = Nat.card (ConnectedComponents S.Space) := by
  have := Fintype.ofFinite (ConnectedComponents S.Space)
  rw [(S.homologyZeroLinearEquiv k).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

end ZeroRing

/-! ### Spheres -/

section Sphere

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] [AB4OfSize.{u} A]
  [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] (R : A)

/-- **The reduced homology of a trisp whose space is an `n`-sphere** is the coefficient object in
degree `n`. -/
def reducedHomologyIsoOfSphere {n : ℕ} (e : S.Space ≃ₜ TopCat.sphere.{u} n) :
    S.reducedHomology R n ≅ R :=
  S.reducedHomologyIso R n ≪≫ (reducedSingularHomologyFunctor R n).mapIso (TopCat.isoOfHomeo e) ≪≫
    reducedSingularHomologyTopCatSphereIso R n

/-- **The reduced homology of a trisp whose space is an `n`-sphere** vanishes in all degrees
different from `n`. -/
theorem isZero_reducedHomology_of_ne {n i : ℕ} (e : S.Space ≃ₜ TopCat.sphere.{u} n) (h : i ≠ n) :
    IsZero (S.reducedHomology R i) :=
  (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R h).of_iso
    (S.reducedHomologyIso R i ≪≫
      (reducedSingularHomologyFunctor R i).mapIso (TopCat.isoOfHomeo e))

/-- In positive degrees different from `n` the homology of a trisp whose space is an `n`-sphere
vanishes. -/
theorem isZero_homology_of_ne {n i : ℕ} (e : S.Space ≃ₜ TopCat.sphere.{u} n) (h : i + 1 ≠ n) :
    IsZero (S.homology R (i + 1)) :=
  (isZero_reducedHomology_of_ne R e h).of_iso (S.reducedHomologySuccIso R i).symm

/-- The homology in degree `n + 1` of a trisp whose space is an `(n + 1)`-sphere is the coefficient
object. -/
def homologyIsoOfSphere {n : ℕ} (e : S.Space ≃ₜ TopCat.sphere.{u} (n + 1)) :
    S.homology R (n + 1) ≅ R :=
  (S.reducedHomologySuccIso R n).symm ≪≫ reducedHomologyIsoOfSphere R e

/-- The homology in degree `0` of a trisp whose space is a sphere of positive dimension is the
coefficient object. -/
def homologyZeroIsoOfSphere {n : ℕ} (e : S.Space ≃ₜ TopCat.sphere.{u} (n + 1)) :
    S.homology R 0 ≅ R :=
  have : PathConnectedSpace (TopCat.sphere.{u} (n + 1)) := inferInstance
  have := e.symm.pathConnectedSpace
  S.homologyZeroIsoOfPathConnected R

end Sphere

/-! ### Tori -/

section Torus

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- **The homology of a trisp whose space is a torus**, a product of circles with index set `ι`: the
homology in degree `m` is a free module of rank `(|ι| choose m)`. -/
theorem nonempty_homology_linearEquiv_of_torus {ι : Type u} [Finite ι]
    (e : S.Space ≃ₜ (ι → TopCat.sphere.{u} 1)) (m : ℕ) :
    Nonempty (S.homologyModule k m ≃ₗ[k] (Fin ((Nat.card ι).choose m) → k)) := by
  let H := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj
    (ModuleCat.of k k)).obj (TopCat.of (ι → TopCat.sphere.{u} 1))
  let f : S.homologyModule k m ≃ₗ[k] H := (S.homologyIso (ModuleCat.of k k) m ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv
  have : Module.Free k (ModuleCat.of k k) := inferInstanceAs (Module.Free k k)
  have : Module.Finite k (ModuleCat.of k k) := inferInstanceAs (Module.Finite k k)
  have h : Module.finrank k H = (Nat.card ι).choose m := by
    refine (ModuleCat.finrank_singularHomology_torus (ModuleCat.of k k) ι m).trans ?_
    rw [show Module.finrank k (ModuleCat.of k k) = 1 from Module.finrank_self k, mul_one]
  have : Module.Free k H := inferInstance
  have : Module.Finite k H := inferInstance
  exact ⟨f.trans (LinearEquiv.ofFinrankEq _ _ (by rw [h, Module.finrank_fin_fun]))⟩

/-- **The homology of a trisp whose space is a `2`-dimensional torus**: the homology is free of
ranks `1`, `2`, `1` in the degrees `0`, `1`, `2` and vanishes in all other degrees. -/
theorem homology_of_torus_two (e : S.Space ≃ₜ TopCat.sphere.{u} 1 × TopCat.sphere.{u} 1) :
    Nonempty (S.homologyModule k 0 ≃ₗ[k] k) ∧
    Nonempty (S.homologyModule k 1 ≃ₗ[k] (Fin 2 → k)) ∧
    Nonempty (S.homologyModule k 2 ≃ₗ[k] k) ∧
    ∀ i, 2 < i → Subsingleton (S.homologyModule k i) := by
  let e' : S.Space ≃ₜ (ULift.{u} (Fin 2) → TopCat.sphere.{u} 1) :=
    (e.trans (Homeomorph.finTwoArrow (X := TopCat.sphere.{u} 1)).symm).trans
      (Homeomorph.piCongrLeft (Y := fun _ => TopCat.sphere.{u} 1) Equiv.ulift).symm
  have h := nonempty_homology_linearEquiv_of_torus k e'
  have hc : Nat.card (ULift.{u} (Fin 2)) = 2 := by simp
  rw [hc] at h
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨f⟩ := h 0
    exact ⟨f.trans (LinearEquiv.funUnique (Fin 1) k k)⟩
  · exact h 1
  · obtain ⟨f⟩ := h 2
    exact ⟨f.trans (LinearEquiv.funUnique (Fin 1) k k)⟩
  · obtain ⟨f⟩ := h i
    rw [Nat.choose_eq_zero_of_lt hi] at f
    exact f.toEquiv.subsingleton

end Torus

end GluingData

/-! ### The boundary of a simplex -/

section Boundary

/-- The trisp of the boundary of the simplex with the `n + 2` vertices `0, …, n + 1`. -/
abbrev simplexBoundaryGluing (n : ℕ) : GluingData.{0} :=
  orderedGluing (AbstractSimplicialComplex.standardSuccSimplexBoundary n)

/-- The space of the boundary of the `(n + 1)`-simplex is an `n`-sphere. -/
def simplexBoundarySpaceHomeomorph (n : ℕ) :
    (simplexBoundaryGluing n).Space ≃ₜ TopCat.sphere.{0} n :=
  ((orderedSpaceHomeomorph (isOrderedComplex_of_linearOrder _)).trans
    (AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere n)).trans
      Homeomorph.ulift.symm

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{0} A] [Abelian A] [AB4OfSize.{0} A]
  [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] (R : A)

/-- **The reduced homology of the boundary of the `(n + 1)`-simplex** in degree `n`. -/
def simplexBoundaryReducedHomologyIso (n : ℕ) :
    (simplexBoundaryGluing n).reducedHomology R n ≅ R :=
  GluingData.reducedHomologyIsoOfSphere R (simplexBoundarySpaceHomeomorph n)

/-- **The reduced homology of the boundary of the `(n + 1)`-simplex** vanishes in the degrees
different from `n`. -/
theorem isZero_reducedHomology_simplexBoundary {n i : ℕ} (h : i ≠ n) :
    IsZero ((simplexBoundaryGluing n).reducedHomology R i) :=
  GluingData.isZero_reducedHomology_of_ne R (simplexBoundarySpaceHomeomorph n) h

end Boundary

end TopComb

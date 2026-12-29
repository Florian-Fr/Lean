module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TopComb.GCW.Obstruction
public import TopComb.GraphBraid.LabelledOrbits
public import TopComb.GraphConfiguration.EulerCharacteristic

/-!
# Invariants in the homology of configuration spaces of graphs

Let `f` be a labelling of `k` numbered points on a finite graph, and let `F` be a field of
characteristic zero. The homology of the space of `k` ordered points is a representation of the
symmetric group. The dimension of the subspace of the vectors that are fixed by all permutations
that preserve `f` is the dimension of the homology of the poset of the patterns of labelled points
whose content is the multiset of the values of `f`.

The homology of the orbit space of a free action of a finite group is the space of invariants, if
the order of the group is invertible in the coefficients. This follows from the transfer of the
covering.

## Main definitions

* `TopComb.GraphAsymptotics.invariantsHomologyEquiv`: **the homology of the orbit space of a finite
  subgroup that acts freely is the space of invariants** if its order is invertible.

## Main results

* `TopComb.GraphAsymptotics.finrank_invariants_homologyRep`: **the dimension of the invariants of
  the permutations that preserve a labelling** as the dimension of the homology of a poset of
  patterns.
* `TopComb.GraphAsymptotics.finite_homologyRep_orderedConfiguration`: the homology of the space of
  ordered points has finite dimension.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter III.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module MulAction TauCeti AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TopComb.InverseBundle
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

/-! ### Invariants and orbit spaces -/

section Transfer

variable {G : Type u} [Group G] (R : Type u) [CommRing R] {Y : Type u} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousConstSMul G Y] {H : Subgroup G} [Finite H] {B : TopCat.{u}}
  {p : TopCat.of Y ⟶ B} (hp : IsQuotientCoveringMap p H) (n : ℕ)

/-- The map in homology of the projection to the orbit space. -/
def projectionHomology (p : TopCat.of Y ⟶ B) (n : ℕ) :
    homologyRep G R Y n →ₗ[R]
      ((TopCat.toSSet.obj B).homology (ModuleCat.of R R) n : ModuleCat.{u} R) :=
  (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom

/-- The transfer in homology of the projection to the orbit space. -/
def transferHomology :
    ((TopCat.toSSet.obj B).homology (ModuleCat.of R R) n : ModuleCat.{u} R) →ₗ[R]
      homologyRep G R Y n :=
  (HomologicalComplex.homologyMap
    (hp.isCoveringMap.singularTransfer hp.finite_fiber (ModuleCat.of R R)) n).hom

variable {n}

theorem projectionHomology_transferHomology
    (x : ((TopCat.toSSet.obj B).homology (ModuleCat.of R R) n : ModuleCat.{u} R)) :
    projectionHomology R p n (transferHomology R hp n x) = Nat.card H • x := by
  have hd (b : B) : Nat.card (p ⁻¹' {b}) = Nat.card H := by
    obtain ⟨e, rfl⟩ := hp.surjective b
    exact Nat.card_congr (hp.fiberEquivGroup ⟨e, rfl⟩)
  exact congrArg (fun φ => φ.hom x)
    (hp.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hp.finite_fiber
      (ModuleCat.of R R) hd n)

theorem transferHomology_projectionHomology [Fintype H] (y : homologyRep G R Y n) :
    transferHomology R hp n (projectionHomology R p n y) =
      ∑ h : H, (homologyRep G R Y n).ρ (h : G) y := by
  have h1 := hp.chainComplexMap_comp_singularTransfer (ModuleCat.of R R)
  have h2 := congrArg (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ n).map h1
  rw [Functor.map_comp, Functor.map_sum] at h2
  refine (congrArg (fun φ => φ.hom y) h2).trans ?_
  rw [ModuleCat.hom_sum]
  exact LinearMap.sum_apply _ _ _

/-- **Invariants and orbit spaces.** Let a finite subgroup `H` act freely, with the covering
`Y → Y / H`. If the order of `H` is invertible in `R`, then the homology of `Y / H` with
coefficients in `R` is the space of the vectors in the homology of `Y` that are fixed by `H`. -/
def invariantsHomologyEquiv (hR : IsUnit (Nat.card H : R)) :
    Representation.invariants ((homologyRep G R Y n).ρ.comp H.subtype) ≃ₗ[R]
      ((TopCat.toSSet.obj B).homology (ModuleCat.of R R) n : ModuleCat.{u} R) :=
  LinearEquiv.ofBijective ((projectionHomology R p n).comp (Submodule.subtype _)) (by
    let := Fintype.ofFinite H
    have key : ∀ x : ((TopCat.toSSet.obj B).homology (ModuleCat.of R R) n : ModuleCat.{u} R),
        ∀ h : H, (homologyRep G R Y n).ρ (h : G) (transferHomology R hp n x) =
          transferHomology R hp n x := fun x h => by
      have h1 := hp.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap_of_comp_eq
        hp.finite_fiber (ModuleCat.of R R) (f := smulTop G Y (h : G))
        (MulAction.bijective (h : G)) (TopCat.ext fun y => hp.map_smul h) n
      exact congrArg (fun φ => φ.hom x) h1
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
      have h1 := transferHomology_projectionHomology R hp (y : homologyRep G R Y n)
      have h2 : ∀ h : H, (homologyRep G R Y n).ρ (h : G) (y : homologyRep G R Y n) = y := y.2
      rw [show projectionHomology R p n (y : homologyRep G R Y n) = 0 from hy, map_zero,
        Finset.sum_congr rfl fun h _ => h2 h, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R] at h1
      exact hR.smul_eq_zero.1 h1.symm
    · intro x
      refine ⟨⟨transferHomology R hp n (hR.unit⁻¹.val • x), fun h => key _ h⟩, ?_⟩
      refine (projectionHomology_transferHomology R hp _).trans ?_
      rw [← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.mul_val_inv, one_smul])

end Transfer

/-! ### Labelled points on graphs -/

section Graph

/-- The covering of the orbit space of a subgroup of the symmetric group on the space of ordered
points on a graph. -/
theorem isQuotientCoveringMap_subgroup {V E : Type*} [Finite V] [Finite E] (Γ : Multigraph V E)
    {k : ℕ} (H : Subgroup (Equiv.Perm (Fin k))) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel H (OrderedConfiguration Γ.Realization k))) H := by
  have : LocallyCompactSpace (OrderedConfiguration Γ.Realization k) :=
    (isOpen_setOf_injective (κ := Fin k) (X := Γ.Realization)).locallyCompactSpace
  have : IsCancelSMul H (OrderedConfiguration Γ.Realization k) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun σ x h => Subtype.ext (Equiv.ext fun i => by
      have h1 := OrderedConfiguration.point_smul_apply (σ : Equiv.Perm (Fin k)) x i
      rw [show (σ : Equiv.Perm (Fin k)) • x = x from h] at h1
      exact x.point_injective h1)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **The invariants of the permutations that preserve a labelling.** Let `f` be a labelling of `k`
points on a finite graph without isolated vertices, and let `F` be a field of characteristic zero.
The space of the vectors in the homology of the space of `k` ordered points that are fixed by all
permutations that preserve `f` has the dimension of the homology of the poset of the patterns of
labelled points with the content of `f` in which exactly the ends of edges at the vertices of
degree different from one are allowed. -/
theorem finrank_invariants_homologyRep {V E : Type} [Fintype V] [Fintype E] {Γ : Multigraph V E}
    (hΓ : ∀ v, Γ.degree v ≠ 0) (F : Type) [Field F] [CharZero F] {I : Type} (i : ℕ) {k : ℕ}
    (f : Fin k → I) :
    finrank F (Representation.invariants ((homologyRep (Equiv.Perm (Fin k)) F
      (OrderedConfiguration Γ.Realization k) i).ρ.comp (fiberSubgroup f).subtype)) =
    finrank F (orderHomology F i (Γ.contentPart Γ.nonleafEnds
      ((Finset.univ : Finset (Fin k)).val.map f))) := by
  let X := OrderedConfiguration Γ.Realization k
  let p : TopCat.of X ⟶ TopCat.of (orbitRel.Quotient (fiberSubgroup f) X) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hp : IsQuotientCoveringMap p (fiberSubgroup f) := isQuotientCoveringMap_subgroup Γ _
  have hF : IsUnit (Nat.card (fiberSubgroup f) : F) :=
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit
  exact (invariantsHomologyEquiv F hp hF).finrank_eq.trans
    ((Multigraph.nonempty_homotopyEquiv_labelledPoints hΓ f).some.singularHomologyIso
      (ModuleCat.of F F) i).toLinearEquiv.finrank_eq

/-- The homology of the space of ordered points is a representation of finite dimension. -/
theorem finite_homologyRep_orderedConfiguration {V E : Type} [Fintype V] [Fintype E]
    {Γ : Multigraph V E} (hΓ : ∀ v, Γ.degree v ≠ 0) (F : Type) [Field F] (i k : ℕ) :
    Module.Finite F (homologyRep (Equiv.Perm (Fin k)) F
      (OrderedConfiguration Γ.Realization k) i) :=
  Module.Finite.equiv (Multigraph.orderedHomologyEquiv hΓ F i k).symm

end Graph

end TopComb.GraphAsymptotics

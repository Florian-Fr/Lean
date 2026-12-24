module

public import TopComb.Homology.ExcisiveCouple
public import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
public import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

@[expose] public section

/-!
# Two subcomplexes of a CW complex as an excisive couple

A subcomplex `A` of a (relative) CW complex `C` is a strong deformation retract of its open radial
neighbourhood `N(A)` (`Topology.RelCWComplex.Subcomplex.radialNeighborhood`), and
`N(A ⊓ B) = N(A) ∩ N(B)`, `N(A ⊔ B) = N(A) ∪ N(B)`. Hence statements on open covers carry over to
covers by two subcomplexes. This file records the homotopy equivalence `A ≃ₕ N(A)` and the
consequence for singular homology.

* `TopComb.radialNeighborhoodEquiv`: the inclusion `A ⊆ N(A)` as a homotopy equivalence.
* `TopComb.isExcisiveCouple_sup`: two subcomplexes `A` and `B` form an excisive couple in the
  space `A ∪ B`, for all coefficients.
* `TopComb.isExcisiveCouple_of_union_eq_univ`: two subcomplexes `A` and `B` of a CW complex `X`
  with `A ∪ B = X` form an excisive couple in `X`.

Together with `TopComb.IsExcisiveCouple` this gives the Mayer–Vietoris sequences of two
subcomplexes. The gluing statements for connectivity are in `CW/ConnectivityGluing.lean`.
-/

noncomputable section

open Set Topology CategoryTheory Limits
open scoped ContinuousMap
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

universe w v u

namespace TopComb

section Equiv

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The inclusion of a subcomplex in its open radial neighbourhood, as a homotopy equivalence. -/
def radialNeighborhoodEquiv (A : Subcomplex C) : A ≃ₕ A.radialNeighborhood :=
  ContinuousMap.HomotopyEquiv.ofRetraction A.subset_radialNeighborhood
    A.radialNeighborhoodRetraction (radialNeighborhoodRetraction_inclusion A)
    A.radialNeighborhoodDeformation.symm.toHomotopy

@[simp]
theorem coe_radialNeighborhoodEquiv (A : Subcomplex C) (a : A) :
    (radialNeighborhoodEquiv A a : X) = a :=
  ContinuousMap.HomotopyEquiv.coe_ofRetraction_apply _ _ _ _ a

end Equiv

section Excisive

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The inclusion of one subset of a space in another induces a quasi-isomorphism on singular
chains if it is a homotopy equivalence. -/
theorem quasiIso_chainComplexMap_inclusion {Y : TopCat.{w}} {S N : Set Y} (hSN : S ⊆ N)
    (e : S ≃ₕ N) (he : ∀ s, (e s : Y) = s) :
    QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hSN))) R) := by
  have hinc : e.toFun = ContinuousMap.inclusion hSN := ContinuousMap.ext fun s => Subtype.ext (he s)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ← hinc]
  have h : IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom e.toFun)) := by
    rw [← e.singularHomologyIso_hom R n]
    infer_instance
  exact h

variable {X : Type w} [TopologicalSpace X] [T2Space X] {K D : Set X} [RelCWComplex K D]

/-- Restriction of `A ≃ₕ N(A)` to the points of an embedding whose range contains the complex. -/
private theorem exists_equiv_preimage {Y : Type*} [TopologicalSpace Y] {j : Y → X}
    (hj : IsEmbedding j) (hr : K ⊆ range j) (A : Subcomplex K) {S N : Set X}
    (hS : (A : Set X) = S) (hN : A.radialNeighborhood = N) :
    ∃ e : ↥(j ⁻¹' S) ≃ₕ ↥(j ⁻¹' N), ∀ s, (e s : Y) = s := by
  subst hS hN
  let e₁ : ↥(j ⁻¹' (A : Set X)) ≃ₜ (A : Set X) :=
    hj.homeomorphOfSubsetRange (A.subset_complex.trans hr)
  let e₂ : ↥(j ⁻¹' A.radialNeighborhood) ≃ₜ A.radialNeighborhood :=
    hj.homeomorphOfSubsetRange (A.radialNeighborhood_subset_complex.trans hr)
  refine ⟨(e₁.toHomotopyEquiv.trans (radialNeighborhoodEquiv A)).trans e₂.symm.toHomotopyEquiv,
    fun s => hj.injective ?_⟩
  have h₁ : ∀ y, j (e₂.symm y) = y := fun y => by
    rw [← hj.homeomorphOfSubsetRange_apply_coe (A.radialNeighborhood_subset_complex.trans hr)]
    exact congrArg Subtype.val (e₂.apply_symm_apply y)
  exact (h₁ _).trans ((coe_radialNeighborhoodEquiv A _).trans
    (hj.homeomorphOfSubsetRange_apply_coe (A.subset_complex.trans hr) s))

private theorem isExcisiveCouple_aux {Y : TopCat.{w}} {j : Y → X} (hj : IsEmbedding j)
    (hr : range j = K) {A B : Subcomplex K} (h : A ⊔ B = ⊤) :
    IsExcisiveCouple R (j ⁻¹' (A : Set X)) (j ⁻¹' (B : Set X)) := by
  have ho : ∀ A : Subcomplex K, IsOpen (j ⁻¹' A.radialNeighborhood) := fun A => by
    have hc : Continuous fun y => (⟨j y, hr ▸ mem_range_self y⟩ : K) :=
      hj.continuous.subtype_mk _
    exact A.isOpen_preimage_val_radialNeighborhood.preimage hc
  have hq : ∀ (A : Subcomplex K) {S N : Set X} (hS : (A : Set X) = S)
      (hN : A.radialNeighborhood = N) (hSN : j ⁻¹' S ⊆ j ⁻¹' N),
      QuasiIso (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hSN))) R) :=
    fun A S N hS hN hSN => by
      obtain ⟨e, he⟩ := exists_equiv_preimage hj hr.ge A hS hN
      exact quasiIso_chainComplexMap_inclusion R hSN e he
  refine .of_nhds R (ho A) (ho B) ?_ (preimage_mono A.subset_radialNeighborhood)
    (preimage_mono B.subset_radialNeighborhood) (hq A rfl rfl _) (hq B rfl rfl _)
    (hq (A ⊓ B) (coe_inf _ _) (radialNeighborhood_inf _ _) _)
  rw [← preimage_union, ← radialNeighborhood_sup, h, radialNeighborhood_top, ← hr,
    preimage_range]

/-- Two subcomplexes `A` and `B` of a (relative) CW complex form an **excisive couple** in the space
`A ∪ B`, for all coefficients. -/
theorem isExcisiveCouple_sup (A B : Subcomplex K) :
    IsExcisiveCouple R (X := TopCat.of ↥(A ⊔ B)) (Subtype.val ⁻¹' (A : Set X))
      (Subtype.val ⁻¹' (B : Set X)) := by
  have h := isExcisiveCouple_aux R (Y := TopCat.of ↥(A ⊔ B)) (j := Subtype.val)
    IsEmbedding.subtypeVal Subtype.range_coe (A := ofLE (le_sup_left : A ≤ A ⊔ B))
    (B := ofLE (le_sup_right : B ≤ A ⊔ B)) (SetLike.coe_injective (by simp [coe_sup]))
  rwa [coe_ofLE, coe_ofLE] at h

/-- Two subcomplexes `A` and `B` of a CW complex `X` with `A ∪ B = X` form an **excisive couple**,
for all coefficients. -/
theorem isExcisiveCouple_of_union_eq_univ {D : Set X} [RelCWComplex (univ : Set X) D]
    {A B : Subcomplex (univ : Set X)} (h : (A : Set X) ∪ B = univ) :
    IsExcisiveCouple R (X := TopCat.of X) (A : Set X) (B : Set X) :=
  isExcisiveCouple_aux R (Y := TopCat.of X) (j := id) .id range_id
    (SetLike.coe_injective (by rw [coe_sup, h, coe_top]))

end Excisive

end TopComb

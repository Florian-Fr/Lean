module

public import TopComb.Cech.TripleGluing
public import TopComb.CechBorel.CayleyPlane.DiskProducts

/-!
# Naturality of the connecting map of a closed pair

For a closed subspace `S` of a Hausdorff space `X` the connecting map `δ : Ȟⁿ(S; R) → Ȟⁿ⁺¹(X, S; R)`
of the pair (`TopComb.Cech.closedConnecting`) is natural: `f^* δ = δ f^*` for a map of pairs
`f : (X, S) → (Y, T)` (`TopComb.Cech.relPull_closedConnecting`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology

universe u v

namespace TopComb.Cech

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {S : Set X} {T : Set Y}

/-- The isomorphism of the group of `S` in `X` with `Ȟⁿ(S)` is given by the inclusion `S → X`. -/
theorem cohomologyToIn_cohomologyInIsoOfClosed (hS : IsClosed S) (M : ModuleCat.{max u v} R)
    (n : ℕ) (z : cohomologyIn PUnit.{1} X (empty_subset S) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set S)) M n).hom
        ((cohomologyInIsoOfClosed S M n hS).hom.hom z) =
      (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
        (empty_subset (univ : Set S)) (empty_subset S) (fun x _ => x.2)
          (empty_subset _)).hom z := by
  have := isIso_cohomologyInMap_subtypeVal S M n hS
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
  have h : (cohomologyInIsoOfClosed S M n hS).hom ≫
      cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set S)) M n =
      cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
        (empty_subset (univ : Set S)) (empty_subset S) (fun x _ => x.2) (empty_subset _) := by
    rw [cohomologyInIsoOfClosed, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z

/-- **The connecting map of a closed pair is natural**: `f^* δ = δ f^*` for a map of pairs
`f : (X, S) → (Y, T)`. -/
theorem relPull_closedConnecting (hS : IsClosed S) (hT : IsClosed T) {f : X → Y}
    (hf : Continuous f) (hST : S ⊆ f ⁻¹' T) {g : S → T} (hg : Continuous g)
    (hfg : ∀ x : S, (g x : Y) = f x) (n : ℕ) (x : RelCohomology R T ∅ n) :
    relPull R hf hST (n + 1) ((closedConnecting T (Smith.fieldCoeff.{v, u} R) n hT).hom x) =
      (closedConnecting S (Smith.fieldCoeff.{v, u} R) n hS).hom
        (relPull R hg (empty_subset _) n x) := by
  let M := Smith.fieldCoeff.{v, u} R
  obtain ⟨y, rfl⟩ : ∃ y, (cohomologyInIsoOfClosed T M n hT).hom.hom y = x :=
    ⟨(cohomologyInIsoOfClosed T M n hT).inv.hom x, by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]; rfl⟩
  let z := (cohomologyInMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) (empty_subset S)
    (empty_subset T) hST (empty_subset _)).hom y
  have key : (cohomologyInIsoOfClosed S M n hS).hom.hom z = relPull R hg (empty_subset _) n
      ((cohomologyInIsoOfClosed T M n hT).hom.hom y) := by
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
    refine ((ConcreteCategory.isIso_iff_bijective
      (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set S)) M n)).1 inferInstance).1 ?_
    refine (cohomologyToIn_cohomologyInIsoOfClosed hS M n z).trans ?_
    refine Eq.trans ?_ (cohomologyInMap_cohomologyToIn M n hg
      ((cohomologyInIsoOfClosed T M n hT).hom.hom y))
    rw [cohomologyToIn_cohomologyInIsoOfClosed hT M n y]
    have hh : Continuous fun x : S => f x := hf.comp continuous_subtype_val
    refine (cohomologyInMap_cohomologyInMap_apply M n continuous_subtype_val hf hh (fun _ => rfl)
      (empty_subset _) (empty_subset _) (empty_subset _) _ _ hST (empty_subset _)
      (fun x _ => hST x.2) (empty_subset _) y).trans ?_
    exact (cohomologyInMap_cohomologyInMap_apply M n hg continuous_subtype_val hh hfg
      (empty_subset _) (empty_subset _) (empty_subset _) _ _ _ _ _ _ y).symm
  have hT' : (closedConnecting T M n hT).hom ((cohomologyInIsoOfClosed T M n hT).hom.hom y) =
      (cohomologyInConnecting PUnit.{1} .rel (empty_subset T) M n).hom y :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((cohomologyInIsoOfClosed T M n hT).hom_inv_id_assoc
        (cohomologyInConnecting PUnit.{1} .rel (empty_subset T) M n))) y
  have hS' : (closedConnecting S M n hS).hom ((cohomologyInIsoOfClosed S M n hS).hom.hom z) =
      (cohomologyInConnecting PUnit.{1} .rel (empty_subset S) M n).hom z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((cohomologyInIsoOfClosed S M n hS).hom_inv_id_assoc
        (cohomologyInConnecting PUnit.{1} .rel (empty_subset S) M n))) z
  rw [← key]
  refine (congrArg _ hT').trans (Eq.trans ?_ hS'.symm)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
      hf (fun _ _ => rfl) (hBA := empty_subset S) (hBA' := empty_subset T) hST
      (empty_subset _))) y).symm

end TopComb.Cech

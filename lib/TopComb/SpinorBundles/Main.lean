module

public import TopComb.SpinorBundles.Gluing
public import TopComb.SpinorBundles.RealModules
public import TopComb.StiefelWhitney.FamilyMaps
public import TopComb.FramedManifolds.Index
public import TopComb.Cech.AlexanderSpanierComparison
public import TopComb.Cech.ManifoldSingularIso

/-!
# Spinor bundles

Let `ξ` be a real vector bundle of rank `8q` over a compact Hausdorff space `C` that is trivial over
a subset `P`.

* `TopComb.exists_spinorBundle`: if the restriction from `C` to `P` is injective in
  Alexander–Spanier cohomology of the degrees 1 and 2 with coefficients in `ℤ/2`, then `ξ` has a
  real Clifford bundle of rank `16^q`, the rank of an irreducible one.
* `TopComb.exists_spinorBundle_of_subsingleton`: the same for a closed topological manifold `C` and
  a subset `P` with `H¹(C, P; ℤ/2) = 0` and `H²(C, P; ℤ/2) = 0` in singular cohomology.

The bundle `ξ` is not assumed to be oriented: the condition in degree 1 gives an orientation, and
the condition in degree 2 a spin structure. See H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*
(1989), Chapter II, for the spinor bundles of a spin structure.
-/

@[expose] public section

noncomputable section

open Topology Module CategoryTheory
open TopComb.ProjectionBundle TopComb.AlexanderSpanier TopComb.FramedManifolds

namespace TopComb

/-- **Spinor bundles.** Let `ξ` be a real vector bundle of rank `8q` over a compact Hausdorff space
`C`, let `φ` be a trivialization of `ξ` over a subset `P`, and let the restriction from `C` to `P`
be injective in the cohomology of the degrees 1 and 2 with coefficients in `ℤ/2`. Then `ξ` has a
real Clifford bundle of rank `16^q`. -/
theorem exists_spinorBundle {C V : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ξ : ProjectionBundle C V} {q : ℕ} (hξ : ξ.HasRank (8 * q)) {P : Set C}
    (φ : FiberMap (.id P) (trivial P (EuclideanSpace ℝ (Fin (8 * q)))) (ξ.pullback (incl P)))
    (h₁ : Function.Injective (map (M := ZMod 2) (n := 1) (ZMod 2) (incl P)))
    (h₂ : Function.Injective (map (M := ZMod 2) (n := 2) (ZMod 2) (incl P))) :
    ∃ (N : ℕ) (S : CliffordBundle ℝ ξ (Fin N)), S.HasRank (16 ^ q) := by
  obtain ⟨κ, _, _, _, hκ, ⟨M⟩⟩ := exists_real_cliffordRep q
  rw [← hκ]
  have hmem (x : P) (v : EuclideanSpace ℝ (Fin (8 * q))) :
      v ∈ (trivial P (EuclideanSpace ℝ (Fin (8 * q)))).fiber x := by
    rw [fiber_trivial]
    exact Submodule.mem_top
  exact exists_cliffordBundle_of_module M hξ h₁ h₂ φ.op.continuous
    (fun x v ↦ φ.mem x v (hmem x v)) fun x ↦
      (injective_iff_map_eq_zero _).2 fun v ↦ φ.inj x v (hmem x v)

/-! ### Closed manifolds -/

/-- If the cohomology of the pair `(C, P)` vanishes in one degree, the restriction from `C` to `P`
is injective in this degree. -/
theorem injective_absPull_incl {k X : Type} [CommRing k] [TopologicalSpace X] (P : Set X) (n : ℕ)
    [Subsingleton (PairH k X P n)] : Function.Injective (absPull (k := k) (incl P) n) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := (absPull_val_eq_zero_iff P n x).1 hx
    rw [Subsingleton.elim a 0, map_zero]

section Manifold

variable {C H : Type} [TopologicalSpace C] [T2Space C] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H C]

variable (H)

include H

/-- For a subset of a manifold the restriction is injective in Alexander–Spanier cohomology if it is
injective in singular cohomology. -/
theorem injective_map_incl [SecondCountableTopology C] {k : Type} [CommRing k] {P : Set C} {n : ℕ}
    (h : Function.Injective (absPull (k := k) (incl P) n)) :
    Function.Injective (map (M := k) (n := n) k (incl P)) := by
  -- the comparison map from Alexander–Spanier to singular cohomology
  let e (X : Type) [TopologicalSpace X] : Cohomology X k k n →ₗ[k] AbsH k X n :=
    (Cech.cechToSingular (TopCat.of X) k (ModuleCat.of k k) n).hom ∘ₗ
      (Cech.equivAlexanderSpanier (ModuleCat.of k k) n X).symm.toLinearMap
  have he : Function.Injective (e C) := by
    have h1 := Cech.isIso_cechToSingular_of_chartedSpace (X := C) k (ModuleCat.of k k) H n
    exact ((ConcreteCategory.isIso_iff_bijective _).1 h1).1.comp
      (Cech.equivAlexanderSpanier (ModuleCat.of k k) n C).symm.injective
  have hnat (x : Cohomology C k k n) : e P (map k (incl P) x) = absPull (incl P) n (e C x) := by
    obtain ⟨y, rfl⟩ := (Cech.equivAlexanderSpanier (ModuleCat.of k k) n C).surjective x
    have h2 := Cech.equivAlexanderSpanier_naturality (M := ModuleCat.of k k) (n := n) (incl P) y
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Cech.cohomologyMap_comp_cechToSingular (TopCat.ofHom (incl P)) k (ModuleCat.of k k) n)) y
    change (Cech.cechToSingular (TopCat.of P) k (ModuleCat.of k k) n).hom
      ((Cech.equivAlexanderSpanier (ModuleCat.of k k) n P).symm _) = absPull (incl P) n
        ((Cech.cechToSingular (TopCat.of C) k (ModuleCat.of k k) n).hom
          ((Cech.equivAlexanderSpanier (ModuleCat.of k k) n C).symm _))
    rw [LinearEquiv.symm_apply_apply]
    refine Eq.trans (congrArg _ ((LinearEquiv.symm_apply_eq _).2 h2.symm)) h3
  intro x y hxy
  refine he (h ?_)
  rw [← hnat, ← hnat, hxy]

/-- **Spinor bundles over closed manifolds.** Let `ξ` be a real vector bundle of rank `8q` over a
closed manifold `C`, and let `φ` be a trivialization of `ξ` over a subset `P` with
`H¹(C, P; ℤ/2) = 0` and `H²(C, P; ℤ/2) = 0`. Then `ξ` has a real Clifford bundle of rank `16^q`. -/
theorem exists_spinorBundle_of_subsingleton [CompactSpace C] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ξ : ProjectionBundle C V} {q : ℕ}
    (hξ : ξ.HasRank (8 * q)) {P : Set C}
    (φ : FiberMap (.id P) (trivial P (EuclideanSpace ℝ (Fin (8 * q)))) (ξ.pullback (incl P)))
    (h₁ : Subsingleton (PairH (ZMod 2) C P 1)) (h₂ : Subsingleton (PairH (ZMod 2) C P 2)) :
    ∃ (N : ℕ) (S : CliffordBundle ℝ ξ (Fin N)), S.HasRank (16 ^ q) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact H C
  exact exists_spinorBundle hξ φ (injective_map_incl H (injective_absPull_incl P 1))
    (injective_map_incl H (injective_absPull_incl P 2))

end Manifold

end TopComb

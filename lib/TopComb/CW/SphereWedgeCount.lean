module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TopComb.CW.SphereWedge
import TopComb.Morse.Wedge

/-!
# The number of spheres in a wedge of spheres

A space of finite CW type that is homotopy equivalent to a wedge of `d`-dimensional spheres has
finitely many spheres in this wedge, and their number is determined by the Euler characteristic.

* `TopComb.finite_of_homotopyEquiv_sphereWedge`: the index set of the wedge is finite.
* `TopComb.eulerChar_eq_of_homotopyEquiv_sphereBouquet`: `χ(X) = 1 + (-1)^d k` if `X` is homotopy
  equivalent to the wedge `TopCat.sphereBouquet k d` of `k` spheres of dimension `d`; therefore the
  number `k` is unique (`TopComb.sphereBouquet_count_unique`).
* `TopComb.nonempty_homotopyEquiv_sphereBouquet_iff`: a `(d - 1)`-connected space with a finite CW
  structure without cells of dimension greater than `d` is homotopy equivalent to the wedge of `k`
  spheres of dimension `d` if and only if `χ(X) = 1 + (-1)^d k`.

For `d = 0` the wedge of `k` spheres of dimension `0` is a space with `k + 1` points up to homotopy,
and for `k = 0` it is a point.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 6.35, p. 100, and
  the proof of Proposition 19.11, p. 333.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap
open Topology.RelCWComplex

namespace TopComb

/-- If a space of finite CW type is homotopy equivalent to a wedge of spheres of dimension `d`, then
the number of spheres is finite. -/
theorem finite_of_homotopyEquiv_sphereWedge {X J : Type} [TopologicalSpace X] [FiniteCWType X]
    {d : ℕ} (e : X ≃ₕ TopCat.sphereWedge.{0} fun _ : J => d) : _root_.Finite J := by
  have : FiniteCWType (TopCat.sphereWedge.{0} fun _ : J => d) := e.finiteCWType_iff.1 inferInstance
  have hH := finite_singularHomology_of_finiteCWType (TopCat.sphereWedge.{0} fun _ : J => d)
    (ModuleCat.of ℚ ℚ) d
  have hR : Module.Finite ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) d).obj
      (TopCat.sphereWedge.{0} fun _ : J => d)) := by
    cases d with
    | zero =>
      have := Module.Finite.equiv (singularHomology₀SplitIso (ModuleCat.of ℚ ℚ)
        (Classical.arbitrary (TopCat.sphereWedge.{0} fun _ : J => 0)) ≪≫
          ModuleCat.biprodIsoProd _ _).toLinearEquiv
      exact Module.Finite.of_surjective (LinearMap.fst ℚ ((reducedSingularHomologyFunctor
        (ModuleCat.of ℚ ℚ) 0).obj (TopCat.sphereWedge.{0} fun _ : J => 0)) (ModuleCat.of ℚ ℚ))
        LinearMap.fst_surjective
    | succ d =>
      exact Module.Finite.equiv ((reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) d).app
        (TopCat.sphereWedge.{0} fun _ : J => d + 1)).toLinearEquiv.symm
  have := Module.Finite.equiv
    (TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := ℚ) (fun _ : J => d) d)
  have := Module.Finite.finite_basis
    (Finsupp.basisSingleOne (R := ℚ) (ι := {_i : J // d = d}))
  exact _root_.Finite.of_injective (fun j : J => (⟨j, rfl⟩ : {_i : J // d = d})) fun _ _ h =>
    congrArg Subtype.val h

/-- **The Euler characteristic of a wedge of spheres**: `χ(X) = 1 + (-1)^d k` for a space `X` that
is homotopy equivalent to the wedge of `k` spheres of dimension `d`. -/
theorem eulerChar_eq_of_homotopyEquiv_sphereBouquet {X : Type} [TopologicalSpace X]
    [FiniteCWType X] {k d : ℕ} (e : X ≃ₕ TopCat.sphereBouquet k d) :
    TauCeti.eulerChar X = 1 + (-1) ^ d * k := by
  have : FiniteCWType (TopCat.sphereBouquet k d) := e.finiteCWType_iff.1 inferInstance
  have hf (q : ℕ) : (-1 : ℤ) ^ q * (Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ)
      q).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TopCat.sphereBouquet k d))) : ℤ) =
      (if q = 0 then 1 else 0) + if q = d then (-1 : ℤ) ^ d * k else 0 := by
    have h := ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add
      (ModuleCat.of ℚ ℚ) (X := TopCat.sphereBouquet k d) q
    rw [TopCat.finrank_reducedSingularHomology_sphereBouquet, Module.finrank_self] at h
    refine (congrArg (fun a : ℕ => (-1 : ℤ) ^ q * (a : ℤ)) h).trans ?_
    split_ifs with h₁ h₂ h₂ <;> subst_vars <;> push_cast <;> ring
  rw [e.eulerChar_eq, eulerChar_eq_finsum_finrank_singularHomology _ ℚ, finsum_congr hf,
    finsum_add_distrib
      ((finite_singleton 0).subset fun q hq => by
        by_contra h
        exact hq (ite_eq_right h))
      ((finite_singleton d).subset fun q hq => by
        by_contra h
        exact hq (ite_eq_right h)),
    finsum_eq_single _ 0 fun q hq => ite_eq_right hq,
    finsum_eq_single _ d fun q hq => ite_eq_right hq,
    ite_eq_left rfl, ite_eq_left rfl]

/-- The number of spheres in a wedge of spheres of dimension `d` that is homotopy equivalent to a
given space of finite CW type is unique. -/
theorem sphereBouquet_count_unique {X : Type} [TopologicalSpace X] [FiniteCWType X] {k l d : ℕ}
    (e : X ≃ₕ TopCat.sphereBouquet k d) (e' : X ≃ₕ TopCat.sphereBouquet l d) : k = l := by
  have h := (eulerChar_eq_of_homotopyEquiv_sphereBouquet e).symm.trans
    (eulerChar_eq_of_homotopyEquiv_sphereBouquet e')
  have h' := mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℤ) ≠ 0)) (add_left_cancel h)
  exact_mod_cast h'

/-- **Highly connected finite complexes are wedges of spheres, with the number of spheres.** Let `X`
be a `(d - 1)`-connected space with a finite CW structure without cells of dimension greater than
`d`. Then `X` is homotopy equivalent to the wedge of `k` spheres of dimension `d` if and only if
`χ(X) = 1 + (-1)^d k`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_iff {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] {k d : ℕ}
    (hX : ∀ m, d < m → IsEmpty (cell (univ : Set X) m)) (h : ConnGE X ((d : ℤ) - 1)) :
    Nonempty (X ≃ₕ TopCat.sphereBouquet k d) ↔
      cwEulerChar (univ : Set X) = 1 + (-1) ^ d * k := by
  have : FiniteCWType X := (Homeomorph.Set.univ X).symm.finiteCWType
  have hχ : TauCeti.eulerChar X = cwEulerChar (univ : Set X) :=
    eulerChar_eq_cwEulerChar (Homeomorph.Set.univ X).symm.toHomotopyEquiv
  refine ⟨fun ⟨e⟩ => hχ ▸ eulerChar_eq_of_homotopyEquiv_sphereBouquet e, fun hk => ?_⟩
  obtain ⟨J, ⟨e⟩⟩ := exists_homotopyEquiv_sphereWedge_univ hX h
  have := finite_of_homotopyEquiv_sphereWedge e
  obtain ⟨e'⟩ := nonempty_homeomorph_sphereBouquet J d
  have e'' := e.trans e'.toHomotopyEquiv
  have h' := (eulerChar_eq_of_homotopyEquiv_sphereBouquet e'').symm.trans (hχ.trans hk)
  have h'' := mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℤ) ≠ 0)) (add_left_cancel h')
  obtain rfl : Nat.card J = k := by exact_mod_cast h''
  exact ⟨e''⟩

end TopComb

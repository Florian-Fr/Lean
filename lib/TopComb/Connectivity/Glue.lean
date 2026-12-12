module

public import TopComb.Connectivity.Bridge
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced

/-!
# Gluing connectivity along an open cover

`TopComb.isConnBelow_of_isOpen_cover`: if `X = U ∪ V` with `U`, `V` open, `U` and `V`
`m`-connected and `U ∩ V` `(m - 1)`-connected, then `X` is `m`-connected. In terms of
`IsConnBelow`: `IsConnBelow (m + 1) U`, `IsConnBelow (m + 1) V` and `IsConnBelow m (U ∩ V)` imply
`IsConnBelow (m + 1) X`.

The proof distinguishes three ranges of `m`.
* `m = 0`: two path-connected sets with a common point have path-connected union.
* `m = 1`: van Kampen (`TauCeti.simplyConnectedSpace_of_interior_union`).
* `m ≥ 2`: `X` is simply connected by the case `m = 1`; the reduced Mayer–Vietoris sequence gives
  `H̃_{j+1}(X) ≅ H̃_j(U ∩ V) = 0` for `j + 1 ≤ m`, and the Hurewicz theorem concludes.

This is the open-cover form of A. Björner, *Topological methods*, Handbook of Combinatorics
(1995), Lemma 10.3, which is Lemma 2.2 of arXiv:2005.05251; see A. Hatcher, *Algebraic
Topology*, Theorem 1.20 and §2.2 for van Kampen and Mayer–Vietoris.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace TopComb

/-- A simply connected space is `IsConnBelow 2`. -/
theorem isConnBelow_two_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] : IsConnBelow 2 X :=
  isConnBelow_succ_iff_isNConnected'.2 (isNConnected_one_iff_simplyConnectedSpace.2 ‹_›)

/-- `IsConnBelow 2` is simple connectivity. -/
theorem isConnBelow_two_iff_simplyConnectedSpace {X : Type*} [TopologicalSpace X] :
    IsConnBelow 2 X ↔ SimplyConnectedSpace X :=
  ⟨fun h => h.simplyConnectedSpace, fun _ => isConnBelow_two_of_simplyConnectedSpace⟩

theorem isPathConnected_of_isConnBelow_one {X : Type*} [TopologicalSpace X] {U : Set X}
    (h : IsConnBelow 1 U) : IsPathConnected U := by
  obtain ⟨_, h⟩ := (isConnBelow_one_iff U).1 h
  exact isPathConnected_iff_pathConnectedSpace.2 h

/-- The case `m = 0` of the gluing lemma: no openness is needed. -/
theorem isConnBelow_one_of_cover {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hcov : U ∪ V = Set.univ) (hU : IsConnBelow 1 U) (hV : IsConnBelow 1 V)
    (hUV : (U ∩ V).Nonempty) : IsConnBelow 1 X := by
  obtain ⟨x, hx⟩ := hUV
  have h := (isPathConnected_of_isConnBelow_one hU).union
    (isPathConnected_of_isConnBelow_one hV) ⟨x, hx⟩
  rw [hcov, ← pathConnectedSpace_iff_univ] at h
  exact (isConnBelow_one_iff X).2 ⟨⟨x⟩, h⟩

/-- The case `m = 1` of the gluing lemma (van Kampen). -/
theorem isConnBelow_two_of_isOpen_cover {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (hU' : IsConnBelow 2 U)
    (hV' : IsConnBelow 2 V) (hUV : IsConnBelow 1 (U ∩ V : Set X)) : IsConnBelow 2 X := by
  have := hU'.simplyConnectedSpace
  have := hV'.simplyConnectedSpace
  have hpc : IsPathConnected (U ∩ V) := isPathConnected_of_isConnBelow_one hUV
  have : SimplyConnectedSpace X :=
    TauCeti.simplyConnectedSpace_of_interior_union (A := U) (B := V)
      (by rw [hU.interior_eq, hV.interior_eq, hcov]) hpc
  exact isConnBelow_two_of_simplyConnectedSpace

/-- **Gluing lemma for open covers.** If `X = U ∪ V` with `U`, `V` open, `U` and `V` are
`m`-connected and `U ∩ V` is `(m - 1)`-connected, then `X` is `m`-connected. This is the
open-cover form of Lemma 2.2 of arXiv:2005.05251 (A. Björner, *Topological methods*,
Lemma 10.3). -/
theorem isConnBelow_of_isOpen_cover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) {m : ℕ}
    (hU' : IsConnBelow (m + 1) U) (hV' : IsConnBelow (m + 1) V)
    (hUV : IsConnBelow m (U ∩ V : Set X)) :
    IsConnBelow (m + 1) X := by
  match m, hU', hV', hUV with
  | 0, hU', hV', hUV =>
    exact isConnBelow_one_of_cover hcov hU' hV'
      (Set.nonempty_coe_sort.1 ((isConnBelow_zero _).1 hUV))
  | 1, hU', hV', hUV => exact isConnBelow_two_of_isOpen_cover hU hV hcov hU' hV' hUV
  | k + 2, hU', hV', hUV =>
    have hsc : SimplyConnectedSpace X :=
      (isConnBelow_two_of_isOpen_cover hU hV hcov (hU'.mono (by omega)) (hV'.mono (by omega))
        (hUV.mono (by omega))).simplyConnectedSpace
    refine isConnBelow_add_two_of_reducedHomology (n := k + 1) fun j hj => ?_
    cases j with
    | zero =>
      have : PathConnectedSpace X := inferInstance
      exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of X)
    | succ i =>
      have hMV := TopCat.reducedMayerVietorisIsoOfIsZero (Y := TopCat.of X)
        (ModuleCat.of ℤ ℤ) hU hV rfl hcov
        (IsConnBelow.isZero_reducedHomology hU' (by omega))
        (IsConnBelow.isZero_reducedHomology hV' (by omega))
        (IsConnBelow.isZero_reducedHomology hU' (by omega))
        (IsConnBelow.isZero_reducedHomology hV' (by omega))
      have hUniv := (IsConnBelow.isZero_reducedHomology (k := k + 1) hUV (by omega)).of_iso hMV
      exact hUniv.of_iso ((Homeomorph.Set.univ X).toHomotopyEquiv.reducedSingularHomologyIso
        (ModuleCat.of ℤ ℤ) (i + 1)).symm

/-- The `IsNConnected` form of `TopComb.isConnBelow_of_isOpen_cover`. -/
theorem isNConnected_of_isOpen_cover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) {n : ℕ}
    (hU' : IsNConnected n U) (hV' : IsNConnected n V) (hUV : IsConnBelow n (U ∩ V : Set X)) :
    IsNConnected n X :=
  isConnBelow_succ_iff_isNConnected'.1 (isConnBelow_of_isOpen_cover hU hV hcov
    (isConnBelow_succ_iff_isNConnected'.2 hU') (isConnBelow_succ_iff_isNConnected'.2 hV') hUV)

end TopComb

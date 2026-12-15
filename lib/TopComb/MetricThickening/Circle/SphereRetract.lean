module

public import TopComb.Index.Antipodal
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

@[expose] public section

/-!
# Spaces that retract onto a sphere

If a space `S` homeomorphic to the sphere `Sⁿ`, `n ≥ 1`, is a retract of a space `Y` (continuous
maps `i : S → Y` and `q : Y → S` with `q ∘ i = id`), then the `n`-th integral singular homology
and cohomology groups of `Y` are nonzero and its `n`-th homotopy groups at the points of `i(S)`
are nontrivial (`nontrivial_of_sphere_retract`). This is the argument of Corollary 21 of
arXiv:1907.06276, where `S = ∂B_{2k}` and `Y = VR^m(S¹; r)`.

Homology and cohomology are TauCeti's singular homology and cohomology with coefficients in `ℤ`;
homotopy groups are Mathlib's `π_ n`. The groups of the sphere are nonzero by TauCeti: its
homology (`ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ`) and cohomology
(`TauCeti.singularCohomologyTopCatSphereEquiv`), `πₙ(Sⁿ) ≠ 0` for `n ≥ 2`
(`TauCeti.nontrivial_homotopyGroup_sphere`) and the fundamental group of the circle
(`Circle.nontrivial_fundamentalGroup`).
-/

noncomputable section

namespace TopComb.CircleThickening

open CategoryTheory Limits AlgebraicTopology TopComb

universe u

/-- The `n`-th singular homology of a space with integer coefficients. -/
abbrev intHomology (n : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)

/-- The `n`-th singular cohomology of a space with integer coefficients. -/
abbrev intCohomology (n : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℤ :=
  (TopCat.of Y).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]

/-! ### Retracts -/

theorem not_isZero_intHomology_of_retract (n : ℕ) (i : C(S, Y)) (q : C(Y, S))
    (h : q.comp i = ContinuousMap.id S) (hS : ¬ IsZero (intHomology n S)) :
    ¬ IsZero (intHomology n Y) := by
  intro hY
  apply hS
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  have hcomp : F.map (TopCat.ofHom i) ≫ F.map (TopCat.ofHom q) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    congr 1
    ext x
    exact congrArg (fun f : C(S, S) => f x) h
  rw [IsZero.iff_id_eq_zero, ← hcomp, hY.eq_of_tgt (F.map (TopCat.ofHom i)) 0, zero_comp]

theorem not_isZero_intCohomology_of_retract (n : ℕ) (i : C(S, Y)) (q : C(Y, S))
    (h : q.comp i = ContinuousMap.id S) (hS : ¬ IsZero (intCohomology n S)) :
    ¬ IsZero (intCohomology n Y) := by
  intro hY
  apply hS
  have hcomp : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom q) n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom i) n = 𝟙 _ := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    congr 1
    ext x
    exact congrArg (fun f : C(S, S) => f x) h
  rw [IsZero.iff_id_eq_zero, ← hcomp,
    hY.eq_of_tgt (TopCat.singularCohomologyMap (TopCat.ofHom q) n) 0, zero_comp]

theorem nontrivial_homotopyGroup_of_retract (n : ℕ) (i : C(S, Y)) (q : C(Y, S))
    (h : q.comp i = ContinuousMap.id S) (s : S) [Nontrivial (HomotopyGroup (Fin n) S s)] :
    Nontrivial (HomotopyGroup (Fin n) Y (i s)) := by
  have hq : q (i s) = s := congrArg (fun f : C(S, S) => f s) h
  have hinj : Function.Injective (HomotopyGroup.map (N := Fin n) i (rfl : i s = i s)) :=
    Function.LeftInverse.injective (g := HomotopyGroup.map q hq)
      (HomotopyGroup.map_map_of_comp_eq_id q i rfl hq h)
  exact hinj.nontrivial

/-! ### The groups of the sphere -/

theorem not_isZero_intHomology_sphere {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsZero (intHomology n (Examples.Sphere n)) := by
  intro h
  have hrank := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
    (ModuleCat.of ℤ ℤ) (E := EuclideanSpace ℝ (Fin (n + 1))) (d := n)
    (finrank_euclideanSpace_fin) n
  have := ModuleCat.subsingleton_of_isZero h
  rw [Module.finrank_zero_of_subsingleton] at hrank
  have hn0 : n ≠ 0 := by omega
  simp [hn0] at hrank

theorem not_isZero_intCohomology_sphere {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsZero (intCohomology n (Examples.Sphere n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  let e : TopCat.sphere.{0} (m + 1) ≅ TopCat.of (Examples.Sphere (m + 1)) :=
    TopCat.isoOfHomeo Homeomorph.ulift
  have h' : IsZero ((TopCat.sphere.{0} (m + 1)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (m + 1)) :=
    h.of_iso ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (m + 1)).mapIso e.op).symm
  have hsub := ModuleCat.subsingleton_of_isZero h'
  let E := TauCeti.singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) m
  have h10 : E.symm (1 : ℤ) = E.symm (0 : ℤ) := hsub.elim _ _
  exact one_ne_zero (E.symm.injective h10)

theorem nontrivial_homotopyGroup_sphere {n : ℕ} (hn : 1 ≤ n) (x : Examples.Sphere n) :
    Nontrivial (HomotopyGroup (Fin n) (Examples.Sphere n) x) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    let e : Examples.Sphere 1 ≃ₜ Circle := TauCeti.EuclideanSpace.sphereHomeomorphCircle
    have := Circle.nontrivial_fundamentalGroup (e x)
    have : Nontrivial (HomotopyGroup (Fin 1) Circle (e x)) :=
      HomotopyGroup.pi1EquivFundamentalGroup.nontrivial
    exact (HomotopyGroup.homeomorphEquiv e x).nontrivial
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact TauCeti.nontrivial_homotopyGroup_sphere (E := EuclideanSpace ℝ (Fin (m + 3)))
      finrank_euclideanSpace_fin x

/-- **The retraction argument of Corollary 21 of arXiv:1907.06276.** If a space `S` homeomorphic to
`Sⁿ`, `n ≥ 1`, is a retract of `Y`, then `Hₙ(Y; ℤ) ≠ 0`, `Hⁿ(Y; ℤ) ≠ 0` and `πₙ(Y, i(s))` is
nontrivial for every `s ∈ S`. -/
theorem nontrivial_of_sphere_retract {n : ℕ} (hn : 1 ≤ n) (e : S ≃ₜ Examples.Sphere n)
    (i : C(S, Y)) (q : C(Y, S)) (h : q.comp i = ContinuousMap.id S) :
    ¬ IsZero (intHomology n Y) ∧ ¬ IsZero (intCohomology n Y) ∧
      ∀ s : S, Nontrivial (HomotopyGroup (Fin n) Y (i s)) := by
  let eS : TopCat.of S ≅ TopCat.of (Examples.Sphere n) := TopCat.isoOfHomeo e
  refine ⟨not_isZero_intHomology_of_retract n i q h fun hS => not_isZero_intHomology_sphere hn
      (hS.of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).mapIso eS).symm),
    not_isZero_intCohomology_of_retract n i q h fun hS => not_isZero_intCohomology_sphere hn
      (hS.of_iso ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        n).mapIso eS.op)),
    fun s => ?_⟩
  have := nontrivial_homotopyGroup_sphere hn (e s)
  have : Nontrivial (HomotopyGroup (Fin n) S s) :=
    (HomotopyGroup.homeomorphEquiv (N := Fin n) e s).nontrivial
  exact nontrivial_homotopyGroup_of_retract n i q h s

end TopComb.CircleThickening

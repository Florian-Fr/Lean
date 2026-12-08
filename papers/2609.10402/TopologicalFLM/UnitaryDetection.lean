module

public import TopologicalFLM.UnitaryStability
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product

/-! A degree-three generator on the unitary group comes from the special
unitary group. Naturality then detects its full chain of Steenrod iterates
on the special unitary group. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory MonoidalCategory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

/-- All degree-three classes on the unitary group come from the special unitary factor
of the determinant splitting, for any abelian coefficient group. -/
theorem unitary_degree_three_from_special {n : ℕ} (i : Fin n) (M : ModuleCat.{0} ℤ) :
    Function.Surjective (pull (specialUnitaryRetraction i) M 3) := by
  let Z := _root_.TopCat.of (SU n)
  let c : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let e := (unitaryDetHomeomorph i).trans (c.prodCongr (Homeomorph.refl (SU n)))
  let p : C(TopCat.sphere.{0} 1 × SU n, SU n) := ContinuousMap.snd
  have proj : p.comp e.toHomotopyEquiv.toFun = specialUnitaryRetraction i :=
    ContinuousMap.ext (unitaryDetHomeomorph_snd i)
  intro x
  let v := pull e.symm.toHomotopyEquiv.toFun M 3 x
  obtain ⟨y, hy⟩ := (TopCat.mem_range_singularCohomologyMap_snd_sphere_iff
    (k := ℤ) (M := M) (n := 2) (d := 0) Z v).2
    ((special_unitary_degree_two_vanishes n (Nat.zero_lt_of_lt i.isLt) M).elim _ _)
  change pull p M 3 y = v at hy
  refine ⟨y, ?_⟩
  rw [← proj, pull_comp, hy]
  change pull e.toHomotopyEquiv.toFun M 3 (pull e.symm.toHomotopyEquiv.toFun M 3 x) = x
  rw [← pull_comp]
  have idmap : e.symm.toHomotopyEquiv.toFun.comp e.toHomotopyEquiv.toFun = ContinuousMap.id _ :=
    ContinuousMap.ext e.symm_apply_apply
  rw [idmap]
  simp [pull]

/-- The two special unitary maps identify degree-three cohomology in every positive rank. -/
theorem unitary_retraction_bijective_degree_three {n : ℕ} (i : Fin n) (M : ModuleCat.{0} ℤ) :
    Function.Bijective (pull (specialUnitaryRetraction i) M 3) := by
  refine ⟨?_, unitary_degree_three_from_special i M⟩
  intro x y h
  have comp : (specialUnitaryRetraction i).comp (suInclusion n) = ContinuousMap.id _ :=
    ContinuousMap.ext (specialPart_inclusion i)
  have hx := pull_comp (suInclusion n) (specialUnitaryRetraction i) M 3 x
  have hy := pull_comp (suInclusion n) (specialUnitaryRetraction i) M 3 y
  rw [comp] at hx hy
  simpa [pull] using hx.trans ((congrArg (pull (suInclusion n) M 3) h).trans hy.symm)

/-- Both degrees in the unitary detection argument hold on the special unitary group
using the Wu data of the unitary group alone. -/
theorem special_unitary_from_unitary_wu {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (t : Wu (Unitary n) n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SU n)) :
    Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V) := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := unitary_degree_three_from_special i (co (ZMod 2)) (t.x (seq 0))
  apply Wu.detect_iterate K t y hn _ e
  intro hz
  let m := Nat.log 2 (n-1)
  have h := t.iterate_map (specialUnitaryRetraction i) y m
  change pull (specialUnitaryRetraction i) _ (degree (seq 0)) y = t.x (seq 0) at hy
  rw [hy, t.iterate_eq m (seq_log_le hn), hz, map_zero] at h
  exact t.nonzero _ (seq_ge m) (seq_log_le hn) h.symm

/-- The unitary Chern suspension data alone imply the special unitary vertex estimate. -/
theorem special_unitary_from_unitary_chern {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (s : SuspensionData (Unitary n) n) (hn : 2 ≤ n)
    (e : HomotopyEquiv K.Realization (SU n)) : Estimates 3 n (Fintype.card V) :=
  (special_unitary_from_unitary_wu K s.toWu hn e).2

end TopologicalFLM.Geometry

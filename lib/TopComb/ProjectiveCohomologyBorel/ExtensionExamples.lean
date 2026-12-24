module

public import TopComb.ClassifyingSpaces.Circle.TorusRing
public import TopComb.Cohomology.LieGroups.SpecialUnitaryBlocks
public import TopComb.ProjectiveCohomologyBorel.ThirdDegree

/-!
# Projective classes for tori and unitary groups

For a torus, a unitary group or a special unitary group `G` and every commutative ring `k`, every
projective class `u ∈ H²(X; k)` of a `G`-space `X` is the restriction of a class of `H²(X_G; k)`:

* `TopComb.JoinBorel.exists_extension_torus`;
* `TopComb.JoinBorel.exists_extension_unitary`;
* `TopComb.JoinBorel.exists_extension_specialUnitary`.

For a torus `H³(BG; k) = 0`, since the cohomology of `BG` is concentrated in even degrees. For the
other groups `H²(G; k) = 0`, and this implies `H³(BG; k) = 0`.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopCat

namespace TopComb.JoinBorel

open TopComb.Geometry

variable {k : Type} [CommRing k] {n : ℕ} {X : Type} [TopologicalSpace X]
  {u : CohomologyGroup k (of X) 2}

/-- Every projective class of a space with an action of the torus `(S¹)ᵐ` is the restriction of a
class of the Borel construction. -/
theorem exists_extension_torus {m : ℕ} [MulAction (Fin m → Circle) X]
    [ContinuousSMul (Fin m → Circle) X] (hu : IsProjectiveClass n u)
    (e : MilnorJoin (Fin m → Circle)) :
    ∃ y, cohomologyMap (fiberIncl (Fin m → Circle) X e) 2 y = u :=
  have := subsingleton_cohomology_torus_of_odd k m (by decide : Odd 3)
  exists_extension hu (fun g ↦ cohomologyMap_translation g 2 u) (fun t _ ↦ Subsingleton.elim t 0) e

/-- The target of a `2`-connected map from a path connected space `Y` with `H²(Y; k) = 0` is path
connected and has `H² = 0`. -/
theorem pathConnected_subsingleton_of_isNConnected {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [PathConnectedSpace Y] {f : C(Y, Z)} (hf : f.IsNConnected 2)
    (hY : Subsingleton (CohomologyGroup k (of Y) 2)) :
    PathConnectedSpace Z ∧ Subsingleton (CohomologyGroup k (of Z) 2) := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have h := (ModuleCat.mono_iff_injective _).1
    (hf.mono_singularCohomologyMap k k (ModuleCat.of k k) le_rfl)
  refine ⟨⟨⟨f y⟩, fun a b ↦ ?_⟩, h.subsingleton⟩
  obtain ⟨a', ha⟩ := hf.exists_joined a
  obtain ⟨b', hb⟩ := hf.exists_joined b
  exact ha.symm.trans (((PathConnectedSpace.joined a' b').map f.continuous).trans hb)

variable (k) in
/-- The unitary group `U(m)`, `m ≥ 1`, is path connected, and `H²(U(m); k) = 0`. -/
theorem pathConnected_subsingleton_unitary {m : ℕ} (hm : m ≠ 0) :
    PathConnectedSpace (Unitary m) ∧ Subsingleton (CohomologyGroup k (of (Unitary m)) 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := Nat.exists_eq_succ_of_ne_zero hm
  let h : TopCat.sphere.{0} 1 ≃ₜ Unitary 1 := Homeomorph.ulift.trans
    (EuclideanSpace.sphereHomeomorphCircle.trans
      (Matrix.UnitaryGroup.detCircleEquivOfUnique (Fin 1)).symm.toHomeomorph)
  have : PathConnectedSpace (Unitary 1) := h.surjective.pathConnectedSpace h.continuous
  have h₂ : Subsingleton (CohomologyGroup k (TopCat.sphere.{0} 1) 2) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_topCatSphere_of_ne k (ModuleCat.of k k) 1 1 (by decide))
  exact pathConnected_subsingleton_of_isNConnected (unitary_blocks_connected r 1)
    (bijective_cohomologyMap_homeomorph k h 2).1.subsingleton

variable (k) in
/-- The special unitary group `SU(m)`, `m ≥ 1`, is path connected, and `H²(SU(m); k) = 0`. -/
theorem pathConnected_subsingleton_specialUnitary {m : ℕ} (hm : m ≠ 0) :
    PathConnectedSpace (SU m) ∧ Subsingleton (CohomologyGroup k (of (SU m)) 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := Nat.exists_eq_succ_of_ne_zero hm
  have : Subsingleton (SU 1) := ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i j ↦ by
    have h (A : SU 1) : A.1 0 0 = 1 :=
      (Matrix.det_fin_one A.1).symm.trans (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h, h])⟩
  have : Unique (SU 1) := uniqueOfSubsingleton 1
  exact pathConnected_subsingleton_of_isNConnected (special_unitary_blocks_connected r 1 one_pos)
    (ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace
      (ModuleCat.of k k) k (ModuleCat.of k k) (of (SU 1)) two_ne_zero))

/-- Every projective class of a space with an action of the unitary group `U(m)`, `m ≥ 1`, is the
restriction of a class of the Borel construction. -/
theorem exists_extension_unitary {m : ℕ} (hm : m ≠ 0) [MulAction (Unitary m) X]
    [ContinuousSMul (Unitary m) X] (hu : IsProjectiveClass n u) (e : MilnorJoin (Unitary m)) :
    ∃ y, cohomologyMap (fiberIncl (Unitary m) X e) 2 y = u :=
  have h := pathConnected_subsingleton_unitary k hm
  have := h.1
  exists_extension_of_subsingleton hu h.2 e

/-- Every projective class of a space with an action of the special unitary group `SU(m)`, `m ≥ 1`,
is the restriction of a class of the Borel construction. -/
theorem exists_extension_specialUnitary {m : ℕ} (hm : m ≠ 0) [MulAction (SU m) X]
    [ContinuousSMul (SU m) X] (hu : IsProjectiveClass n u) (e : MilnorJoin (SU m)) :
    ∃ y, cohomologyMap (fiberIncl (SU m) X e) 2 y = u :=
  have h := pathConnected_subsingleton_specialUnitary k hm
  have := h.1
  exists_extension_of_subsingleton hu h.2 e

end TopComb.JoinBorel

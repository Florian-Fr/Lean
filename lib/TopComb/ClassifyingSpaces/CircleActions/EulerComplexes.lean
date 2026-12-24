module

public import TopComb.ClassifyingSpaces.CircleActions.CircleComplexes
public import TopComb.ClassifyingSpaces.CircleActions.EulerClass

/-!
# The hypotheses for Euler classes of circle actions on complexes

Let `X` be an `S¹`-complex of bounded dimension with finitely many isotropy groups. The localization
theorem holds for the fixed point set `X^G`. So `X` satisfies the hypotheses of the theory of Euler
classes as soon as `X` and `X^G` are cohomology spheres, and if `X^G` is empty, then a power of the
class `t` of `X_G` is zero.

* `TopComb.CircleEuler.sphereAction_of_complex`: the case with fixed points;
* `TopComb.CircleEuler.exists_baseClass_pow_eq_zero_of_complex`: the case without fixed points.
-/

@[expose] public section

open Set MulAction

namespace TopComb.CircleEuler

open CircleBorel

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (L : GCWComplex Circle (univ : Set X)) (K : Type) [Field K] [CharZero K] {d : ℕ}

include L

/-- **The hypotheses for the Euler class** hold for an `S¹`-complex `X` of bounded dimension with
finitely many isotropy groups, if `X` and `X^G` have the cohomology of spheres. -/
theorem sphereAction_of_complex (hd : L.skeletonLT d = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) {n r : ℕ}
    (hX : IsSphere K X n) (hF : IsSphere K (fixedSetSubMulAction Circle X) r) :
    SphereAction K X n r :=
  ⟨hX, hF, isCircleLocalIso_of_complex L K hd hfin⟩

/-- For an `S¹`-complex of bounded dimension with finitely many isotropy groups and without fixed
points some power of the class `t` is zero. -/
theorem exists_baseClass_pow_eq_zero_of_complex (hd : L.skeletonLT d = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite)
    (hF : fixedPoints Circle X = ∅) : ∃ k, baseClass K X ^ k = 0 := by
  let f : EquivariantMap Circle X (subMulActionCompl (fixedSetSubMulAction Circle X)) :=
    { toFun := fun x ↦ ⟨x, fun hx ↦ (hF ▸ hx : x ∈ (∅ : Set X))⟩
      continuous_toFun := by fun_prop
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨k, hk⟩ := exists_baseClass_pow_eq_zero K
    (isFiniteSubgroupType_compl_of_complex L hd hfin)
  exact ⟨k, baseClass_pow_eq_zero_of_map f hk⟩

end TopComb.CircleEuler

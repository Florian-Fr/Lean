module

public import TopComb.EquivariantHomotopy.StableStem.DegreeHom
public import TopComb.EquivariantHomotopy.StableTheories.StemAction
public import TopComb.KTheory.EquivariantDegrees.DegreeZero
public import TopComb.KTheory.EquivariantStable.CompactSpaces
public import TopComb.KTheory.EquivariantStable.SelfMapCoefficients

/-!
# The operation of the stable stem on equivariant K-theory

Let `G` be a finite group. The groups of the stable theory `K̃_G^*` are modules over the ring `ω₀ᴳ`
of stable self-maps of `S⁰`: the class of a pointed `G`-map `f : S^V → S^V` acts by the map which
`f ∧ id : S^V ∧ X → S^V ∧ X` induces under the suspension isomorphism.

* `TopComb.EquivariantStable.stem_smul_stableK`: if `f^* b_V = r b_V` with `r ∈ R(G)`, then the
  class of `f` acts on `K̃_G^*(X)` as the multiplication by `r`.
* `TopComb.EquivariantStable.pull_selfMap_of_subsingleton`: for the trivial group and `V ≠ 0` the
  coefficient `r` is the degree of `f`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (8.13), Exercise 9, p. 160, and
IV (10.22), Exercise 6, p. 292.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology OnePoint Module

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

universe u

/-! ### The operation of the class of a self-map -/

section Operation

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : ∀ X, C X → IsCompactT2 X)
  (hT : IsTransferStable C)

/-- **The operation of `ω₀ᴳ` on equivariant K-theory.** Let `f : S^V → S^V` be a pointed `G`-map and
`f^* b_V = r b_V` with `r ∈ R(G)`. Then the class of `f` in `ω₀ᴳ` acts on the groups `K̃_G^*(X)` as
the multiplication by `r`. -/
theorem stem_smul_stableK (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (V : ComplexRep G)
    {f : SphereSelfMap G V} {r : repRing ℂ G}
    (hr : pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
      r • complexBottK V)
    (x : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)) :
    letI := (stableK C hC).stemModule hT a X
    (stemClass f • (show ((stableK C hC).h a).obj (.op X) from x) :
      ((stableK C hC).h a).obj (.op X)) = (show ((stableK C hC).h a).obj (.op X) from r • x) := by
  let := (stableK C hC).stemModule hT a X
  have := (stableK C hC).isIso_σRep V a X (hT.suspension.obj V X).property
  refine (ConcreteCategory.bijective_of_isIso
    ((stableK C hC).σRep V a X (hT.suspension.obj V X).property)).1 ?_
  refine ((stableK C hC).stem_smul_stemClass hT a X V f x).trans ?_
  have h : ∀ {n n' : ℕ} (e : n = n') (z : (suspendedK C n).obj (.op (hT.suspension.obj V X))),
      (suspendedK C n').map (StableExtension.smashHom hT.suspension V f X).op
        ((degreeShift C e).app _ z) = (degreeShift C e).app _ ((suspendedK C n).map
          (StableExtension.smashHom hT.suspension V f X).op z) := by
    rintro n _ rfl z
    rfl
  refine (h _ _).trans (congrArg _ ?_)
  exact reducedKMap_smash_complexDegreeThom hr (hC _ X.property) _ x

end Operation

/-! ### The trivial group -/

section TrivialGroup

variable {T : Type} [Group T] [Subsingleton T] [Finite T]

/-- For the trivial group an element of `ω₀` is the multiple of the unit element by its degree. -/
theorem stemClass_eq_intCast (V : ComplexRep T) (hV : 0 < finrank ℂ V) (f : SphereSelfMap T V) :
    stemClass f = (sphereFixedDegree f ⊤ : StableStem T) := by
  refine stableStem_ext fun H ↦ ?_
  obtain rfl : H = ⊤ := (Subgroup.eq_top_iff' H).2 fun g ↦ by
    rw [Subsingleton.elim g 1]
    exact one_mem H
  have h : repFixed V (⊤ : Subgroup T) = ⊤ := Submodule.eq_top_iff'.2 fun v g _ ↦ by
    rw [Subsingleton.elim g 1, one_smul]
  rw [map_intCast, stemDegree_stemClass, Int.cast_id]
  rw [h, finrank_top, finrank_real_of_complex]
  omega

/-- **The coefficient of a self-map for the trivial group.** For a pointed map `f : S^V → S^V`,
`V ≠ 0`, the pullback `f^* b_V` is the multiple of the Bott class by the degree of `f`. -/
theorem pull_selfMap_of_subsingleton (V : ComplexRep T) (hV : 0 < finrank ℂ V)
    (f : SphereSelfMap T V) :
    pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
      (sphereFixedDegree f ⊤ : repRing ℂ T) • complexBottK V := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨r, hr⟩ := exists_pull_selfMap_complexBottK f
  suffices h : r = (sphereFixedDegree f ⊤ : repRing ℂ T) by rw [hr, h]
  let P := TrivialGSpace T PUnit.{1}
  have : ContinuousSMul T P := ⟨continuous_snd⟩
  let X : (compactT2.{0, 0} T).FullSubcategory :=
    ⟨(GTopPair.ofSpace P : GTopPair T).quotSpace, isCompactT2_quotSpace_ofSpace P⟩
  let y := (degreeZeroEquiv (G := T) P).symm 1
  let := (compactK.{0, 0} T).stemModule isTransferStable_compactT2 (0, 0) X
  have h1 := stem_smul_stableK (fun _ h ↦ h) isTransferStable_compactT2 (0, 0) X V hr y
  rw [stemClass_eq_intCast V hV f, Int.cast_smul_eq_zsmul] at h1
  have h2 : r • y = sphereFixedDegree f ⊤ • y := h1.symm
  have h3 := congrArg (degreeZeroEquiv (G := T) P) h2
  rw [map_smul, map_zsmul, LinearEquiv.apply_symm_apply] at h3
  refine productBundleK_injective_of_fixed (X := P) PUnit.unit (fun _ ↦ rfl) ?_
  rw [map_intCast]
  rw [Algebra.smul_def, mul_one, zsmul_one] at h3
  exact h3

end TrivialGroup

end TopComb.EquivariantStable

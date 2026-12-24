module

public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TheoryModules
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizedAction

/-!
# Euler classes and the action of `ω₀ᴳ` as products with stable cohomotopy

Let `h` be a stable equivariant homology or cohomology theory with suspension isomorphisms for a
class `𝒜` of complex representations. The sum of the groups of `h` for a pointed `G`-space is a
module over the graded ring of the stable maps of spheres. The multiplication with the Euler class
of a representation `V`, the operators of the maps `S^V → S^W` on a cohomology theory, and the
module structure over the ring `ω₀ᴳ` are special cases (T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, III §3, p. 194).

* `StableCohomologyTheoryOver.smul_eq_euler`, `StableHomologyTheoryOver.smul_eq_euler`: the product
  with the element of the inclusion `S⁰ → S^V`.
* `StableCohomologyTheoryOver.smul_ofSphereMap`: the product with the element of a map `S^V → S^W`.
* `StableCohomologyTheoryOver.smul_ofSphereMap_stem`,
  `StableHomologyTheoryOver.smul_ofSphereMap_stem`: the product with the element of a map
  `S^V → S^V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  [C.IsClosedUnderIsomorphisms] (hC : IsGradedActionStable 𝒜 C) {A : Type v} [AddCommGroup A]
  [DecidableEq A] {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- **The product with the element of a map `f : S^V → S^W` is the operator of `f`** which is
defined for the localization. The class `C` is closed under suspensions with all complex
representations. -/
theorem smul_ofSphereMap (hC' : IsSuspensionStable C) (f : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X) :
    (T.cohomotopyModule hC X).smul (.op (CohomotopyRingOver.ofSphereMap hV hW f)) x =
      T.sphereOp hC' hV hW f X x :=
  T.susp_injective hC' hV X ((T.repShift_smul_ofSphereMap hC hV hW f X x).trans
    (T.susp_sphereOp hC' hV hW f X x).symm)

/-- **The multiplication with the Euler class of `V`** is the product with the element of the
inclusion `S⁰ → S^V`. -/
theorem smul_eq_euler (hC' : IsSuspensionStable C) (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory) (x : T.Total X) :
    (T.cohomotopyModule hC X).smul (.op (CohomotopyRingOver.ofSphereMap zero_mem hV f)) x =
      T.euler hC' hV X x :=
  (T.smul_ofSphereMap hC zero_mem hV hC' f X x).trans (T.sphereOp_eq_euler hC' hV f hf X x)

/-- **In degree `0`** the product with the element of a map `f : S^V → S^V` is that of the module
structure over `ω₀ᴳ`. -/
theorem smul_ofSphereMap_stem (f : SphereMap V V) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj (.op X)) :
    (T.cohomotopyModule hC X).smul (.op (CohomotopyRingOver.ofSphereMap hV hV f))
        (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
      .of (fun a ↦ (T.h a).obj (.op X)) a
        ((T.stemModule hC.toIsActionStable a X).smul (stemClassOver hV f) x) := by
  refine (T.repShift_bijective hC hV X).1 ((T.repShift_smul_ofSphereMap hC hV hV f X _).trans ?_)
  rw [repShift_of, repShift_of, res_of]
  exact congrArg _ (T.stem_smul_stemClassOver hC.toIsActionStable a X hV f x).symm

end StableCohomologyTheoryOver

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- **The multiplication with the Euler class of `V`** is the product with the element of the
inclusion `S⁰ → S^V`. -/
theorem smul_eq_euler (hC' : IsSuspensionStable C) (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory) (x : T.Total X) :
    (T.cohomotopyModule hC X).smul (CohomotopyRingOver.ofSphereMap zero_mem hV f) x =
      T.euler hC' hV X x := by
  refine T.susp_injective hC' hV X ((T.repShift_smul_ofSphereMap hC zero_mem hV f X x).trans ?_)
  have h1 : T.repShift hC zero_mem X x = T.push (zeroHom hC' (.zero G) X) x := by
    have h2 := T.susp_euler hC' (zero_mem (𝒜 := 𝒜)) X x
    rw [T.euler_zero hC' X] at h2
    exact h2
  rw [susp_euler, h1, ← push_comp]
  refine congrArg (fun k : X ⟶ hC'.obj V X ↦ T.push k x)
    (ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦ ?_))
  exact congrArg (fun v ↦ (Smash.mk v z : RepSuspension G V X.obj.smul_pt)) hf

/-- **In degree `0`** the product with the element of a map `f : S^V → S^V` is that of the module
structure over `ω₀ᴳ`. -/
theorem smul_ofSphereMap_stem (f : SphereMap V V) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj X) :
    (T.cohomotopyModule hC X).smul (CohomotopyRingOver.ofSphereMap hV hV f)
        (.of (fun a ↦ (T.h a).obj X) a x) =
      .of (fun a ↦ (T.h a).obj X) a
        ((T.stemModule hC.toIsActionStable a X).smul (stemClassOver hV f) x) := by
  refine (T.repShift_bijective hC hV X).1 ((T.repShift_smul_ofSphereMap hC hV hV f X _).trans ?_)
  rw [repShift_of, repShift_of, push_of]
  exact congrArg _ (T.stem_smul_stemClassOver hC.toIsActionStable a X hV f x).symm

end StableHomologyTheoryOver

end TopComb

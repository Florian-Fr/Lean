module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Localization.Module

/-!
# Localizations of graded algebras

Let `R` be a commutative ring, `A = ⨁_i A_i` a graded `R`-algebra and `S ⊆ R` a multiplicative
subset. The localization `S⁻¹A` with respect to the elements of `S`, which have degree zero, is
again a graded ring: its homogeneous component of degree `i` is the image of the injective map
`S⁻¹(A_i) → S⁻¹A` (`TopComb.localizedComponent`, `TopComb.localizedComponent_injective`), and `S⁻¹A`
is the direct sum of these submodules (`TopComb.isInternal_localizedGrading`). The structure of a
graded ring is `TopComb.localizedGradedRing`. -/

@[expose] public section

noncomputable section

open DirectSum

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] (S : Submonoid R) (A : ι → Type*)
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-! ### The homogeneous components -/

/-- The map `S⁻¹(A_i) → S⁻¹(⨁_i A_i)`. -/
def localizedComponent (i : ι) : LocalizedModule S (A i) →ₗ[R] LocalizedModule S (⨁ i, A i) :=
  (LocalizedModule.map S (lof R ι A i)).restrictScalars R

theorem localizedComponent_mk (i : ι) (a : A i) (s : S) :
    localizedComponent S A i (LocalizedModule.mk a s) = LocalizedModule.mk (of A i a) s :=
  LocalizedModule.map_mk S _ _ s

/-- The projection `S⁻¹(⨁_i A_i) → S⁻¹(A_i)`. -/
def localizedProjection (i : ι) : LocalizedModule S (⨁ i, A i) →ₗ[R] LocalizedModule S (A i) :=
  (LocalizedModule.map S (DirectSum.component R ι A i)).restrictScalars R

omit [DecidableEq ι] in
theorem localizedProjection_mk (i : ι) (a : ⨁ i, A i) (s : S) :
    localizedProjection S A i (LocalizedModule.mk a s) = LocalizedModule.mk (a i) s :=
  LocalizedModule.map_mk S _ _ s

theorem localizedProjection_component (i : ι) (y : LocalizedModule S (A i)) :
    localizedProjection S A i (localizedComponent S A i y) = y := by
  induction y using LocalizedModule.induction_on with
  | h a s => rw [localizedComponent_mk, localizedProjection_mk, of_eq_same]

theorem localizedProjection_component_of_ne {i j : ι} (h : i ≠ j) (y : LocalizedModule S (A i)) :
    localizedProjection S A j (localizedComponent S A i y) = 0 := by
  induction y using LocalizedModule.induction_on with
  | h a s =>
    rw [localizedComponent_mk, localizedProjection_mk, of_eq_of_ne _ _ _ h.symm,
      LocalizedModule.zero_mk]

theorem localizedComponent_injective (i : ι) : Function.Injective (localizedComponent S A i) :=
  Function.LeftInverse.injective (localizedProjection_component S A i)

/-- The homogeneous component of degree `i` of `S⁻¹(⨁_i A_i)`. -/
def localizedGrading (i : ι) : Submodule R (LocalizedModule S (⨁ i, A i)) :=
  LinearMap.range (localizedComponent S A i)

theorem mk_of_mem_localizedGrading {i : ι} (a : A i) (s : S) :
    LocalizedModule.mk (of A i a) s ∈ localizedGrading S A i :=
  ⟨LocalizedModule.mk a s, localizedComponent_mk S A i a s⟩

theorem localizedProjection_coe (j : ι) (z : ⨁ i, localizedGrading S A i) :
    localizedProjection S A j (DirectSum.coeAddMonoidHom (localizedGrading S A) z) =
      localizedProjection S A j (z j : LocalizedModule S (⨁ i, A i)) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero]
  | of i w =>
    rw [coeAddMonoidHom_of]
    by_cases h : i = j
    · subst h
      rw [of_eq_same]
    · obtain ⟨y, hy⟩ := w.2
      rw [of_eq_of_ne _ _ _ (Ne.symm h), ← hy, localizedProjection_component_of_ne S A h,
        ZeroMemClass.coe_zero, map_zero]
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', DirectSum.add_apply, Submodule.coe_add, map_add]

/-- **`S⁻¹(⨁_i A_i)` is the direct sum of the submodules `S⁻¹(A_i)`.** -/
theorem isInternal_localizedGrading : DirectSum.IsInternal (localizedGrading S A) := by
  constructor
  · intro z w hzw
    refine DFinsupp.ext fun j ↦ Subtype.ext ?_
    obtain ⟨y, hy⟩ := (z j).2
    obtain ⟨y', hy'⟩ := (w j).2
    have h1 := (localizedProjection_coe S A j z).symm.trans
      ((congrArg (localizedProjection S A j) hzw).trans (localizedProjection_coe S A j w))
    rw [← hy, ← hy', localizedProjection_component, localizedProjection_component] at h1
    exact hy.symm.trans ((congrArg (localizedComponent S A j) h1).trans hy')
  · intro x
    induction x using LocalizedModule.induction_on with
    | h a s =>
      induction a using DirectSum.induction_on with
      | zero => exact ⟨0, by rw [map_zero, LocalizedModule.zero_mk]⟩
      | of i a => exact ⟨of _ i ⟨_, mk_of_mem_localizedGrading S A a s⟩, coeAddMonoidHom_of _ _ _⟩
      | add a b ha hb =>
        obtain ⟨z, hz⟩ := ha
        obtain ⟨w, hw⟩ := hb
        exact ⟨z + w, by
          rw [map_add, hz, hw, LocalizedModule.mk_add_mk, ← smul_add,
            LocalizedModule.mk_cancel_common_left]⟩

/-! ### The graded ring -/

variable [AddMonoid ι] [GRing A] [GAlgebra R A]

instance gradedMonoid_localizedGrading : SetLike.GradedMonoid (localizedGrading S A) where
  one_mem := by
    rw [OreLocalization.one_def]
    exact mk_of_mem_localizedGrading S A GradedMonoid.GOne.one 1
  mul_mem i j x y := by
    rintro ⟨x, rfl⟩ ⟨y, rfl⟩
    induction x using LocalizedModule.induction_on with
    | h a s =>
      induction y using LocalizedModule.induction_on with
      | h b t =>
        rw [localizedComponent_mk, localizedComponent_mk, LocalizedModule.mk_mul_mk, of_mul_of]
        exact mk_of_mem_localizedGrading S A _ _

/-- **The localization of a graded algebra is a graded ring**, with the homogeneous components
`S⁻¹(A_i)`. -/
instance localizedGradedRing : GradedRing (localizedGrading S A) where
  toDecomposition := (isInternal_localizedGrading S A).chooseDecomposition

end TopComb

module

public import TopComb.Cohomology.SpherePeriodAction
public import TopComb.Cohomology.SpherePeriodLift
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Basic

/-!
# The integral cohomology sphere hypothesis

For spaces with finitely generated integral homology a cohomology sphere
is a homology sphere. Invariance of the top cohomology orientation is
equivalent to invariance on top homology by naturality of evaluation.
Finiteness follows from a finite number of equivariant cells in each degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology Set

namespace TopComb.SpherePeriod

attribute [local instance 2000] ModuleCat.instLinear

local notation "A" => ModuleCat.of ℤ ℤ

/-- When integral homology in degree `i` is free it is detected by
evaluation against integral singular cohomology classes. -/
theorem detect (T : TopCat.{0}) (i : ℕ) [Module.Free ℤ (H T i)] {x y : H T i}
    (h : ∀ a : Coh T i, T.singularKronecker ℤ i a x = T.singularKronecker ℤ i a y) :
    x = y := by
  apply (Module.Free.chooseBasis ℤ (H T i)).eval_injective
  apply LinearMap.ext
  intro φ
  obtain ⟨a, ha⟩ := T.singularKronecker_surjective A A i (ModuleCat.ofHom φ)
  exact (show (ModuleCat.ofHom φ : H T i ⟶ A) x = (ModuleCat.ofHom φ : H T i ⟶ A) y from by
    rw [← ha]; exact h a)

theorem homology_rank_eq (T : TopCat.{0}) (i : ℕ) (hi : 0 < i)
    [Module.Finite ℤ (H T i)] [Module.Free ℤ (H T i)]
    (h : ∀ j, Module.Free ℤ (H T j)) :
    Module.finrank ℤ (H T i) = Module.finrank ℤ (Coh T i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have := h j
  have : Projective (H T j) := ModuleCat.projective_of_free (Module.Free.chooseBasis _ _)
  let e := T.singularKroneckerEquivSuccOfProjectiveHomology A A j
  let u : (H T (j + 1) ⟶ A) ≃ₗ[ℤ] H T (j + 1) →ₗ[ℤ] ℤ := ModuleCat.homLinearEquiv
  exact (Module.finrank_linearMap_self ℤ ℤ (H T (j + 1))).symm.trans
    (e.trans u).finrank_eq.symm

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {n : ℕ}

/-- The orientation condition of III (4.44) in integral singular cohomology. -/
def PreservesOrientation (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (n : ℕ) : Prop :=
  ∀ g : G, TopCat.singularCohomologyMap (R := A) (k := ℤ) (M := A) (smulTop G X g) n = 𝟙 _

/-- Integral cohomology of a positive-dimensional sphere with invariant orientation. -/
structure CohSphere (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (n : ℕ) where
  positive : 0 < n
  connected : PathConnectedSpace X
  generator : Coh (TopCat.of X) n ≃ₗ[ℤ] ℤ
  preserves : PreservesOrientation G X n
  vanish : ∀ i, i ≠ 0 → i ≠ n → IsZero (Coh (TopCat.of X) i)

namespace CohSphere

variable (h : CohSphere G X n) (hfin : ∀ i, Module.Finite ℤ (H (TopCat.of X) i))

include h in
private theorem no_torsion (i m : ℕ) (hm : 0 < m) (x : Coh (TopCat.of X) (i + 1))
    (hx : m • x = 0) : x = 0 := by
  by_cases he : i + 1 = n
  · subst n
    apply h.generator.injective
    have hn := congrArg h.generator hx
    rw [map_nsmul, map_zero, nsmul_eq_mul] at hn
    rw [map_zero]
    exact (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  · have := ModuleCat.isZero_iff_subsingleton.mp (h.vanish _ (by omega) he)
    exact Subsingleton.elim _ _

include h hfin in
theorem free (i : ℕ) : Module.Free ℤ (H (TopCat.of X) i) := by
  have := hfin i
  exact free_homology _ _ (h.no_torsion i)

include h hfin in
theorem fixed (g : G) (x : (homologyRep G ℤ X n).V) :
    (homologyRep G ℤ X n).ρ g x = x := by
  have := h.free hfin n
  apply detect (TopCat.of X) n
  intro a
  have he := TopCat.singularKronecker_naturality (smulTop G X g) ℤ n a
  rw [h.preserves g, ModuleCat.id_apply] at he
  exact ConcreteCategory.congr_hom he.symm x

include h hfin in
theorem zero (i : ℕ) (hi : i ≠ 0) (hj : i ≠ n) :
    IsZero (homologyRep G ℤ X i) := by
  have := h.free hfin i
  rw [IsZero.iff_id_eq_zero]
  ext x
  apply detect (TopCat.of X) i
  intro a
  have := ModuleCat.isZero_iff_subsingleton.mp (h.vanish _ hi hj)
  rw [Subsingleton.elim a 0, map_zero]
  rfl

/-- Convert the cohomology hypothesis into the equivariant homology
identifications used by the spherical resolution. -/
def sphere : Sphere G X n where
  positive := h.positive
  connected := h.connected
  generator := by
    have := hfin n
    have := h.free hfin n
    let e : H (TopCat.of X) n ≃ₗ[ℤ] ℤ := LinearEquiv.ofFinrankEq (H (TopCat.of X) n) ℤ
      ((homology_rank_eq _ n h.positive (h.free hfin)).trans h.generator.finrank_eq)
    exact e
  preserves := h.fixed hfin
  vanish := h.zero hfin

end CohSphere

end TopComb.SpherePeriod

namespace TopComb.SpherePeriod

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X)) (hf : ∀ i, Finite (K.cell i))

include hf in
/-- Finite type in each degree suffices for finite generation of integral homology. -/
theorem finite_homology (i : ℕ) : Module.Finite ℤ (H (TopCat.of X) i) := by
  let := K.toRelCWComplex
  let := RelCWComplex.toCWComplex (univ : Set X)
  have := hf i
  have : Finite (RelCWComplex.cell (univ : Set X) i) := inferInstanceAs (Finite (K.OrdCell i))
  have := TauCeti.finite_cellularHomology (univ : Set X) (ModuleCat.of ℤ ℤ) i
  exact Module.Finite.equiv
    (TauCeti.cellularSingularHomologyIsoUniv (X := X) (ModuleCat.of ℤ ℤ) i).toLinearEquiv

end TopComb.SpherePeriod

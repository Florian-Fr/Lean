module

public import TopComb.Cohomology.BorelGysin

/-!
# Euler obstruction for a map avoiding the origin

The graph of a map avoiding zero splits the projection from `V₀ × X`.
The Euler class therefore annihilates Borel cohomology, as in tom Dieck,
*Transformation Groups*, III.(3.10).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

namespace TopComb

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [NormedAddCommGroup V] [DistribMulAction G V]
  (f : EquivariantMap G X V) (hf : ∀ x, f x ≠ 0)

/-- The graph gives a section of the equivariant projection away from zero. -/
def borelGraph : EquivariantMap G X (borelNonzero G X V) where
  toFun x := ⟨(f x, x), hf x⟩
  continuous_toFun := (f.continuous.prodMk continuous_id).subtype_mk _
  map_smul' g x := Subtype.ext (Prod.ext (f.map_smul g x) rfl)

theorem borelGraph_section :
    (borelVecProj G X V).comp ((Volovikov.subMulActionIncl _).comp (borelGraph f hf)) =
      EquivariantMap.id G X :=
  EquivariantMap.ext fun _ => rfl

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  [ContinuousConstSMul G X] {k : Type} [Field k] {r : ℕ}

attribute [local instance] borelContinuousConstSMul

include f hf

/-- A nowhere-zero map forces the Euler class on the Borel space to vanish
for every relative input class, without the Thom isomorphism hypothesis. -/
theorem borelEuler_eq_zero_of_map
    (t : borelCohomologyRel (ModuleCat.of k k) k (ModuleCat.of k k) (borelNonzero G X V) r) :
    borelEuler t = 0 := by
  let i := Volovikov.subMulActionIncl (borelNonzero G X V)
  let g := borelGraph f hf
  let π := borelVecProj G X V
  let a := borelRelToAbs (ModuleCat.of k k) k (ModuleCat.of k k) (borelNonzero G X V) r t
  have ha : borelCohomologyMap i r a = 0 :=
    ConcreteCategory.congr_hom (borelRelToAbs_comp_borelRestrict
      (ModuleCat.of k k) k (ModuleCat.of k k) (borelNonzero G X V) r) t
  have he : borelCohomologyMap π r (borelEuler t) = a :=
    borelProj_borelZero (ModuleCat.of k k) r a
  have h := borelCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) π (i.comp g) r
  rw [show π.comp (i.comp g) = _ from borelGraph_section f hf, borelCohomologyMap_id,
    borelCohomologyMap_comp] at h
  have e := ConcreteCategory.congr_hom h (borelEuler t)
  change borelEuler t = borelCohomologyMap g r (borelCohomologyMap i r
    (borelCohomologyMap π r (borelEuler t))) at e
  rw [he, ha, map_zero] at e
  exact e

/-- Multiplication by the Euler class annihilates Borel cohomology. -/
theorem borelEulerCup_eq_zero_of_map (M : ModuleCat.{0} k)
    (t : borelCohomologyRel (ModuleCat.of k k) k (ModuleCat.of k k) (borelNonzero G X V) r)
    (i j : ℕ) (h : i + r = j) : borelEulerCup M t i j h = 0 := by
  unfold borelEulerCup
  rw [borelEuler_eq_zero_of_map f hf t, map_zero]

end TopComb

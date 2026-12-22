module

public import TopComb.Cohomology.BorelGradedNaturality

/-!
# The grading of the specialization isomorphism

For odd primes the degree of a homogeneous summand is its parity. At the prime two the
degree-one generator specializes to one, so only the trivial grading descends. We use
complementary orthogonal projections, one for each element of `ℤ/2`. They are induced by
the projections on the original direct sum and commute with pullbacks and the fixed point
map of tom Dieck III.(4.15).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- The grading retained by evaluation. In characteristic two it is concentrated in degree
zero. At odd primes it is cohomological degree modulo two. -/
def degreeModTwo (p i : ℕ) : ZMod 2 := if p = 2 then 0 else i

/-- The scalar defining the projection onto degree `e`. -/
def gradeCoeff (p : ℕ) (e : ZMod 2) (i : ℕ) : ZMod p :=
  if degreeModTwo p i = e then 1 else 0

lemma degreeModTwo_of_eta_ne_zero {a b c : ℕ} (h : a + b = c) (u : Coh p a)
    (hu : eta p ht hs a u ≠ 0) : degreeModTwo p c = degreeModTwo p b := by
  subst c
  by_cases hp : p = 2
  · simp [degreeModTwo, hp]
  have he : 2 ∣ a := by
    by_contra hn
    have ha : a = 2 * (a / 2) + 1 := by omega
    generalize a / 2 = j at ha
    subst a
    exact hu (eta_odd p ht hs hp j u)
  simp [degreeModTwo, hp, Nat.cast_add, (ZMod.natCast_eq_zero_iff a 2).mpr he]

lemma gradeCoeff_balance {a b c : ℕ} (h : a + b = c) (e : ZMod 2) (u : Coh p a)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] (v : V) :
    gradeCoeff p e c • (eta p ht hs a u • v) =
      eta p ht hs a u • (gradeCoeff p e b • v) := by
  by_cases hu : eta p ht hs a u = 0
  · simp [hu]
  · unfold gradeCoeff
    rw [degreeModTwo_of_eta_ne_zero p ht hs h u hu, smul_comm]

lemma gradeCoeff_add (i : ℕ) : gradeCoeff p 0 i + gradeCoeff p 1 i = 1 := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (degreeModTwo p i) with h | h <;>
    simp [gradeCoeff, h]

lemma gradeCoeff_mul (e d : ZMod 2) (i : ℕ) :
    gradeCoeff p e i * gradeCoeff p d i = if e = d then gradeCoeff p e i else 0 := by
  by_cases h : degreeModTwo p i = e
  · simp [gradeCoeff, h]
  · simp [gradeCoeff, h]

/-- Projection onto a homogeneous part of ordinary total cohomology. -/
def ordinaryGrade (e : ZMod 2) : TotalOrdinary p X →ₗ[ZMod p] TotalOrdinary p X :=
  DirectSum.toModule _ _ _ fun i => gradeCoeff p e i • inclOrdinary p X i

omit [MulAction (Cg p) X] in
theorem ordinaryGrade_apply (e : ZMod 2) (i : ℕ) (x : H p (TopCat.of X) i) :
    ordinaryGrade p X e (inclOrdinary p X i x) = gradeCoeff p e i • inclOrdinary p X i x := by
  rw [ordinaryGrade, inclOrdinary, DirectSum.toModule_lof, LinearMap.smul_apply]

/-- Projection induced by parity on the specialized tensor product. -/
def specializedGrade (e : ZMod 2) :
    Specialized p ht hs X →ₗ[ZMod p] Specialized p ht hs X :=
  liftSpecialized p ht hs X (fun i => gradeCoeff p e i • specialize p ht hs X i) (by
    intro a b c h u x
    rw [LinearMap.smul_apply, specialize_action, LinearMap.smul_apply, gradeCoeff_balance p ht hs h])

theorem specializedGrade_apply (e : ZMod 2) (i : ℕ) (x : H p (Base p X) i) :
    specializedGrade p ht hs X e (specialize p ht hs X i x) =
      gradeCoeff p e i • specialize p ht hs X i x := by
  rw [specializedGrade, liftSpecialized_apply, LinearMap.smul_apply]

omit [MulAction (Cg p) X] in
theorem ordinaryGrade_sum : ordinaryGrade p X 0 + ordinaryGrade p X 1 = LinearMap.id := by
  refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  change ordinaryGrade p X 0 (inclOrdinary p X i x) + ordinaryGrade p X 1 (inclOrdinary p X i x) =
    inclOrdinary p X i x
  rw [ordinaryGrade_apply, ordinaryGrade_apply, ← add_smul, gradeCoeff_add, one_smul]

theorem specializedGrade_sum :
    specializedGrade p ht hs X 0 + specializedGrade p ht hs X 1 = LinearMap.id := by
  refine specialized_ext p ht hs X fun i x => ?_
  rw [LinearMap.add_apply, specializedGrade_apply, specializedGrade_apply,
    ← add_smul, gradeCoeff_add, one_smul, LinearMap.id_apply]

omit [MulAction (Cg p) X] in
theorem ordinaryGrade_comp (e d : ZMod 2) :
    (ordinaryGrade p X e).comp (ordinaryGrade p X d) =
      if e = d then ordinaryGrade p X e else 0 := by
  refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  change ordinaryGrade p X e (ordinaryGrade p X d (inclOrdinary p X i x)) =
    (if e = d then ordinaryGrade p X e else 0) (inclOrdinary p X i x)
  rw [ordinaryGrade_apply, map_smul, ordinaryGrade_apply, smul_smul, mul_comm, gradeCoeff_mul]
  split
  · rw [ordinaryGrade_apply]
  · rw [zero_smul, LinearMap.zero_apply]

theorem specializedGrade_comp (e d : ZMod 2) :
    (specializedGrade p ht hs X e).comp (specializedGrade p ht hs X d) =
      if e = d then specializedGrade p ht hs X e else 0 := by
  refine specialized_ext p ht hs X fun i x => ?_
  rw [LinearMap.comp_apply, specializedGrade_apply, map_smul, specializedGrade_apply, smul_smul,
    mul_comm, gradeCoeff_mul]
  split
  · rw [specializedGrade_apply]
  · rw [zero_smul, LinearMap.zero_apply]

variable {X} {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y]

theorem ordinaryGrade_natural (f : EquivariantMap (Cg p) X Y) (e : ZMod 2) :
    (ordinaryGrade p X e).comp (ordinaryTotalPull p f) =
      (ordinaryTotalPull p f).comp (ordinaryGrade p Y e) := by
  refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  change ordinaryGrade p X e (ordinaryTotalPull p f (inclOrdinary p Y i x)) =
    ordinaryTotalPull p f (ordinaryGrade p Y e (inclOrdinary p Y i x))
  rw [ordinaryTotalPull_apply, ordinaryGrade_apply, ordinaryGrade_apply, map_smul,
    ordinaryTotalPull_apply]

theorem specializedGrade_natural (f : EquivariantMap (Cg p) X Y) (e : ZMod 2) :
    (specializedGrade p ht hs X e).comp (specializedPull p ht hs f) =
      (specializedPull p ht hs f).comp (specializedGrade p ht hs Y e) := by
  refine specialized_ext p ht hs Y fun i x => ?_
  rw [LinearMap.comp_apply, specializedPull_apply, specializedGrade_apply, LinearMap.comp_apply,
    specializedGrade_apply, map_smul, specializedPull_apply]

theorem evalTrivial_graded (hX : ∀ (g : Cg p) (x : X), g • x = x) (e : ZMod 2) :
    (evalTrivial p ht hs hX).comp (specializedGrade p ht hs X e) =
      (ordinaryGrade p X e).comp (evalTrivial p ht hs hX) := by
  refine specialized_ext p ht hs X fun i z => ?_
  have h : ((evalTrivial p ht hs hX).comp (specializedGrade p ht hs X e)).comp
        (specialize p ht hs X i) =
      ((ordinaryGrade p X e).comp (evalTrivial p ht hs hX)).comp (specialize p ht hs X i) := by
    refine trivial_ext p hX fun a b hab x y => ?_
    simp only [LinearMap.comp_apply, specializedGrade_apply, evalTrivial_apply, map_smul,
      ordinaryGrade_apply]
    exact gradeCoeff_balance p ht hs hab e x _
  exact LinearMap.congr_fun h z

variable (X)

local notation "F" => (fixedSetSubMulAction (Cg p) X)

/-- The map of III.(4.15) preserves the grading, even before imposing the hypotheses
needed to know that it is an isomorphism. -/
theorem toFixed_graded (e : ZMod 2) :
    (toFixed p ht hs X).comp (specializedGrade p ht hs X e) =
      (ordinaryGrade p F e).comp (toFixed p ht hs X) := by
  have he : restrictSpecialized p ht hs X =
      specializedPull p ht hs (Volovikov.subMulActionIncl F) := by
    refine specialized_ext p ht hs X fun i x => ?_
    rw [restrictSpecialized_apply, specializedPull_apply]
    rfl
  rw [toFixed, he, LinearMap.comp_assoc, ← specializedGrade_natural, ← LinearMap.comp_assoc,
    evalTrivial_graded, LinearMap.comp_assoc]

section Range

variable {k M N : Type} [Field k] [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]

/-- A linear equivalence commuting with the projections identifies their images. -/
def gradedEquiv (f : M ≃ₗ[k] N) (P : M →ₗ[k] M) (Q : N →ₗ[k] N)
    (h : f.toLinearMap.comp P = Q.comp f.toLinearMap) :
    LinearMap.range P ≃ₗ[k] LinearMap.range Q :=
  f.ofSubmodules _ _ (by
    rw [← LinearMap.range_comp, h, LinearMap.range_comp, LinearMap.range_eq_top.mpr f.surjective,
      Submodule.map_top])

end Range

/-- **The graded isomorphism of III.(4.15)** in each component. -/
def fixedGradedEquiv [ContinuousConstSMul (Cg p) X] [T2Space X]
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) (e : ZMod 2) :
    LinearMap.range (specializedGrade p ht hs X e) ≃ₗ[ZMod p]
      LinearMap.range (ordinaryGrade p F e) :=
  gradedEquiv (fixedEquiv p ht hs X htaut hfin) _ _ (toFixed_graded p ht hs X e)

end TopComb.BorelCyclicDegrees

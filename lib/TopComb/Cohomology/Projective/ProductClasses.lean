module

public import TopComb.Cohomology.Integral.Monomials
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.Generators
public import TopComb.Cohomology.Singular

public section

/-!
# Products of hyperplane classes on powers of projective space

The product of the top integral hyperplane powers on a Cartesian power
of complex projective space pairs nontrivially with a product cycle.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveProductClasses.lean`.
-/

noncomputable section
namespace TopComb.Geometry.IntegralCup

open CategoryTheory MonoidalCategory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def powerClass {p : ℕ} (a : IH X p) : (j : ℕ) → IH X (p*j)
  | 0 => (_root_.TopCat.of X).singularCohomologyZeroOne (k := ℤ)
  | j+1 => prod (by rw [Nat.mul_succ,Nat.add_comm]) a (powerClass a j)

theorem act_powerClass {p : ℕ} (a : IH X p) (j : ℕ) : act (powerClass a j) = act a ^ j := by
  induction j with
  | zero => exact act_unit
  | succ j ih => rw [powerClass, act_prod, ih, pow_succ']

theorem powerClass_map {p : ℕ} (f : C(X,Y)) (a : IH Y p) (j : ℕ) :
    pull f integers _ (powerClass a j) = powerClass (pull f integers p a) j := by
  induction j with
  | zero => exact singularCohomologyMap_singularCohomologyZeroOne (k := ℤ) (_root_.TopCat.ofHom f)
  | succ j ih => simp only [powerClass, prod, natural_cup, ih]; rfl

/-- Coordinate evaluation on a Cartesian power. -/
@[expose] def coord {m : ℕ} (i : Fin m) : C(Fin m → X, X) := ⟨fun v => v i, continuous_apply i⟩

private def consMap (m : ℕ) : C(X × (Fin m → X), Fin (m+1) → X) :=
  ⟨fun p => Fin.cons p.1 p.2, continuous_pi fun i =>
    Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i⟩

theorem cartesian_top (a : IH X 2) (d : ℕ) (h : pairsNonzero (powerClass a d)) (m : ℕ) :
    pairsNonzero (monomial (fun i : Fin m => pull (coord i) integers 2 a) (fun _ => d)) := by
  induction m with
  | zero =>
    let point : Fin 0 → X := Fin.elim0
    have he := singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℤ)
      (X := _root_.TopCat.of (Fin 0 → X)) point
    rw [singularCohomologyZeroEval_apply, ModuleCat.comp_apply] at he
    exact ⟨_, fun hz => one_ne_zero (he.symm.trans hz)⟩
  | succ m ih =>
    let b (i : Fin m) := pull (coord i) integers 2 a
    let z := monomial b (fun _ => d)
    let g := consMap (X := X) m
    apply pairsNonzero_of_pull g
    have hd : 2*d + 2*(indices (fun _ : Fin m => d)).length =
        2*(indices (fun _ : Fin (m+1) => d)).length := by rw [indices_length, indices_length, Fin.sum_univ_succ]; omega
    have ext := pairsNonzero_external hd (powerClass a d) z h ih
    convert ext using 1
    apply act_injective
    rw [monomial_map, act_monomial, op_cons, act_prod, powerClass_map, act_powerClass]
    have hzero : pull g integers 2 (pull (coord 0) integers 2 a) = pull ContinuousMap.fst integers 2 a := by
      rw [←pull_comp]; rfl
    have htail (i : Fin m) : pull g integers 2 (pull (coord i.succ) integers 2 a) =
        pull (ContinuousMap.snd : C(X × (Fin m → X), Fin m → X)) integers 2 (b i) := by
      change pull g integers 2 (pull (coord i.succ) integers 2 a) = pull _ _ _ (pull _ _ _ a)
      rw [←pull_comp, ←pull_comp]; rfl
    change _ = _ * act (pull ContinuousMap.snd integers _ (monomial b (fun _ => d)))
    rw [hzero, monomial_map, act_monomial, funext htail]

/-- A single Euclidean projective-line class is nilpotent at exponent `d+1`
and its `d`-th power has a nonzero integral Kronecker evaluation. -/
theorem projective_top (d : ℕ) : ∃ a : IH (ComplexLines (d+1)) 2,
    powerClass a (d+1) = 0 ∧ pairsNonzero (powerClass a d) := by
  let e := (ComplexProjectiveSpace.homeomorphProjectivization d).trans
    ((EuclideanSpace.equiv (Fin (d+1)) ℂ).symm.mapProjectivization)
  let f := e.toHomotopyEquiv.toFun
  have hi : IsIso (pull f integers 2) := e.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ integers 2
  obtain ⟨u,hu⟩ := complex_power_generators d
  obtain ⟨a,ha⟩ := (asIso (pull f integers 2)).toLinearEquiv.surjective u
  change pull f integers 2 a = u at ha
  refine ⟨a, ?_, pairsNonzero_of_pull f _ ?_⟩
  · have : IsIso (pull f integers (2*(d+1))) := e.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ integers _
    apply (asIso (pull f integers _)).toLinearEquiv.injective
    have sub := ModuleCat.subsingleton_of_isZero
      (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := d) integers integers (m := 2*(d+1)) (by omega))
    exact sub.elim _ _
  rw [powerClass_map,ha]
  have nonzero : powerClass u d ≠ 0 := by
    cases d with
    | zero =>
      have he := singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℤ)
        (X := _root_.TopCat.of (ComplexProjectiveSpace 0)) (Classical.arbitrary _)
      intro hz
      change (_root_.TopCat.of _).singularCohomologyZeroOne (k := ℤ) = 0 at hz
      rw [hz, map_zero] at he
      exact zero_ne_one he
    | succ k =>
      have eq : powerClass u (k+1) = posPower u k := act_injective _ ((act_powerClass ..).trans (act_power ..).symm)
      rw [eq]
      intro hz
      exact one_ne_zero ((hu k (by omega)).1 (a₁ := 1) (a₂ := 0) (by simp [hz]))
  let eqv := ComplexProjectiveSpace.singularCohomologyEquivSelf ℤ integers (le_refl d)
  have he : eqv (powerClass u d) ≠ 0 := (map_ne_zero_iff eqv eqv.injective).mpr nonzero
  change ComplexProjectiveSpace.singularCohomologyEquivSelf ℤ integers (le_refl d) (powerClass u d) ≠ 0 at he
  rw [ComplexProjectiveSpace.singularCohomologyEquivSelf_apply] at he
  exact ⟨_, he⟩

end TopComb.Geometry.IntegralCup

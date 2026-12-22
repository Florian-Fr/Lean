module

public import TopComb.Cech.TorusDimensionConnected
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# A real representation realizing the connected fixed dimensions

Use a trivial real summand and one complex rotation plane for each copy of a
weight. Fixed vectors have precisely the coordinates on which all the
corresponding characters are trivial. For connected subgroups this calculates
the shifted dimension of the original fixed space.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open MulAction BorelFormula
open scoped Classical

variable {k : ℕ} (r : ℕ) (m : Subtorus k →₀ ℕ)

/-- A trivial real summand and the specified multiplicities of rotation planes. -/
abbrev Model := (Fin r → ℝ) × ((H : m.support) → Fin (m H) → ℂ)

/-- Simultaneous scalar multiplication on the summands of the model. -/
def diagonal : (ℝ × (m.support → ℂ)) →ₗ[ℝ] (Model r m →L[ℝ] Model r m) where
  toFun a := LinearMap.toContinuousLinearMap {
    toFun := fun x => (a.1 • x.1, fun H i => a.2 H * x.2 H i)
    map_add' := fun _ _ => Prod.ext (smul_add _ _ _) (funext fun _ => funext fun _ =>
      mul_add _ _ _)
    map_smul' := fun b x => Prod.ext (smul_comm _ _ _) (funext fun H => funext fun i =>
      mul_smul_comm b (a.2 H) (x.2 H i)) }
  map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => Prod.ext (add_smul _ _ _)
    (funext fun _ => funext fun _ => add_mul _ _ _)
  map_smul' := fun b a => ContinuousLinearMap.ext fun x => Prod.ext (smul_assoc _ _ _)
    (funext fun H => funext fun i => smul_mul_assoc b (a.2 H) (x.2 H i))

/-- The real representation with weight `weight H` on the block labelled `H`. -/
def modelAction : ContRepresentation ℝ (Fin k → Circle) (Model r m) where
  toMonoidHom := {
    toFun t := diagonal r m (1, fun H => torusChar (weight H.val) t)
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      refine Prod.ext (one_smul ℝ x.1) (funext fun H => funext fun i => ?_)
      change (torusChar (weight H.val) 1 : ℂ) * x.2 H i = x.2 H i
      rw [map_one, Circle.coe_one, one_mul]
    map_mul' t u := by
      apply ContinuousLinearMap.ext
      intro x
      refine Prod.ext (one_smul ℝ ((1 : ℝ) • x.1)).symm (funext fun H => funext fun i => ?_)
      change (torusChar (weight H.val) (t * u) : ℂ) * x.2 H i =
        (torusChar (weight H.val) t : ℂ) * ((torusChar (weight H.val) u : ℂ) * x.2 H i)
      rw [map_mul, Circle.coe_mul, mul_assoc] }

theorem modelAction_continuous : Continuous (modelAction r m) :=
  (diagonal r m).continuous_of_finiteDimensional.comp (show Continuous
    (fun t => ((1 : ℝ), fun H : m.support => (torusChar (weight H.val) t : ℂ))) from
      continuous_const.prodMk (continuous_pi fun H =>
        continuous_subtype_val.comp (continuous_torusChar (weight H.val))))

/-- The real dimension of the model is the shifted sphere dimension. -/
theorem finrank_model :
    Module.finrank ℝ (Model r m) = r + ∑ H ∈ m.support, 2 * m H := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype]
  rw [Finset.sum_subtype m.support (p := fun H => H ∈ m.support) (fun _ => Iff.rfl)]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

variable (A : Subgroup (Fin k → Circle))

/-- A nontrivial rotation leaves no nonzero vector fixed on its block. -/
theorem model_fixed_iff (x : Model r m) :
    x ∈ ((modelAction r m).restrict A.subtype).invariants ↔
      ∀ H : m.support, ¬ A ≤ H.val.val → ∀ i, x.2 H i = 0 := by
  constructor
  · intro hx H hn i
    by_contra hne
    apply hn
    intro t ht
    rw [← weight_ker H.val]
    have h := congrArg (fun v : Model r m => v.2 H i) (hx ⟨t, ht⟩)
    change (torusChar (weight H.val) t : ℂ) * x.2 H i = x.2 H i at h
    exact Circle.coe_injective ((mul_eq_right₀ hne).mp h)
  intro hx t
  refine Prod.ext (one_smul ℝ x.1) (funext fun H => funext fun i => ?_)
  change (torusChar (weight H.val) t.val : ℂ) * x.2 H i = x.2 H i
  by_cases hle : A ≤ H.val.val
  · have h : torusChar (weight H.val) t.val = 1 := by
      rw [← MonoidHom.mem_ker, weight_ker]
      exact hle t.property
    rw [h, Circle.coe_one, one_mul]
  rw [hx H hle, mul_zero]

/-- Restriction to the blocks whose weights vanish on the subgroup is an
isomorphism from the fixed space. Its inverse extends the coordinates by zero. -/
def modelFixedEquiv :
    ((modelAction r m).restrict A.subtype).invariants ≃ₗ[ℝ]
      ((Fin r → ℝ) × ((H : {H : m.support // A ≤ H.val.val}) → Fin (m H.val) → ℂ)) where
  toFun x := (x.val.1, fun H => x.val.2 H.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    ⟨(y.1, fun H => if h : A ≤ H.val.val then y.2 ⟨H, h⟩ else 0),
      (model_fixed_iff r m A _).mpr fun H hn i => by simp [hn]⟩
  left_inv x := by
    refine Subtype.ext (Prod.ext rfl (funext fun H => ?_))
    by_cases h : A ≤ H.val.val
    · exact dite_eq_left h
    refine (dite_eq_right h).trans ?_
    exact funext fun i => ((model_fixed_iff r m A _).mp x.property H h i).symm
  right_inv y := Prod.ext rfl (funext fun H => dite_eq_left H.property)

/-- The model has the specified dimensions at all subgroup fixed spaces. -/
theorem finrank_model_fixed :
    Module.finrank ℝ ((modelAction r m).restrict A.subtype).invariants =
      r + ∑ H ∈ m.support with A ≤ H.val, 2 * m H := by
  rw [(modelFixedEquiv r m A).finrank_eq, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_filter,
    Finset.sum_subtype m.support (p := fun H => H ∈ m.support) (fun _ => Iff.rfl)]
  congr 1
  rw [← Finset.sum_filter (s := (Finset.univ : Finset m.support))
    (p := fun H : m.support => A ≤ H.val.val)
    (f := fun H => 2 * m H.val)]
  rw [Finset.sum_subtype _ (p := fun H : m.support => A ≤ H.val.val) (by simp)]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X] {n : ℕ}

/-- Realization of the shifted fixed dimensions on connected subgroups by
one continuous real representation. -/
theorem realization (hX : TorusFinitistic k X)
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (t : ℕ) (b : Subtorus k →₀ ℕ) (π : ContRepresentation ℝ (Fin k → Circle) (Model t b)),
      Continuous π ∧ Module.finrank ℝ (Model t b) = n + 1 ∧
      ∀ H : Subgroup (Fin k → Circle), IsConnected (H : Set (Fin k → Circle)) →
        ShiftedSphere (fixedPoints H X) (Module.finrank ℝ (π.restrict H.subtype).invariants) := by
  obtain ⟨t, b, h, hu⟩ := all_connected hX hfin hS
  refine ⟨t, b, modelAction t b, modelAction_continuous t b, ?_, fun H hn => ?_⟩
  · rw [finrank_model, ← h.sum]
  rw [finrank_model_fixed]
  exact hu H hn

end TopComb.Cech.TorusDimension

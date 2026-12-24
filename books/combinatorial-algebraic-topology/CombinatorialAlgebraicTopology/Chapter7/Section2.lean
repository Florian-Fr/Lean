module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Homotopy.MappingCylinder
public import TopComb.Homotopy.Cofibration

/-!
# Chapter 7, Sections 1 and 2: retractions of the cylinder, and NDR-pairs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Proposition 7.3 and Section 7.2, pp. 103–105.

An NDR-pair `(X, A)` is given by `TauCeti.NDRPair A`: a function `u : X → I`, the field `control`,
and a homotopy `h`, the field `deformation`, with the time as first coordinate. The mapping cylinder
`M(i)` is `TauCeti.MappingCylinder i`.
-/

@[expose] public section

open Set Topology TauCeti TopComb
open scoped unitInterval

universe u v

namespace CombinatorialAlgebraicTopology

section Retraction

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- The standard map `j` (p. 103) from the mapping cylinder `M(i)` of the inclusion `i : A → X` to
the cylinder of `X`: it is the inclusion `x ↦ (0, x)` on the base `X`, and it sends the point with
the coordinates `(t, a)` of the cylinder over `A` to `(1 - t, a)`, because the cylinder over `A` is
glued to `X` at `t = 1`. -/
noncomputable def cylinderInclusion (A : Set X) :
    C(MappingCylinder (ContinuousMap.subtypeVal A), I × X) :=
  MappingCylinder.lift ⟨fun p => (unitInterval.symm p.1, (p.2 : X)), by fun_prop⟩
    ⟨fun x => (0, x), by fun_prop⟩ fun _ => Prod.ext unitInterval.symm_one rfl

/-- The values of the map from the mapping cylinder `M(i)` to the cylinder of `X`. -/
theorem cylinderInclusion_apply (A : Set X) :
    (∀ t (a : A), cylinderInclusion A (MappingCylinder.mkCyl _ (t, a)) =
      (unitInterval.symm t, (a : X))) ∧
    ∀ x, cylinderInclusion A (MappingCylinder.mkBase _ x) = (0, x) :=
  ⟨fun _ _ => MappingCylinder.lift_mkCyl _ _, fun _ => MappingCylinder.lift_mkBase _ _⟩

/-- **Proposition 7.3** (p. 103). The inclusion `i` of a subspace `A` of `X` is a cofibration if and
only if the mapping cylinder `M(i)` is a retract of the cylinder of `X`: there is a continuous map
`r` from the cylinder of `X` to `M(i)` such that `r ∘ j` is the identity of `M(i)`. The subspace `A`
need not be closed. -/
theorem proposition_7_3 :
    IsCofibration (ContinuousMap.subtypeVal A) ↔
      ∃ r : C(I × X, MappingCylinder (ContinuousMap.subtypeVal A)),
        ∀ m, r (cylinderInclusion A m) = m := by
  constructor
  · intro h
    obtain ⟨G, h₀, hG⟩ := h (MappingCylinder (ContinuousMap.subtypeVal A))
      (MappingCylinder.mkBase _)
      ((MappingCylinder.mkCyl _).comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩)
      fun a => by
        change MappingCylinder.mkCyl _ (unitInterval.symm 0, a) = _
        rw [unitInterval.symm_zero, MappingCylinder.mkCyl_one]
    refine ⟨G, fun m => ?_⟩
    induction m using MappingCylinder.ind with
    | cyl q =>
      obtain ⟨t, a⟩ := q
      rw [(cylinderInclusion_apply A).1]
      refine (hG (unitInterval.symm t) a).trans ?_
      change MappingCylinder.mkCyl _ (unitInterval.symm (unitInterval.symm t), a) = _
      rw [unitInterval.symm_symm]
    | base x => rw [(cylinderInclusion_apply A).2, h₀]
  · rintro ⟨r, hr⟩ Y _ f H hH
    let ψ : C(MappingCylinder (ContinuousMap.subtypeVal A), Y) := MappingCylinder.lift
      (H.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩) f fun a =>
        (congrArg (fun t => H (t, a)) unitInterval.symm_one).trans (hH a)
    refine ⟨ψ.comp r, fun x => ?_, fun t a => ?_⟩
    · have h := hr (MappingCylinder.mkBase _ x)
      rw [(cylinderInclusion_apply A).2] at h
      exact (congrArg ψ h).trans (MappingCylinder.lift_mkBase _ x)
    · have h := hr (MappingCylinder.mkCyl _ (unitInterval.symm t, a))
      rw [(cylinderInclusion_apply A).1, unitInterval.symm_symm] at h
      refine (congrArg ψ h).trans ((MappingCylinder.lift_mkCyl _ _).trans ?_)
      exact congrArg (fun t => H (t, a)) (unitInterval.symm_symm t)

/-- **Proposition 7.3** (p. 103) for a closed subspace `A`: the inclusion is a cofibration if and
only if there is a retraction of the cylinder of `X` onto its subspace `X × {0} ∪ A × I`. -/
theorem proposition_7_3_closed (hA : IsClosed A) :
    IsCofibration (ContinuousMap.subtypeVal A) ↔
      ∃ r : C(I × X, I × X), (∀ p, (r p).1 = 0 ∨ (r p).2 ∈ A) ∧
        ∀ p : I × X, p.1 = 0 ∨ p.2 ∈ A → r p = p := by
  rw [isCofibration_subtypeVal_iff, hasHomotopyExtensionProperty_iff_exists_retraction hA]
  simp only [mem_cylinderExtensionDomain_iff]

end Retraction

section NDRPairs

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- **Definition 7.4** (p. 103): `(X, A)` is an NDR-pair if and only if there are continuous maps
`u : X → I` and `h : X × I → X` such that (1) `A = u⁻¹(0)`, (2) `h(x, 0) = x` for all `x ∈ X`,
(3) `h(a, t) = a` for all `t ∈ I` and `a ∈ A`, and (4) `h(x, 1) ∈ A` for all `x ∈ X` with
`u(x) < 1`. In particular `A` is closed. -/
theorem definition_7_4 :
    (Nonempty (NDRPair A) ↔ ∃ (u : C(X, I)) (h : C(X × I, X)), A = u ⁻¹' {0} ∧
      (∀ x, h (x, 0) = x) ∧ (∀ t, ∀ a ∈ A, h (a, t) = a) ∧ ∀ x, u x < 1 → h (x, 1) ∈ A) ∧
    (Nonempty (NDRPair A) → IsClosed A) := by
  refine ⟨⟨fun ⟨N⟩ => ?_, fun ⟨u, h, h₁, h₂, h₃, h₄⟩ => ?_⟩, fun ⟨N⟩ => N.isClosed⟩
  · exact ⟨N.control, N.deformation.comp ContinuousMap.prodSwap,
      Set.ext fun x => (N.control_eq_zero_iff x).symm, N.deformation_zero,
      fun t _ ha => N.deformation_of_mem t ha, fun _ hx => N.deformation_one_mem hx⟩
  · exact ⟨⟨u, fun x => (Set.ext_iff.1 h₁ x).symm, h.comp ContinuousMap.prodSwap, h₂,
      fun t x hx => h₃ t x hx, fun {x} hx => h₄ x hx⟩⟩

/-- **Example 7.5 (0)** (p. 104): a point of `ℝⁿ` gives an NDR-pair. -/
theorem example_7_5_0 (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    Nonempty (NDRPair ({a} : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨⟨⟨fun x => ⟨min 1 (dist x a), le_min zero_le_one dist_nonneg, min_le_left _ _⟩,
    by fun_prop⟩, fun x => ?_, ⟨fun p => a + (1 - (p.1 : ℝ)) • (p.2 - a), by fun_prop⟩,
    fun x => ?_, fun t x hx => ?_, fun {x} _ => ?_⟩⟩
  · rw [mem_singleton_iff, ← dist_eq_zero (x := x), Subtype.ext_iff]
    change min 1 (dist x a) = 0 ↔ _
    constructor
    · intro h
      rcases min_choice 1 (dist x a) with h' | h' <;> linarith
    · intro h
      rw [h]
      exact min_eq_right zero_le_one
  · simp
  · rw [mem_singleton_iff.1 hx]
    simp
  · simp

/-- **Example 7.5 (1)** (p. 104): for `X = [0, 1]` and `A = [0, 1)` the pair `(X, A)` is not an
NDR-pair, and the inclusion of `A` is not a cofibration. -/
theorem example_7_5_1 :
    IsEmpty (NDRPair (Iio (1 : I))) ∧
      ¬ IsCofibration (ContinuousMap.subtypeVal (Iio (1 : I))) := by
  have key : ¬ IsClosed (Iio (1 : I)) := by
    intro h
    have h₁ : (1 : I) ∈ closure (Iio (1 : I)) := by
      rw [closure_Iio' ⟨0, zero_lt_one⟩]
      exact le_rfl
    exact lt_irrefl _ (h.closure_eq ▸ h₁ : (1 : I) ∈ Iio (1 : I))
  exact ⟨⟨fun N => key N.isClosed⟩,
    fun h => key (isCofibration_subtypeVal_iff.1 h).isClosed⟩

/-- **Proposition 7.7** (p. 104). Let `A` be a closed subspace of `X`. Then `(X, A)` is an NDR-pair
if and only if the inclusion of `A` in `X` is a cofibration. -/
theorem proposition_7_7 (hA : IsClosed A) :
    Nonempty (NDRPair A) ↔ IsCofibration (ContinuousMap.subtypeVal A) := by
  rw [nonempty_ndrPair_iff, isCofibration_subtypeVal_iff]
  exact and_iff_right hA

/-- **Example 7.5 (2)** (p. 104): for `X = ℝ` and `A = {0} ∪ {1 / n | n ≥ 1}` the pair `(X, A)` is
not an NDR-pair, and the inclusion of `A` is not a cofibration. -/
theorem example_7_5_2 {A : Set ℝ} (hA : A = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}) :
    IsEmpty (NDRPair A) ∧ ¬ IsCofibration (ContinuousMap.subtypeVal A) := by
  have h₀ : (0 : ℝ) ∈ A := hA ▸ Or.inl rfl
  have hn : ∀ n : ℕ, 1 ≤ n → (1 / n : ℝ) ∈ A := fun n h => hA ▸ Or.inr ⟨n, h, rfl⟩
  have key : IsEmpty (NDRPair A) := by
    refine ⟨fun N => ?_⟩
    have hu : N.control 0 < 1 := by
      rw [(N.control_eq_zero_iff 0).2 h₀]
      exact zero_lt_one
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isOpen_lt N.control.continuous (continuous_const (y := (1 : I)))) 0 hu
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hε
    -- a point strictly between two consecutive elements of `A`
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hpos' : (0 : ℝ) < n + 2 := by positivity
    obtain ⟨y, hy, hy'⟩ := exists_between
      (show (1 / (n + 2) : ℝ) < 1 / (n + 1) from one_div_lt_one_div_of_lt hpos (by linarith))
    have hy₀ : 0 < y := lt_trans (by positivity) hy
    have hyA : y ∉ A := by
      rw [hA]
      rintro (h | ⟨m, hm, rfl⟩)
      · exact hy₀.ne' h
      · have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
        have h₁ := (one_div_lt_one_div hpos' hm₀).1 hy
        have h₂ := (one_div_lt_one_div hm₀ hpos).1 hy'
        have h₁' : m < n + 2 := by exact_mod_cast h₁
        have h₂' : n + 1 < m := by exact_mod_cast h₂
        omega
    have hmem : (1 / (n + 1) : ℝ) ∈ A := by exact_mod_cast hn (n + 1) (by omega)
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1 / (n + 1)) (by positivity)
      (f := fun x => N.deformation (1, x)) (by fun_prop)
      (show y ∈ Icc (N.deformation (1, 0)) (N.deformation (1, 1 / (n + 1))) by
        rw [N.deformation_of_mem 1 h₀, N.deformation_of_mem 1 hmem]
        exact ⟨hy₀.le, hy'.le⟩)
    refine hyA (hxy ▸ N.deformation_one_mem (hball ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hn'
  refine ⟨key, fun h => key.elim' ?_⟩
  exact (nonempty_ndrPair_iff.2 ⟨(isCofibration_subtypeVal_iff.1 h).isClosed,
    isCofibration_subtypeVal_iff.1 h⟩).some

/-- **Proposition 7.6** (p. 104). If `(X, A)` is an NDR-pair with the maps `u` and `h`, then
`(X × I, A × I)` is an NDR-pair with the maps `(x, t) ↦ u(x)` and `(x, t, p) ↦ (h(x, p), t)`. The
interval may be replaced by any space `T`. -/
theorem proposition_7_6 (N : NDRPair A) (T : Type v) [TopologicalSpace T] :
    ∃ M : NDRPair (A ×ˢ (univ : Set T)),
      (∀ x t, M.control (x, t) = N.control x) ∧
      ∀ p x t, M.deformation (p, (x, t)) = (N.deformation (p, x), t) :=
  ⟨{  control := N.control.comp ContinuousMap.fst
      control_eq_zero_iff := fun x => (N.control_eq_zero_iff x.1).trans
        ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
      deformation := ⟨fun p => (N.deformation (p.1, p.2.1), p.2.2), by fun_prop⟩
      deformation_zero := fun x => Prod.ext (N.deformation_zero x.1) rfl
      deformation_of_mem := fun t _ hx => Prod.ext (N.deformation_of_mem t hx.1) rfl
      deformation_one_mem := fun hx => ⟨N.deformation_one_mem hx, mem_univ _⟩ },
    fun _ _ => rfl, fun _ _ _ => rfl⟩

end NDRPairs

end CombinatorialAlgebraicTopology

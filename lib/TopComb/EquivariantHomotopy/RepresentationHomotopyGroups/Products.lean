module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.ExactSequence

/-!
# The product of homotopy groups indexed by representations

The products of `π^G_{(n+1)+V}(X)` (`TopComb.RepHomotopyGroup`) and of `π^G_{(n+2)+V}(X, A)`
(`TopComb.RelRepHomotopyGroup`) are given by the addition of maps with respect to any of the
coordinates of `ℝⁿ⁺¹`. We write a point of `S^{(n+1)+V}` as `[x, s]` (`TopComb.cubeSphere`) with
`x ∈ Iⁿ⁺¹` and `s ∈ S^V`. The product `[f] · [f']` is the class of the map which is
`f'([x₀, …, 2xᵢ, …, xₙ, s])` for `xᵢ ≤ 1/2` and `f([x₀, …, 2xᵢ - 1, …, xₙ, s])` for `xᵢ ≥ 1/2`
(`TopComb.RepHomotopyGroup.mk_mul_mk`, `TopComb.RelRepHomotopyGroup.mk_mul_mk`). The order of the
factors is that of Mathlib's homotopy groups.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval TauCeti
open scoped Topology.Homotopy

universe u v w

namespace TopComb

section Absolute

variable {G : Type*} [Group G] {V : Type*} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction G V] {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀}

/-- **The product of `π^G_{(n+1)+V}(X)`.** For each coordinate `i` the product of the classes of `f`
and `f'` is represented by the sum of `f'` and `f` with respect to the `i`-th coordinate. -/
theorem RepHomotopyGroup.mk_mul_mk (i : Fin (n + 1))
    (f f' : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ x₀) :
    ∃ h : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ x₀,
      (∀ x s, h.1 (cubeSphere G x s) = if (x i : ℝ) ≤ 1 / 2
        then f'.1 (cubeSphere G (Function.update x i (projIcc 0 1 zero_le_one (2 * x i))) s)
        else f.1 (cubeSphere G (Function.update x i (projIcc 0 1 zero_le_one (2 * x i - 1))) s)) ∧
      (mk f * mk f' : RepHomotopyGroup V (n + 1) hx₀) = mk h := by
  let e := Equiv.refl (Fin (n + 1))
  obtain ⟨h, hh⟩ := exists_toCubes_eq e hx₀
    (GenLoop.transAt i (toCubes e hx₀ f') (toCubes e hx₀ f))
  refine ⟨h, fun x s ↦ ?_, cubeMulEquiv.injective ?_⟩
  · have h1 := congrArg (fun γ : Ω^ (Fin (n + 1)) (BasedMapSpace G (∞ : OnePoint V) x₀)
      (BasedMapSpace.base ∞ hx₀) ↦ (γ x).1 s) hh
    refine h1.trans ?_
    by_cases hx : (x i : ℝ) ≤ 1 / 2
    · rw [ite_eq_left hx]
      refine (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) x₀ ↦ k.1 s)
        (ite_eq_left hx)).trans ?_
      exact congrArg (fun y ↦ f'.1 (cubeSphere G y s)) rfl
    · rw [ite_eq_right hx]
      refine (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) x₀ ↦ k.1 s)
        (ite_eq_right hx)).trans ?_
      exact congrArg (fun y ↦ f.1 (cubeSphere G y s)) rfl
  · rw [map_mul]
    exact (HomotopyGroup.mul_spec (i := i)).trans (congrArg _ hh.symm)

end Absolute

section Relative

variable {G : Type v} [Group G] {V : Type w} [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction G V] {n : ℕ} {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : SubMulAction G X} {a₀ : A} {ha₀ : ∀ g : G, g • a₀ = a₀}

/-- **The product of `π^G_{(n+2)+V}(X, A)`.** For each coordinate `i` of `ℝⁿ⁺¹` the product of the
classes of `f` and `f'` is represented by the sum of `f'` and `f` with respect to the `i`-th
coordinate. -/
theorem RelRepHomotopyGroup.mk_mul_mk (i : Fin (n + 1))
    (f f' : ConeMap (∞ : AddSphere G V (n + 1)) A a₀) :
    ∃ h : ConeMap (∞ : AddSphere G V (n + 1)) A a₀,
      (∀ t x s, h.1 (t, cubeSphere G x s) = if (x i : ℝ) ≤ 1 / 2
        then f'.1 (t, cubeSphere G (Function.update x i (projIcc 0 1 zero_le_one (2 * x i))) s)
        else f.1
          (t, cubeSphere G (Function.update x i (projIcc 0 1 zero_le_one (2 * x i - 1))) s)) ∧
      (mk f * mk f' : RelRepHomotopyGroup V (n + 1) ha₀) = mk h := by
  let e := Equiv.refl (Fin (n + 1))
  obtain ⟨h, hh⟩ := exists_toRelCubes_eq e ha₀
    (RelGenLoop.transAt i (toRelCubes e ha₀ f') (toRelCubes e ha₀ f))
  refine ⟨h, fun t x s ↦ ?_, cubeMulEquiv.injective ?_⟩
  · have h1 := congrArg (fun p : RelGenLoop (Fin (n + 1)) (mapSpacePair V A a₀ ha₀) ↦
      (p (σ t, x) : BasedMapSpace G (∞ : OnePoint V) (a₀ : X)).1 s) hh
    have h2 := (toRelCubes_apply e ha₀ h (σ t) x s).symm.trans h1
    rw [symm_symm] at h2
    refine h2.trans ?_
    refine (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
      (RelGenLoop.transAt_apply i _ _ (σ t) x)).trans ?_
    by_cases hx : (x i : ℝ) ≤ 1 / 2
    · rw [ite_eq_left hx, ite_eq_left hx]
      refine (toRelCubes_apply e ha₀ f' _ _ s).trans ?_
      rw [symm_symm]
      exact congrArg (fun y ↦ f'.1 (t, cubeSphere G y s)) rfl
    · rw [ite_eq_right hx, ite_eq_right hx]
      refine (toRelCubes_apply e ha₀ f _ _ s).trans ?_
      rw [symm_symm]
      exact congrArg (fun y ↦ f.1 (t, cubeSphere G y s)) rfl
  · rw [map_mul]
    exact (RelHomotopyGroup.mul_spec (i := i)).trans (congrArg _ hh.symm)

end Relative

end TopComb

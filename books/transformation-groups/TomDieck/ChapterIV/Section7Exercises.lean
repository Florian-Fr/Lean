module

public import TopComb.LieGroups.Finiteness.PerfectSubgroups
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Chapter IV, Section 7, Exercise 1

T. tom Dieck, *Transformation Groups*, IV (7.9), p. 270, Exercise 1: for an extension
`1 → T → G → F → 1` of a torus `T` by a finite group `F` with action `φ : F → Aut(T)` and
`F' = ker φ`, the number of conjugacy classes of perfect subgroups of `G` is finite if and only if
`F/F'` is solvable.

Subgroups are closed, and a closed subgroup is perfect if it is the closure of its commutator
subgroup, as in the definition on p. 263.
-/

@[expose] public section

open Set Topology TopComb
open scoped commutatorElement

namespace TomDieck

variable {G F : Type*} [Group G] [Group F] {k : ℕ} (i : (Fin k → Circle) →* G) (π : G →* F)

/-- **IV(7.9), Exercise 1**, the map `φ`: for an extension `1 → T → G → F → 1` with abelian kernel
`T` there is a unique homomorphism `φ : F → Aut(T)` which is induced by the conjugation action of
`G` on `T`. -/
theorem exercise_IV_7_9_1_action (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : i.range = π.ker) :
    ∃! φ : F →* MulAut (Fin k → Circle), ∀ g t, i (φ (π g) t) = g * i t * g⁻¹ := by
  have hN : i.range.Normal := hex ▸ inferInstance
  let E : (Fin k → Circle) ≃* i.range := MonoidHom.ofInjective hi
  have hE : ∀ x : i.range, i (E.symm x) = x := fun x ↦
    congrArg Subtype.val (E.apply_symm_apply x)
  let φ₀ : G →* MulAut (Fin k → Circle) :=
    (MulAut.congr E.symm).toMonoidHom.comp MulAut.conjNormal
  have hφ₀ : ∀ g t, i (φ₀ g t) = g * i t * g⁻¹ := fun g t ↦
    hE (MulAut.conjNormal g (E t))
  have hker : π.ker ≤ φ₀.ker := fun g hg ↦ by
    obtain ⟨s, rfl⟩ : g ∈ i.range := hex ▸ hg
    refine MulEquiv.ext fun t ↦ hi ?_
    rw [hφ₀, ← map_mul, mul_comm s t, map_mul]
    exact mul_inv_cancel_right _ _
  refine ⟨π.liftOfSurjective hπ ⟨φ₀, hker⟩, fun g t ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have h : π.liftOfSurjective hπ ⟨φ₀, hker⟩ (π g) = φ₀ g :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨φ₀, hker⟩ g
    change i ((π.liftOfSurjective hπ ⟨φ₀, hker⟩ (π g)) t) = _
    rw [h, hφ₀]
  · refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨g, rfl⟩ := hπ x
    have h : π.liftOfSurjective hπ ⟨φ₀, hker⟩ (π g) = φ₀ g :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨φ₀, hker⟩ g
    exact MulEquiv.ext fun t ↦ hi ((hψ g t).trans ((hφ₀ g t).symm.trans
      (congrArg (fun a : MulAut (Fin k → Circle) ↦ i (a t)) h.symm)))

/-- **IV(7.9), Exercise 1.** Let `1 → T → G → F → 1` be an extension of a torus `T` by a finite
group `F`, let `φ : F → Aut(T)` be the map which is induced by the conjugation action, and let `F'`
be the kernel of `φ`. The number of conjugacy classes of perfect subgroups of `G` is finite if and
only if `F/F'` is solvable. -/
theorem exercise_IV_7_9_1 [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Finite F]
    (hic : Continuous i) (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : i.range = π.ker) (φ : F →* MulAut (Fin k → Circle))
    (hφ : ∀ g t, i (φ (π g) t) = g * i t * g⁻¹) :
    (OrbitType.mk '' {P : Subgroup G | IsClosed (P : Set G) ∧
      ⁅P, P⁆.topologicalClosure = P}).Finite ↔ Group.IsSolvable (F ⧸ φ.ker) := by
  have hN : i.range.Normal := hex ▸ inferInstance
  have hfi : i.range.FiniteIndex := hex ▸ inferInstance
  let E : (Fin k → Circle) ≃* i.range := MonoidHom.ofInjective hi
  have hE : Continuous E := hic.subtype_mk _
  let e : i.range ≃ₜ* (Fin k → Circle) := ContinuousMulEquiv.symm
    { E with
      continuous_toFun := hE
      continuous_invFun := (hE.homeoOfEquivCompactToT2 (f := E.toEquiv)).symm.continuous }
  rw [finite_perfect_orbitTypes_iff i.range e]
  have hker : Subgroup.centralizer (i.range : Set G) = (φ.comp π).ker := by
    ext g
    rw [Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
    constructor
    · intro h
      refine MulEquiv.ext fun t ↦ hi ?_
      change i (φ (π g) t) = i t
      rw [hφ, ← h (i t) ⟨t, rfl⟩, mul_inv_cancel_right]
    · rintro h _ ⟨t, rfl⟩
      have h1 := hφ g t
      rw [show φ (π g) = 1 from h] at h1
      change i t = _ at h1
      exact eq_mul_inv_iff_mul_eq.1 h1
  have hrange : (φ.comp π).range = φ.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hπ, ← MonoidHom.range_eq_map]
  let u : (G ⧸ Subgroup.centralizer (i.range : Set G)) ≃* (F ⧸ φ.ker) :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      ((QuotientGroup.quotientKerEquivRange (φ.comp π)).trans
        ((MulEquiv.subgroupCongr hrange).trans (QuotientGroup.quotientKerEquivRange φ).symm))
  exact ⟨fun h ↦ Group.isSolvable_of_surjective (f := u.toMonoidHom) u.surjective,
    fun h ↦ Group.isSolvable_of_surjective (f := u.symm.toMonoidHom) u.symm.surjective⟩

end TomDieck

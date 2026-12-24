module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Splitting of exact sequences of modules

* `TopComb.nonempty_equiv_coker_prod_ker`: in an exact sequence `A → B → C → D → E` for which the
  kernel of `g : D → E` is projective, `C` is the product of the cokernel of `A → B` and of the
  kernel of `g`.
* `TopComb.nonempty_coker_equiv_of_leftInverse`: the cokernel of a map `R → R × T` with a left
  inverse is isomorphic to `T`, for a principal ideal domain `R` and a module `T` that is a torsion
  module or isomorphic to `R`.
* `TopComb.nonempty_ker_equiv_of_surjective`: the kernel of a surjective map `Rᵃ → Rᵇ` is isomorphic
  to `R^{a-b}`.
-/

@[expose] public section

noncomputable section

namespace TopComb

section Exact

variable {R A B C D E : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- **Splitting**: if `A → B → C → D → E` is exact and the kernel of `g : D → E` is projective, then
`C ≅ coker f × ker g`, where `f` is the map `A → B`. -/
theorem nonempty_equiv_coker_prod_ker {f : A →ₗ[R] B} {d : B →ₗ[R] C} {e : C →ₗ[R] D}
    {g : D →ₗ[R] E} (h₁ : Function.Exact f d) (h₂ : Function.Exact d e) (h₃ : Function.Exact e g)
    [Module.Projective R (LinearMap.ker g)] :
    Nonempty (C ≃ₗ[R] (B ⧸ LinearMap.range f) × LinearMap.ker g) := by
  let e' : C →ₗ[R] LinearMap.ker g := e.codRestrict _ fun x => (h₃ (e x)).2 ⟨x, rfl⟩
  have he' : Function.Surjective e' := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := (h₃ y).1 hy
    exact ⟨x, rfl⟩
  let d' : (B ⧸ LinearMap.range f) →ₗ[R] C := (LinearMap.range f).liftQ d
    fun x hx => (h₁ x).2 hx
  have hd' : Function.Injective d' := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ((h₁ x).1 hx)
  have hex : Function.Exact d' e' := by
    intro x
    refine (Subtype.ext_iff.trans (h₂ x)).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property e' LinearMap.id he'
  exact ⟨(hex.splitSurjectiveEquiv hd' ⟨s, hs⟩).1⟩

/-- The cokernel of a map with a left inverse is isomorphic to the kernel of the left inverse. -/
def cokerEquivKer {f : A →ₗ[R] B} {g : B →ₗ[R] A} (h : g ∘ₗ f = LinearMap.id) :
    (B ⧸ LinearMap.range f) ≃ₗ[R] LinearMap.ker g :=
  have h' : ∀ x, g (f x) = x := fun x => congrArg (· x) h
  LinearEquiv.ofLinearMap
    ((LinearMap.range f).liftQ ((LinearMap.id - f ∘ₗ g).codRestrict _ fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, h',
        LinearMap.id_apply, sub_self]) (by
      rintro _ ⟨x, rfl⟩
      refine Subtype.ext ?_
      change f x - f (g (f x)) = 0
      rw [h', sub_self]))
    ((LinearMap.range f).mkQ ∘ₗ (LinearMap.ker g).subtype)
    (LinearMap.ext fun x => Subtype.ext (by
      change x.1 - f (g x.1) = x.1
      rw [LinearMap.mem_ker.1 x.2, map_zero, sub_zero]))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.eq _).2
      ⟨-g x, by
        change f (-g x) = x - f (g x) - x
        rw [map_neg]
        abel⟩))

end Exact

section Domain

variable {R T : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup T]
  [Module R T]

/-- The kernel of a surjective map `Rᵃ → Rᵇ` is isomorphic to `R^{a-b}`. -/
theorem nonempty_ker_equiv_of_surjective {a b : ℕ} {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (eA : A ≃ₗ[R] (Fin a → R)) (eB : B ≃ₗ[R] (Fin b → R))
    {f : A →ₗ[R] B} (hf : Function.Surjective f) :
    Nonempty (LinearMap.ker f ≃ₗ[R] (Fin (a - b) → R)) := by
  have := Module.Free.of_equiv eA.symm
  have := Module.Finite.equiv eA.symm
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top, eA.finrank_eq, eB.finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)⟩

/-- **Cancellation**: let `R` be a principal ideal domain and let `T` be a torsion module or a
module isomorphic to `R`. If a map `R → R × T` has a left inverse, then its cokernel is isomorphic
to `T`. -/
theorem nonempty_coker_equiv_of_leftInverse {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (eA : A ≃ₗ[R] R) (eB : B ≃ₗ[R] R × T)
    (hT : (∀ x : T, ∃ r : R, r ≠ 0 ∧ r • x = 0) ∨ Nonempty (T ≃ₗ[R] R)) {f : A →ₗ[R] B}
    {g : B →ₗ[R] A} (h : g ∘ₗ f = LinearMap.id) :
    Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[R] T) := by
  have h' : ∀ x, g (f x) = x := fun x => congrArg (· x) h
  rcases hT with hT | ⟨⟨eT⟩⟩
  · let g' : R × T →ₗ[R] R := eA.toLinearMap ∘ₗ g ∘ₗ eB.symm.toLinearMap
    have h₀ : ∀ x : T, g' (0, x) = 0 := fun x => by
      obtain ⟨r, hr, hx⟩ := hT x
      have h₀ : r * g' (0, x) = 0 := by
        rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, hx, smul_zero]
        exact map_zero g'
      exact (mul_eq_zero.1 h₀).resolve_left hr
    have h₁ : ∀ (r : R) (x : T), g' (r, x) = r * g' (1, 0) := fun r x => by
      rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
        ← add_zero (g' (r, 0)), ← h₀ x, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h₂ : g' (1, 0) ≠ 0 := fun h₂ => by
      have h₃ : g' (eB (f (eA.symm 1))) = 1 := by
        change eA (g (eB.symm (eB _))) = 1
        rw [LinearEquiv.symm_apply_apply, h', LinearEquiv.apply_symm_apply]
      have h₄ := h₁ (eB (f (eA.symm 1))).1 (eB (f (eA.symm 1))).2
      rw [h₂, mul_zero] at h₄
      exact one_ne_zero (h₃.symm.trans h₄)
    let j : T →ₗ[R] LinearMap.ker g := (eB.symm.toLinearMap ∘ₗ LinearMap.inr R R T).codRestrict _
      fun x => eA.map_eq_zero_iff.1 (h₀ x)
    have hj : Function.Bijective j := by
      refine ⟨fun x y hxy => ?_, fun ⟨y, hy⟩ => ⟨(eB y).2, Subtype.ext ?_⟩⟩
      · exact (Prod.ext_iff.1 (eB.symm.injective (congrArg Subtype.val hxy))).2
      · change eB.symm (0, (eB y).2) = y
        rw [LinearEquiv.symm_apply_eq]
        refine Prod.ext ?_ rfl
        have h₃ : g' (eB y) = 0 := by
          change eA (g (eB.symm (eB y))) = 0
          rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker.1 hy, map_zero]
        have h₄ := h₁ (eB y).1 (eB y).2
        exact ((mul_eq_zero.1 (h₄.symm.trans h₃)).resolve_right h₂).symm
    exact ⟨cokerEquivKer h ≪≫ₗ (LinearEquiv.ofBijective j hj).symm⟩
  · have e : B ≃ₗ[R] (R × R) := eB ≪≫ₗ (LinearEquiv.refl R R).prodCongr eT
    have := Module.Free.of_equiv e.symm
    have := Module.Finite.equiv e.symm
    have := Module.Free.of_equiv eT.symm
    have := Module.Finite.equiv eT.symm
    have hs : Function.Surjective g := fun x => ⟨f x, h' x⟩
    have h₁ := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.2 hs, finrank_top, eA.finrank_eq, e.finrank_eq, Module.finrank_prod,
      Module.finrank_self] at h₁
    exact ⟨cokerEquivKer h ≪≫ₗ LinearEquiv.ofFinrankEq _ _ (by
      rw [eT.finrank_eq, Module.finrank_self]; omega)⟩

end Domain

end TopComb

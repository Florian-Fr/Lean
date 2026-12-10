module

public import AdmissiblePrescribable.RelCore.Rado
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The solution space of a carrier tuple

Carriers `c j ⊆ α` (`j : Fin m`) with lifted vertex values `X j v ∈ ℝ^D` (per carrier). The
solution space `solSp` consists of coefficient tuples `q j : c j → ℝ` whose values
`∑_{v ∈ c j} q j v • X j v` agree for all `j`. If `C j ⊆ c j` are independent, then for any `S`
`dim solSp ≤ dim ⋂_{j ∈ S} span X j (c j) + ∑ⱼ #(c j \ C j)` (`finrank_solSp_le`): a solution is
determined by its common value and its coordinates off the `C j`. (As in `PLApprox/StrongM.lean`,
but the vertex values may depend on the carrier.)
-/

noncomputable section

open Finset Module Submodule

namespace AdmissiblePrescribable.PLGen

variable {D : ℕ} {α : Type*} [DecidableEq α] {m : ℕ}

/-- The coefficient space. -/
abbrev CoefSp (c : Fin m → Finset α) := (j : Fin m) → ↥(c j) → ℝ

/-- The value `∑_{v ∈ c j} q j v • X v` of the `j`-th coefficients. -/
def valL (c : Fin m → Finset α) (X : Fin m → α → Fin D → ℝ) (j : Fin m) :
    CoefSp c →ₗ[ℝ] (Fin D → ℝ) where
  toFun q := ∑ v, q j v • X j v
  map_add' q q' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a q := by simp [Finset.smul_sum, smul_smul]

/-- The solution space: all values agree with the `j₀`-th. -/
def solSp (c : Fin m → Finset α) (X : Fin m → α → Fin D → ℝ) (j₀ : Fin m) : Submodule ℝ (CoefSp c) :=
  ⨅ j, LinearMap.ker (valL c X j - valL c X j₀)

omit [DecidableEq α] in
theorem mem_solSp {c : Fin m → Finset α} {X : Fin m → α → Fin D → ℝ} {j₀ : Fin m} {q : CoefSp c} :
    q ∈ solSp c X j₀ ↔ ∀ j, valL c X j q = valL c X j₀ q := by
  simp [solSp, Submodule.mem_iInf, sub_eq_zero]

/-- **The dimension of the solution space.** -/
theorem finrank_solSp_le (c : Fin m → Finset α) (X : Fin m → α → Fin D → ℝ) (j₀ : Fin m)
    (S : Finset (Fin m)) (C : Fin m → Finset α) (hCc : ∀ j, C j ⊆ c j)
    (hli : ∀ j, LinearIndependent ℝ fun v : ↥(C j) => X j v) :
    finrank ℝ (solSp c X j₀) ≤
      finrank ℝ ↥(⨅ j ∈ S, span ℝ (X j '' (c j : Set α))) + ∑ j, #(c j \ C j) := by
  classical
  set W := ⨅ j ∈ S, span ℝ (X j '' (c j : Set α))
  let R : CoefSp c →ₗ[ℝ] ((j : Fin m) → ↥(c j \ C j) → ℝ) :=
    { toFun := fun q j v => q j ⟨v.1, (mem_sdiff.1 v.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ψ : solSp c X j₀ →ₗ[ℝ] (Fin D → ℝ) × ((j : Fin m) → ↥(c j \ C j) → ℝ) :=
    (LinearMap.prod (valL c X j₀) R).comp (solSp c X j₀).subtype
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨q, hq⟩ h0
    have hv : valL c X j₀ q = 0 := congrArg Prod.fst h0
    have hR : ∀ j (v : ↥(c j \ C j)), q j ⟨v.1, (mem_sdiff.1 v.2).1⟩ = 0 := fun j v =>
      congrFun (congrFun (congrArg Prod.snd h0) j) v
    refine Subtype.ext (funext fun j => funext fun v => ?_)
    -- the extension of `q j` by zero
    let e : α → ℝ := fun w => if hw : w ∈ c j then q j ⟨w, hw⟩ else 0
    have hval : ∑ w ∈ c j, e w • X j w = 0 := by
      have h1 := (mem_solSp.1 hq) j
      rw [hv] at h1
      rw [← h1, valL, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_coe_sort (c j)]
      exact Finset.sum_congr rfl fun w _ => by simp [e, w.2]
    have hoff : ∀ w ∈ c j, w ∉ C j → e w = 0 := fun w hw hwC => by
      simpa [e, hw] using hR j ⟨w, mem_sdiff.2 ⟨hw, hwC⟩⟩
    have hvalC : ∑ w : ↥(C j), e w • X j w = 0 := by
      rw [Finset.sum_coe_sort (C j) fun w => e w • X j w, ← hval]
      refine Finset.sum_subset (hCc j) fun w hw hwC => ?_
      rw [hoff w hw hwC, zero_smul]
    by_cases hvC : (v : α) ∈ C j
    · have := Fintype.linearIndependent_iff.1 (hli j) (fun w => e w) hvalC ⟨v, hvC⟩
      simpa [e, v.2] using this
    · simpa [e, v.2] using hoff v v.2 hvC
  have hrange : LinearMap.range Ψ ≤ W.prod ⊤ := by
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    refine Submodule.mem_prod.2 ⟨?_, trivial⟩
    show valL c X j₀ q ∈ W
    refine (Submodule.mem_iInf _).2 fun j => (Submodule.mem_iInf _).2 fun hj => ?_
    rw [← (mem_solSp.1 hq) j, valL, LinearMap.coe_mk, AddHom.coe_mk]
    exact Submodule.sum_mem _ fun w _ =>
      Submodule.smul_mem _ _ (subset_span ⟨w, w.2, rfl⟩)
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono hrange
  rw [RelCore.finrank_prod_sub, finrank_top, Module.finrank_pi_fintype] at h2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  omega

end AdmissiblePrescribable.PLGen

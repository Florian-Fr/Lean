module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Module.Pi
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Incidence probabilities in a finite affine chart, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset
open scoped Classical

private theorem eval_count {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (g : A →+ B) [DecidablePred (fun x => g x = 0)]
    (hg : Function.Surjective g) :
    #{x | g x = 0} * Fintype.card B = Fintype.card A := by
  let : Fintype g.ker := Fintype.ofFinite _
  have h := AddSubgroup.card_ker_mul_card_of_surjective hg
  simp only [Nat.card_eq_fintype_card] at h
  rw [← h]
  congr 1
  rw [Fintype.card_subtype]
  congr 2

variable {d : ℕ} {F : Type} [Field F]

/-- A field-valued linear form on homogeneous coordinates. -/
abbrev Form (F : Type) [Field F] (d : ℕ) := (Fin (d+1) → F) →ₗ[F] F

/-- Homogeneous coordinates on the affine chart. -/
def chart (x : Fin d → F) : Fin (d+1) → F := Fin.cons 1 x

theorem chart_ne_zero (x : Fin d → F) : chart x ≠ 0 := by
  intro he
  simpa [chart] using congrFun he 0

variable [Fintype (Form F d)]

/-- All forms vanishing at the homogeneous representative, including the zero form. -/
def through (x : Fin d → F) : Finset (Form F d) := {ℓ | ℓ (chart x) = 0}

@[simp] theorem mem_through {x : Fin d → F} {ℓ : Form F d} :
    ℓ ∈ through x ↔ ℓ (chart x) = 0 := by simp [through]


theorem through_all (x : Fin d → F) : (0 : Form F d) ∈ through x := by simp

variable [Fintype F]

theorem through_card (x : Fin d → F) :
    #(through x) * Fintype.card F = Fintype.card (Form F d) := by
  let g : Form F d →ₗ[F] F := LinearMap.applyₗ (chart x)
  refine eval_count g.toAddMonoidHom fun b => ⟨b • LinearMap.proj 0, ?_⟩
  change (b • (LinearMap.proj 0 : Form F d)) (chart x) = b
  simp [chart]

theorem through_pair {x y : Fin d → F} (hxy : x ≠ y) :
    #(through x ∩ through y) * Fintype.card F ^ 2 = Fintype.card (Form F d) := by
  let g : Form F d →ₗ[F] F × F := (LinearMap.applyₗ (chart x)).prod (LinearMap.applyₗ (chart y))
  have surj : Function.Surjective g.toAddMonoidHom := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
    rintro ⟨b, b'⟩
    let c := (b' - b) / (y k - x k)
    let ℓ : Form F d := (b - c * x k) • LinearMap.proj 0 + c • LinearMap.proj k.succ
    refine ⟨ℓ, Prod.ext ?_ ?_⟩
    · change ℓ (chart x) = b
      simp [ℓ, chart]
    · change ℓ (chart y) = b'
      simp [ℓ, chart]
      have hk' : y k - x k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      dsimp [c]
      field_simp
      ring
  have heq : through x ∩ through y = {ℓ ∈ (univ : Finset (Form F d)) |
      g.toAddMonoidHom ℓ = 0} := by
    ext ℓ
    simp [g, Prod.ext_iff]
  rw [heq, sq, ← Fintype.card_prod]
  exact eval_count _ surj

end TopComb.TopologicalPach

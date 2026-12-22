module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Algebraic actions of the additive p-adic integers on spheres

Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Lemma 2.4, pp. 39–40. The p-adic field embeds as a rational vector space in the reals.
Translation along any nonzero vector of real Euclidean space gives a faithful action
on its one-point compactification. This construction treats the acting group abstractly.
-/

@[expose] public section

noncomputable section

open Cardinal Function Metric

namespace TopComb

/-- The p-adic field embeds linearly over the rationals into the reals. -/
theorem exists_injective_padic_ratLinearMap_real (p : ℕ) [Fact p.Prime] :
    ∃ f : ℚ_[p] →ₗ[ℚ] ℝ, Injective f := by
  apply rank_le_iff_exists_linearMap.mp
  calc
    Module.rank ℚ ℚ_[p] ≤ #(ℚ_[p]) := rank_le_card _ _
    _ ≤ #(PadicSeq p) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = Module.rank ℚ ℝ := by simp [aleph0_power_aleph0]

/-- Restriction to the p-adic integers gives an injective additive homomorphism. -/
theorem exists_injective_padicInt_addMonoidHom_real (p : ℕ) [Fact p.Prime] :
    ∃ f : ℤ_[p] →+ ℝ, Injective f := by
  obtain ⟨f, hf⟩ := exists_injective_padic_ratLinearMap_real p
  exact ⟨f.toAddMonoidHom.comp PadicInt.Coe.ringHom.toAddMonoidHom,
    fun _ _ h => PadicInt.coe_inj.mp (hf h)⟩

section Translation

variable {A E S : Type*} [AddGroup A] [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [TopologicalSpace S]

/-- The translation action associated to an additive map into `E`, extended to the
one-point compactification and conjugated to a homeomorphic space `S`. -/
def onePointTranslation (f : A →+ E) (e : OnePoint E ≃ₜ S) :
    Multiplicative A →* (S ≃ₜ S) where
  toFun a := e.symm.trans ((Homeomorph.addLeft (f a.toAdd)).onePointCongr.trans e)
  map_one' := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Homeomorph.trans_apply, Homeomorph.onePointCongr_apply, e.symm_apply_apply,
      Homeomorph.one_apply]
    cases y using OnePoint.rec <;> simp
  map_mul' a b := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Homeomorph.mul_apply, Homeomorph.trans_apply, Homeomorph.onePointCongr_apply,
      e.symm_apply_apply]
    cases y using OnePoint.rec <;> simp [add_assoc]

theorem onePointTranslation_injective {f : A →+ E} (hf : Injective f)
    (e : OnePoint E ≃ₜ S) : Injective (onePointTranslation f e) := by
  intro a b h
  have ht := DFunLike.congr_fun h (e (0 : E))
  have he : e ↑(f a.toAdd + 0) = e ↑(f b.toAdd + 0) := by
    simpa [onePointTranslation] using ht
  exact Multiplicative.toAdd.injective
    (hf (add_right_cancel (OnePoint.coe_injective (e.injective he))))

end Translation

/-- A group embedding of the additive p-adic integers into the homeomorphisms of any
positive-dimensional sphere. Only algebraic injectivity is asserted. -/
theorem exists_injective_padicInt_homeomorph_sphere (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 0 < n) : ∃ φ : Multiplicative ℤ_[p] →*
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), Injective φ := by
  obtain ⟨f, hf⟩ := exists_injective_padicInt_addMonoidHom_real p
  let F : ℤ_[p] →+ (Fin n → ℝ) :=
    { toFun a := fun _ => f a
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hF : Injective F := fun _ _ h => hf (congrFun h ⟨0, hn⟩)
  let e := onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := Fin n → ℝ) (by simp)
  exact ⟨onePointTranslation F e, onePointTranslation_injective hF e⟩

end TopComb

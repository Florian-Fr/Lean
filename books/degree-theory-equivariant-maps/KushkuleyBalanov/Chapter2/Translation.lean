module

public import KushkuleyBalanov.Chapter2.Reflection
public import TopComb.TransformationGroups.CircleTranslation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Chapter 2, §2.3. Translation on the circle

In logarithmic coordinates the positive reals act by translations on the compactified
line. The identity and the constant map at infinity agree on the exceptional set and
have degrees one and zero. The same maps work for an abstract subgroup isomorphic to
the additive p-adic integers. The restricted action is discontinuous in that parameter.
-/

@[expose] public section

noncomputable section

open TopComb TauCeti OnePoint Function Module Submodule

namespace KushkuleyBalanov

/-- The complex unit circle as the one-point compactification of the real line. -/
def compactifiedLineCircle : OnePoint ℝ ≃ₜ Circle := by
  have : Fact (finrank ℝ ℂ = finrank ℝ ℝ + 1) := ⟨by
    rw [finrank_self, Complex.finrank_real_complex]⟩
  have h : finrank ℝ ℝ = finrank ℝ (ℝ ∙ (1 : ℂ))ᗮ :=
    (finrank_orthogonal_span_singleton one_ne_zero).symm
  let e : ℝ ≃ₜ (ℝ ∙ (1 : ℂ))ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq h).some
  exact e.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere (norm_one (α := ℂ)))

/-- **Translation model for Example 2.2** (p. 40). The positive reals act continuously
and freely off a single fixed point. The p-adic subgroup acts by homeomorphisms,
with a discontinuous orbit map. In both cases equality on the exceptional set is
compatible with a degree difference of one. -/
theorem example_2_2 (p : ℕ) [Fact p.Prime]
    (o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1) :
    ∃ (T : {x : ℝ // 0 < x} →* (Circle ≃ₜ Circle))
      (ι : Multiplicative ℤ_[p] →* {x : ℝ // 0 < x}) (z : Circle),
      Continuous (fun u : {x : ℝ // 0 < x} × Circle => T u.1 u.2) ∧ Injective ι ∧
      (∃ x : Circle, ¬ Continuous fun a : ℤ_[p] => T (ι (Multiplicative.ofAdd a)) x) ∧
      (∀ g, T g z = z) ∧ (∀ g ≠ 1, ∀ x, T g x = x ↔ x = z) ∧
      (∀ a ≠ 1, ∀ x, T (ι a) x = x ↔ x = z) ∧
      ∃ φ ψ : C(Circle, Circle), (∀ g x, φ (T g x) = T g (φ x)) ∧
        (∀ g x, ψ (T g x) = T g (ψ x)) ∧ φ z = ψ z ∧
        o.degree o (by simp) φ = 1 ∧ o.degree o (by simp) ψ = 0 := by
  let e := compactifiedLineCircle
  let L := positiveRealLogEquiv
  let T := (onePointTranslation (AddMonoidHom.id ℝ) e).comp L.toMonoidHom
  obtain ⟨f, hf⟩ := exists_injective_padicInt_addMonoidHom_real p
  let ι := L.symm.toMonoidHom.comp (AddMonoidHom.toMultiplicative f)
  have hi : Injective ι := L.symm.injective.comp
    (Multiplicative.ofAdd.injective.comp (hf.comp Multiplicative.toAdd.injective))
  have hfix (g) : T g (e ∞) = e ∞ := by simp [T, onePointTranslation]
  have hfree (g) (hg : g ≠ 1) (x : Circle) : T g x = x ↔ x = e ∞ :=
    onePointTranslation_fixed_iff e (f := AddMonoidHom.id ℝ) (fun _ _ h => h) (L g)
      (fun h => hg (L.injective (h.trans (map_one L).symm))) x
  refine ⟨T, ι, e ∞, ?_, hi, ⟨e (0 : ℝ), ?_⟩, hfix, hfree,
    fun a ha => hfree _ (fun h => ha (hi (h.trans (map_one ι).symm))),
    ContinuousMap.id _, ContinuousMap.const _ (e ∞), fun _ _ => rfl,
    fun g _ => (hfix g).symm, rfl, o.degree_id _, ?_⟩
  · have hlog : Continuous (fun u : {x : ℝ // 0 < x} × Circle => Real.log u.1.val) :=
      (continuous_subtype_val.comp continuous_fst).log fun u => u.1.2.ne'
    exact ((continuous_onePointTranslation_real e).comp
      (hlog.prodMk continuous_snd)).congr fun _ => rfl
  · intro hc
    apply not_continuous_onePointTranslation_of_compact e hf
    refine hc.congr fun a => ?_
    change onePointTranslation (AddMonoidHom.id ℝ) e (L (L.symm (Multiplicative.ofAdd (f a))))
      (e (0 : ℝ)) = _
    rw [L.apply_symm_apply]
    rfl
  · by_contra h
    obtain ⟨_, hx⟩ := o.surjective_of_degree_ne_zero o (by simp) (by simp)
      (ContinuousMap.const Circle (e ∞)).continuous.isProperMap h (e (0 : ℝ))
    exact OnePoint.coe_ne_infty _ (e.injective hx.symm)

end KushkuleyBalanov

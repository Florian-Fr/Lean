module

public import TopComb.TransformationGroups.PadicAction
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Translation on the compactified real line

An injective homomorphism into the additive reals gives an action by translations
with just one exceptional point. The real action is jointly continuous. Restriction
along an algebraic embedding of a nontrivial compact group cannot be jointly continuous.

The application is Example 2.2 of Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, p. 40.
-/

@[expose] public section

noncomputable section

open Set Metric Topology OnePoint Filter Function

namespace TopComb

variable {A S : Type*} [AddGroup A] [TopologicalSpace S] {f : A →+ ℝ}
  (e : OnePoint ℝ ≃ₜ S)

/-- **Fixed points of a nontrivial translation.** Its unique fixed point is infinity. -/
theorem onePointTranslation_fixed_iff (hf : Injective f)
    (a : Multiplicative A) (ha : a ≠ 1) (x : S) :
    onePointTranslation f e a x = x ↔ x = e ∞ := by
  obtain ⟨p, rfl⟩ := e.surjective x
  cases p using OnePoint.rec with
  | infty => simp [onePointTranslation]
  | coe t =>
    have h : f a.toAdd ≠ 0 := fun he =>
      ha (Multiplicative.toAdd.injective (hf (he.trans (map_zero f).symm)))
    simp [onePointTranslation, h]

/-- **Joint continuity of translations** on the one-point compactification of the
line. For translation parameters in a compact interval, the inverse translates of a
compact set all lie in one compact set. -/
theorem continuous_onePointTranslation_real :
    Continuous fun p : ℝ × S =>
      onePointTranslation (AddMonoidHom.id ℝ) e (Multiplicative.ofAdd p.1) p.2 := by
  let T (p : ℝ × OnePoint ℝ) := OnePoint.map (p.1 + ·) p.2
  have hT : Continuous T := by
    refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ => ?_
    cases p using OnePoint.rec with
    | coe x =>
      have h : IsOpenEmbedding (Prod.map id ((↑) : ℝ → OnePoint ℝ) :
          ℝ × ℝ → ℝ × OnePoint ℝ) := IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
      exact (h.continuousAt_iff (x := (t, x))).1
        (OnePoint.continuous_coe.comp (continuous_fst.add continuous_snd)).continuousAt
    | infty =>
      refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun K ⟨_, hK⟩ => ?_
      let D := (fun p : ℝ × ℝ => p.1 - p.2) '' (K ×ˢ closedBall t 1)
      have hd : IsCompact D := (hK.prod (isCompact_closedBall t 1)).image
        (continuous_fst.sub continuous_snd)
      have hn : closedBall t 1 ×ˢ (((↑) '' Dᶜ ∪ {∞}) : Set (OnePoint ℝ)) ∈ 𝓝 (t, ∞) :=
        prod_mem_nhds (closedBall_mem_nhds _ one_pos)
          (hasBasis_nhds_infty.mem_of_mem ⟨hd.isClosed, hd⟩)
      filter_upwards [hn]
      rintro ⟨u, y⟩ ⟨hu, ⟨x, hx, rfl⟩ | hy⟩
      · exact Or.inl ⟨u + x, fun h => hx ⟨(u + x, u), ⟨h, hu⟩, add_sub_cancel_left _ _⟩, rfl⟩
      · rw [show y = ∞ from hy]
        exact Or.inr rfl
  exact e.continuous.comp (hT.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

/-- For an abstract embedding of a nontrivial compact group, the orbit map through
zero is discontinuous. Each group element acts by a homeomorphism. -/
theorem not_continuous_onePointTranslation_of_compact [TopologicalSpace A]
    [CompactSpace A] [Nontrivial A] (hf : Injective f) :
    ¬ Continuous fun a : A => onePointTranslation f e (Multiplicative.ofAdd a) (e (0 : ℝ)) := by
  intro hc
  have hf' : Continuous f := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2
    refine (e.symm.continuous.comp hc).congr fun x => ?_
    simp [onePointTranslation]
  obtain ⟨a, -, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf'.continuousOn
  obtain ⟨b, hb⟩ := exists_ne (0 : A)
  have h1 : f (a + b) ≤ f a := h (mem_univ _)
  have h2 : f (a + -b) ≤ f a := h (mem_univ _)
  rw [map_add] at h1
  rw [map_add, map_neg] at h2
  exact hb (hf (by rw [map_zero]; linarith))

/-- Logarithmic coordinates on the multiplicative group of positive reals. -/
def positiveRealLogEquiv : {x : ℝ // 0 < x} ≃* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log x.val)
  invFun x := ⟨Real.exp x.toAdd, Real.exp_pos _⟩
  left_inv x := Subtype.ext (Real.exp_log x.2)
  right_inv x := congrArg Multiplicative.ofAdd (Real.log_exp x.toAdd)
  map_mul' x y := congrArg Multiplicative.ofAdd (Real.log_mul x.2.ne' y.2.ne')

end TopComb

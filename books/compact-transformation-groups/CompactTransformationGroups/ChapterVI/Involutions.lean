module

public import TopComb.TransformationGroups.InvolutionCylinder

/-!
# Chapter VI, Section 8: smooth involutions on `Sⁿ × I`

Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338).

Encodings. `Sⁿ` is the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, `n ≥ 0`, and `Sⁿ × I` has
the product smooth structure with model `(𝓡 n).prod (𝓡∂ 1)`. The mod `2` cohomology groups are the
Čech groups `TopComb.Cech.cohomology PUnit.{1} X A K i` with `K = Smith.fieldCoeff (ZMod 2)`. A
manifold with boundary of dimension `k + 1` is `TopComb.IsManifoldWithBoundaryOfDim F k`, with
boundary `TopComb.manifoldBoundary F k`, and it is orientable when its interior is
(`TopComb.Cech.IsOrientable`, over `ℤ`), as in Theorem IV.4.4. The case `k = -1`, in which `Sᵏ` is
empty, is the case of an empty fixed set, as in Theorem III.7.11.

* Lemma VI.8.1: `lemma_VI_8_1`.
-/

@[expose] public section

noncomputable section

open Set Metric TopComb TopComb.Cech
open scoped Manifold ContDiff

namespace CompactTransformationGroups

/-- **Lemma VI.8.1** (p. 338). Let `T` be a smooth involution on `Sⁿ × I` preserving both ends. Let
`F` be the fixed set and let `F₀`, `F₁` be its intersections with `Sⁿ × {0}` and `Sⁿ × {1}`. Then
`F` is empty, or for some `0 ≤ k ≤ n`:

* `(F, F₀, F₁)` has the mod `2` cohomology of `(Sᵏ × I, Sᵏ × {0}, Sᵏ × {1})`, for the three absolute
  groups and for the relative groups of `(F, F₀)`, `(F, F₁)` and `(F, F₀ ∪ F₁)`, and the
  restrictions from `F` to `F₀` and to `F₁` are isomorphisms;
* `F` is a manifold of dimension `k + 1` with boundary `F₀ ∪ F₁`, and it is orientable.

Bredon obtains the orientability from the universal coefficient theorem for `k ≠ 1` and from the
classification of surfaces for `k = 1`; the proof here treats all `k` by cohomology with integral
coefficients. -/
theorem lemma_VI_8_1 (n : ℕ)
    (T : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1)
    (hsm : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ T) (hT : Function.Involutive T)
    (h₀ : ∀ x, (T (x, 0)).2 = 0) (h₁ : ∀ x, (T (x, 1)).2 = 1) :
    letI F := {z | T z = z}
    letI F₀ : Set F := {z | z.1.2 = 0}
    letI F₁ : Set F := {z | z.1.2 = 1}
    letI K := Smith.fieldCoeff.{0, 0} (ZMod 2)
    IsEmpty F ∨ ∃ k ≤ n,
      letI S := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × Icc (0 : ℝ) 1
      letI S₀ : Set S := {z | z.2 = 0}
      letI S₁ : Set S := {z | z.2 = 1}
      (∀ i,
        Nonempty (cohomology PUnit.{1} F ∅ K i ≃ₗ[ZMod 2] cohomology PUnit.{1} S ∅ K i) ∧
        Nonempty (cohomology PUnit.{1} F₀ ∅ K i ≃ₗ[ZMod 2] cohomology PUnit.{1} S₀ ∅ K i) ∧
        Nonempty (cohomology PUnit.{1} F₁ ∅ K i ≃ₗ[ZMod 2] cohomology PUnit.{1} S₁ ∅ K i) ∧
        Nonempty (cohomology PUnit.{1} F F₀ K i ≃ₗ[ZMod 2] cohomology PUnit.{1} S S₀ K i) ∧
        Nonempty (cohomology PUnit.{1} F F₁ K i ≃ₗ[ZMod 2] cohomology PUnit.{1} S S₁ K i) ∧
        Nonempty (cohomology PUnit.{1} F (F₀ ∪ F₁) K i ≃ₗ[ZMod 2]
          cohomology PUnit.{1} S (S₀ ∪ S₁) K i)) ∧
      (∀ i, Function.Bijective (cohomologyRestriction F₀ K i).hom ∧
        Function.Bijective (cohomologyRestriction F₁ K i).hom) ∧
      IsManifoldWithBoundaryOfDim F k ∧ manifoldBoundary F k = F₀ ∪ F₁ ∧
      IsOrientable ℤ (k + 1) ↥(F₀ ∪ F₁)ᶜ := by
  have hc : IsClosed {z | T z = z} := isClosed_eq hsm.continuous continuous_id
  have : CompactSpace {z | T z = z} := isCompact_iff_compactSpace.1 hc.isCompact
  have hF (s : Icc (0 : ℝ) 1) : IsClosed {z : {z | T z = z} | z.1.2 = s} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  refine (involution_sphere_cylinder (hsm.of_le (by exact_mod_cast le_top)) hT h₀ h₁).imp_right ?_
  rintro ⟨k, hk, hS, hr₀, hr₁, hm, hb, ho⟩
  exact ⟨k, hk, cohomology_equiv_sphere_cylinder (hF 0) (hF 1)
      (disjoint_left.2 fun z (hz : z.1.2 = 0) hz' => zero_ne_one (hz.symm.trans hz')) hr₀ hr₁ hS,
    fun i => ⟨bijective_cohomologyRestriction_of_subsingleton _ (hF 0) hr₀ i,
      bijective_cohomologyRestriction_of_subsingleton _ (hF 1) hr₁ i⟩, hm, hb, ho⟩

end CompactTransformationGroups

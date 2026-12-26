module

public import TopComb.CarnotCaratheodory.LocalTheorem
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The local theorem of Chow and Rashevsky on manifolds

Let `V i` be a family of vector fields of class `C²` on a smooth manifold `M` of finite dimension
without boundary. If the values of the iterated Lie brackets span the tangent space at each point
(`IsMBracketGenerating I V`), then every function `d : M → M → [0, ∞]` that satisfies the axioms of
a pseudometric and is small along short integral curves of the fields is continuous
(`eventually_lt_of_isMBracketGenerating`).

The fields and the brackets are pulled back by a chart, and the local theorem on normed spaces is
applied.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.2.
-/

@[expose] public section

open Set Filter VectorField Manifold
open scoped Topology ContDiff ENNReal

namespace TopComb.CarnotCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*}

theorem isManifold_minSmoothness : IsManifold I (minSmoothness ℝ 2) M := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact IsManifold.of_le (n := ∞) (by simp)

variable (I) in
/-- **Iterated Lie brackets** of a family of vector fields on a manifold: the fields of the family,
and the brackets of differentiable iterated brackets. -/
inductive IsIteratedMBracket (V : ι → (x : M) → TangentSpace I x) :
    ((x : M) → TangentSpace I x) → Prop
  /-- The fields of the family. -/
  | of (i : ι) : IsIteratedMBracket V (V i)
  /-- The bracket of two iterated brackets. -/
  | bracket {X Y : (x : M) → TangentSpace I x} : IsIteratedMBracket V X → IsIteratedMBracket V Y →
      MDiff (T% X) → MDiff (T% Y) → IsIteratedMBracket V (mlieBracket I X Y)

variable (I) in
/-- The family `V` is **bracket generating** on `M` if at each point the values of the iterated
brackets span the tangent space. -/
def IsMBracketGenerating (V : ι → (x : M) → TangentSpace I x) : Prop :=
  ∀ x, Submodule.span ℝ {w | ∃ X, IsIteratedMBracket I V X ∧ X x = w} = ⊤

variable {V : ι → (x : M) → TangentSpace I x}

/-- The iterated brackets of smooth fields are smooth. -/
theorem IsIteratedMBracket.contMDiff [CompleteSpace E]
    (hV : ∀ i, CMDiff ∞ (T% (V i))) {X : (x : M) → TangentSpace I x}
    (hX : IsIteratedMBracket I V X) : CMDiff ∞ (T% X) := by
  induction hX with
  | of i => exact hV i
  | bracket _ _ _ _ hX hY =>
    have := isManifold_minSmoothness (I := I) (M := M)
    have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by simpa using ‹IsManifold I ∞ M›
    exact ContDiff.mlieBracket_vectorField (n := ⊤) (m := ⊤) hX hY (by simp)

section Chart

variable [CompleteSpace E] {T : Set E} {g : E → M}

/-- Iterated brackets are pulled back to iterated brackets by a map with invertible derivative. -/
theorem IsIteratedMBracket.exists_pullback (hT : IsOpen T)
    (hg : ∀ y ∈ T, CMDiffAt ∞ g y) (hg' : ∀ y ∈ T, (mfderiv% g y).IsInvertible)
    {X : (x : M) → TangentSpace I x} (hX : IsIteratedMBracket I V X) :
    ∃ Y : E → E, IsIteratedBracket (fun i => (mpullback 𝓘(ℝ, E) I g (V i) : E → E)) T Y ∧
      EqOn Y (mpullback 𝓘(ℝ, E) I g X) T := by
  have := isManifold_minSmoothness (I := I) (M := M)
  induction hX with
  | of i => exact ⟨_, .of i, fun _ _ => rfl⟩
  | @bracket X Y _ _ h1 h2 hX hY =>
    obtain ⟨X', hX', eX⟩ := hX
    obtain ⟨Y', hY', eY⟩ := hY
    have hd (Z : (x : M) → TangentSpace I x) (hZ : MDiff (T% Z)) (Z' : E → E)
        (e : EqOn Z' (mpullback 𝓘(ℝ, E) I g Z) T) : DifferentiableOn ℝ Z' T := fun y hy => by
      have h3 : MDiffAt (T% (mpullback 𝓘(ℝ, E) I g Z)) y :=
        MDifferentiableAt.mpullback_vectorField (n := ∞) (hZ (g y)) (hg y hy) (hg' y hy) (by simp)
      have h4 : DifferentiableAt ℝ (mpullback 𝓘(ℝ, E) I g Z : E → E) y := by
        have h5 := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.mdifferentiableAt
          one_ne_zero |>.comp y h3
        exact h5.differentiableAt
      exact (h4.congr_of_eventuallyEq (e.eventuallyEq_of_mem
        (hT.mem_nhds hy))).differentiableWithinAt
    refine ⟨_, hX'.bracket hY' (hd X h1 X' eX) (hd Y h2 Y' eY), fun y hy => ?_⟩
    have h3 : mpullback 𝓘(ℝ, E) I g (mlieBracket I X Y) y =
        lieBracket ℝ (mpullback 𝓘(ℝ, E) I g X : E → E) (mpullback 𝓘(ℝ, E) I g Y : E → E) y := by
      rw [mpullback_mlieBracket (n := ∞) (h1 (g y)) (h2 (g y)) (hg y hy) (by simp),
        ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
      exact congrFun lieBracketWithin_univ y
    exact (Filter.EventuallyEq.lieBracket_vectorField_eq (eX.eventuallyEq_of_mem (hT.mem_nhds hy))
      (eY.eventuallyEq_of_mem (hT.mem_nhds hy))).trans h3.symm

/-- A bracket generating family is pulled back to a bracket generating family by a map with
invertible derivative. -/
theorem IsMBracketGenerating.pullback (hV : IsMBracketGenerating I V)
    (hT : IsOpen T) (hg : ∀ y ∈ T, CMDiffAt ∞ g y)
    (hg' : ∀ y ∈ T, (mfderiv% g y).IsInvertible) :
    IsBracketGenerating (fun i => (mpullback 𝓘(ℝ, E) I g (V i) : E → E)) T := by
  intro y hy
  obtain ⟨e, he⟩ := hg' y hy
  let e' : TangentSpace I (g y) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y := e.symm.toLinearEquiv.toLinearMap
  -- The inverse of the derivative maps the span onto the span.
  have key : ∀ w : TangentSpace 𝓘(ℝ, E) y, w ∈ Submodule.span ℝ
      (e' '' {w | ∃ X, IsIteratedMBracket I V X ∧ X (g y) = w}) := by
    intro w
    rw [← Submodule.map_span, hV (g y)]
    exact ⟨e w, trivial, e.symm_apply_apply w⟩
  refine top_le_iff.1 fun w _ => Submodule.span_mono ?_ (key w)
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  obtain ⟨Y, hY, eY⟩ := hX.exists_pullback hT hg hg'
  refine ⟨Y, hY, (eY hy).trans ?_⟩
  rw [mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
  rfl

/-- **The local theorem of Chow and Rashevsky on manifolds**, near a point in the image of a map `g`
with invertible derivative. -/
theorem eventually_lt_of_isMBracketGenerating_chart [FiniteDimensional ℝ E]
    {d : M → M → ℝ≥0∞} (htri : ∀ x y z, d x z ≤ d x y + d y z) (hcomm : ∀ x y, d x y = d y x)
    (hself : ∀ x, d x x = 0) (hV : ∀ i, CMDiff 2 (T% (V i))) (hspan : IsMBracketGenerating I V)
    (hd : ∀ i a, ∀ ε > 0, ∃ N ∈ 𝓝 a, ∃ τ > 0, ∀ (γ : ℝ → M) (t : ℝ), |t| < τ →
      (∀ s ∈ uIcc 0 t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V i (γ s))) ∧ γ s ∈ N) → d (γ 0) (γ t) < ε)
    (hT : IsOpen T) (hg : ∀ y ∈ T, CMDiffAt ∞ g y)
    (hg' : ∀ y ∈ T, (mfderiv% g y).IsInvertible) {y : E} (hy : y ∈ T) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, d (g y) (g z) < ε := by
  refine eventually_lt_of_isBracketGenerating (D := fun y z => d (g y) (g z))
    (fun _ _ _ => htri _ _ _)
    (fun _ _ => hcomm _ _) (fun _ => hself _) hT (fun i y hy => ?_) (hspan.pullback hT hg hg')
    (fun i a ha ε hε => ?_) hy hε
  · have h1 : CMDiffAt 2 (T% (mpullback 𝓘(ℝ, E) I g (V i))) y :=
      ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (hV i (g y)) (hg y hy) (hg' y hy)
        (by simp)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 h1).contDiffWithinAt
  · obtain ⟨N, hN, τ, hτ, h⟩ := hd i (g a) ε hε
    refine ⟨g ⁻¹' N ∩ T, inter_mem ((hg a ha).continuousAt hN) (hT.mem_nhds ha), τ, hτ,
      fun γ t ht hγ => h (g ∘ γ) t ht fun s hs => ⟨?_, (hγ s hs).2.1⟩⟩
    obtain ⟨h1, h2, h3⟩ := hγ s hs
    have h4 := ((hg _ h3).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      h1.hasFDerivAt.hasMFDerivAt
    refine h4.congr_mfderiv ?_
    ext
    obtain ⟨e, he⟩ := hg' _ h3
    rw [mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
    have h5 : e ((1 : ℝ) • e.symm (V i (g (γ s)))) = (1 : ℝ) • V i (g (γ s)) := by
      rw [map_smul, e.apply_symm_apply]
    exact h5

end Chart

/-- **The local theorem of Chow and Rashevsky on manifolds.** Let the values of the iterated
brackets of the fields `V i` of class `C²` span the tangent space at each point of the smooth
manifold `M` of finite dimension without boundary. If `d : M → M → [0, ∞]` satisfies the axioms of a
pseudometric and is small along short integral curves of the fields, then `d p q` tends to `0` as
`q` tends to `p`. -/
theorem eventually_lt_of_isMBracketGenerating [FiniteDimensional ℝ E] [I.Boundaryless]
    {d : M → M → ℝ≥0∞} (htri : ∀ x y z, d x z ≤ d x y + d y z) (hcomm : ∀ x y, d x y = d y x)
    (hself : ∀ x, d x x = 0) (hV : ∀ i, CMDiff 2 (T% (V i))) (hspan : IsMBracketGenerating I V)
    (hd : ∀ i a, ∀ ε > 0, ∃ N ∈ 𝓝 a, ∃ τ > 0, ∀ (γ : ℝ → M) (t : ℝ), |t| < τ →
      (∀ s ∈ uIcc 0 t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V i (γ s))) ∧ γ s ∈ N) → d (γ 0) (γ t) < ε)
    (p : M) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ q in 𝓝 p, d p q < ε := by
  have := FiniteDimensional.completeSpace ℝ E
  have hT : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  have key := eventually_lt_of_isMBracketGenerating_chart (I := I) (g := (extChartAt I p).symm)
    htri hcomm hself hV hspan hd hT
    (fun y hy => (contMDiffOn_extChartAt_symm p).contMDiffAt (hT.mem_nhds hy)) (fun y hy => by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
      rwa [I.range_eq_univ, mfderivWithin_univ] at h) (mem_extChartAt_target p) hε
  filter_upwards [(continuousAt_extChartAt p).eventually key, extChartAt_source_mem_nhds (I := I) p]
    with q hq hq'
  rwa [extChartAt_to_inv, (extChartAt I p).left_inv hq'] at hq

end TopComb.CarnotCaratheodory

module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Iterated Lie brackets and tangent immersions

Let `V i` be a family of vector fields on an open subset `U` of a normed space `E`. The *iterated
Lie brackets* of the family are the fields that are obtained from the fields `V i` by repeated
brackets (`IsIteratedBracket V U`). The definition demands that both entries of a bracket are
differentiable on `U`; for smooth fields this always holds
(`IsIteratedBracket.contDiffOn`, `IsIteratedBracket.bracket_of_contDiffOn`). The index type is
arbitrary and the number of brackets is not bounded.

The main result is `IsIteratedBracket.mem_range_fderiv`: if `f : S → E` is an immersion of a
finite-dimensional space and the fields `V i` are tangent to `f`, then all iterated brackets are
tangent to `f`. So if the iterated brackets span `E`, the immersion is a submersion
(`surjective_fderiv_of_forall_mem_range`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.2.
* A. J. Krener, *A generalization of Chow's theorem and the bang-bang theorem to nonlinear control
  problems*, SIAM J. Control 12 (1974).
-/

@[expose] public section

open Set Filter VectorField
open scoped Topology ContDiff

namespace TopComb.CarnotCaratheodory

variable {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- **Iterated Lie brackets** of a family of vector fields on the open set `U`: the fields of the
family, and the brackets of iterated brackets that are differentiable on `U`. -/
inductive IsIteratedBracket (V : ι → E → E) (U : Set E) : (E → E) → Prop
  /-- The fields of the family. -/
  | of (i : ι) : IsIteratedBracket V U (V i)
  /-- The bracket of two iterated brackets. -/
  | bracket {X Y : E → E} : IsIteratedBracket V U X → IsIteratedBracket V U Y →
      DifferentiableOn ℝ X U → DifferentiableOn ℝ Y U →
      IsIteratedBracket V U (lieBracket ℝ X Y)

/-- The family `V` is **bracket generating** on `U` if at each point of `U` the values of the
iterated brackets span the space. -/
def IsBracketGenerating (V : ι → E → E) (U : Set E) : Prop :=
  ∀ x ∈ U, Submodule.span ℝ {w | ∃ X, IsIteratedBracket V U X ∧ X x = w} = ⊤

variable {V : ι → E → E} {U : Set E}

/-- The iterated brackets of smooth fields are smooth. -/
theorem IsIteratedBracket.contDiffOn (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) U)
    {X : E → E} (hX : IsIteratedBracket V U X) : ContDiffOn ℝ ∞ X U := by
  induction hX with
  | of i => exact hV i
  | bracket _ _ _ _ hX hY =>
    refine ContDiffOn.congr (hX.lieBracketWithin_vectorField hY hU.uniqueDiffOn (m := ∞)
      (by simp)) fun x hx => (lieBracketWithin_of_isOpen hU hx).symm

/-- For smooth fields the brackets of iterated brackets are iterated brackets. -/
theorem IsIteratedBracket.bracket_of_contDiffOn (hU : IsOpen U)
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) U) {X Y : E → E} (hX : IsIteratedBracket V U X)
    (hY : IsIteratedBracket V U Y) : IsIteratedBracket V U (lieBracket ℝ X Y) :=
  hX.bracket hY ((hX.contDiffOn hU hV).differentiableOn (by simp))
    ((hY.contDiffOn hU hV).differentiableOn (by simp))

/-- Iterated brackets on an open set are iterated brackets on each smaller open set. -/
theorem IsIteratedBracket.mono {U' : Set E} (h : U' ⊆ U) {X : E → E}
    (hX : IsIteratedBracket V U X) : IsIteratedBracket V U' X := by
  induction hX with
  | of i => exact .of i
  | bracket _ _ h1 h2 hX hY => exact hX.bracket hY (h1.mono h) (h2.mono h)

theorem IsBracketGenerating.mono {U' : Set E} (hV : IsBracketGenerating V U) (h : U' ⊆ U) :
    IsBracketGenerating V U' := fun x hx => by
  refine top_le_iff.1 ((hV x (h hx)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨X, hX.mono h, rfl⟩

/-- A family with more fields has more iterated brackets. -/
theorem IsIteratedBracket.of_family {κ : Type*} {W : κ → E → E} (h : ∀ i, ∃ k, W k = V i)
    {X : E → E} (hX : IsIteratedBracket V U X) : IsIteratedBracket W U X := by
  induction hX with
  | of i =>
    obtain ⟨k, hk⟩ := h i
    exact hk ▸ .of k
  | bracket _ _ h1 h2 hX hY => exact hX.bracket hY h1 h2

/-! ### Tangent immersions -/

/-- If a field `X` is tangent to an immersion `f`, then the field on the source that `f` maps to `X`
is differentiable. -/
theorem exists_differentiableAt_fderiv_apply_eq [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ S] {f : S → E} {s₀ : S}
    (hf : ContDiffAt ℝ 2 f s₀) (hinj : Function.Injective (fderiv ℝ f s₀)) {X : E → E}
    (hX : DifferentiableAt ℝ X (f s₀)) (ht : ∀ᶠ s in 𝓝 s₀, X (f s) ∈ range (fderiv ℝ f s)) :
    ∃ a : S → S, DifferentiableAt ℝ a s₀ ∧ ∀ᶠ s in 𝓝 s₀, fderiv ℝ f s (a s) = X (f s) := by
  have := FiniteDimensional.completeSpace ℝ S
  -- A left inverse `L` of the derivative at `s₀`.
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] S, L ∘L fderiv ℝ f s₀ = ContinuousLinearMap.id ℝ S := by
    obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
    exact ⟨L, ContinuousLinearMap.ext hL⟩
  have hd : DifferentiableAt ℝ (fun s => L ∘L fderiv ℝ f s) s₀ :=
    (differentiableAt_const _).clm_comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hinv : (L ∘L fderiv ℝ f s₀).IsInvertible := hL ▸ ⟨ContinuousLinearEquiv.refl ℝ S, rfl⟩
  refine ⟨fun s => (L ∘L fderiv ℝ f s).inverse (L (X (f s))), ?_, ?_⟩
  · refine DifferentiableAt.clm_apply ?_ ?_
    · exact ((hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).comp s₀ hd
    · exact L.differentiableAt.comp s₀ (hX.comp s₀ (hf.differentiableAt (by norm_num)))
  · filter_upwards [ht, hd.continuousAt.eventually
      (hinv.eventually_nhds)] with s ⟨b, hb⟩ hs
    have h1 : (L ∘L fderiv ℝ f s).inverse (L (X (f s))) = b := by
      rw [← hb]
      exact hs.inverse_apply_self b
    rw [h1, hb]

/-- The bracket of two fields that are tangent to an immersion is tangent to the immersion. -/
theorem lieBracket_mem_range_fderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ S]
    {f : S → E} {s₀ : S}
    (hf : ContDiffAt ℝ 2 f s₀) (hinj : Function.Injective (fderiv ℝ f s₀)) {X Y : E → E}
    (hX : DifferentiableAt ℝ X (f s₀)) (hY : DifferentiableAt ℝ Y (f s₀))
    (hXt : ∀ᶠ s in 𝓝 s₀, X (f s) ∈ range (fderiv ℝ f s))
    (hYt : ∀ᶠ s in 𝓝 s₀, Y (f s) ∈ range (fderiv ℝ f s)) :
    lieBracket ℝ X Y (f s₀) ∈ range (fderiv ℝ f s₀) := by
  obtain ⟨a, ha, hXa⟩ := exists_differentiableAt_fderiv_apply_eq hf hinj hX hXt
  obtain ⟨b, hb, hYb⟩ := exists_differentiableAt_fderiv_apply_eq hf hinj hY hYt
  have hfd := hf.differentiableAt two_ne_zero
  refine ⟨lieBracket ℝ a b s₀, ?_⟩
  rw [fderiv_apply_lieBracket (n := 2) hf (by simp) ha hb]
  have h1 : fderiv ℝ (fun s => fderiv ℝ f s (b s)) s₀ = fderiv ℝ Y (f s₀) ∘L fderiv ℝ f s₀ := by
    rw [Filter.EventuallyEq.fderiv_eq hYb]
    exact fderiv_comp s₀ hY hfd
  have h2 : fderiv ℝ (fun s => fderiv ℝ f s (a s)) s₀ = fderiv ℝ X (f s₀) ∘L fderiv ℝ f s₀ := by
    rw [Filter.EventuallyEq.fderiv_eq hXa]
    exact fderiv_comp s₀ hX hfd
  rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hXa.self_of_nhds,
    hYb.self_of_nhds]
  rfl

/-- **Brackets of tangent fields are tangent.** If the fields `V i` are tangent to the immersion `f`
near `s₀`, then so are their iterated brackets. -/
theorem IsIteratedBracket.mem_range_fderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ S]
    (hU : IsOpen U) {f : S → E}
    {s₀ : S} (hf : ContDiffAt ℝ 2 f s₀) (hinj : Function.Injective (fderiv ℝ f s₀))
    (hfU : f s₀ ∈ U) (ht : ∀ᶠ s in 𝓝 s₀, ∀ i, V i (f s) ∈ range (fderiv ℝ f s)) {X : E → E}
    (hX : IsIteratedBracket V U X) : ∀ᶠ s in 𝓝 s₀, X (f s) ∈ range (fderiv ℝ f s) := by
  induction hX with
  | of i => exact ht.mono fun s hs => hs i
  | @bracket X Y _ _ h1 h2 hX hY =>
    have hinj' : ∀ᶠ s in 𝓝 s₀, Function.Injective (fderiv ℝ f s) :=
      (hf.continuousAt_fderiv two_ne_zero).eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
    filter_upwards [hf.eventually (by simp), hinj',
      hf.continuousAt.eventually (hU.mem_nhds hfU), hX.eventually_nhds, hY.eventually_nhds]
      with s hs hsi hsU hsX hsY
    exact lieBracket_mem_range_fderiv hs hsi (h1.differentiableAt (hU.mem_nhds hsU))
      (h2.differentiableAt (hU.mem_nhds hsU)) hsX hsY

/-- An immersion to which a bracket generating family is tangent is a submersion. -/
theorem surjective_fderiv_of_forall_mem_range [FiniteDimensional ℝ E] [FiniteDimensional ℝ S]
    (hU : IsOpen U)
    (hV : IsBracketGenerating V U) {f : S → E} {s₀ : S} (hf : ContDiffAt ℝ 2 f s₀)
    (hinj : Function.Injective (fderiv ℝ f s₀)) (hfU : f s₀ ∈ U)
    (ht : ∀ᶠ s in 𝓝 s₀, ∀ i, V i (f s) ∈ range (fderiv ℝ f s)) :
    Function.Surjective (fderiv ℝ f s₀) := by
  have h : (⊤ : Submodule ℝ E) ≤ (fderiv ℝ f s₀ : S →ₗ[ℝ] E).range := by
    rw [← hV _ hfU, Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    exact (hX.mem_range_fderiv hU hf hinj hfU ht).self_of_nhds
  exact LinearMap.range_eq_top.1 (top_le_iff.1 h)

end TopComb.CarnotCaratheodory

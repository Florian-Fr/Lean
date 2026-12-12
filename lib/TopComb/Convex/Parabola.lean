module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Convex position on a parabola

Each point of the parabola is exposed by its tangent linear functional. Consequently, the convex
hull of any subset of the parabola contains no other points of the parabola. This realizes the
finite convex configurations in Example 4.2 of arXiv:1608.04279.
-/

noncomputable section

namespace TopComb

/-- The planar parabola used for finite configurations in convex position. -/
def parabola (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]

@[simp] theorem parabola_zero (t : ℝ) : parabola t 0 = t := rfl

@[simp] theorem parabola_one (t : ℝ) : parabola t 1 = t ^ 2 := rfl

/-- Distinct real parameters give distinct points on the parabola (Example 4.2 of
arXiv:1608.04279). -/
theorem parabola_injective : Function.Injective parabola := by
  intro s t h
  exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h

/-- The linear functional whose level set at `parabola t` is the tangent line there. -/
def parabolaFunctional (t : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := x 1 - 2 * t * x 0
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

@[simp] theorem parabolaFunctional_apply (s t : ℝ) :
    parabolaFunctional t (parabola s) = s ^ 2 - 2 * t * s := rfl

/-- A tangent linear functional strictly exposes its point of the parabola
(Example 4.2 of arXiv:1608.04279). -/
theorem parabolaFunctional_lt {s t : ℝ} (hst : s ≠ t) :
    parabolaFunctional t (parabola t) < parabolaFunctional t (parabola s) := by
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hst)
  simp only [parabolaFunctional_apply]
  nlinarith

/-- Convex hulls of parabola subsets contain exactly their generating parabola points
(Example 4.2 of arXiv:1608.04279). -/
theorem parabola_mem_convexHull_iff {S : Set ℝ} {t : ℝ} :
    parabola t ∈ convexHull ℝ (parabola '' S) ↔ t ∈ S := by
  constructor
  · intro h
    by_contra ht
    let f := parabolaFunctional t
    have hsub : parabola '' S ⊆ f ⁻¹' Set.Ioi (f (parabola t)) := by
      rintro x ⟨s, hs, rfl⟩
      exact parabolaFunctional_lt (fun heq => ht (heq ▸ hs))
    have hc := (convex_Ioi (f (parabola t))).linear_preimage f
    exact lt_irrefl _ (convexHull_min hsub hc h)
  · intro ht
    exact subset_convexHull ℝ _ ⟨t, ht, rfl⟩

/-- Every finite type admits a planar realization in convex position, with the membership
property needed in Example 4.2 of arXiv:1608.04279. -/
theorem exists_convex_position_plane (α : Type*) [Fintype α] :
    ∃ p : α → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
      ∀ (S : Set α) (x : α), p x ∈ convexHull ℝ (p '' S) ↔ x ∈ S := by
  classical
  let e := Fintype.equivFin α
  let t : α → ℝ := fun x => (e x).val
  have ht : Function.Injective t := by
    intro x y h
    apply e.injective
    apply Fin.ext
    change ((e x).val : ℝ) = ((e y).val : ℝ) at h
    exact_mod_cast h
  refine ⟨parabola ∘ t, parabola_injective.comp ht, ?_⟩
  intro S x
  have himage : (parabola ∘ t) '' S = parabola '' (t '' S) := by
    simp only [Set.image_image, Function.comp_def]
  rw [himage]
  change parabola (t x) ∈ convexHull ℝ (parabola '' (t '' S)) ↔ x ∈ S
  rw [parabola_mem_convexHull_iff]
  exact ht.mem_set_image

end TopComb

module

public import TauCeti.Geometry.Manifold.RegularValue

/-! # Transversality to a graph

A section of a trivial vector bundle has graph `r ↦ (r, g r)`. To test transversality
to a map `w ↦ (a w, b w)`, it suffices to check regularity of zero for `g ∘ a - b`.
In the multijet application the components of `g` evaluate a smooth map at the
points of a configuration and `(a, b)` is the inclusion of a submanifold.
-/

@[expose] public section

open TauCeti
open scoped ContDiff Manifold

namespace TopComb.Multijet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : Type*} [TopologicalSpace L] {K : ModelWithCorners ℝ F L}
  {W : Type*} [TopologicalSpace W] [ChartedSpace L W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I K) in
/-- Transversality of the graph of `g` to `(a, b)` over `w`. At a coincidence point the two
tangent images must span the tangent space of the product, written in components. -/
def graphTransverseAt (g : R → V) (a : W → R) (b : W → V) (w : W) : Prop :=
  g (a w) = b w → ∀ (u : TangentSpace I (a w)) (v : V),
    ∃ (s : TangentSpace I (a w)) (t : TangentSpace K w),
      s + mfderiv K I a w t = u ∧ mvfderiv I g (a w) s + mvfderiv K b w t = v

variable {g : R → V} {a : W → R} {b : W → V}

/-- The graph criterion at a single point needs only differentiability there. -/
theorem graphTransverseAt_iff_of_mdifferentiableAt {w : W}
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g (a w)) (ha : MDifferentiableAt K I a w)
    (hb : MDifferentiableAt K 𝓘(ℝ, V) b w) :
    graphTransverseAt I K g a b w ↔
      (g (a w) - b w = 0 → IsRegularPoint K 𝓘(ℝ, V) (fun z => g (a z) - b z) w) := by
  rw [graphTransverseAt, sub_eq_zero, isRegularPoint_iff_surjective_mvfderiv]
  change _ ↔ (g (a w) = b w → Function.Surjective (mvfderiv K (g ∘ a - b) w))
  rw [mvfderiv_sub (hg.comp w ha) hb, mvfderiv_comp w hg ha]
  constructor
  · intro h he v
    obtain ⟨s, t, hs, ht⟩ := h he 0 (-v)
    refine ⟨t, ?_⟩
    change mvfderiv I g (a w) (mfderiv K I a w t) - mvfderiv K b w t = v
    apply neg_injective
    rw [neg_sub, ← neg_add_eq_sub, ← map_neg, ← eq_neg_of_add_eq_zero_left hs, ht]
  · intro h he u v
    obtain ⟨t, ht⟩ := h he (mvfderiv I g (a w) u - v)
    change mvfderiv I g (a w) (mfderiv K I a w t) - mvfderiv K b w t =
      mvfderiv I g (a w) u - v at ht
    refine ⟨u - mfderiv K I a w t, t, sub_add_cancel _ _, ?_⟩
    rw [map_sub, sub_eq_add_neg, add_assoc, neg_add_eq_sub, ← neg_sub, ht,
      ← sub_eq_add_neg, sub_sub_cancel]

/-- At a coincidence the derivative of the difference detects graph transversality. -/
theorem graphTransverseAt_iff (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (ha : ContMDiff K I ∞ a) (hb : ContMDiff K 𝓘(ℝ, V) ∞ b) (w : W) :
    graphTransverseAt I K g a b w ↔
      (g (a w) - b w = 0 → IsRegularPoint K 𝓘(ℝ, V) (fun z => g (a z) - b z) w) :=
  graphTransverseAt_iff_of_mdifferentiableAt (hg.mdifferentiable (by simp) (a w))
    (ha.mdifferentiable (by simp) w) (hb.mdifferentiable (by simp) w)

/-- The graph and the parametrized map are transverse exactly when zero is a regular
value of their vertical difference. -/
theorem forall_graphTransverseAt_iff (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (ha : ContMDiff K I ∞ a) (hb : ContMDiff K 𝓘(ℝ, V) ∞ b) :
    (∀ w, graphTransverseAt I K g a b w) ↔
      IsRegularValue K 𝓘(ℝ, V) (fun z => g (a z) - b z) 0 := by
  rw [isRegularValue_iff]
  exact forall_congr' (graphTransverseAt_iff hg ha hb)

/-- The component test is the usual sum of tangent images of the two maps to the product.
The equality of base points in the product justifies transport of the second image. -/
theorem graphTransverseAt_iff_range_sup (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (ha : ContMDiff K I ∞ a) (hb : ContMDiff K 𝓘(ℝ, V) ∞ b) (w : W) :
    graphTransverseAt I K g a b w ↔
      (g (a w) = b w →
        (mfderiv I (I.prod 𝓘(ℝ, V)) (fun r => (r, g r)) (a w)).range ⊔
          ((tangentSpaceCast (I.prod 𝓘(ℝ, V)) (a w, b w) (a w, g (a w))).toContinuousLinearMap.comp
            (mfderiv K (I.prod 𝓘(ℝ, V)) (fun z => (a z, b z)) w)).range = ⊤) := by
  rw [graphTransverseAt]
  have hg' := hg.mdifferentiable (by simp) (a w)
  have ha' := ha.mdifferentiable (by simp) w
  have hb' := hb.mdifferentiable (by simp) w
  erw [mfderiv_prodMk (mdifferentiableAt_id (I := I)) hg', mfderiv_id, mfderiv_prodMk ha' hb']
  apply imp_congr_right
  intro _
  constructor
  · intro h
    apply top_unique
    intro z _
    obtain ⟨s, t, hs, ht⟩ := h z.1 z.2
    exact Submodule.mem_sup.mpr ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, Prod.ext hs ht⟩
  · intro h u v
    have hmem := (le_of_eq h.symm) (x := (u, v)) trivial
    obtain ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, hst⟩ := Submodule.mem_sup.mp hmem
    exact ⟨s, t, congrArg Prod.fst hst, congrArg Prod.snd hst⟩

end TopComb.Multijet

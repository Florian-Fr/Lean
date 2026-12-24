module

public import TopComb.Trisp.QuotientComplex

/-!
# Two examples of quotients of simplicial actions

* The reflection of an interval: the group `ℤ/2` acts on the full simplex with the vertices `ℤ/2` by
  translations. Condition (S1) does not hold (`TopComb.not_fixesInvariantFaces_interval`). The orbit
  space is again an interval (`TopComb.exists_intervalOrbitHomeomorph`); one of its end points is
  the orbit of the vertices, and the other one is the midpoint, which is not a vertex.
* The rotation of the hollow triangle: the group `ℤ/3` acts on the boundary of the simplex with the
  vertices `ℤ/3` by translations. Condition (S1) holds and Condition (S2) does not hold
  (`TopComb.fixesInvariantFaces_hollowTriangle`, `TopComb.not_conditionA_hollowTriangle`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 14.1.2.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open MulAction

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb

/-- Every action on the vertices is a simplicial action on the full simplex. -/
instance isSimplicialAction_fullSimplex {V G : Type*} [Group G] [MulAction G V] :
    (⊤ : AbstractSimplicialComplex V).IsSimplicialAction G :=
  ⟨fun g σ hσ => by
    have h : σ.Nonempty := (⊤ : AbstractSimplicialComplex V).isRelLowerSet_faces.prop_of_mem hσ
    exact h.map⟩

/-- Every action on the vertices is a simplicial action on the boundary of the simplex. -/
instance isSimplicialAction_simplexBoundaryUniv {V G : Type*} [Fintype V] [Nontrivial V] [Group G]
    [MulAction G V] : (simplexBoundaryUniv V).IsSimplicialAction G :=
  ⟨fun g σ hσ => by
    rw [mem_simplexBoundaryUniv_iff] at hσ ⊢
    refine ⟨hσ.1.map, Finset.ssubset_univ_iff.2 fun h => (Finset.ssubset_univ_iff.1 hσ.2) ?_⟩
    rw [← Finset.card_eq_iff_eq_univ] at h ⊢
    rwa [Finset.card_map] at h⟩

/-! ### The reflection of an interval -/

/-- The reflection of the interval does not satisfy Condition (S1). -/
theorem not_fixesInvariantFaces_interval :
    ¬ FixesInvariantFaces (⊤ : AbstractSimplicialComplex (ZMod 2)) (Multiplicative (ZMod 2)) := by
  intro h
  have h₁ := h (Multiplicative.ofAdd 1) Finset.univ Finset.univ_nonempty (by decide) 0
    (Finset.mem_univ _)
  exact absurd h₁ (by decide)

/-- The coordinates of a point of the interval have the sum one. -/
theorem interval_add_eq_one (x : (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization) :
    x.1 0 + x.1 1 = 1 := by
  have h := mem_convexHull_carrier _ x
  rw [@Finset.coe_image, mem_standardSimplex_iff] at h
  have h₁ := h.2.1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h₁
  exact (Fin.sum_univ_two (fun i : Fin 2 => x.1 i)).symm.trans h₁

/-- The coordinates of a point of the interval are nonnegative. -/
theorem interval_nonneg (x : (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization) (i : ZMod 2) :
    0 ≤ x.1 i := by
  have h := mem_convexHull_carrier _ x
  rw [@Finset.coe_image, mem_standardSimplex_iff] at h
  exact h.1 i

/-- The coordinates of a translate of a point of the interval. -/
theorem interval_smul_apply (g : Multiplicative (ZMod 2))
    (x : (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization) (i : ZMod 2) :
    (g • x).1 i = x.1 (g⁻¹ • i) := by
  have h : i = g • (g⁻¹ • i) := (smul_inv_smul g i).symm
  conv_lhs => rw [h]
  rw [realizationMulAction_smul_val]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

/-- **The orbit space of the reflection of the interval is an interval.** The homeomorphism with
`[0, 1]` maps the orbit of `x` to `|x₀ - x₁|`; hence the end point `1` is the orbit of the vertices,
and the end point `0` is the orbit of the midpoint. -/
theorem exists_intervalOrbitHomeomorph :
    ∃ e : orbitRel.Quotient (Multiplicative (ZMod 2))
        (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization ≃ₜ unitInterval,
      ∀ x, (e (Quotient.mk _ x) : ℝ) = |x.1 0 - x.1 1| := by
  let K : AbstractSimplicialComplex (ZMod 2) := ⊤
  have : CompactSpace K.Realization := K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  let f (x : K.Realization) : unitInterval := ⟨|x.1 0 - x.1 1|, abs_nonneg _, by
    have h₁ := interval_add_eq_one x
    have h₂ := interval_nonneg x 0
    have h₃ := interval_nonneg x 1
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hf : Continuous f := by
    have h₁ (i : ZMod 2) : Continuous fun x : K.Realization => x.1 i :=
      (continuous_apply i).comp (continuous_realization_coe K)
    exact ((h₁ 0).sub (h₁ 1)).abs.subtype_mk _
  have hcases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
    revert g; decide
  have hs (x : K.Realization) (i : ZMod 2) :
      (Multiplicative.ofAdd (1 : ZMod 2) • x).1 i = x.1 (i + 1) := by
    rw [interval_smul_apply]
    exact congrArg x.1 (by revert i; decide)
  have hinv : ∀ (g : Multiplicative (ZMod 2)) (x : K.Realization), f (g • x) = f x := by
    intro g x
    rcases hcases g with rfl | rfl
    · rw [one_smul]
    · refine Subtype.ext ?_
      change |(Multiplicative.ofAdd (1 : ZMod 2) • x).1 0 -
        (Multiplicative.ofAdd (1 : ZMod 2) • x).1 1| = |x.1 0 - x.1 1|
      rw [hs, hs]
      exact abs_sub_comm _ _
  let F : orbitRel.Quotient (Multiplicative (ZMod 2)) K.Realization → unitInterval :=
    Quotient.lift f (by rintro _ y ⟨g, rfl⟩; exact hinv g y)
  have hFc : Continuous F := hf.quotient_lift _
  have hext {x y : K.Realization} (h₀ : x.1 0 = y.1 0) (h₁ : x.1 1 = y.1 1) : x = y := by
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl <;> assumption
  have hFi : Function.Injective F := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    have h₁ : |x.1 0 - x.1 1| = |y.1 0 - y.1 1| := congrArg Subtype.val hab
    have h₂ := interval_add_eq_one x
    have h₃ := interval_add_eq_one y
    rcases abs_eq_abs.1 h₁ with h | h
    · exact congrArg _ (hext (by linarith) (by linarith))
    · refine Quotient.sound ⟨Multiplicative.ofAdd 1, hext ?_ ?_⟩
      · exact (hs y 0).trans (by change y.1 1 = _; linarith)
      · exact (hs y 1).trans (by change y.1 0 = _; linarith)
  have hFs : Function.Surjective F := by
    intro t
    let w : ZMod 2 →₀ ℝ := Finsupp.single 0 ((1 + (t : ℝ)) / 2) +
      Finsupp.single 1 ((1 - (t : ℝ)) / 2)
    have hw₀ : w 0 = (1 + (t : ℝ)) / 2 := by simp [w]
    have hw₁ : w 1 = (1 - (t : ℝ)) / 2 := by simp [w]
    have hw : w ∈ (standardGeometricComplex K).space := by
      refine mem_realization_iff.2 ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
      rw [@Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun i => ?_, ?_, Finset.subset_univ _⟩
      · have hi : i = 0 ∨ i = 1 := by revert i; decide
        rcases hi with rfl | rfl
        · rw [hw₀]; linarith [t.2.1]
        · rw [hw₁]; linarith [t.2.2]
      · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        refine (Fin.sum_univ_two (fun i : Fin 2 => w i)).trans ?_
        change w 0 + w 1 = 1
        rw [hw₀, hw₁]; ring
    refine ⟨Quotient.mk _ ⟨w, hw⟩, Subtype.ext ?_⟩
    change |w 0 - w 1| = t
    rw [hw₀, hw₁, show (1 + (t : ℝ)) / 2 - (1 - (t : ℝ)) / 2 = t by ring, abs_of_nonneg t.2.1]
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩), fun x => rfl⟩

/-- In the orbit space of the reflection of the interval the end point `1` is the orbit of the
vertices. -/
theorem intervalOrbitHomeomorph_eq_one_iff
    {e : orbitRel.Quotient (Multiplicative (ZMod 2))
      (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization ≃ₜ unitInterval}
    (he : ∀ x, (e (Quotient.mk _ x) : ℝ) = |x.1 0 - x.1 1|)
    (x : (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization) :
    e (Quotient.mk _ x) = 1 ↔ ∃ v, x = (⊤ : AbstractSimplicialComplex (ZMod 2)).vertex v := by
  have hcases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  have hthird : ∀ i v w : ZMod 2, i ≠ v → v ≠ w → i = w := by decide
  rw [Subtype.ext_iff, he]
  change |x.1 0 - x.1 1| = 1 ↔ _
  constructor
  · intro h
    have h₁ := interval_add_eq_one x
    have h₂ (v w : ZMod 2) (hvw : v ≠ w) (hv : x.1 v = 1) (hw : x.1 w = 0) :
        x = (⊤ : AbstractSimplicialComplex (ZMod 2)).vertex v := by
      refine Subtype.ext (Finsupp.ext fun i => ?_)
      rw [vertex_val]
      by_cases hi : i = v
      · rw [hi, hv, Finsupp.single_eq_same]
      · have h₃ : i = w := hthird i v w hi hvw
        rw [h₃, hw, Finsupp.single_eq_of_ne hvw.symm]
    rcases abs_eq_abs.1 (h.trans abs_one.symm) with h | h
    · exact ⟨0, h₂ 0 1 (by decide) (by linarith) (by linarith)⟩
    · exact ⟨1, h₂ 1 0 (by decide) (by linarith) (by linarith)⟩
  · rintro ⟨v, rfl⟩
    rcases hcases v with rfl | rfl <;> simp

/-- In the orbit space of the reflection of the interval the end point `0` is the orbit of the
midpoint; in particular, it is not the orbit of a vertex. -/
theorem intervalOrbitHomeomorph_eq_zero_iff
    {e : orbitRel.Quotient (Multiplicative (ZMod 2))
      (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization ≃ₜ unitInterval}
    (he : ∀ x, (e (Quotient.mk _ x) : ℝ) = |x.1 0 - x.1 1|)
    (x : (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization) :
    e (Quotient.mk _ x) = 0 ↔ x.1 0 = 1 / 2 ∧ x.1 1 = 1 / 2 := by
  rw [Subtype.ext_iff, he]
  change |x.1 0 - x.1 1| = 0 ↔ _
  have h₁ := interval_add_eq_one x
  rw [abs_eq_zero]
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩

/-! ### The rotation of the hollow triangle -/

/-- The rotation of the hollow triangle satisfies Condition (S1). -/
theorem fixesInvariantFaces_hollowTriangle :
    FixesInvariantFaces (simplexBoundaryUniv (ZMod 3)) (Multiplicative (ZMod 3)) := by
  have key : ∀ (g : Multiplicative (ZMod 3)) (σ : Finset (ZMod 3)), σ ≠ Finset.univ →
      σ.image (g • ·) = σ → ∀ v ∈ σ, g • v = v := by decide
  intro g σ hσ hg
  rw [mem_simplexBoundaryUniv_iff] at hσ
  exact key g σ hσ.2.ne ((Finset.map_eq_image ⟨(g • ·), MulAction.injective g⟩ σ).symm.trans hg)

/-- The rotation of the hollow triangle does not satisfy Condition (S2). -/
theorem not_conditionA_hollowTriangle :
    ¬ Smith.ConditionA (simplexBoundaryUniv (ZMod 3)) (Multiplicative (ZMod 3)) := by
  intro h
  have h₁ := h (Multiplicative.ofAdd 1) (s := {0, 1})
    (mem_simplexBoundaryUniv_iff.2 (by decide)) 1 (by decide) ⟨0, by decide, by decide⟩
  exact absurd h₁ (by decide)

end TopComb

module

public import TopComb.Unknot.VerticalCollapse
public import TopComb.Unknot.Facets
public import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

@[expose] public section

/-!
# Non-vertical simplices are graph pieces

A simplex `conv c ⊆ F × ℝ` is **non-vertical** if the projections `(c i).1` are affinely
independent (Zeeman's Lemma 22 (ii): every vertical line meets each simplex at most once). It is
then the graph of a continuous affine function over the projected simplex (`convexHull_eq_graph`).
So it is a graph piece in the sense of `TopComb.Unknot.VerticalCollapse`, and
`collapses_under` applies to the down-sets of finite unions of non-vertical simplices.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

/-- The projected simplex of a vertex family in `F × ℝ`. -/
def projHull (c : Fin (m + 1) → F × ℝ) : Set F :=
  convexHull ℝ (range fun i => (c i).1)

theorem isCell_projHull [FiniteDimensional ℝ F] {c : Fin (m + 1) → F × ℝ}
    (hc : AffineIndependent ℝ fun i => (c i).1) : IsConvexCell (projHull c) :=
  ⟨hc.range.isConvexPolyhedron_convexHull, (finite_range _).isCompact_convexHull (𝕜 := ℝ)⟩

omit [NormedSpace ℝ F] in
theorem continuousAffineMap_sum_apply {ι : Type*} [NormedSpace ℝ F] (t : Finset ι)
    (G : ι → F →ᴬ[ℝ] ℝ) (y : F) : (∑ i ∈ t, G i) y = ∑ i ∈ t, G i y := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ContinuousAffineMap.add_apply, ih]

/-- **A non-vertical simplex is a graph.** -/
theorem exists_graph [FiniteDimensional ℝ F] {c : Fin (m + 1) → F × ℝ}
    (hc : AffineIndependent ℝ fun i => (c i).1) :
    ∃ g : F →ᴬ[ℝ] ℝ, (∀ i, g (c i).1 = (c i).2) ∧
      convexHull ℝ (range c) = {q | q.1 ∈ projHull c ∧ q.2 = g q.1} := by
  obtain ⟨f, hf, hf1, hf0⟩ := hc.exists_continuousAffineMap_apply_affineCombination
  set p : Fin (m + 1) → F := fun i => (c i).1
  let g : F →ᴬ[ℝ] ℝ := ∑ i, (c i).2 • f i
  have hg : ∀ w : Fin (m + 1) → ℝ, ∑ j, w j = 1 →
      g (Finset.univ.affineCombination ℝ p w) = ∑ i, w i * (c i).2 := by
    intro w hw
    simp only [g, continuousAffineMap_sum_apply, ContinuousAffineMap.smul_apply, smul_eq_mul,
      hf w hw]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hgb : ∀ w ∈ modelSimplex m, g (simplexBaryMap p w) = ∑ i, w i * (c i).2 := fun w hw => by
    rw [simplexBaryMap_eq_affineCombination p hw.2, hg w hw.2]
  have hfst : ∀ w, (simplexBaryMap c w).1 = simplexBaryMap p w := fun w => by
    simp only [simplexBaryMap_apply, Prod.fst_sum, Prod.smul_fst, p]
  have hsnd : ∀ w, (simplexBaryMap c w).2 = ∑ i, w i * (c i).2 := fun w => by
    simp only [simplexBaryMap_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  refine ⟨g, fun i => ?_, ?_⟩
  · have := hgb (Pi.single i 1) (single_mem_modelSimplex i)
    rw [simplexBaryMap_single] at this
    rw [this]
    simp [Pi.single_apply]
  · ext q
    rw [← simplexBaryMap_image_modelSimplex, projHull, ← simplexBaryMap_image_modelSimplex]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw, (hfst w).symm⟩, by rw [hfst, hgb w hw, hsnd]⟩
    · rintro ⟨⟨w, hw, hwq⟩, hq2⟩
      refine ⟨w, hw, Prod.ext (by rw [hfst, hwq]) ?_⟩
      rw [hsnd, ← hgb w hw, hwq, hq2]

end TopComb

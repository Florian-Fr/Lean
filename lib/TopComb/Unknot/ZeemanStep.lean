module

public import TopComb.Unknot.Wedge
public import TopComb.Unknot.VerticalCollapse

@[expose] public section

/-!
# Zeeman's step: collapsing the shadow of one simplex

This is the step `Lᵢ ↘ Lᵢ₊₁` in the proof of Zeeman's Lemma 20 (*Seminar on combinatorial topology*,
Ch. IV). It removes the shadow of a non-vertical simplex `A = conv(c₀, …, c_{m+1})` whose facet
`B = conv(c₁, …, c_{m+1})` is free.

1. Remove the wedge `W = bA` (apex `b = B̂ − δe`) by the simplicial collapse from its facet `bB`.
   The kept part is `A` together with the lower facets `abCₗ` (`TopComb.mem_wedgeKept_iff`), which is
   Zeeman's `T ∩ bA = a(bB)˙ = A ∪ abḂ`.
2. Sweep the region below the lower facets with `TopComb.collapses_under`: the top pieces are the
   graphs `lowₗ = g − δ(m+1) αₗ` over the cells `Eₗ` of `π(A)` where the barycentric coordinate
   `αₗ` is minimal.

The result is `TopComb.collapses_shadowAbove`, stated relative to a closed set `Y` (in the
application `Lᵢ₊₁`) with explicit hypotheses. The δ-hypotheses `hlo` and `hwedge` are the interface
`WedgeStmt` (Zeeman's wedge, `TopComb.Unknot.WedgeLemma`); the others come from the sunniness of the
collapse of `X`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

/-- The vertices of the wedge: `a = c₀` first, then the apex `b`, then `c₁, …, c_{m+1}`. The
simplicial collapse of the wedge keeps the facets through vertex `0`. -/
def wedgeVerts (c : Fin (m + 2) → F × ℝ) (δ : ℝ) : Fin (m + 3) → F × ℝ :=
  Fin.cons (c 0) (Fin.cons (wedgeApex c δ) fun l : Fin (m + 1) => c l.succ)

theorem range_wedgeVerts (c : Fin (m + 2) → F × ℝ) (δ : ℝ) :
    range (wedgeVerts c δ) = insert (wedgeApex c δ) (range c) := by
  rw [wedgeVerts, Fin.range_cons, Fin.range_cons, Set.insert_comm]
  congr 1
  conv_rhs => rw [← Fin.cons_self_tail c, Fin.range_cons]
  rfl

theorem wedge_eq_convexHull (c : Fin (m + 2) → F × ℝ) (δ : ℝ) :
    wedge c δ = convexHull ℝ (range (wedgeVerts c δ)) := by
  rw [wedge, range_wedgeVerts]

/-- The barycentric weights on `A` of a combination of the wedge vertices. -/
def wedgeWeights (w : Fin (m + 3) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (w 0) fun l => w l.succ.succ + w 1 / (m + 1)

theorem sum_wedgeWeights (w : Fin (m + 3) → ℝ) : ∑ i, wedgeWeights w i = ∑ i, w i := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := w), Fin.sum_univ_succ (f := fun i => w i.succ)]
  simp only [wedgeWeights, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [show (1 : Fin (m + 3)) = Fin.succ 0 from rfl]
  field_simp
  ring

/-- **The wedge vertices in barycentric terms.** -/
theorem simplexBaryMap_wedgeVerts (c : Fin (m + 2) → F × ℝ) (δ : ℝ) (w : Fin (m + 3) → ℝ) :
    simplexBaryMap (wedgeVerts c δ) w = simplexBaryMap c (wedgeWeights w) - (w 1 * δ) • vert := by
  simp only [simplexBaryMap_apply, Fin.sum_univ_succ, wedgeVerts, Fin.cons_zero, Fin.cons_succ,
    wedgeWeights, wedgeApex, facetBary, zero_smul, zero_add, add_smul, Finset.sum_add_distrib,
    smul_sub, smul_add]
  rw [show (1 : Fin (m + 3)) = Fin.succ 0 from rfl]
  simp only [Finset.smul_sum, smul_smul, mul_one_div]
  abel

theorem fst_simplexBaryMap {k : ℕ} (c : Fin (k + 1) → F × ℝ) (w : Fin (k + 1) → ℝ) :
    (simplexBaryMap c w).1 = simplexBaryMap (fun i => (c i).1) w := by
  simp only [simplexBaryMap_apply, Prod.fst_sum, Prod.smul_fst]

theorem snd_simplexBaryMap {k : ℕ} (c : Fin (k + 1) → F × ℝ) (w : Fin (k + 1) → ℝ) :
    (simplexBaryMap c w).2 = ∑ i, w i * (c i).2 := by
  simp only [simplexBaryMap_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]

@[simp] theorem fst_sub_smul_vert (x : F × ℝ) (s : ℝ) : (x - s • vert).1 = x.1 := by
  simp [vert]

@[simp] theorem snd_sub_smul_vert (x : F × ℝ) (s : ℝ) : (x - s • vert).2 = x.2 - s := by
  simp [vert]

/-! ### Coordinates on the wedge -/

section Coords

variable (f : Fin (m + 2) → F →ᴬ[ℝ] ℝ) (g : F →ᴬ[ℝ] ℝ) (δ : ℝ)

/-- Candidate barycentric coordinates of a point with respect to the wedge vertices, built from
barycentric coordinate functions `f` of `π(A)` and the height function `g` of `A`. -/
def wedgeCoords (q : F × ℝ) : Fin (m + 3) → ℝ :=
  Fin.cons (f 0 q.1) (Fin.cons ((g q.1 - q.2) / δ) fun l => f l.succ q.1 - (g q.1 - q.2) / δ / (m + 1))

/-- The lower facet functions of the wedge: `lowₗ = g − δ (m+1) α_{l+1}`. -/
def wedgeLow (l : Fin (m + 1)) : F →ᴬ[ℝ] ℝ :=
  g - (δ * (m + 1)) • f l.succ

theorem wedgeLow_apply (l : Fin (m + 1)) (y : F) :
    wedgeLow f g δ l y = g y - δ * (m + 1) * f l.succ y := by
  simp [wedgeLow, ContinuousAffineMap.sub_apply, ContinuousAffineMap.smul_apply, smul_eq_mul,
    mul_assoc]

variable {c : Fin (m + 2) → F × ℝ} {f g δ}

/-- **Coordinates recover the weights.** -/
theorem wedgeCoords_simplexBaryMap (hδ : δ ≠ 0)
    (hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap (fun i => (c i).1) w) = w i)
    (hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap (fun i => (c i).1) w) = (simplexBaryMap c w).2)
    {w : Fin (m + 3) → ℝ} (hw : ∑ j, w j = 1) :
    wedgeCoords f g δ (simplexBaryMap (wedgeVerts c δ) w) = w := by
  have hα : ∑ j, wedgeWeights w j = 1 := by rw [sum_wedgeWeights, hw]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [simplexBaryMap_wedgeVerts]
  have h1 : (g (simplexBaryMap c (wedgeWeights w) - (w 1 * δ) • vert).1 -
      (simplexBaryMap c (wedgeWeights w) - (w 1 * δ) • vert).2) / δ = w 1 := by
    rw [fst_sub_smul_vert, snd_sub_smul_vert, fst_simplexBaryMap, hg _ hα]
    field_simp
    ring
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [wedgeCoords, Fin.cons_zero, fst_sub_smul_vert, fst_simplexBaryMap, hf _ hα]
    rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => simp only [wedgeCoords, Fin.cons_succ, Fin.cons_zero, h1]; rfl
    | succ l =>
      simp only [wedgeCoords, Fin.cons_succ, h1]
      rw [fst_sub_smul_vert, fst_simplexBaryMap, hf _ hα]
      simp only [wedgeWeights, Fin.cons_succ]
      rw [show (1 : Fin (m + 3)) = Fin.succ 0 from rfl]
      ring

/-- **The wedge is a geometric simplex.** -/
theorem affineIndependent_wedgeVerts (hδ : δ ≠ 0)
    (hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap (fun i => (c i).1) w) = w i)
    (hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap (fun i => (c i).1) w) = (simplexBaryMap c w).2) :
    AffineIndependent ℝ (wedgeVerts c δ) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ h₁ h₂ h
  rw [← simplexBaryMap_eq_affineCombination _ h₁, ← simplexBaryMap_eq_affineCombination _ h₂] at h
  rw [← wedgeCoords_simplexBaryMap hδ hf hg h₁, ← wedgeCoords_simplexBaryMap hδ hf hg h₂, h]

theorem coord_nonneg_iff (hδ : 0 < δ) {y : F} {t : ℝ} :
    0 ≤ (g y - t) / δ ↔ t ≤ g y := by
  rw [le_div_iff₀ hδ, zero_mul, sub_nonneg]

theorem coord_eq_zero_iff (hδ : 0 < δ) {y : F} {t : ℝ} :
    (g y - t) / δ = 0 ↔ t = g y := by
  rw [div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => h.resolve_right hδ.ne' |>.symm, fun h => Or.inl h.symm⟩

theorem low_coord_nonneg_iff (hδ : 0 < δ) (l : Fin (m + 1)) {y : F} {t : ℝ} :
    0 ≤ f l.succ y - (g y - t) / δ / (m + 1) ↔ wedgeLow f g δ l y ≤ t := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [wedgeLow_apply, sub_nonneg, div_div, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem low_coord_eq_zero_iff (hδ : 0 < δ) (l : Fin (m + 1)) {y : F} {t : ℝ} :
    f l.succ y - (g y - t) / δ / (m + 1) = 0 ↔ t = wedgeLow f g δ l y := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [wedgeLow_apply, sub_eq_zero, div_div, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The wedge in heights**: over `π(A)`, between the lower facet functions and `A`. -/
theorem mem_wedge_iff_heights (hδ : 0 < δ)
    (hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap (fun i => (c i).1) w) = w i)
    (hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap (fun i => (c i).1) w) = (simplexBaryMap c w).2)
    {q : F × ℝ} :
    q ∈ wedge c δ ↔ q.1 ∈ projHull c ∧ q.2 ≤ g q.1 ∧ ∀ l, wedgeLow f g δ l q.1 ≤ q.2 := by
  rw [wedge_eq_convexHull, ← simplexBaryMap_image_modelSimplex]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hco := wedgeCoords_simplexBaryMap hδ.ne' hf hg hw.2
    have hnn : ∀ j, 0 ≤ wedgeCoords f g δ (simplexBaryMap (wedgeVerts c δ) w) j := fun j => by
      rw [hco]; exact hw.1 j
    refine ⟨?_, ?_, fun l => ?_⟩
    · rw [simplexBaryMap_wedgeVerts, fst_sub_smul_vert, fst_simplexBaryMap, projHull,
        ← simplexBaryMap_image_modelSimplex]
      refine ⟨wedgeWeights w, ⟨fun i => ?_, by rw [sum_wedgeWeights, hw.2]⟩, rfl⟩
      cases i using Fin.cases with
      | zero => exact hw.1 0
      | succ l =>
        simp only [wedgeWeights, Fin.cons_succ]
        exact add_nonneg (hw.1 _) (div_nonneg (hw.1 _) (by positivity))
    · have := hnn (Fin.succ 0)
      simp only [wedgeCoords, Fin.cons_succ, Fin.cons_zero] at this
      exact (coord_nonneg_iff hδ).1 this
    · have := hnn l.succ.succ
      simp only [wedgeCoords, Fin.cons_succ] at this
      exact (low_coord_nonneg_iff hδ l).1 this
  · rintro ⟨hq1, hq2, hlow⟩
    rw [projHull, ← simplexBaryMap_image_modelSimplex] at hq1
    obtain ⟨β, hβ, hβq⟩ := hq1
    have hfq : ∀ i, f i q.1 = β i := fun i => by rw [← hβq, hf β hβ.2]
    refine ⟨wedgeCoords f g δ q, ⟨fun j => ?_, ?_⟩, ?_⟩
    · cases j using Fin.cases with
      | zero => simp only [wedgeCoords, Fin.cons_zero, hfq]; exact hβ.1 0
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          simp only [wedgeCoords, Fin.cons_succ, Fin.cons_zero]
          exact (coord_nonneg_iff hδ).2 hq2
        | succ l =>
          simp only [wedgeCoords, Fin.cons_succ]
          exact (low_coord_nonneg_iff hδ l).2 (hlow l)
    · rw [← sum_wedgeWeights]
      have : wedgeWeights (wedgeCoords f g δ q) = β := by
        funext i
        cases i using Fin.cases with
        | zero => simp [wedgeWeights, wedgeCoords, hfq]
        | succ l =>
          simp only [wedgeWeights, wedgeCoords, Fin.cons_succ]
          rw [show (1 : Fin (m + 3)) = Fin.succ 0 from rfl]
          simp only [Fin.cons_succ, Fin.cons_zero, hfq]
          ring
      rw [this, hβ.2]
    · have hW : wedgeWeights (wedgeCoords f g δ q) = β := by
        funext i
        cases i using Fin.cases with
        | zero => simp [wedgeWeights, wedgeCoords, hfq]
        | succ l =>
          simp only [wedgeWeights, wedgeCoords, Fin.cons_succ]
          rw [show (1 : Fin (m + 3)) = Fin.succ 0 from rfl]
          simp only [Fin.cons_succ, Fin.cons_zero, hfq]
          ring
      rw [simplexBaryMap_wedgeVerts, hW]
      refine Prod.ext ?_ ?_
      · rw [fst_sub_smul_vert, fst_simplexBaryMap, hβq]
      · rw [snd_sub_smul_vert, ← hg β hβ.2, hβq]
        rw [show (1 : Fin (m + 3)) = Fin.succ 0 from rfl]
        simp only [wedgeCoords, Fin.cons_succ, Fin.cons_zero]
        field_simp
        ring

/-- **The kept part of the wedge collapse**: the points of the wedge on `A` or on a lower facet. -/
theorem mem_wedgeKept_iff (hδ : 0 < δ)
    (hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap (fun i => (c i).1) w) = w i)
    (hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap (fun i => (c i).1) w) = (simplexBaryMap c w).2)
    {q : F × ℝ} :
    q ∈ simplexKept (wedgeVerts c δ) ↔
      q ∈ wedge c δ ∧ (q.2 = g q.1 ∨ ∃ l, q.2 = wedgeLow f g δ l q.1) := by
  constructor
  · rintro ⟨w, ⟨hw, j, hj0, hj⟩, rfl⟩
    have hco := wedgeCoords_simplexBaryMap hδ.ne' hf hg hw.2
    refine ⟨?_, ?_⟩
    · rw [wedge_eq_convexHull, ← simplexBaryMap_image_modelSimplex]
      exact ⟨w, hw, rfl⟩
    · have hz : wedgeCoords f g δ (simplexBaryMap (wedgeVerts c δ) w) j = 0 := by rw [hco, hj]
      cases j using Fin.cases with
      | zero => exact absurd rfl hj0
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          simp only [wedgeCoords, Fin.cons_succ, Fin.cons_zero] at hz
          exact Or.inl ((coord_eq_zero_iff hδ).1 hz)
        | succ l =>
          simp only [wedgeCoords, Fin.cons_succ] at hz
          exact Or.inr ⟨l, (low_coord_eq_zero_iff hδ l).1 hz⟩
  · rintro ⟨hq, hcase⟩
    have hq' := hq
    rw [wedge_eq_convexHull, ← simplexBaryMap_image_modelSimplex] at hq'
    obtain ⟨w, hw, rfl⟩ := hq'
    have hco := wedgeCoords_simplexBaryMap hδ.ne' hf hg hw.2
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    rcases hcase with h | ⟨l, h⟩
    · refine ⟨Fin.succ 0, Fin.succ_ne_zero _, ?_⟩
      rw [← hco]
      simp only [wedgeCoords, Fin.cons_succ, Fin.cons_zero]
      exact (coord_eq_zero_iff hδ).2 h
    · refine ⟨l.succ.succ, Fin.succ_ne_zero _, ?_⟩
      rw [← hco]
      simp only [wedgeCoords, Fin.cons_succ]
      exact (low_coord_eq_zero_iff hδ l).2 h

end Coords

/-! ### The step -/

/-- The part of the shadow of `A = conv c` at height at least `lo`, together with `A`. -/
def shadowAbove (lo : ℝ) (c : Fin (m + 2) → F × ℝ) : Set (F × ℝ) :=
  {q | lo ≤ q.2 ∧ ∃ p ∈ convexHull ℝ (range c), q.1 = p.1 ∧ q.2 ≤ p.2}

theorem isClosed_under {J : Type*} [Finite J] {Q : Set F} (hQ : IsClosed Q) (lo : ℝ)
    (D : J → Set F) (g : J → F →ᴬ[ℝ] ℝ) (hD : ∀ j, IsClosed (D j)) :
    IsClosed (under Q lo D g) := by
  have : under Q lo D g = ⋃ j, {q : F × ℝ | q.1 ∈ Q ∧ q.1 ∈ D j ∧ lo ≤ q.2 ∧ q.2 ≤ g j q.1} := by
    ext q
    constructor
    · rintro ⟨h1, h2, j, h3, h4⟩
      exact mem_iUnion.2 ⟨j, h1, h3, h2, h4⟩
    · intro h
      obtain ⟨j, h1, h3, h2, h4⟩ := mem_iUnion.1 h
      exact ⟨h1, h2, j, h3, h4⟩
  rw [this]
  refine isClosed_iUnion_of_finite fun j => ?_
  exact (hQ.preimage continuous_fst).inter (((hD j).preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd ((g j).continuous.comp continuous_fst))))

/-- **Zeeman's step** (Lemma 20, the `bA` step, conditional on the δ-hypotheses). Let `Y` be closed,
containing `A = conv c` and the region `under Q lo D gD`. Suppose:
* `hfacet`: the facets of `A` through `c₀` lie in `under Q lo D gD` (they stay in `K_{i+1}`);
* `hshadow`: the only points of `Y` in the shadow of `A` outside `under Q lo D gD` lie on `A`
  (sunniness of the collapse of `X`);
* `hlo`, `hwedge` (`WedgeStmt`): the wedge lies above `lo` and meets `under Q lo D gD` only in `A`.

Then `Y ∪ shadowAbove lo c ↘ Y`. -/
theorem collapses_shadowAbove [FiniteDimensional ℝ F] {Q : Set F} (hQ : IsConvexCell Q) (lo : ℝ)
    {c : Fin (m + 2) → F × ℝ} (hc : AffineIndependent ℝ fun i => (c i).1)
    (hAQ : projHull c ⊆ Q) {δ : ℝ} (hδ : 0 < δ)
    {J : Type*} [Finite J] (D : J → Set F) (gD : J → F →ᴬ[ℝ] ℝ) (hD : ∀ j, IsConvexCell (D j))
    (hglo : ∀ j, ∀ y ∈ D j, lo ≤ gD j y) (hcov : ∀ y ∈ Q, ∃ j, y ∈ D j)
    {Y : Set (F × ℝ)} (hY : IsClosed Y) (hunder : under Q lo D gD ⊆ Y)
    (hAY : convexHull ℝ (range c) ⊆ Y)
    (hfacet : ∀ w ∈ modelSimplex (m + 1), (∃ l : Fin (m + 1), w l.succ = 0) →
      simplexBaryMap c w ∈ under Q lo D gD)
    (hshadow : ∀ q ∈ Y ∩ shadowAbove lo c, q ∉ under Q lo D gD → q ∈ convexHull ℝ (range c))
    (hlo : ∀ q ∈ wedge c δ, lo ≤ q.2)
    (hwedge : wedge c δ ∩ under Q lo D gD ⊆ convexHull ℝ (range c)) :
    Collapses (Y ∪ shadowAbove lo c) Y := by
  classical
  set p : Fin (m + 2) → F := fun i => (c i).1 with hp
  obtain ⟨f, hf0, -, -⟩ := hc.exists_continuousAffineMap_apply_affineCombination
  have hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap p w) = w i :=
    fun w hw i => by rw [simplexBaryMap_eq_affineCombination p hw]; exact hf0 w hw i
  obtain ⟨g, hgv, hgraph⟩ := exists_graph hc
  have hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap p w) = (simplexBaryMap c w).2 := by
    intro w hw
    rw [simplexBaryMap_eq_affineCombination p hw, snd_simplexBaryMap]
    have := Finset.map_affineCombination Finset.univ p w hw g.toAffineMap
    rw [ContinuousAffineMap.coe_toAffineMap] at this
    rw [this, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, p, hgv, smul_eq_mul]
  have hfnn : ∀ y ∈ projHull c, ∀ i, 0 ≤ f i y := by
    intro y hy i
    rw [projHull, ← simplexBaryMap_image_modelSimplex] at hy
    obtain ⟨β, hβ, rfl⟩ := hy
    rw [hf β hβ.2]
    exact hβ.1 i
  have hA : ∀ q : F × ℝ, q ∈ convexHull ℝ (range c) ↔ q.1 ∈ projHull c ∧ q.2 = g q.1 :=
    fun q => by rw [hgraph]; rfl
  have hsh : ∀ q : F × ℝ, q ∈ shadowAbove lo c ↔ lo ≤ q.2 ∧ q.1 ∈ projHull c ∧ q.2 ≤ g q.1 := by
    intro q
    constructor
    · rintro ⟨h1, p', hp', he, hle⟩
      rw [hA] at hp'
      refine ⟨h1, he ▸ hp'.1, ?_⟩
      rw [he, ← hp'.2]
      exact hle
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (q.1, g q.1), (hA _).2 ⟨h2, rfl⟩, rfl, h3⟩
  have hW : ∀ q : F × ℝ, q ∈ wedge c δ ↔
      q.1 ∈ projHull c ∧ q.2 ≤ g q.1 ∧ ∀ l, wedgeLow f g δ l q.1 ≤ q.2 :=
    fun q => mem_wedge_iff_heights hδ hf hg
  have hm : 0 < δ * (m + 1) := by positivity
  -- the top pieces of the sweep
  set low := wedgeLow f g δ with hlow
  set E : Fin (m + 1) → Set F :=
    fun l => projHull c ∩ {y | ∀ l' : Fin (m + 1), (f l.succ - f l'.succ) y ≤ 0} with hEdef
  have hE : ∀ (l : Fin (m + 1)) (y : F),
      y ∈ E l ↔ y ∈ projHull c ∧ ∀ l' : Fin (m + 1), f l.succ y ≤ f l'.succ y := by
    intro l y
    show (y ∈ projHull c ∧ ∀ l' : Fin (m + 1), (f l.succ - f l'.succ) y ≤ 0) ↔ _
    simp only [ContinuousAffineMap.sub_apply, sub_nonpos]
  have hEcell : ∀ l, IsConvexCell (E l) := fun l =>
    (isCell_projHull hc).inter (TauCeti.isConvexPolyhedron_setOf_forall _)
  have hEcov : ∀ y ∈ projHull c, ∃ l, y ∈ E l := by
    intro y hy
    obtain ⟨l, -, hl⟩ := Finset.exists_min_image Finset.univ
      (fun l : Fin (m + 1) => f l.succ y) Finset.univ_nonempty
    exact ⟨l, (hE l y).2 ⟨hy, fun l' => hl l' (Finset.mem_univ _)⟩⟩
  have hlow_le : ∀ l, ∀ y ∈ E l, ∀ l', low l' y ≤ low l y := by
    intro l y hy l'
    rw [hlow, wedgeLow_apply, wedgeLow_apply]
    have := ((hE l y).1 hy).2 l'
    nlinarith
  have hlow_g : ∀ l, ∀ y ∈ projHull c, low l y ≤ g y := by
    intro l y hy
    rw [hlow, wedgeLow_apply]
    have := mul_nonneg hm.le (hfnn y hy l.succ)
    linarith
  set U := under Q lo E low with hUdef
  have hUsh : U ⊆ shadowAbove lo c := by
    rintro q ⟨-, h2, l, hl, hle⟩
    have hy := ((hE l q.1).1 hl).1
    exact (hsh q).2 ⟨h2, hy, hle.trans (hlow_g l _ hy)⟩
  have hWsh : wedge c δ ⊆ shadowAbove lo c := by
    intro q hq
    have := (hW q).1 hq
    exact (hsh q).2 ⟨hlo q hq, this.1, this.2.1⟩
  have hdecomp : Y ∪ shadowAbove lo c = (Y ∪ U) ∪ wedge c δ := by
    apply Set.Subset.antisymm
    · rintro q (hq | hq)
      · exact Or.inl (Or.inl hq)
      · obtain ⟨h1, h2, h3⟩ := (hsh q).1 hq
        obtain ⟨l, hl⟩ := hEcov q.1 h2
        by_cases hle : q.2 ≤ low l q.1
        · exact Or.inl (Or.inr ⟨hAQ h2, h1, l, hl, hle⟩)
        · push Not at hle
          exact Or.inr ((hW q).2 ⟨h2, h3, fun l' => (hlow_le l q.1 hl l').trans hle.le⟩)
    · rintro q ((hq | hq) | hq)
      · exact Or.inl hq
      · exact Or.inr (hUsh hq)
      · exact Or.inr (hWsh hq)
  have hT : IsClosed (Y ∪ U) :=
    hY.union (isClosed_under hQ.2.isClosed lo E low fun l => (hEcell l).2.isClosed)
  have hkept : convexHull ℝ (range (wedgeVerts c δ)) ∩ (Y ∪ U) =
      simplexKept (wedgeVerts c δ) := by
    rw [← wedge_eq_convexHull]
    ext q
    rw [mem_wedgeKept_iff hδ hf hg]
    constructor
    · rintro ⟨hqW, hqY | hqU⟩
      · refine ⟨hqW, Or.inl ?_⟩
        by_cases hqD : q ∈ under Q lo D gD
        · exact ((hA q).1 (hwedge ⟨hqW, hqD⟩)).2
        · exact ((hA q).1 (hshadow q ⟨hqY, hWsh hqW⟩ hqD)).2
      · obtain ⟨-, -, l, -, hle⟩ := hqU
        exact ⟨hqW, Or.inr ⟨l, le_antisymm hle (((hW q).1 hqW).2.2 l)⟩⟩
    · rintro ⟨hqW, h | ⟨l, h⟩⟩
      · exact ⟨hqW, Or.inl (hAY ((hA q).2 ⟨((hW q).1 hqW).1, h⟩))⟩
      · have hq := (hW q).1 hqW
        refine ⟨hqW, Or.inr ⟨hAQ hq.1, hlo q hqW, l, (hE l q.1).2 ⟨hq.1, fun l' => ?_⟩, h.le⟩⟩
        have h' := hq.2.2 l'
        rw [h, wedgeLow_apply, wedgeLow_apply] at h'
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_left hcon hm
        linarith
  have h1 : ElemCollapse (Y ∪ shadowAbove lo c) (Y ∪ U) := by
    rw [hdecomp, wedge_eq_convexHull]
    exact (isCollapseCell_simplex (affineIndependent_wedgeVerts hδ.ne' hf hg)).elemCollapse _ hT
      hkept
  have hdisj : (U \ under Q lo D gD) ∩ Y = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q ⟨⟨hqU, hqD⟩, hqY⟩ => hqD ?_
    have hqA := hshadow q ⟨hqY, hUsh hqU⟩ hqD
    obtain ⟨-, -, l, -, hle⟩ := hqU
    have hA' := (hA q).1 hqA
    have hz : f l.succ q.1 = 0 := by
      have h0 := hfnn q.1 hA'.1 l.succ
      rw [hlow, wedgeLow_apply, hA'.2] at hle
      refine le_antisymm ?_ h0
      by_contra hcon
      push Not at hcon
      have := mul_pos hm hcon
      linarith
    rw [← simplexBaryMap_image_modelSimplex] at hqA
    obtain ⟨w, hw, rfl⟩ := hqA
    refine hfacet w hw ⟨l, ?_⟩
    rw [fst_simplexBaryMap, hf w hw.2] at hz
    exact hz
  have h2 : Collapses (Y ∪ U) Y :=
    collapses_under hQ lo D gD E low hD hEcell hglo hcov hY hunder hdisj
  exact Relation.ReflTransGen.head h1 h2

end TopComb

module

public import LecturesOnDiscreteGeometry.Chapter6.RandomSamples
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Cuttings.LineCuttings
public import TopComb.Cuttings.TrapezoidScheme

/-!
# Chapter 6: Vertical decompositions of arrangements of lines

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.5, pp. 155–158.

A family of `n` nonvertical lines is given by the pairs `l i = (a, b)`; the line `l i` is the graph
of `lineHeight (l i) x = a x + b`. The set `lineDecomposition l S` is the vertical decomposition
`𝒯(S)` of the arrangement of the lines `l i`, `i ∈ S`. Its regions are generalized trapezoids
`trapezoid L R g h`: the points with abscissas between `L` and `R` that lie above the line `g` and
below the line `h` or on these lines, where each of the four sides may be missing.

General position means `DistinctCrossings l`: the slopes are different, and different pairs of lines
cross at different abscissas. This excludes three lines with a common point, and two vertices on a
vertical line.
-/

public section

open Module TopComb TopComb.FiniteSample TopComb.KSets TopComb.Cuttings

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The vertical decomposition** (p. 156) of the arrangement of the lines `l i`, `i ∈ S`. From
each common point `v` of two different lines the vertical segments upwards and downwards are drawn
until they meet another line, or to infinity: a point on the vertical line through `v` belongs to
them if no point strictly between it and `v` lies on a line. The regions are the closures of the
components of the rest of the plane. -/
theorem page_156_vertical_decomposition (l : Fin n → ℝ × ℝ) (S : Finset (Fin n))
    (Δ : Set (ℝ × ℝ)) : Δ ∈ lineDecomposition l S ↔
      let X : Set (ℝ × ℝ) := {p | ∃ i ∈ S, lineHeight (l i) p.1 = p.2}
      let W : Set (ℝ × ℝ) := {q | ∃ v : ℝ × ℝ, (∃ i ∈ S, ∃ j ∈ S, l i ≠ l j ∧
        lineHeight (l i) v.1 = v.2 ∧ lineHeight (l j) v.1 = v.2) ∧ q.1 = v.1 ∧
          ∀ y, (v.2 < y ∧ y < q.2) ∨ (q.2 < y ∧ y < v.2) → (v.1, y) ∉ X}
      ∃ p ∉ X ∪ W, Δ = closure (connectedComponentIn (X ∪ W)ᶜ p) := by
  have h1 : skeleton (lineUnion l S) (lineVertices l S) =
      {p | ∃ i ∈ S, lineHeight (l i) p.1 = p.2} ∪ {q | ∃ v : ℝ × ℝ, (∃ i ∈ S, ∃ j ∈ S, l i ≠ l j ∧
        lineHeight (l i) v.1 = v.2 ∧ lineHeight (l j) v.1 = v.2) ∧ q.1 = v.1 ∧
          ∀ y, (v.2 < y ∧ y < q.2) ∨ (q.2 < y ∧ y < v.2) →
            (v.1, y) ∉ {p : ℝ × ℝ | ∃ i ∈ S, lineHeight (l i) p.1 = p.2}} := by
    ext p
    rw [mem_skeleton]
    exact Iff.rfl
  change (∃ p ∉ skeleton (lineUnion l S) (lineVertices l S), Δ = _) ↔ _
  rw [h1]

/-- **The regions are generalized trapezoids** (p. 156), for arbitrary nonvertical lines. The lower
and the upper side of each region lie on lines of `S`, and the interior is the open trapezoid. The
regions cover the plane, and their interiors are disjoint. Each region is a union of at most two
generalized triangles with disjoint interiors. -/
theorem page_156_trapezoids (l : Fin n → ℝ × ℝ) (S : Finset (Fin n)) :
    (∀ Δ ∈ lineDecomposition l S, ∃ (L R : Option ℝ) (g h : Option (Fin n)),
      (∀ i ∈ g, i ∈ S) ∧ (∀ i ∈ h, i ∈ S) ∧ Δ = trapezoid L R (g.map l) (h.map l) ∧
        interior Δ = openTrapezoid L R (g.map l) (h.map l) ∧ (interior Δ).Nonempty) ∧
    (∀ p, ∃ Δ ∈ lineDecomposition l S, p ∈ Δ) ∧
    (lineDecomposition l S).PairwiseDisjoint interior ∧
    ∀ Δ ∈ lineDecomposition l S, ∃ 𝒟 : Finset (Set (ℝ × ℝ)), 𝒟.card ≤ 2 ∧
      (∀ Γ ∈ 𝒟, IsGeneralizedSimplex Γ ∧ (interior Γ).Nonempty) ∧ ⋃ Γ ∈ 𝒟, Γ = Δ ∧
        (𝒟 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior := by
  refine ⟨fun Δ hΔ => ?_, exists_mem_lineDecomposition l S,
    pairwiseDisjoint_lineDecomposition l S, fun Δ hΔ => ?_⟩
  · obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
    exact ⟨L, R, g, h, T.mem_lower, T.mem_upper, T.eq_trapezoid, T.interior_eq,
      T.interior_eq ▸ T.nonempty⟩
  · obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
    obtain ⟨𝒟, h1, h2, h3, h4⟩ := exists_triangles_trapezoid T.nonempty
    rw [T.eq_trapezoid]
    exact ⟨𝒟, h1, fun Γ hΓ => ⟨(h2 Γ hΓ).1, (h2 Γ hΓ).2.1⟩,
      (Set.iUnion₂_subset fun Γ hΓ => (h2 Γ hΓ).2.2).antisymm h3, h4⟩

/-- **The defining set** (p. 157) of a trapezoid `Δ` that occurs for some set of lines in general
position. The set `D(Δ) = touchingLines l Δ` consists of the lines that meet `Δ`, but not its
interior. If `Δ` has a vertex, then these are the lines through at least one vertex of `Δ`. -/
theorem page_157_defining_set {l : Fin n → ℝ × ℝ} (hl : DistinctCrossings l) {S : Finset (Fin n)}
    {Δ : Set (ℝ × ℝ)} (hΔ : Δ ∈ lineDecomposition l S) :
    (∀ i, i ∈ touchingLines l Δ ↔ (∃ p ∈ Δ, lineHeight (l i) p.1 = p.2) ∧
      ¬ ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2) ∧
    ((Δ.extremePoints ℝ).Nonempty → ∀ i, i ∈ touchingLines l Δ ↔
      ∃ p ∈ Δ.extremePoints ℝ, lineHeight (l i) p.1 = p.2) := by
  refine ⟨fun i => ?_, fun h i => mem_touchingLines_iff_exists_extremePoint hl hΔ h⟩
  rw [mem_touchingLines]
  push Not
  rfl

/-- **The conditions (C0)–(C3)** (p. 158) for the vertical decompositions `𝒯(S)` of `n` lines in
general position. Let `I(Δ) = lineConflicts l Δ` be the set of the lines that meet the interior of
`Δ`, and `D(Δ) = touchingLines l Δ` the defining set.

(C0) `|D(Δ)| ≤ 4`, and at most `23` trapezoids have a given defining set.

(C1) If `Δ ∈ 𝒯(S)`, then `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`.

(C2) If `Δ` occurs for some set, `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`, then `Δ ∈ 𝒯(S)`. This holds for
arbitrary nonvertical lines.

(C3) `|𝒯(S)| ≤ 3 C(|S|, 2) + |S| + 1`. This holds for arbitrary different nonvertical lines. -/
theorem page_158_axioms (l : Fin n → ℝ × ℝ) :
    (DistinctCrossings l → ∀ S, ∀ Δ ∈ lineDecomposition l S, (touchingLines l Δ).card ≤ 4) ∧
    (DistinctCrossings l → ∀ D : Finset (Fin n),
      {Δ | (∃ S, Δ ∈ lineDecomposition l S) ∧ touchingLines l Δ = D}.ncard ≤ 23) ∧
    (DistinctCrossings l → ∀ S, ∀ Δ ∈ lineDecomposition l S,
      touchingLines l Δ ⊆ S ∧ Disjoint (lineConflicts l Δ) S) ∧
    (∀ S S', ∀ Δ ∈ lineDecomposition l S', touchingLines l Δ ⊆ S →
      Disjoint (lineConflicts l Δ) S → Δ ∈ lineDecomposition l S) ∧
    (Function.Injective l → ∀ S,
      (lineDecomposition l S).ncard ≤ 3 * S.card.choose 2 + S.card + 1) :=
  ⟨fun hl _ _ hΔ => card_touchingLines_le hl hΔ, fun hl D => ncard_touchingLines_eq_le hl D,
    fun hl _ _ hΔ => ⟨touchingLines_subset hl hΔ, disjoint_lineConflicts hΔ⟩,
    fun _ _ _ hΔ h1 h2 => mem_lineDecomposition_of_touchingLines_subset hΔ h1 h2,
    fun hl _ => ncard_lineDecomposition_le hl.injOn⟩

/-- **Proposition 6.5.2, trapezoids with large excess are rare** (p. 156). Let `n` lines in general
position be given, `1 ≤ r ≤ n / 2` and `t ≥ 0`, and let `S` be a random sample in which each line
occurs independently with probability `r / n`. The expected number of the trapezoids `Δ ∈ 𝒯(S)`
whose interiors meet at least `t n / r` lines is at most `C 2 ^ (-t) r²` with `C = 737280`. -/
theorem proposition_6_5_2 {l : Fin n → ℝ × ℝ} (hl : DistinctCrossings l) {r t : ℝ} (hr : 1 ≤ r)
    (hrn : r ≤ n / 2) (ht : 0 ≤ t) :
    bernoulliMean (r / n) Finset.univ (fun S => ({Δ ∈ lineDecomposition l S | t * (n / r) ≤
      ({i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard : ℝ)}.ncard : ℝ)) ≤
        737280 * (2 : ℝ) ^ (-t) * r ^ 2 := by
  have h1 := bernoulliMean_card_trapezoids_le hl hr (by rwa [Fintype.card_fin]) ht
  rw [Fintype.card_fin] at h1
  have hcard : ∀ Δ, {i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard =
      (lineConflicts l Δ).card := fun Δ => by
    classical
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    exact mem_lineConflicts.symm
  simpa only [hcard] using h1

/-- **The trapezoids in the proof of 6.5.1** (p. 156): there is a constant `K`, such that for every
family of `n` lines in general position and every `u ≥ 1` some set `S` of the lines has a vertical
decomposition with at most `K (u log(u+1))²` trapezoids, each of which meets at most `n / u` lines
in its interior. -/
theorem page_156_good_sample : ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {l : Fin n → ℝ × ℝ},
    DistinctCrossings l → ∀ u : ℝ, 1 ≤ u → ∃ S : Finset (Fin n),
      ((lineDecomposition l S).ncard : ℝ) ≤ K * (u * Real.log (u + 1)) ^ 2 ∧
      ∀ Δ ∈ lineDecomposition l S,
        ({i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard : ℝ) ≤ n / u := by
  obtain ⟨K, hK, H⟩ := lemma_6_5_1_abstract.{0, 0} 4 2 (A := 3 / 2) (by norm_num)
  refine ⟨K, hK, fun {n l} hl u hu => ?_⟩
  obtain ⟨S, -, h1, h2⟩ := H (trapezoidScheme l hl) (trapezoidScheme_definedByAtMost hl)
    (trapezoidScheme_sizeAtMost hl) Finset.univ u hu
  refine ⟨S, ?_, fun Δ hΔ => ?_⟩
  · rwa [Set.ncard_eq_toFinset_card _ (finite_lineDecomposition l S)]
  · have h3 := h2 Δ ((mem_trapezoidScheme_regions hl).2 hΔ)
    rw [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [← Set.ncard_coe_finset]
    congr 2
    ext i
    exact mem_lineConflicts.symm

/-- **Lemma 6.5.1, a suboptimal cutting lemma** (p. 155): for every finite set of lines in the plane
and every `u ≥ 1` there is a `1/u`-cutting with at most `K (u log(u+1))²` generalized triangles,
with `K = 1200`. The proof uses the stronger bound `512 u²`. -/
theorem lemma_6_5_1 (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) {u : ℝ} (hu : 1 ≤ u) :
    ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      IsCutting (fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) =>
        (ℓ : Set (EuclideanSpace ℝ (Fin 2)))) L u 𝒞 ∧
      (𝒞.card : ℝ) ≤ 1200 * (u * Real.log (u + 1)) ^ 2 ∧
      (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint interior := by
  obtain ⟨g, hg⟩ := exists_forms_of_lines finrank_euclideanSpace_fin L hL
  obtain ⟨𝒞, h1, h2, h3⟩ := exists_isCutting_lines finrank_euclideanSpace_fin g L
    (fun ℓ hℓ => (hg ℓ hℓ).1) hu
  refine ⟨𝒞, h1.congr_sets fun ℓ hℓ => (hg ℓ hℓ).2, h2.trans ?_, h3⟩
  have h4 : 0.69 ≤ Real.log (u + 1) := by
    have h5 := Real.log_two_gt_d9
    have h6 : Real.log 2 ≤ Real.log (u + 1) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h5 : 0.69 ^ 2 ≤ Real.log (u + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg u)]

end LecturesOnDiscreteGeometry

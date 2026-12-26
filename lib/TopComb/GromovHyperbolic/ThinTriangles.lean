module

public import TopComb.GromovHyperbolic.Segments
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import TopComb.MetricConvergence.ScaledGeometry

/-!
# Thin triangles in geodesic spaces

A geodesic space `X` has `δ`-thin triangles if each side of a triangle with geodesic sides lies in
the closed `δ`-neighbourhood of the union of the two other sides (`HasThinTriangles δ X`). This is
the first definition of a `δ`-hyperbolic space in D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001), Section 8.4. The second one is the condition on four points
`Metric.IsGromovHyperbolicWith δ X`,
`min (a | b)_p (b | c)_p - δ ≤ (a | c)_p` for the Gromov product `Metric.gromovProduct`.

Between them stands the condition that for a point `p` of a side `[bc]` of a triangle `a b c` one of
the Gromov products `(a | b)_p` and `(a | c)_p` is at most `δ`: one of the triangles `a p b`,
`a p c` is almost degenerate. The three conditions are equivalent, with explicit constants:

* thin triangles with `δ` give the condition on almost degenerate triangles with `δ`
  (`HasThinTriangles.min_gromovProduct_le`), which gives thin triangles with `3 δ`
  (`hasThinTriangles_of_min_gromovProduct_le`);
* thin triangles with `δ` give the condition on four points with `3 δ`
  (`HasThinTriangles.isGromovHyperbolicWith`), and the condition on four points with `δ` gives thin
  triangles with `3 δ` (`IsGromovHyperbolicWith.hasThinTriangles`).

## Further results

* `HasThinTriangles.infDist_le`: the Gromov product `(b | c)_a` is the distance from `a` to a
  segment from `b` to `c`, up to `2 δ`.
* `HasThinTriangles.dist_le_of_dist_eq`: two sides `[ab]` and `[ac]` stay `6 δ`-close up to the
  distance `(b | c)_a` from `a`; `HasThinTriangles.exists_mem_forall_dist_le`: a point divides the
  side `[bc]` into parts that are `2 δ`-close to `[ba]` and to `[ca]`.
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

/-- The space `X` has **`δ`-thin triangles**, `δ ≥ 0`: for any three points `a`, `b`, `c` and any
segments `A` from `b` to `c`, `B` from `a` to `c` and `C` from `a` to `b`, every point of `A` is at
distance at most `δ` from a point of `B ∪ C`. The condition is of interest for geodesic spaces. -/
def HasThinTriangles (δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ δ ∧ ∀ ⦃a b c : X⦄ ⦃A B C : Set X⦄, IsSegment A b c → IsSegment B a c → IsSegment C a b →
    ∀ p ∈ A, ∃ q ∈ B ∪ C, dist p q ≤ δ

variable {X : Type*} [PseudoMetricSpace X] {δ δ' : ℝ} {a b c p : X} {A B C : Set X}

namespace HasThinTriangles

theorem nonneg (h : HasThinTriangles δ X) : 0 ≤ δ := h.1

theorem mono (h : HasThinTriangles δ X) (hδ : δ ≤ δ') : HasThinTriangles δ' X :=
  ⟨h.1.trans hδ, fun _ _ _ _ _ _ hA hB hC p hp ↦
    let ⟨q, hq, hpq⟩ := h.2 hA hB hC p hp
    ⟨q, hq, hpq.trans hδ⟩⟩

/-- Every side of a triangle lies in the closed `δ`-neighbourhood of the union of the two others. -/
theorem exists_dist_le (h : HasThinTriangles δ X) (hA : IsSegment A b c) (hB : IsSegment B a c)
    (hC : IsSegment C a b) :
    (∀ p ∈ A, ∃ q ∈ B ∪ C, dist p q ≤ δ) ∧ (∀ p ∈ B, ∃ q ∈ A ∪ C, dist p q ≤ δ) ∧
      ∀ p ∈ C, ∃ q ∈ A ∪ B, dist p q ≤ δ :=
  ⟨h.2 hA hB hC, h.2 hB hA hC.symm, h.2 hC hA.symm hB.symm⟩

/-- Thin triangles pass to spaces that are isometrically embedded. -/
theorem of_isometry {Y : Type*} [PseudoMetricSpace Y] (h : HasThinTriangles δ X)
    {f : Y → X} (hf : Isometry f) : HasThinTriangles δ Y := by
  refine ⟨h.1, fun a b c A B C hA hB hC p hp ↦ ?_⟩
  obtain ⟨q, hq, hpq⟩ := h.2 (hA.image hf) (hB.image hf) (hC.image hf) (f p) ⟨p, hp, rfl⟩
  rw [← image_union] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  exact ⟨q, hq, by rwa [hf.dist_eq] at hpq⟩

/-- **Two segments with the same endpoints** are at distance at most `δ` from each other: a pair of
segments is a degenerate triangle. -/
theorem exists_dist_le_of_same_endpoints (h : HasThinTriangles δ X) (hA : IsSegment A a b)
    (hB : IsSegment B a b) (hp : p ∈ A) : ∃ q ∈ B, dist p q ≤ δ := by
  obtain ⟨q, hq | hq, hpq⟩ := h.2 hA (isSegment_singleton b) hB.symm p hp
  · rw [mem_singleton_iff.1 hq] at hpq
    exact ⟨b, hB.right_mem, hpq⟩
  · exact ⟨q, hq, hpq⟩

/-- **A segment from `a` to `b` lies in the `(δ + dist b c)`-neighbourhood of a segment from `a` to
`c`.** This is Lemma 8.4.2 of *A Course in Metric Geometry*. -/
theorem exists_dist_le_add_dist [IsGeodesicSpace X] (h : HasThinTriangles δ X)
    (hC : IsSegment C a b) (hB : IsSegment B a c) (hp : p ∈ C) :
    ∃ q ∈ B, dist p q ≤ δ + dist b c := by
  obtain ⟨A, hA⟩ := exists_isSegment b c
  obtain ⟨q, hq | hq, hpq⟩ := (h.exists_dist_le hA hB hC).2.2 p hp
  · refine ⟨c, hB.right_mem, ?_⟩
    linarith [dist_triangle p q c, hA.dist_add_dist hq, dist_nonneg (x := b) (y := q)]
  · exact ⟨q, hq, by linarith [dist_nonneg (x := b) (y := c)]⟩

/-- **One of the two triangles is almost degenerate**: if `p` lies on a segment from `b` to `c`,
then `(a | b)_p ≤ δ` or `(a | c)_p ≤ δ`. This is inequality (8.3) of *A Course in Metric
Geometry*. -/
theorem min_gromovProduct_le [IsGeodesicSpace X] (h : HasThinTriangles δ X) (a : X)
    (hA : IsSegment A b c) (hp : p ∈ A) :
    min (gromovProduct p a b) (gromovProduct p a c) ≤ δ := by
  obtain ⟨B, hB⟩ := exists_isSegment a c
  obtain ⟨C, hC⟩ := exists_isSegment a b
  obtain ⟨q, hq | hq, hpq⟩ := h.2 hA hB hC p hp
  · exact (min_le_right _ _).trans ((hB.gromovProduct_le_dist hq p).trans hpq)
  · exact (min_le_left _ _).trans ((hC.gromovProduct_le_dist hq p).trans hpq)

end HasThinTriangles

/-! ### Almost degenerate triangles -/

/-- If a segment from `a` to `b` is covered by the closed sets `{f ≤ δ}` and `{g ≤ δ}`, the first of
which contains `a` and the second `b`, then these sets have a common point on the segment. -/
theorem IsSegment.exists_le_and_le {S : Set X} (hS : IsSegment S a b) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ p ∈ S, f p ≤ δ ∨ g p ≤ δ) (ha : f a ≤ δ)
    (hb : g b ≤ δ) : ∃ p ∈ S, f p ≤ δ ∧ g p ≤ δ := by
  obtain ⟨p, hp, h1, h2⟩ := isPreconnected_closed_iff.1 hS.isPreconnected
    {p | f p ≤ δ} {p | g p ≤ δ}
    (isClosed_le hf continuous_const) (isClosed_le hg continuous_const) hfg ⟨a, hS.left_mem, ha⟩
    ⟨b, hS.right_mem, hb⟩
  exact ⟨p, hp, h1, h2⟩

theorem continuous_gromovProduct_left (a b : X) : Continuous fun p ↦ gromovProduct p a b := by
  simp only [gromovProduct_eq]
  fun_prop

theorem continuous_gromovProduct_right (p a : X) : Continuous fun b ↦ gromovProduct p a b := by
  simp only [gromovProduct_eq]
  fun_prop

/-- Suppose that for every segment `A` from `b` to `c` and every `p ∈ A` one of `(a | b)_p` and
`(a | c)_p` is at most `δ`. Then **the distance from `a` to a segment from `b` to `c` is at most
`(b | c)_a + 2 δ`**. This is inequality (8.4) of *A Course in Metric Geometry*. -/
theorem exists_dist_le_gromovProduct_add
    (h : ∀ ⦃a b c : X⦄ ⦃A : Set X⦄, IsSegment A b c → ∀ p ∈ A,
      min (gromovProduct p a b) (gromovProduct p a c) ≤ δ)
    (a : X) (hA : IsSegment A b c) : ∃ p ∈ A, dist a p ≤ gromovProduct a b c + 2 * δ := by
  have h0 : 0 ≤ δ := by
    have := h (a := a) (isSegment_singleton a) a rfl
    rwa [gromovProduct_self_left, min_self] at this
  obtain ⟨p, hp, h1, h2⟩ := hA.exists_le_and_le (continuous_gromovProduct_left a b)
    (continuous_gromovProduct_left a c) (fun p hp ↦ min_le_iff.1 (h hA p hp))
    (by simpa using h0) (by simpa using h0)
  refine ⟨p, hp, ?_⟩
  rw [gromovProduct_eq] at h1 h2 ⊢
  linarith [hA.dist_add_dist hp, dist_comm p a, dist_comm p b]

/-- **The condition on almost degenerate triangles implies thin triangles**, with `3 δ`. This is
Exercise 8.4.5 of *A Course in Metric Geometry*. -/
theorem hasThinTriangles_of_min_gromovProduct_le (h0 : 0 ≤ δ)
    (h : ∀ ⦃a b c : X⦄ ⦃A : Set X⦄, IsSegment A b c → ∀ p ∈ A,
      min (gromovProduct p a b) (gromovProduct p a c) ≤ δ) : HasThinTriangles (3 * δ) X := by
  refine ⟨by positivity, fun a b c A B C hA hB hC p hp ↦ ?_⟩
  rcases min_le_iff.1 (h (a := a) hA p hp) with h' | h'
  · obtain ⟨q, hq, hpq⟩ := exists_dist_le_gromovProduct_add h p hC
    exact ⟨q, Or.inr hq, by linarith⟩
  · obtain ⟨q, hq, hpq⟩ := exists_dist_le_gromovProduct_add h p hB
    exact ⟨q, Or.inl hq, by linarith⟩

namespace HasThinTriangles

variable [IsGeodesicSpace X]

/-- **The Gromov product `(b | c)_a` is the distance from `a` to a segment from `b` to `c`, up to
`2 δ`.** The lower bound holds in every space (`IsSegment.gromovProduct_le_infDist`). These are the
inequalities (8.4) of *A Course in Metric Geometry*. -/
theorem infDist_le (h : HasThinTriangles δ X) (a : X) (hA : IsSegment A b c) :
    infDist a A ≤ gromovProduct a b c + 2 * δ := by
  obtain ⟨p, hp, hap⟩ := exists_dist_le_gromovProduct_add
    (fun a b c A hA p hp ↦ h.min_gromovProduct_le a hA hp) a hA
  exact (infDist_le_dist_of_mem hp).trans hap

/-- **Thin triangles imply the condition on four points**, with `3 δ`. This is inequality (8.5) of
*A Course in Metric Geometry*. -/
theorem isGromovHyperbolicWith (h : HasThinTriangles δ X) : IsGromovHyperbolicWith (3 * δ) X := by
  refine ⟨mul_nonneg (by norm_num) h.1, fun p b a c ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_isSegment b c
  obtain ⟨B, hB⟩ := exists_isSegment a c
  obtain ⟨C, hC⟩ := exists_isSegment a b
  obtain ⟨q, hq, hpq⟩ := exists_dist_le_gromovProduct_add
    (fun a b c A hA p hp ↦ h.min_gromovProduct_le a hA hp) p hA
  obtain ⟨q', hq' | hq', hqq⟩ := h.2 hA hB hC q hq
  · have := hB.gromovProduct_le_dist hq' p
    linarith [min_le_right (gromovProduct p b a) (gromovProduct p a c), dist_triangle p q q']
  · have := hC.gromovProduct_le_dist hq' p
    rw [gromovProduct_comm] at this
    linarith [min_le_left (gromovProduct p b a) (gromovProduct p a c), dist_triangle p q q']

end HasThinTriangles

/-- **The condition on four points implies thin triangles**, with `3 δ`. -/
theorem _root_.Metric.IsGromovHyperbolicWith.hasThinTriangles (h : IsGromovHyperbolicWith δ X) :
    HasThinTriangles (3 * δ) X := by
  refine hasThinTriangles_of_min_gromovProduct_le h.nonneg fun a b c A hA p hp ↦ ?_
  have := h.le_gromovProduct p b a c
  rw [hA.gromovProduct_eq_zero hp, gromovProduct_comm p b a] at this
  linarith

variable (X) in
/-- **A geodesic space is Gromov hyperbolic if and only if its triangles are thin.** -/
theorem isGromovHyperbolic_iff_exists_hasThinTriangles [IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔ ∃ δ, HasThinTriangles δ X :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.hasThinTriangles⟩, fun ⟨_, h⟩ ↦ h.isGromovHyperbolicWith.isGromovHyperbolic⟩

/-! ### Two sides of a triangle near their common vertex -/

namespace HasThinTriangles

/-- **Two sides of a triangle stay close to each other near the common vertex.** Let `x` and `y` be
points of segments from `a` to `b` and from `a` to `c` with `dist a x = dist a y ≤ (b | c)_a`. Then
`dist x y ≤ 6 δ`. This is the first part of Lemma 8.4.3 of *A Course in Metric Geometry*, with
another constant. -/
theorem dist_le_of_dist_eq [IsGeodesicSpace X] (h : HasThinTriangles δ X) (hC : IsSegment C a b)
    (hB : IsSegment B a c) {x y : X} (hx : x ∈ C) (hy : y ∈ B) (hxy : dist a x = dist a y)
    (hle : dist a x ≤ gromovProduct a b c) : dist x y ≤ 6 * δ := by
  obtain ⟨A, hA⟩ := exists_isSegment b c
  have h0 := h.1
  obtain ⟨-, hB', hC'⟩ := h.exists_dist_le hA hB hC
  obtain ⟨q, hq | hq, hxq⟩ := hC' x hx
  · obtain ⟨r, hr | hr, hyr⟩ := hB' y hy
    · -- Both points are close to the third side.
      have h1 := hC.dist_add_dist hx
      have h2 := hB.dist_add_dist hy
      have h3 := hA.dist_add_dist hq
      have h4 := hA.dist_add_dist hr
      have h5 := hA.gromovProduct_le_dist hq a
      rw [gromovProduct_eq] at hle h5
      have h6 : dist q r ≤ 4 * δ := by
        rw [hA.dist_eq hq hr, abs_le]
        constructor <;>
        linarith [dist_triangle x q b, dist_triangle q x b, dist_triangle y r c,
          dist_triangle r y c,
          dist_triangle a x q, dist_comm q x, dist_comm r y, dist_comm b q, dist_comm b r]
      linarith [dist_triangle4 x q r y, dist_comm r y]
    · have := hC.dist_eq hr hx
      rw [hxy] at this
      have h7 : |dist a r - dist a y| ≤ dist y r := by
        rw [dist_comm a r, dist_comm a y, dist_comm y r]
        exact abs_dist_sub_le r y a
      linarith [dist_triangle y r x, dist_comm x y]
  · have := hB.dist_eq hq hy
    rw [← hxy] at this
    have h7 : |dist a q - dist a x| ≤ dist x q := by
      rw [dist_comm a q, dist_comm a x, dist_comm x q]
      exact abs_dist_sub_le q x a
    linarith [dist_triangle x q y]

/-- **A point divides the side `[bc]` into a part close to `[ba]` and a part close to `[ca]`**, both
with the constant `2 δ`. This is the second part of Lemma 8.4.3 of *A Course in Metric Geometry*,
with another constant. -/
theorem exists_mem_forall_dist_le [IsGeodesicSpace X] (h : HasThinTriangles δ X)
    (hA : IsSegment A b c) (hB : IsSegment B a c) (hC : IsSegment C a b) :
    ∃ p ∈ A, ∃ A₁ A₂ : Set X, IsSegment A₁ b p ∧ IsSegment A₂ p c ∧ A₁ ∪ A₂ = A ∧
      (∀ x ∈ A₁, ∃ y ∈ C, dist x y ≤ 2 * δ) ∧ ∀ x ∈ A₂, ∃ y ∈ B, dist x y ≤ 2 * δ := by
  have h0 := h.1
  obtain ⟨p, hp, h1, h2⟩ := hA.exists_le_and_le (δ := δ) (continuous_infDist_pt C)
    (continuous_infDist_pt B) (fun p hp ↦ by
      obtain ⟨q, hq | hq, hpq⟩ := h.2 hA hB hC p hp
      · exact Or.inr ((infDist_le_dist_of_mem hq).trans hpq)
      · exact Or.inl ((infDist_le_dist_of_mem hq).trans hpq))
    (by rwa [infDist_zero_of_mem hC.right_mem]) (by rwa [infDist_zero_of_mem hB.right_mem])
  obtain ⟨A₁, A₂, hA₁, hA₂, hA₁₂⟩ := hA.exists_subsegments hp
  -- A segment from `u` to `p` is close to a segment `S` that starts at `u` and comes close to `p`.
  have key {u v : X} {S T : Set X} (hS : IsSegment S u v) (hT : IsSegment T u p)
      (hd : infDist p S ≤ δ) : ∀ x ∈ T, ∃ y ∈ S, dist x y ≤ 2 * δ := by
    intro x hx
    obtain ⟨q, hq, hpq⟩ := hS.isCompact.exists_infDist_eq_dist hS.nonempty p
    rw [hpq] at hd
    obtain ⟨S₁, S₂, hS₁, -, hS₁₂⟩ := hS.exists_subsegments hq
    obtain ⟨R, hR⟩ := exists_isSegment p q
    obtain ⟨y, hy | hy, hxy⟩ := (h.exists_dist_le hR hS₁ hT).2.2 x hx
    · refine ⟨q, hq, ?_⟩
      linarith [dist_triangle x y q, hR.dist_add_dist hy, dist_nonneg (x := p) (y := y)]
    · exact ⟨y, hS₁₂ ▸ Or.inl hy, by linarith⟩
  exact ⟨p, hp, A₁, A₂, hA₁, hA₂, hA₁₂, key hC.symm hA₁ h1, key hB.symm hA₂.symm h2⟩

end HasThinTriangles

/-! ### Scaling -/

open MetricConvergence in
/-- If the triangles of `X` are `δ`-thin, those of the scaled space `c X` are `|c| δ`-thin. -/
theorem HasThinTriangles.scaledSpace (h : HasThinTriangles δ X) {c : ℝ} (hc : c ≠ 0) :
    HasThinTriangles (|c| * δ) (ScaledSpace c X) := by
  have key {S : Set (ScaledSpace c X)} {x y : ScaledSpace c X} (hS : IsSegment S x y) :
      IsSegment ((toScaled c).symm '' S) ((toScaled c).symm x) ((toScaled c).symm y) := by
    obtain ⟨γ, hγ, rfl⟩ := hS
    exact ⟨(toScaled c).symm ∘ γ, (isGeodesicSegment_toScaled_comp_iff hc).1 hγ, image_comp _ _ _⟩
  refine ⟨mul_nonneg (abs_nonneg c) h.1, fun x y z A B C hA hB hC p hp ↦ ?_⟩
  obtain ⟨q, hq, hpq⟩ := h.2 (key hA) (key hB) (key hC) _ ⟨p, hp, rfl⟩
  rw [← image_union] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  exact ⟨q, hq, by
    rw [dist_scaledSpace]
    exact mul_le_mul_of_nonneg_left hpq (abs_nonneg c)⟩

end TopComb.GromovHyperbolic

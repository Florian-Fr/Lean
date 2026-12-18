module

public import RandomInvolution.Examples
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# `Z(C₅)` triangulates the Möbius strip

§1 of arXiv:2210.11316: "if `G` is a 5-cycle, `Z(G)` is the minimal triangulation of a Möbius
strip". The Möbius strip is the unit square `[0, 1]²` with `(0, t)` glued to `(1, 1 − t)`
(`MobiusStrip`, the quotient by `mobiusSetoid`).

The map `mobF : [0, 1]² → |Z(C₅)| ⊂ ℝ⁵` is affine on each of the five triangles of the square
with vertices

* `(0, 1)`, `(0, 0)`, `(1/3, 1)`, sent to the vertices `0`, `3`, `1` of `Z(C₅)`;
* `(0, 0)`, `(1/3, 1)`, `(1/2, 0)`, sent to `3`, `1`, `4`;
* `(1/3, 1)`, `(1/2, 0)`, `(2/3, 1)`, sent to `1`, `4`, `2`;
* `(1/2, 0)`, `(2/3, 1)`, `(1, 0)`, sent to `4`, `2`, `0`;
* `(2/3, 1)`, `(1, 0)`, `(1, 1)`, sent to `2`, `0`, `3`,

the five facets `{i, i + 1, i + 3}` of `Z(C₅)` (`zfaces_cycleGraph_five`). Its coordinates are
written with `max` and `min`, so it is continuous. It is onto (`exists_mobF_eq`) and identifies
exactly the glued points (`mobF_eq_iff`); the square is compact and `|Z(C₅)|` is Hausdorff, so
the induced map from the Möbius strip is a homeomorphism (`zpoints_cycleGraph_five_homeomorph`).
-/

@[expose] public section

noncomputable section

open Finset TopComb unitInterval SimpleGraph

namespace RandomInvolution

/-! ### The Möbius strip -/

/-- The gluing `(0, t) ∼ (1, 1 − t)` of the unit square, as an equivalence relation. -/
def MobRel (x y : I × I) : Prop :=
  x = y ∨ ((x.1 : ℝ) = 0 ∧ (y.1 : ℝ) = 1 ∧ (y.2 : ℝ) = 1 - x.2) ∨
    ((x.1 : ℝ) = 1 ∧ (y.1 : ℝ) = 0 ∧ (y.2 : ℝ) = 1 - x.2)

theorem mobRel_equivalence : Equivalence MobRel := by
  refine ⟨fun x => Or.inl rfl, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨h2, h1, by linarith⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, by linarith⟩)
  · rcases h1 with rfl | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact h2
    · rcases h2 with rfl | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · exact Or.inr (Or.inl ⟨a1, a2, a3⟩)
      · exact absurd (a2.symm.trans b1) (by norm_num)
      · exact Or.inl (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith)))
    · rcases h2 with rfl | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · exact Or.inr (Or.inr ⟨a1, a2, a3⟩)
      · exact Or.inl (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith)))
      · exact absurd (a2.symm.trans b1) (by norm_num)

/-- The gluing of the Möbius strip. -/
def mobiusSetoid : Setoid (I × I) := ⟨MobRel, mobRel_equivalence⟩

/-- **The Möbius strip**: the unit square `[0, 1]²` with `(0, t)` glued to `(1, 1 − t)`, with the
quotient topology. -/
abbrev MobiusStrip : Type := Quotient mobiusSetoid

/-! ### The map from the square onto `|Z(C₅)|` -/

/-- The coordinate of the vertex `0`: it sits at `(0, 1)` and at `(1, 0)`. -/
def mz0 (s t : ℝ) : ℝ := max 0 (t - 3 * s) + max 0 (min (2 * s - 1 - t / 3) (1 - t))

/-- The coordinate of the vertex `1`, at `(1/3, 1)`. -/
def mz1 (s t : ℝ) : ℝ := max 0 (min (3 * s) (min t (3 / 2 + t / 2 - 3 * s)))

/-- The coordinate of the vertex `2`, at `(2/3, 1)`. -/
def mz2 (s t : ℝ) : ℝ := max 0 (min (3 * s - 3 / 2 + t / 2) (min t (3 - 3 * s)))

/-- The coordinate of the vertex `3`: it sits at `(0, 0)` and at `(1, 1)`. -/
def mz3 (s t : ℝ) : ℝ := max 0 (min (1 - t) (1 - t / 3 - 2 * s)) + max 0 (3 * s - 3 + t)

/-- The coordinate of the vertex `4`, at `(1/2, 0)`. -/
def mz4 (s t : ℝ) : ℝ := max 0 (min (2 * s - 2 * t / 3) (min (1 - t) (2 - 2 * s - 2 * t / 3)))

/-- The piecewise affine map from the square to `ℝ⁵`. -/
def mobF (s t : ℝ) : Fin 5 → ℝ := ![mz0 s t, mz1 s t, mz2 s t, mz3 s t, mz4 s t]

theorem region_cases (s t : ℝ) :
    s ≤ t / 3 ∨ (t / 3 ≤ s ∧ s ≤ 1 / 2 - t / 6) ∨ (1 / 2 - t / 6 ≤ s ∧ s ≤ 1 / 2 + t / 6) ∨
      (1 / 2 + t / 6 ≤ s ∧ s ≤ 1 - t / 3) ∨ 1 - t / 3 ≤ s := by
  rcases le_total s (t / 3) with h0 | h0
  · exact Or.inl h0
  rcases le_total s (1 / 2 - t / 6) with h1 | h1
  · exact Or.inr (Or.inl ⟨h0, h1⟩)
  rcases le_total s (1 / 2 + t / 6) with h2 | h2
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  rcases le_total s (1 - t / 3) with h3 | h3
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

section Regions

variable {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
include hs0 hs1 ht0 ht1

theorem mz_region0 (h : s ≤ t / 3) :
    mz0 s t = t - 3 * s ∧ mz1 s t = 3 * s ∧ mz2 s t = 0 ∧ mz3 s t = 1 - t ∧ mz4 s t = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mz0, mz1, mz2, mz3, mz4, max_def, min_def] <;>
    split_ifs <;> linarith

omit hs1 in
theorem mz_region1 (h : t / 3 ≤ s ∧ s ≤ 1 / 2 - t / 6) :
    mz0 s t = 0 ∧ mz1 s t = t ∧ mz2 s t = 0 ∧ mz3 s t = 1 - t / 3 - 2 * s ∧
      mz4 s t = 2 * s - 2 * t / 3 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mz0, mz1, mz2, mz3, mz4, max_def, min_def] <;>
    split_ifs <;> linarith

omit hs1 in
theorem mz_region2 (h : 1 / 2 - t / 6 ≤ s ∧ s ≤ 1 / 2 + t / 6) :
    mz0 s t = 0 ∧ mz1 s t = 3 / 2 + t / 2 - 3 * s ∧ mz2 s t = 3 * s - 3 / 2 + t / 2 ∧
      mz3 s t = 0 ∧ mz4 s t = 1 - t := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mz0, mz1, mz2, mz3, mz4, max_def, min_def] <;>
    split_ifs <;> linarith

omit hs0 hs1 in
theorem mz_region3 (h : 1 / 2 + t / 6 ≤ s ∧ s ≤ 1 - t / 3) :
    mz0 s t = 2 * s - 1 - t / 3 ∧ mz1 s t = 0 ∧ mz2 s t = t ∧ mz3 s t = 0 ∧
      mz4 s t = 2 - 2 * s - 2 * t / 3 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mz0, mz1, mz2, mz3, mz4, max_def, min_def] <;>
    split_ifs <;> linarith

theorem mz_region4 (h : 1 - t / 3 ≤ s) :
    mz0 s t = 1 - t ∧ mz1 s t = 0 ∧ mz2 s t = 3 - 3 * s ∧ mz3 s t = 3 * s - 3 + t ∧
      mz4 s t = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mz0, mz1, mz2, mz3, mz4, max_def, min_def] <;>
    split_ifs <;> linarith

end Regions

/-- The values of `mobF` on the five triangles. -/
theorem mz_cases {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s ≤ t / 3 ∧ mz0 s t = t - 3 * s ∧ mz1 s t = 3 * s ∧ mz2 s t = 0 ∧ mz3 s t = 1 - t ∧
      mz4 s t = 0) ∨
    ((t / 3 ≤ s ∧ s ≤ 1 / 2 - t / 6) ∧ mz0 s t = 0 ∧ mz1 s t = t ∧ mz2 s t = 0 ∧
      mz3 s t = 1 - t / 3 - 2 * s ∧ mz4 s t = 2 * s - 2 * t / 3) ∨
    ((1 / 2 - t / 6 ≤ s ∧ s ≤ 1 / 2 + t / 6) ∧ mz0 s t = 0 ∧ mz1 s t = 3 / 2 + t / 2 - 3 * s ∧
      mz2 s t = 3 * s - 3 / 2 + t / 2 ∧ mz3 s t = 0 ∧ mz4 s t = 1 - t) ∨
    ((1 / 2 + t / 6 ≤ s ∧ s ≤ 1 - t / 3) ∧ mz0 s t = 2 * s - 1 - t / 3 ∧ mz1 s t = 0 ∧
      mz2 s t = t ∧ mz3 s t = 0 ∧ mz4 s t = 2 - 2 * s - 2 * t / 3) ∨
    (1 - t / 3 ≤ s ∧ mz0 s t = 1 - t ∧ mz1 s t = 0 ∧ mz2 s t = 3 - 3 * s ∧
      mz3 s t = 3 * s - 3 + t ∧ mz4 s t = 0) := by
  rcases region_cases s t with h | h | h | h | h
  · exact Or.inl ⟨h, mz_region0 hs0 hs1 ht0 ht1 h⟩
  · exact Or.inr (Or.inl ⟨h, mz_region1 hs0 ht0 ht1 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, mz_region2 hs0 ht0 ht1 h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, mz_region3 ht0 ht1 h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, mz_region4 hs0 hs1 ht0 ht1 h⟩)))

theorem zpoints_cycleGraph_five_iff (y : Fin 5 → ℝ) :
    y ∈ Zpoints (cycleGraph 5) ↔ ((∀ v, 0 ≤ y v) ∧ ∑ v, y v = 1) ∧
      ∃ F ∈ mobiusFacets, univ.filter (fun v => y v ≠ 0) ⊆ F := by
  simp only [Zpoints, Set.mem_ofPred_eq, zfaces_cycleGraph_five, generated, simplex]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, h2⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
    have : ∑ v, y v = 0 := sum_eq_zero fun v _ => not_not.1 (hne (mem_univ v))
    linarith [h1.2]

theorem filter_ne_zero_subset {y : Fin 5 → ℝ} {F : Finset (Fin 5)} (h : ∀ v ∉ F, y v = 0) :
    univ.filter (fun v => y v ≠ 0) ⊆ F := by
  intro v hv
  by_contra hvF
  exact (mem_filter.1 hv).2 (h v hvF)

/-- The square is mapped into `|Z(C₅)|`. -/
theorem mobF_mem {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mobF s t ∈ Zpoints (cycleGraph 5) := by
  rw [zpoints_cycleGraph_five_iff]
  have hsum : ∀ (a b c d e : ℝ), ∑ v, ![a, b, c, d, e] v = a + b + c + d + e := by
    intro a b c d e
    rw [Fin.sum_univ_five]
    rfl
  have hnn : ∀ v, 0 ≤ mobF s t v := by
    intro v
    fin_cases v
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · exact le_max_left _ _
  refine ⟨⟨hnn, ?_⟩, ?_⟩
  · rw [mobF, hsum]
    rcases region_cases s t with h | h | h | h | h
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region0 hs0 hs1 ht0 ht1 h
      rw [a0, a1, a2, a3, a4]; ring
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region1 hs0 ht0 ht1 h
      rw [a0, a1, a2, a3, a4]; ring
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region2 hs0 ht0 ht1 h
      rw [a0, a1, a2, a3, a4]; ring
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region3 ht0 ht1 h
      rw [a0, a1, a2, a3, a4]; ring
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region4 hs0 hs1 ht0 ht1 h
      rw [a0, a1, a2, a3, a4]; ring
  · rcases region_cases s t with h | h | h | h | h
    · obtain ⟨-, -, a2, -, a4⟩ := mz_region0 hs0 hs1 ht0 ht1 h
      refine ⟨{0, 1, 3}, by simp [mobiusFacets], filter_ne_zero_subset fun v hv => ?_⟩
      fin_cases v <;> simp_all [mobF]
    · obtain ⟨a0, -, a2, -, -⟩ := mz_region1 hs0 ht0 ht1 h
      refine ⟨{3, 4, 1}, by simp [mobiusFacets], filter_ne_zero_subset fun v hv => ?_⟩
      fin_cases v <;> simp_all [mobF]
    · obtain ⟨a0, -, -, a3, -⟩ := mz_region2 hs0 ht0 ht1 h
      refine ⟨{1, 2, 4}, by simp [mobiusFacets], filter_ne_zero_subset fun v hv => ?_⟩
      fin_cases v <;> simp_all [mobF]
    · obtain ⟨-, a1, -, a3, -⟩ := mz_region3 ht0 ht1 h
      refine ⟨{4, 0, 2}, by simp [mobiusFacets], filter_ne_zero_subset fun v hv => ?_⟩
      fin_cases v <;> simp_all [mobF]
    · obtain ⟨-, a1, -, -, a4⟩ := mz_region4 hs0 hs1 ht0 ht1 h
      refine ⟨{2, 3, 0}, by simp [mobiusFacets], filter_ne_zero_subset fun v hv => ?_⟩
      fin_cases v <;> simp_all [mobF]

/-- The glued points have the same image. -/
theorem mobF_glue {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : mobF 0 t = mobF 1 (1 - t) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ :=
    mz_region0 (s := 0) (t := t) le_rfl zero_le_one ht0 ht1 (by linarith)
  obtain ⟨b0, b1, b2, b3, b4⟩ := mz_region4 (s := 1) (t := 1 - t) zero_le_one le_rfl
    (by linarith) (by linarith) (by linarith)
  funext v
  fin_cases v
  · show mz0 0 t = mz0 1 (1 - t); rw [a0, b0]; ring
  · show mz1 0 t = mz1 1 (1 - t); rw [a1, b1]; ring
  · show mz2 0 t = mz2 1 (1 - t); rw [a2, b2]; ring
  · show mz3 0 t = mz3 1 (1 - t); rw [a3, b3]; ring
  · show mz4 0 t = mz4 1 (1 - t); rw [a4, b4]

/-- **The fibers of `mobF` are the gluing classes.** -/
theorem mobF_eq_iff {s t s' t' : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0' : 0 ≤ s') (hs1' : s' ≤ 1) (ht0' : 0 ≤ t') (ht1' : t' ≤ 1)
    (h : mobF s t = mobF s' t') :
    (s = s' ∧ t = t') ∨ (s = 0 ∧ s' = 1 ∧ t' = 1 - t) ∨ (s = 1 ∧ s' = 0 ∧ t' = 1 - t) := by
  have e0 : mz0 s t = mz0 s' t' := congrFun h 0
  have e1 : mz1 s t = mz1 s' t' := congrFun h 1
  have e2 : mz2 s t = mz2 s' t' := congrFun h 2
  have e3 : mz3 s t = mz3 s' t' := congrFun h 3
  have e4 : mz4 s t = mz4 s' t' := congrFun h 4
  rcases mz_cases hs0 hs1 ht0 ht1 with
    ⟨hx, a0, a1, a2, a3, a4⟩ | ⟨hx, a0, a1, a2, a3, a4⟩ | ⟨hx, a0, a1, a2, a3, a4⟩ |
      ⟨hx, a0, a1, a2, a3, a4⟩ | ⟨hx, a0, a1, a2, a3, a4⟩ <;>
  rcases mz_cases hs0' hs1' ht0' ht1' with
    ⟨hy, b0, b1, b2, b3, b4⟩ | ⟨hy, b0, b1, b2, b3, b4⟩ | ⟨hy, b0, b1, b2, b3, b4⟩ |
      ⟨hy, b0, b1, b2, b3, b4⟩ | ⟨hy, b0, b1, b2, b3, b4⟩ <;>
  rw [a0, b0] at e0 <;> rw [a1, b1] at e1 <;> rw [a2, b2] at e2 <;> rw [a3, b3] at e3 <;>
  rw [a4, b4] at e4 <;>
  (first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))

/-- **`mobF` is onto `|Z(C₅)|`**: a point of the facet of a triangle is the image of the
corresponding convex combination of its vertices. -/
theorem exists_mobF_eq {y : Fin 5 → ℝ} (hy : y ∈ Zpoints (cycleGraph 5)) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ mobF s t = y := by
  rw [zpoints_cycleGraph_five_iff] at hy
  obtain ⟨⟨hnn, hsum⟩, F, hF, hsub⟩ := hy
  rw [Fin.sum_univ_five] at hsum
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  have h3 := hnn 3
  have h4 := hnn 4
  have hz : ∀ v, v ∉ F → y v = 0 := fun v hv => by
    by_contra hne
    exact hv (hsub (mem_filter.2 ⟨mem_univ v, hne⟩))
  simp only [mobiusFacets, mem_insert, mem_singleton] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · -- `{0, 1, 3}`: the first triangle
    have y2 := hz 2 (by decide)
    have y4 := hz 4 (by decide)
    obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region0 (s := y 1 / 3) (t := y 0 + y 1) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨y 1 / 3, y 0 + y 1, by linarith, by linarith, by linarith, by linarith, ?_⟩
    funext v
    fin_cases v
    · show mz0 _ _ = y 0; rw [a0]; linarith
    · show mz1 _ _ = y 1; rw [a1]; linarith
    · show mz2 _ _ = y 2; rw [a2]; linarith
    · show mz3 _ _ = y 3; rw [a3]; linarith
    · show mz4 _ _ = y 4; rw [a4]; linarith
  · -- `{1, 2, 4}`: the middle triangle
    have y0 := hz 0 (by decide)
    have y3 := hz 3 (by decide)
    obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region2 (s := y 1 / 3 + y 4 / 2 + 2 * y 2 / 3)
      (t := y 1 + y 2) (by linarith) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    refine ⟨y 1 / 3 + y 4 / 2 + 2 * y 2 / 3, y 1 + y 2, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
    funext v
    fin_cases v
    · show mz0 _ _ = y 0; rw [a0]; linarith
    · show mz1 _ _ = y 1; rw [a1]; linarith
    · show mz2 _ _ = y 2; rw [a2]; linarith
    · show mz3 _ _ = y 3; rw [a3]; linarith
    · show mz4 _ _ = y 4; rw [a4]; linarith
  · -- `{2, 3, 0}`: the last triangle
    have y1 := hz 1 (by decide)
    have y4 := hz 4 (by decide)
    obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region4 (s := 2 * y 2 / 3 + y 0 + y 3) (t := y 2 + y 3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨2 * y 2 / 3 + y 0 + y 3, y 2 + y 3, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
    funext v
    fin_cases v
    · show mz0 _ _ = y 0; rw [a0]; linarith
    · show mz1 _ _ = y 1; rw [a1]; linarith
    · show mz2 _ _ = y 2; rw [a2]; linarith
    · show mz3 _ _ = y 3; rw [a3]; linarith
    · show mz4 _ _ = y 4; rw [a4]; linarith
  · -- `{3, 4, 1}`: the second triangle
    have y0 := hz 0 (by decide)
    have y2 := hz 2 (by decide)
    obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region1 (s := y 1 / 3 + y 4 / 2) (t := y 1)
      (by linarith) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    refine ⟨y 1 / 3 + y 4 / 2, y 1, by linarith, by linarith, by linarith, by linarith, ?_⟩
    funext v
    fin_cases v
    · show mz0 _ _ = y 0; rw [a0]; linarith
    · show mz1 _ _ = y 1; rw [a1]
    · show mz2 _ _ = y 2; rw [a2]; linarith
    · show mz3 _ _ = y 3; rw [a3]; linarith
    · show mz4 _ _ = y 4; rw [a4]; linarith
  · -- `{4, 0, 2}`: the fourth triangle
    have y1 := hz 1 (by decide)
    have y3 := hz 3 (by decide)
    obtain ⟨a0, a1, a2, a3, a4⟩ := mz_region3 (s := y 4 / 2 + 2 * y 2 / 3 + y 0) (t := y 2)
      (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    refine ⟨y 4 / 2 + 2 * y 2 / 3 + y 0, y 2, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
    funext v
    fin_cases v
    · show mz0 _ _ = y 0; rw [a0]; linarith
    · show mz1 _ _ = y 1; rw [a1]; linarith
    · show mz2 _ _ = y 2; rw [a2]
    · show mz3 _ _ = y 3; rw [a3]; linarith
    · show mz4 _ _ = y 4; rw [a4]; linarith

theorem continuous_mobF : Continuous fun p : ℝ × ℝ => mobF p.1 p.2 := by
  refine continuous_pi fun v => ?_
  fin_cases v <;> simp only [mobF, mz0, mz1, mz2, mz3, mz4] <;> fun_prop

/-! ### The homeomorphism -/

/-- The map from the square to `|Z(C₅)|`. -/
def mobSq (x : I × I) : Zpoints (cycleGraph 5) :=
  ⟨mobF x.1 x.2, mobF_mem x.1.2.1 x.1.2.2 x.2.2.1 x.2.2.2⟩

theorem continuous_mobSq : Continuous mobSq :=
  (continuous_mobF.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem mobSq_eq_iff (x y : I × I) : mobSq x = mobSq y ↔ MobRel x y := by
  constructor
  · intro h
    rcases mobF_eq_iff x.1.2.1 x.1.2.2 x.2.2.1 x.2.2.2 y.1.2.1 y.1.2.2 y.2.2.1 y.2.2.2
        (congrArg Subtype.val h) with ⟨h1, h2⟩ | h | h
    · exact Or.inl (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rfl
    · refine Subtype.ext ?_
      show mobF x.1 x.2 = mobF y.1 y.2
      rw [h1, h2, h3]
      exact mobF_glue x.2.2.1 x.2.2.2
    · refine Subtype.ext ?_
      show mobF x.1 x.2 = mobF y.1 y.2
      rw [h1, h2, h3]
      have := mobF_glue (t := 1 - x.2) (by linarith [x.2.2.2]) (by linarith [x.2.2.1])
      rw [show (1 : ℝ) - (1 - x.2) = x.2 by ring] at this
      exact this.symm

/-- The map from the Möbius strip to `|Z(C₅)|` induced by `mobSq`. -/
def mobToZ : MobiusStrip → Zpoints (cycleGraph 5) :=
  Quotient.lift mobSq fun x y h => (mobSq_eq_iff x y).2 h

theorem mobToZ_bijective : Function.Bijective mobToZ := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · induction a using Quotient.inductionOn with
    | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
    exact Quotient.sound ((mobSq_eq_iff x y).1 h)
  · obtain ⟨s, t, hs0, hs1, ht0, ht1, h⟩ := exists_mobF_eq y.2
    exact ⟨Quotient.mk _ (⟨s, hs0, hs1⟩, ⟨t, ht0, ht1⟩), Subtype.ext h⟩

/-- **§1, first example, as a space**: the realization `|Z(C₅)|` is homeomorphic to the Möbius
strip. -/
theorem zpoints_cycleGraph_five_homeomorph : Nonempty (Zpoints (cycleGraph 5) ≃ₜ MobiusStrip) :=
  ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective mobToZ mobToZ_bijective)
    (continuous_mobSq.quotient_lift _)).symm⟩

end RandomInvolution

module

public import LecturesOnPolytopes.Lecture3.Graphs
public import TopComb.Polytopes.BeyondFaces
public import TopComb.Polytopes.GeneralPositionLines
public import TopComb.Polytopes.PolarDuality
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Lecture 3: points beyond a face, lines and functionals in general position

G. M. Ziegler, *Lectures on Polytopes*, Section 3.1, pp. 77–80.

In this section `P` is a polytope with the origin in its interior, and it is given by one inequality
`a i x ≤ 1` for each facet (`P = P(A, 1)` in the book). The vectors `a i` are the rows of the matrix
`A`, here linear functionals; the structure `FacetRows` collects the assumptions.
-/

@[expose] public section

open Set Convex Filter Topology TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- **The representation of `P` by its facets** (p. 77): `P` is the set of the solutions of the
inequalities `a i x ≤ 1`, every inequality defines a facet, and different indices have different
functionals. -/
structure FacetRows (P : Set E) (a : ι → StrongDual ℝ E) : Prop where
  eq_setOf : P = {x | ∀ i, a i x ≤ 1}
  isFacet : ∀ i, IsFacet P {x ∈ P | a i x = 1}
  injective : Function.Injective a

variable {P F : Set E} {a : ι → StrongDual ℝ E}

namespace FacetRows

theorem le_one (h : FacetRows P a) (i : ι) : ∀ x ∈ P, a i x ≤ 1 := fun x hx => by
  rw [h.eq_setOf] at hx
  exact hx i

variable [Finite ι]

/-- The origin is an interior point. -/
theorem zero_mem_interior (h : FacetRows P a) : 0 ∈ interior P := by
  have h1 : IsOpen {x | ∀ i, a i x < 1} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (a i).continuous continuous_const
  refine interior_maximal (fun x hx => ?_) h1 fun i => ?_
  · rw [h.eq_setOf]
    exact fun i => (hx i).le
  · rw [map_zero]
    exact zero_lt_one

theorem affineSpan_eq_top (h : FacetRows P a) : affineSpan ℝ P = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior
    ⟨0, interior_mono (subset_convexHull ℝ P) h.zero_mem_interior⟩

variable [FiniteDimensional ℝ E]

/-- Every facet is given by one of the inequalities. -/
theorem exists_eq (h : FacetRows P a) (H : Set E) (hH : IsFacet P H) :
    ∃ i, H = {x ∈ P | a i x = 1} := by
  obtain ⟨i, hi⟩ := exists_inequality_of_isFacet (A := ⊤) (g := fun i => functionalSub (a i) 1)
    (by simpa using h.eq_setOf) hH
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

/-- Different indices belong to different facets. -/
theorem facet_ne (h : FacetRows P a) (hP : IsPolytope P) (i j : ι) (hij : i ≠ j) :
    {x ∈ P | a i x = 1} ≠ {x ∈ P | a j x = 1} := fun heq => hij <| h.injective <| by
  obtain ⟨b, -, -, hb⟩ :=
    StrongDual.existsUnique_facet_functional hP h.zero_mem_interior (h.isFacet i)
  rw [hb (a i) (h.le_one i) fun x hx => hx.2,
    hb (a j) (h.le_one j) fun x hx => (heq ▸ hx : x ∈ {x ∈ P | a j x = 1}).2]

end FacetRows

variable [FiniteDimensional ℝ E] [Finite ι]

/-- **Points beyond a face** (p. 78). The point `y` is beyond the face `F` if and only if
`a i y > 1` for the inequalities that are valid with equality on `F`, and `a i y < 1` for all other
inequalities. Since `a i 0 < 1`, this means that `y` and the origin are on different sides of the
hyperplanes of the facets that contain `F`, and on the same side of the hyperplanes of the other
facets. -/
theorem page_78_beyond (h : FacetRows P a) (hF : IsFace P F) (y : E) :
    IsBeyond P F y ↔
      ∀ i, ((∀ x ∈ F, a i x = 1) → 1 < a i y) ∧ (¬(∀ x ∈ F, a i x = 1) → a i y < 1) := by
  rw [isBeyond_iff_of_facets h.le_one h.isFacet h.exists_eq hF.subset, h.affineSpan_eq_top]
  exact and_iff_right (AffineSubspace.mem_top ℝ E y)

/-- **How to find a point beyond a face** (p. 78). Let `x` be a relative interior point of the
proper face `F`. The point `t x` with `t > 1` is beyond `F` if `a i (t x) < 1` holds whenever
`0 < a i x < 1`, and this is true for all `t > 1` that are close to `1`. In particular every
nonempty proper face has a point beyond it. -/
theorem page_78_ray (hP : IsPolytope P) (h : FacetRows P a) (hF : IsFace P F) {x : E}
    (hx : x ∈ intrinsicInterior ℝ F) :
    (∀ t : ℝ, 1 < t → (∀ i, 0 < a i x → a i x < 1 → a i (t • x) < 1) → IsBeyond P F (t • x)) ∧
      ∃ T : ℝ, 1 < T ∧ ∀ t, 1 < t → t < T → IsBeyond P F (t • x) := by
  have h0 : (0 : E) ∈ intrinsicInterior ℝ P :=
    interior_subset_intrinsicInterior h.zero_mem_interior
  constructor
  · intro t ht hi
    refine (page_78_beyond h hF _).2 fun i => ⟨fun hFi => ?_, fun hFi => ?_⟩
    · rw [map_smul, hFi x (intrinsicInterior_subset hx), smul_eq_mul, mul_one]
      exact ht
    · have h1 : a i x < 1 := (h.le_one i x (hF.subset (intrinsicInterior_subset hx))).lt_of_ne
        fun h1 => hFi (forall_eq_of_mem_intrinsicInterior hP hF hx (h.le_one i) h1)
      rcases lt_or_ge 0 (a i x) with h2 | h2
      · exact hi i h2 h1
      · rw [map_smul, smul_eq_mul]
        nlinarith
  · obtain ⟨T, hT, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_isBeyond hP hF h0 hx)
    refine ⟨T, hT, fun t ht htT => ?_⟩
    have h2 : IsBeyond P F (0 + t • (x - 0)) := h1 ⟨ht, htT⟩
    simpa using h2

/-- **Definition 3.1** (p. 79). The line through the origin in the direction `u` is in general
position (it is not parallel to the hyperplane of a facet and does not meet the intersection of two
of them) if and only if `a i u ≠ 0` for all `i` and `a i u ≠ a j u` for all `i ≠ j`. -/
theorem definition_3_1 (hP : IsPolytope P) (h : FacetRows P a) (u : E) :
    IsLineInGeneralPosition P 0 u ↔ (∀ i, a i u ≠ 0) ∧ ∀ i j, i ≠ j → a i u ≠ a j u := by
  rw [isLineInGeneralPosition_iff h.affineSpan_eq_top h.isFacet h.exists_eq (h.facet_ne hP)]
  simp

/-- **Lemma 3.2** (p. 79). Let `P` be a polytope in `ℝ^d` with the origin in its interior, and let
`u` be a vector. For all sufficiently small `t > 0` the line through the origin in the direction
`u + (t, t², …, t^d)` is in general position. (The assumption `u ≠ 0` is not needed.) -/
theorem lemma_3_2 {d : ℕ} {P : Set (Fin d → ℝ)} (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (u : Fin d → ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, 0 < t → t < T →
      IsLineInGeneralPosition P 0 (u + fun i => t ^ (i.val + 1)) := by
  obtain ⟨T, hT, h⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_isLineInGeneralPosition hP h0 u)
  exact ⟨T, hT, fun t ht htT => h ⟨ht, htT⟩⟩

open scoped Matrix in
/-- **Lemma 3.4** (p. 80). Let `P` be a polytope in `ℝ^d`, and let `c` be a row vector. For all
sufficiently small `t > 0` the linear functional with the row vector `c + (t, t², …, t^d)` is in
general position with respect to `P`. (The assumption `c ≠ 0` is not needed, and the origin can be
any point.) -/
theorem lemma_3_4 {d : ℕ} {P : Set (Fin d → ℝ)} (hP : IsPolytope P) (c : Fin d → ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, 0 < t → t < T →
      InGeneralPosition (dotProductBilin ℝ ℝ (c + fun i => t ^ (i.val + 1))) P := by
  obtain ⟨T, hT, h⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_injOn_add_pow hP.extremePoints_finite c)
  exact ⟨T, hT, fun t ht htT v hv w hw hvw heq => hvw (h ⟨ht, htT⟩ hv hw heq)⟩

end LecturesOnPolytopes

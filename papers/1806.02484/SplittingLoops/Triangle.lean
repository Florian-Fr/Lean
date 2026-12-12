module

public import SplittingLoops.Geometry
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Rectangles inscribed in a triangle

Example 2.7 of arXiv:1806.02484: no rectangle inscribed in a curve that traces a triangle has a
vertex at a corner with an acute angle. More generally, no rectangle with vertices in a triangle
has a vertex at such a corner, since the angle at that corner between any two other points of the
triangle is acute.
-/

@[expose] public section

noncomputable section
open Set Finset TopComb.Loops
open scoped RealInnerProductSpace EuclideanGeometry

namespace SplittingLoops

section Acute

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points of a triangle differ from the corner `A` by nonnegative combinations of the two
edge vectors at `A`. -/
theorem exists_edge_coords_of_mem_convexHull {A B C P : E} (hP : P ∈ convexHull ℝ {A, B, C}) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ P - A = s • (B - A) + t • (C - A) := by
  let K : Set E := {P | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ P - A = s • (B - A) + t • (C - A)}
  have hK : Convex ℝ K := by
    rintro x ⟨s₁, t₁, hs₁, ht₁, hx⟩ y ⟨s₂, t₂, hs₂, ht₂, hy⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, a * t₁ + b * t₂, by positivity, by positivity, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    have hx' : x = A + (s₁ • (B - A) + t₁ • (C - A)) := by rw [← hx]; abel
    have hy' : y = A + (s₂ • (B - A) + t₂ • (C - A)) := by rw [← hy]; abel
    rw [hx', hy']
    module
  have hsub : ({A, B, C} : Set E) ⊆ K := by
    intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  exact convexHull_min hsub hK hP

/-- If the edge vectors at `A` make an acute angle, so do the vectors from `A` to any two points
of the triangle other than `A`. -/
theorem inner_pos_of_mem_convexHull {A B C P Q : E} (h : 0 < ⟪B - A, C - A⟫)
    (hP : P ∈ convexHull ℝ {A, B, C}) (hQ : Q ∈ convexHull ℝ {A, B, C}) (hPA : P ≠ A)
    (hQA : Q ≠ A) : 0 < ⟪P - A, Q - A⟫ := by
  obtain ⟨s, t, hs, ht, hP'⟩ := exists_edge_coords_of_mem_convexHull hP
  obtain ⟨s', t', hs', ht', hQ'⟩ := exists_edge_coords_of_mem_convexHull hQ
  set u := B - A
  set v := C - A
  have hu : 0 < ⟪u, u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have : u ≠ 0 := fun h0 ↦ by simp [h0] at h
    positivity
  have hv : 0 < ⟪v, v⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have : v ≠ 0 := fun h0 ↦ by simp [h0] at h
    positivity
  have hexp : ⟪P - A, Q - A⟫ =
      s * s' * ⟪u, u⟫ + s * t' * ⟪u, v⟫ + t * s' * ⟪u, v⟫ + t * t' * ⟪v, v⟫ := by
    rw [hP', hQ']
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    ring
  have hst : 0 < s ∨ 0 < t := by
    by_contra hc
    push Not at hc
    obtain rfl : s = 0 := le_antisymm hc.1 hs
    obtain rfl : t = 0 := le_antisymm hc.2 ht
    exact hPA (sub_eq_zero.mp (by simpa using hP'))
  have hst' : 0 < s' ∨ 0 < t' := by
    by_contra hc
    push Not at hc
    obtain rfl : s' = 0 := le_antisymm hc.1 hs'
    obtain rfl : t' = 0 := le_antisymm hc.2 ht'
    exact hQA (sub_eq_zero.mp (by simpa using hQ'))
  rw [hexp]
  have h1 : 0 ≤ s * s' * ⟪u, u⟫ := by positivity
  have h2 : 0 ≤ s * t' * ⟪u, v⟫ := by positivity
  have h3 : 0 ≤ t * s' * ⟪u, v⟫ := by positivity
  have h4 : 0 ≤ t * t' * ⟪v, v⟫ := by positivity
  rcases hst with hs0 | ht0 <;> rcases hst' with hs0' | ht0'
  · have : 0 < s * s' * ⟪u, u⟫ := by positivity
    linarith
  · have : 0 < s * t' * ⟪u, v⟫ := by positivity
    linarith
  · have : 0 < t * s' * ⟪u, v⟫ := by positivity
    linarith
  · have : 0 < t * t' * ⟪v, v⟫ := by positivity
    linarith

/-- A rectangle has a right angle at each of its four vertices. -/
theorem IsRectangle.inner_eq_zero {P₀ P₁ P₂ P₃ : E} (h : IsRectangle P₀ P₁ P₂ P₃) :
    ⟪P₁ - P₀, P₃ - P₀⟫ = 0 ∧ ⟪P₂ - P₁, P₀ - P₁⟫ = 0 ∧ ⟪P₃ - P₂, P₁ - P₂⟫ = 0 ∧
      ⟪P₀ - P₃, P₂ - P₃⟫ = 0 := by
  obtain ⟨⟨hpar, -⟩, h0⟩ := h
  have e2 : P₂ = P₁ + P₃ - P₀ := by rw [← hpar]; abel
  subst e2
  have e21 : P₁ + P₃ - P₀ - P₁ = P₃ - P₀ := by abel
  have e01 : P₀ - P₁ = -(P₁ - P₀) := by abel
  have e32 : P₃ - (P₁ + P₃ - P₀) = -(P₁ - P₀) := by abel
  have e12 : P₁ - (P₁ + P₃ - P₀) = -(P₃ - P₀) := by abel
  have e03 : P₀ - P₃ = -(P₃ - P₀) := by abel
  have e23 : P₁ + P₃ - P₀ - P₃ = P₁ - P₀ := by abel
  have h0' : ⟪P₃ - P₀, P₁ - P₀⟫ = 0 := by rw [real_inner_comm]; exact h0
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [e21, e01, inner_neg_right, h0', neg_zero]
  · rw [e32, e12, inner_neg_left, inner_neg_right, neg_neg, h0]
  · rw [e03, e23, inner_neg_left, h0', neg_zero]

/-- No rectangle with its vertices in a triangle has a vertex at a corner `A` with an acute
angle. -/
theorem not_isRectangle_of_mem_convexHull {A B C : E} (hA : ∠ B A C < Real.pi / 2)
    {P : Fin 4 → E} (hP : ∀ i, P i ∈ convexHull ℝ {A, B, C}) (hrect : IsRectangle (P 0) (P 1)
    (P 2) (P 3)) (i : Fin 4) : P i ≠ A := by
  have hin : 0 < ⟪B - A, C - A⟫ := by
    by_contra hle
    push Not at hle
    have := InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hle
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hA
    linarith
  have hinj : Function.Injective ![P 0, P 1, P 2, P 3] := hrect.1.2
  have hne (j k : Fin 4) (hjk : j ≠ k) : P j ≠ P k := by
    intro h
    apply hjk
    apply hinj
    fin_cases j <;> fin_cases k <;> first | rfl | simpa using h
  obtain ⟨h0, h1, h2, h3⟩ := IsRectangle.inner_eq_zero hrect
  intro hi
  fin_cases i
  · have := inner_pos_of_mem_convexHull hin (hP 1) (hP 3)
      (hi ▸ hne 1 0 (by decide)) (hi ▸ hne 3 0 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at hi
    rw [hi] at h0
    linarith
  · have := inner_pos_of_mem_convexHull hin (hP 2) (hP 0)
      (hi ▸ hne 2 1 (by decide)) (hi ▸ hne 0 1 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at hi
    rw [hi] at h1
    linarith
  · have := inner_pos_of_mem_convexHull hin (hP 3) (hP 1)
      (hi ▸ hne 3 2 (by decide)) (hi ▸ hne 1 2 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hi
    rw [hi] at h2
    linarith
  · have := inner_pos_of_mem_convexHull hin (hP 0) (hP 2)
      (hi ▸ hne 0 3 (by decide)) (hi ▸ hne 2 3 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hi
    rw [hi] at h3
    linarith

/-- No rectangle inscribed in a curve whose image lies in a triangle has a vertex at a corner `A`
with an acute angle. -/
theorem not_inscribes_rectangle_at_acute_corner {A B C : E} (hA : ∠ B A C < Real.pi / 2)
    {γ : ℝ → E} (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ convexHull ℝ {A, B, C}) :
    ¬ ∃ t : Fin 4 → ℝ, Inscribes γ IsRectangle t ∧ ∃ i, γ (t i) = A := by
  rintro ⟨t, ⟨-, ht, hrect⟩, i, hi⟩
  exact not_isRectangle_of_mem_convexHull hA (fun j ↦ hγ (t j) (ht j)) hrect i hi

end Acute

/-! ### The curve tracing a triangle -/

/-- The coefficient of `B − A` along the curve tracing the triangle `ABC`. -/
def triAlpha (s : ℝ) : ℝ := max 0 (min (3 * s) (2 - 3 * s))

/-- The coefficient of `C − A` along the curve tracing the triangle `ABC`. -/
def triBeta (s : ℝ) : ℝ := max 0 (min (3 * s - 1) (3 - 3 * s))

/-- The piecewise linear loop tracing the triangle `ABC` from `A` through `B` and `C` back to
`A`, each edge in a third of the unit interval. -/
def triangleLoop {E : Type*} [AddCommGroup E] [Module ℝ E] (A B C : E) (s : ℝ) : E :=
  A + triAlpha s • (B - A) + triBeta s • (C - A)

theorem triCoords_of_le_third {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1 / 3) :
    triAlpha s = 3 * s ∧ triBeta s = 0 := by
  constructor
  · rw [triAlpha, min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [triBeta, min_eq_left (by linarith), max_eq_left (by linarith)]

theorem triCoords_of_mem_middle {s : ℝ} (h0 : 1 / 3 ≤ s) (h : s ≤ 2 / 3) :
    triAlpha s = 2 - 3 * s ∧ triBeta s = 3 * s - 1 := by
  constructor
  · rw [triAlpha, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [triBeta, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem triCoords_of_two_thirds_le {s : ℝ} (h0 : 2 / 3 ≤ s) (h : s ≤ 1) :
    triAlpha s = 0 ∧ triBeta s = 3 - 3 * s := by
  constructor
  · rw [triAlpha, min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [triBeta, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem triCoords_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ triAlpha s ∧ 0 ≤ triBeta s ∧ triAlpha s + triBeta s ≤ 1 := by
  obtain ⟨h0, h1⟩ := hs
  rcases le_total s (1 / 3) with ha | ha
  · obtain ⟨e1, e2⟩ := triCoords_of_le_third h0 ha
    rw [e1, e2]
    refine ⟨by linarith, le_rfl, by linarith⟩
  rcases le_total s (2 / 3) with hb | hb
  · obtain ⟨e1, e2⟩ := triCoords_of_mem_middle ha hb
    rw [e1, e2]
    refine ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨e1, e2⟩ := triCoords_of_two_thirds_le hb h1
    rw [e1, e2]
    refine ⟨le_rfl, by linarith, by linarith⟩

theorem triangleLoop_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (A B C : E)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : triangleLoop A B C s ∈ convexHull ℝ {A, B, C} := by
  obtain ⟨ha, hb, hab⟩ := triCoords_mem hs
  have hmem := (convex_convexHull ℝ ({A, B, C} : Set E)).sum_mem
    (t := (univ : Finset (Fin 3))) (w := ![1 - triAlpha s - triBeta s, triAlpha s, triBeta s])
    (z := ![A, B, C]) (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring) (fun i _ ↦ by
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  convert hmem using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, triangleLoop]
  module

/-- The loop tracing a nondegenerate triangle is a simple loop. -/
theorem isSimpleLoop_triangleLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C : E} (h : AffineIndependent ℝ ![A, B, C]) : IsSimpleLoop (triangleLoop A B C) := by
  have hli : LinearIndependent ℝ ![B - A, C - A] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)] at h
    have := h.comp (fun j : Fin 2 ↦ (⟨j.succ, Fin.succ_ne_zero j⟩ : {x : Fin 3 // x ≠ 0}))
      (fun j k hjk ↦ Fin.succ_injective _ (congrArg Subtype.val hjk))
    convert this using 1
    funext j
    fin_cases j <;> simp [vsub_eq_sub]
  refine ⟨?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    unfold triangleLoop triAlpha triBeta
    fun_prop
  · simp [triangleLoop, triAlpha, triBeta]
    norm_num
  · intro s hs s' hs' hss
    have hco : triAlpha s = triAlpha s' ∧ triBeta s = triBeta s' := by
      have h0 : (triAlpha s - triAlpha s') • (B - A) + (triBeta s - triBeta s') • (C - A) = 0 := by
        have hss' : triAlpha s • (B - A) + triBeta s • (C - A) =
            triAlpha s' • (B - A) + triBeta s' • (C - A) := by
          simpa [triangleLoop, add_assoc] using hss
        rw [sub_smul, sub_smul, ← sub_eq_zero.mpr hss']
        abel
      have := LinearIndependent.pair_iff.mp hli _ _ h0
      exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩
    obtain ⟨h0, h1⟩ := hs
    obtain ⟨h0', h1'⟩ := hs'
    obtain ⟨ea, eb⟩ := hco
    rcases le_total s (1 / 3) with ha | ha <;> rcases le_total s' (1 / 3) with ha' | ha'
    · rw [(triCoords_of_le_third h0 ha).1, (triCoords_of_le_third h0' ha').1] at ea
      linarith
    · rcases le_total s' (2 / 3) with hb' | hb'
      · obtain ⟨e1, e2⟩ := triCoords_of_le_third h0 ha
        obtain ⟨e1', e2'⟩ := triCoords_of_mem_middle ha' hb'
        rw [e1, e1'] at ea
        rw [e2, e2'] at eb
        linarith
      · rw [(triCoords_of_le_third h0 ha).2, (triCoords_of_two_thirds_le hb' h1'.le).2] at eb
        linarith
    · rcases le_total s (2 / 3) with hb | hb
      · obtain ⟨e1, e2⟩ := triCoords_of_mem_middle ha hb
        obtain ⟨e1', e2'⟩ := triCoords_of_le_third h0' ha'
        rw [e1, e1'] at ea
        rw [e2, e2'] at eb
        linarith
      · rw [(triCoords_of_two_thirds_le hb h1.le).2, (triCoords_of_le_third h0' ha').2] at eb
        linarith
    · rcases le_total s (2 / 3) with hb | hb <;> rcases le_total s' (2 / 3) with hb' | hb'
      · rw [(triCoords_of_mem_middle ha hb).2, (triCoords_of_mem_middle ha' hb').2] at eb
        linarith
      · obtain ⟨e1, e2⟩ := triCoords_of_mem_middle ha hb
        obtain ⟨e1', e2'⟩ := triCoords_of_two_thirds_le hb' h1'.le
        rw [e1, e1'] at ea
        rw [e2, e2'] at eb
        linarith
      · obtain ⟨e1, e2⟩ := triCoords_of_two_thirds_le hb h1.le
        obtain ⟨e1', e2'⟩ := triCoords_of_mem_middle ha' hb'
        rw [e1, e1'] at ea
        rw [e2, e2'] at eb
        linarith
      · rw [(triCoords_of_two_thirds_le hb h1.le).2,
          (triCoords_of_two_thirds_le hb' h1'.le).2] at eb
        linarith

/--
Example 2.7 of arXiv:1806.02484: the curve tracing a triangle `ABC` with an acute angle at `A` is
a simple loop, and no rectangle inscribed in it has the vertex `A`.
-/
theorem example_2_7 {A B C : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![A, B, C])
    (hA : ∠ B A C < Real.pi / 2) :
    IsSimpleLoop (triangleLoop A B C) ∧
      ¬ ∃ t : Fin 4 → ℝ, Inscribes (triangleLoop A B C) IsRectangle t ∧
        ∃ i, triangleLoop A B C (t i) = A :=
  ⟨isSimpleLoop_triangleLoop h,
    not_inscribes_rectangle_at_acute_corner hA (fun _ hs ↦ triangleLoop_mem_convexHull A B C hs)⟩

end SplittingLoops

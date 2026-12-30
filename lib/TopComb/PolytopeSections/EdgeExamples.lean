module

public import TopComb.PolytopeSections.VertexSigns
public import TopComb.Polytope.Product
public import TopComb.Polytopes.FaceLattice
public import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Lines that meet the same edges of a triangle and of a square

Two examples in the plane `ℝ × ℝ` compare the set of edges of a polygon `P` that a line meets with
the signs of the vertices of `P` with respect to the line. The lines are the sets `{x | l x = c}`
for the linear functionals `l = linearForm a b : (x, y) ↦ a x + b y`.

*The triangle* with the vertices `(0,0)`, `(1,0)`, `(0,1)`, and the lines `x + y = 0` and
`x + y = 1/2`:

* `triangle_edge_inter_nonempty_iff`: both lines meet exactly the edges at `(0,0)`.
* `triangle_inter_zero`, `triangle_inter_half`: the sections are a point and a segment.
* `isEmpty_faceLattice_triangle_orderIso`: **the face lattices of the sections are not isomorphic**.
* `not_sameVertexSigns_triangle`: the lines do not give the vertices the same signs.

*The square* `[0,1]²`, and the lines `x + y/2 = 1/4` and `x/2 + y = 1/4`:

* `square_edge_inter_nonempty_iff`: both lines meet exactly the edges at `(0,0)`.
* `sameVertexSigns_square`: the lines contain no vertex and give the vertices the same signs.
* `exists_vertices_square_lt_and_gt`: **the normal vectors lie in different regions of the
  arrangement of the lines `{u | ⟨u, v - w⟩ = 0}`**, where `v ≠ w` are vertices of the square, for
  each choice of the signs of the normal vectors.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.1 and Section 3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.PolytopeSections

/-- A segment meets the hyperplane `{x | l x = c}` if and only if `c` lies between the values of `l`
at the end points. -/
theorem segment_inter_hyperplane_nonempty_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] ℝ) (c : ℝ) (v w : E) :
    (segment ℝ v w ∩ {x | l x = c}).Nonempty ↔ c ∈ uIcc (l v) (l w) := by
  rw [← segment_eq_uIcc, ← LinearMap.coe_toAffineMap, ← image_segment ℝ l.toAffineMap]
  exact Iff.rfl

/-- The linear functional `(x, y) ↦ a x + b y` on the plane. -/
noncomputable def linearForm (a b : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

@[simp]
theorem linearForm_apply (a b : ℝ) (x : ℝ × ℝ) : linearForm a b x = a * x.1 + b * x.2 := rfl

theorem linearForm_ne_zero {a b : ℝ} (ha : a ≠ 0) : linearForm a b ≠ 0 := fun h =>
  ha (by simpa using LinearMap.congr_fun h (1, 0))

/-- A set that is cut out of `P` by the maximum of a linear functional is a face. -/
private theorem isFace_of_linearForm {P F : Set (ℝ × ℝ)} (a b m : ℝ)
    (hF : ∀ x, x ∈ F ↔ x ∈ P ∧ a * x.1 + b * x.2 = m) (hP : ∀ x ∈ P, a * x.1 + b * x.2 ≤ m) :
    IsFace P F := by
  rintro ⟨z, hz⟩
  refine ⟨(linearForm a b).toContinuousLinearMap, ?_⟩
  ext x
  change x ∈ F ↔ x ∈ P ∧ ∀ y ∈ P, linearForm a b y ≤ linearForm a b x
  simp only [linearForm_apply]
  rw [hF]
  refine and_congr_right fun hx => ⟨fun h y hy => h ▸ hP y hy, fun h => ?_⟩
  exact (hP x hx).antisymm (((hF z).1 hz).2 ▸ h z ((hF z).1 hz).1)

private theorem mem_segment_fst {x : ℝ × ℝ} :
    x ∈ segment ℝ (0 : ℝ × ℝ) (1, 0) ↔ x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
    exact ⟨trivial, hb, by linarith⟩
  · rintro ⟨h, h0, h1⟩
    exact ⟨1 - x.1, x.1, by linarith, h0, by ring, by ext <;> simp [h]⟩

private theorem mem_segment_snd {x : ℝ × ℝ} :
    x ∈ segment ℝ (0 : ℝ × ℝ) (0, 1) ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
    exact ⟨trivial, hb, by linarith⟩
  · rintro ⟨h, h0, h1⟩
    exact ⟨1 - x.2, x.2, by linarith, h0, by ring, by ext <;> simp [h]⟩

/-! ### The triangle -/

/-- The triangle with the vertices `(0,0)`, `(1,0)`, `(0,1)`. -/
def triangle : Set (ℝ × ℝ) := convexHull ℝ {0, (1, 0), (0, 1)}

theorem isPolytope_triangle : IsPolytope triangle := by
  classical exact ⟨{0, (1, 0), (0, 1)}, by simp [triangle]⟩

theorem mem_triangle_iff {x : ℝ × ℝ} : x ∈ triangle ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
  constructor
  · have h : Convex ℝ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} := by
      rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb hab
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      exact ⟨by positivity, by positivity, by nlinarith⟩
    refine fun hx => convexHull_min ?_ h hx
    rintro _ (rfl | rfl | rfl) <;> norm_num
  · rintro ⟨h1, h2, h3⟩
    have hv : ∀ i, (![0, (1, 0), (0, 1)] : Fin 3 → ℝ × ℝ) i ∈ triangle := fun i =>
      subset_convexHull ℝ _ (by fin_cases i <;> simp)
    have h := (isPolytope_triangle.convex).sum_mem (t := Finset.univ)
      (w := ![1 - x.1 - x.2, x.1, x.2])
      (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      fun i _ => hv i
    rw [Fin.sum_univ_three] at h
    convert h using 1
    ext <;> simp

theorem extremePoints_triangle : triangle.extremePoints ℝ = {0, (1, 0), (0, 1)} := by
  refine Subset.antisymm extremePoints_convexHull_subset fun v hv => ?_
  rcases hv with rfl | rfl | rfl <;> rw [← isFace_singleton_iff isPolytope_triangle]
  · refine isFace_of_linearForm (-1) (-1) 0 (fun x => ?_) fun x hx => ?_
    · rw [mem_triangle_iff, mem_singleton_iff, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        norm_num [h1, h2]
      · rintro ⟨⟨h1, h2, -⟩, h⟩
        exact ⟨by simp; linarith, by simp; linarith⟩
    · obtain ⟨h1, h2, -⟩ := mem_triangle_iff.1 hx
      linarith
  · refine isFace_of_linearForm 1 0 1 (fun x => ?_) fun x hx => ?_
    · rw [mem_triangle_iff, mem_singleton_iff, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        norm_num [h1, h2]
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        exact ⟨by simp; linarith, by simp; linarith⟩
    · obtain ⟨h1, h2, h3⟩ := mem_triangle_iff.1 hx
      linarith
  · refine isFace_of_linearForm 0 1 1 (fun x => ?_) fun x hx => ?_
    · rw [mem_triangle_iff, mem_singleton_iff, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        norm_num [h1, h2]
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        exact ⟨by simp; linarith, by simp; linarith⟩
    · obtain ⟨h1, h2, h3⟩ := mem_triangle_iff.1 hx
      linarith

/-- The segments from `(0,0)` to the other two vertices are edges of the triangle. -/
theorem isFace_triangle_segments : IsFace triangle (segment ℝ 0 (1, 0)) ∧
    IsFace triangle (segment ℝ 0 (0, 1)) := by
  constructor
  · refine isFace_of_linearForm 0 (-1) 0 (fun x => ?_) fun x hx => ?_
    · rw [mem_segment_fst, mem_triangle_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h2, h1.ge, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        exact ⟨by linarith, h1, by linarith⟩
    · have := (mem_triangle_iff.1 hx).2.1
      linarith
  · refine isFace_of_linearForm (-1) 0 0 (fun x => ?_) fun x hx => ?_
    · rw [mem_segment_snd, mem_triangle_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1.ge, h2, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        exact ⟨by linarith, h2, by linarith⟩
    · have := (mem_triangle_iff.1 hx).1
      linarith

/-- **The lines `x + y = 0` and `x + y = 1/2` meet the same edges of the triangle**, the edges at
`(0,0)`. -/
theorem triangle_edge_inter_nonempty_iff {v w : triangle.extremePoints ℝ}
    (h : (graph triangle).Adj v w) :
    ((segment ℝ (v : ℝ × ℝ) w ∩ {x | linearForm 1 1 x = 0}).Nonempty ↔
      (v : ℝ × ℝ) = 0 ∨ (w : ℝ × ℝ) = 0) ∧
    ((segment ℝ (v : ℝ × ℝ) w ∩ {x | linearForm 1 1 x = 1 / 2}).Nonempty ↔
      (v : ℝ × ℝ) = 0 ∨ (w : ℝ × ℝ) = 0) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  have hne : v ≠ w := fun h' => h.1 (Subtype.ext h')
  rw [extremePoints_triangle] at hv hw
  simp only [segment_inter_hyperplane_nonempty_iff, mem_uIcc]
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | norm_num [Prod.ext_iff]

/-- The line `x + y = 0` meets the triangle in the point `(0,0)`. -/
theorem triangle_inter_zero : triangle ∩ {x | linearForm 1 1 x = 0} = {0} := by
  ext x
  rw [mem_inter_iff, mem_triangle_iff, mem_ofPred_eq, linearForm_apply, mem_singleton_iff,
    Prod.ext_iff]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h⟩
    exact ⟨by simp; linarith, by simp; linarith⟩
  · rintro ⟨h1, h2⟩
    norm_num [h1, h2]

/-- The line `x + y = 1/2` meets the triangle in a segment. -/
theorem triangle_inter_half :
    triangle ∩ {x | linearForm 1 1 x = 1 / 2} = segment ℝ (1 / 2, 0) (0, 1 / 2) := by
  ext x
  rw [mem_inter_iff, mem_triangle_iff, mem_ofPred_eq, linearForm_apply]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h⟩
    refine ⟨2 * x.1, 2 * x.2, by linarith, by linarith, by linarith, ?_⟩
    ext <;> simp <;> ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> linarith

/-- **The sections of the triangle by the lines `x + y = 0` and `x + y = 1/2` do not have isomorphic
face lattices.** With `triangle_edge_inter_nonempty_iff`: the set of the edges that a line meets
does not determine the face lattice of the section. Compare Theorem 1.1 (i) of
arXiv:2304.14239. -/
theorem isEmpty_faceLattice_triangle_orderIso :
    IsEmpty (FaceLattice (triangle ∩ {x | linearForm 1 1 x = 0}) ≃o
      FaceLattice (triangle ∩ {x | linearForm 1 1 x = 1 / 2})) := by
  rw [triangle_inter_zero]
  refine ⟨fun e => ?_⟩
  have hp : ((1 / 2, 0) : ℝ × ℝ) ∈ triangle ∩ {x | linearForm 1 1 x = 1 / 2} := by
    rw [triangle_inter_half]
    exact left_mem_segment ℝ _ _
  have hq : ((0, 1 / 2) : ℝ × ℝ) ∈ triangle ∩ {x | linearForm 1 1 x = 1 / 2} := by
    rw [triangle_inter_half]
    exact right_mem_segment ℝ _ _
  have hF : IsFace (triangle ∩ {x | linearForm 1 1 x = 1 / 2}) {((1 / 2, 0) : ℝ × ℝ)} := by
    refine isFace_of_linearForm 1 0 (1 / 2) (fun x => ?_) ?_
    · constructor
      · rintro rfl
        exact ⟨hp, by norm_num⟩
      · rintro ⟨⟨-, h⟩, h'⟩
        rw [mem_ofPred_eq, linearForm_apply] at h
        rw [mem_singleton_iff, Prod.ext_iff]
        exact ⟨by linarith, by linarith⟩
    · rintro x ⟨hx, h⟩
      rw [mem_ofPred_eq, linearForm_apply] at h
      have := (mem_triangle_iff.1 hx).2.1
      linarith
  have key : ∀ F : FaceLattice ({0} : Set (ℝ × ℝ)), F = ⊥ ∨ F = ⊤ := fun F =>
    (subset_singleton_iff_eq.1 F.2.subset).imp Subtype.ext Subtype.ext
  rcases key (e.symm ⟨_, hF⟩) with h | h <;> rw [OrderIso.symm_apply_eq] at h
  · rw [e.map_bot] at h
    exact singleton_ne_empty _ (congrArg Subtype.val h)
  · rw [e.map_top] at h
    have h' := (congrArg Subtype.val h).ge hq
    simp [Prod.ext_iff] at h'

/-- The lines `x + y = 0` and `x + y = 1/2` do not give the vertices of the triangle the same signs,
up to a common change of sign. -/
theorem not_sameVertexSigns_triangle :
    ¬ SameVertexSigns triangle (linearForm 1 1) 0 (linearForm 1 1) (1 / 2) := by
  have h0 : (0 : ℝ × ℝ) ∈ triangle.extremePoints ℝ := by simp [extremePoints_triangle]
  have h1 : vertexSigns triangle (linearForm 1 1) 0 ⟨0, h0⟩ = 0 := by simp
  have h2 : vertexSigns triangle (linearForm 1 1) (1 / 2) ⟨0, h0⟩ = -1 := by simp
  rintro (h | h) <;> have h' := congrFun h ⟨0, h0⟩
  · rw [h1, h2] at h'
    exact absurd h' (by decide)
  · rw [Pi.neg_apply, h1, h2] at h'
    exact absurd h' (by decide)

/-! ### The square -/

/-- The square `[0,1]²`. -/
def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem isPolytope_square : IsPolytope square := by
  have h : IsPolytope (Icc (0 : ℝ) 1) := by
    classical exact ⟨{0, 1}, by simp [convexHull_pair, segment_eq_Icc]⟩
  exact Polytope.isPolytope_prod h h

theorem extremePoints_square : square.extremePoints ℝ = {0, 1} ×ˢ {0, 1} := by
  rw [square, extremePoints_prod, Set.extremePoints_Icc zero_le_one]

/-- The segments from `(0,0)` to `(1,0)` and to `(0,1)` are edges of the square. -/
theorem isFace_square_segments : IsFace square (segment ℝ 0 (1, 0)) ∧
    IsFace square (segment ℝ 0 (0, 1)) := by
  constructor
  · refine isFace_of_linearForm 0 (-1) 0 (fun x => ?_) fun x hx => ?_
    · rw [mem_segment_fst]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2, by rw [h1]; simp⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h⟩
        exact ⟨by linarith, h1⟩
    · have := hx.2.1
      linarith
  · refine isFace_of_linearForm (-1) 0 0 (fun x => ?_) fun x hx => ?_
    · rw [mem_segment_snd]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by rw [h1]; simp, h2⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h⟩
        exact ⟨by linarith, h2⟩
    · have := hx.1.1
      linarith

/-- **The lines `x + y/2 = 1/4` and `x/2 + y = 1/4` meet the same edges of the square**, the edges
at `(0,0)`. -/
theorem square_edge_inter_nonempty_iff {v w : square.extremePoints ℝ} (h : (graph square).Adj v w) :
    ((segment ℝ (v : ℝ × ℝ) w ∩ {x | linearForm 1 (1 / 2) x = 1 / 4}).Nonempty ↔
      (v : ℝ × ℝ) = 0 ∨ (w : ℝ × ℝ) = 0) ∧
    ((segment ℝ (v : ℝ × ℝ) w ∩ {x | linearForm (1 / 2) 1 x = 1 / 4}).Nonempty ↔
      (v : ℝ × ℝ) = 0 ∨ (w : ℝ × ℝ) = 0) := by
  obtain ⟨⟨v₁, v₂⟩, hv⟩ := v
  obtain ⟨⟨w₁, w₂⟩, hw⟩ := w
  have hne : (v₁, v₂) ≠ (w₁, w₂) := fun h' => h.1 (Subtype.ext h')
  rw [extremePoints_square] at hv hw
  simp only [segment_inter_hyperplane_nonempty_iff, mem_uIcc]
  obtain ⟨rfl | rfl, rfl | rfl⟩ := hv <;> obtain ⟨rfl | rfl, rfl | rfl⟩ := hw <;>
    first | exact absurd rfl hne | norm_num [Prod.ext_iff]

/-- The lines `x + y/2 = 1/4` and `x/2 + y = 1/4` contain no vertex of the square, and they give the
vertices the same signs. -/
theorem sameVertexSigns_square :
    (∀ v ∈ square.extremePoints ℝ, linearForm 1 (1 / 2) v ≠ 1 / 4 ∧
      linearForm (1 / 2) 1 v ≠ 1 / 4) ∧
    vertexSigns square (linearForm (1 / 2) 1) (1 / 4) =
      vertexSigns square (linearForm 1 (1 / 2)) (1 / 4) := by
  constructor
  · rw [extremePoints_square]
    rintro ⟨v₁, v₂⟩ ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num
  · ext ⟨⟨v₁, v₂⟩, hv⟩
    rw [extremePoints_square] at hv
    simp only [vertexSigns_apply, linearForm_apply]
    obtain ⟨rfl | rfl, rfl | rfl⟩ := hv
    · rw [sign_neg (by norm_num), sign_neg (by norm_num)]
    all_goals rw [sign_pos (by norm_num), sign_pos (by norm_num)]

/-- **The normal vectors `(1, 1/2)` and `±(1/2, 1)` lie in different regions of the arrangement of
the lines `{u | ⟨u, v - w⟩ = 0}`**, where `v ≠ w` are vertices of the square: no two vertices have
the same value under one of the functionals, and for each sign there are two vertices that the two
functionals order differently. With `square_edge_inter_nonempty_iff` and `sameVertexSigns_square`:
lines that meet the same edges, contain no vertex and give the vertices the same signs can have
normal vectors in different regions of this arrangement. Compare Theorem 1.1 (i) and Section 3 of
arXiv:2304.14239. -/
theorem exists_vertices_square_lt_and_gt :
    InjOn (linearForm 1 (1 / 2)) (square.extremePoints ℝ) ∧
    InjOn (linearForm (1 / 2) 1) (square.extremePoints ℝ) ∧
    (∃ v ∈ square.extremePoints ℝ, ∃ w ∈ square.extremePoints ℝ,
      linearForm 1 (1 / 2) v < linearForm 1 (1 / 2) w ∧
        linearForm (1 / 2) 1 w < linearForm (1 / 2) 1 v) ∧
    ∃ v ∈ square.extremePoints ℝ, ∃ w ∈ square.extremePoints ℝ,
      linearForm 1 (1 / 2) v < linearForm 1 (1 / 2) w ∧
        (-linearForm (1 / 2) 1) w < (-linearForm (1 / 2) 1) v := by
  rw [extremePoints_square]
  refine ⟨?_, ?_, ⟨(0, 1), by simp, (1, 0), by simp, by norm_num, by norm_num⟩,
    ⟨(0, 0), by simp, (1, 1), by simp, by norm_num, by norm_num⟩⟩
  all_goals
    rintro ⟨v₁, v₂⟩ ⟨rfl | rfl, rfl | rfl⟩ ⟨w₁, w₂⟩ ⟨rfl | rfl, rfl | rfl⟩ h <;>
      first | rfl | (exfalso; norm_num at h)

end TopComb.PolytopeSections

module

public import TopComb.HyperplaneSections.UpperBound
public import Mathlib.Order.Antichain

/-!
# The slicing poset of a polytope

Let `l` be a linear functional and `P` a polytope. The vertices of `P` and the edges on which `l` is
not constant form a partially ordered set. An element is smaller than another one if there is a path
in the graph along which `l` increases strictly, from the upper end of the first element to the
lower end of the second. A vertex is its own upper and lower end.

* `TopComb.HyperplaneSections.SlicingPoset`: the partially ordered set.
* `TopComb.HyperplaneSections.SlicingPoset.cell`: the relative interior of a vertex or an edge.
* `TopComb.HyperplaneSections.isMaxAntichain_slice`: **the vertices and edges whose relative
  interiors meet a level of `l` form a maximal antichain**.
* `TopComb.HyperplaneSections.ncard_slice`: the number of elements of this antichain is the number
  of vertices of the section.
* `TopComb.HyperplaneSections.exists_partialOrder_isMaxAntichain`: **for every functional there is a
  partial order such that all nonempty sections by its levels give maximal antichains**.
* `TopComb.HyperplaneSections.exists_vertex_lt_edge`: a vertex on a level is smaller than an edge
  from this vertex to a larger value. The closed edge meets the level as well, so that the relative
  interiors are used in the definition of the antichain.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Theorem 1.2 and Section 4.
* P. E. O'Neil, *Hyperplane cuts of an n-cube*, Discrete Math. 1 (1971), 193–195.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes

namespace TopComb.HyperplaneSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}

/-- There is a path in the graph of `P` from `u` to `v` along which `l` increases strictly. The path
that consists of one vertex is admitted. -/
def IncreasingPath (P : Set E) (l : E →ₗ[ℝ] ℝ) : P.extremePoints ℝ → P.extremePoints ℝ → Prop :=
  ReflTransGen fun u v => (graph P).Adj u v ∧ l u < l v

theorem IncreasingPath.eq_or_lt {u v : P.extremePoints ℝ} (h : IncreasingPath P l u v) :
    u = v ∨ l u < l v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl | ih
    · exact Or.inr h.2
    · exact Or.inr (ih.trans h.2)

/-- **The elements of the slicing poset** of a polytope for the functional `l`: a vertex `v`, given
by the pair `(v, v)`, or an edge on which `l` is not constant, given by the pair of its ends in the
order of the values of `l`. -/
def SlicingPoset (P : Set E) (l : E →ₗ[ℝ] ℝ) : Type _ :=
  {p : P.extremePoints ℝ × P.extremePoints ℝ // p.1 = p.2 ∨ (graph P).Adj p.1 p.2 ∧ l p.1 < l p.2}

namespace SlicingPoset

/-- The lower end of an element. -/
def lower (p : SlicingPoset P l) : P.extremePoints ℝ := p.1.1

/-- The upper end of an element. -/
def upper (p : SlicingPoset P l) : P.extremePoints ℝ := p.1.2

@[ext] theorem ext {p q : SlicingPoset P l} (h1 : p.lower = q.lower) (h2 : p.upper = q.upper) :
    p = q := Subtype.ext (Prod.ext h1 h2)

/-- A vertex as an element of the slicing poset. -/
def vertex (l : E →ₗ[ℝ] ℝ) (v : P.extremePoints ℝ) : SlicingPoset P l := ⟨(v, v), Or.inl rfl⟩

/-- An edge as an element of the slicing poset. -/
def edge {u v : P.extremePoints ℝ} (h : (graph P).Adj u v) (hl : l u < l v) : SlicingPoset P l :=
  ⟨(u, v), Or.inr ⟨h, hl⟩⟩

theorem increasingPath (p : SlicingPoset P l) : IncreasingPath P l p.lower p.upper := by
  rcases p.2 with h | h
  · have h : p.lower = p.upper := h
    rw [h]
    exact .refl
  · exact .single h

/-- **The slicing order** (arXiv:2412.12419, Section 4): `p ≤ q` if the elements are equal or if
there is an increasing path from the upper end of `p` to the lower end of `q`. -/
instance : PartialOrder (SlicingPoset P l) where
  le p q := p = q ∨ IncreasingPath P l p.upper q.lower
  le_refl p := Or.inl rfl
  le_trans p q r := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ((h1.trans q.increasingPath).trans h2)
  le_antisymm p q := by
    rintro (h | h1) (h' | h2)
    · exact h
    · exact h
    · exact h'.symm
    · -- all values are equal
      have e1 := h1.eq_or_lt
      have e2 := q.increasingPath.eq_or_lt
      have e3 := h2.eq_or_lt
      have e4 := p.increasingPath.eq_or_lt
      have key {a b : P.extremePoints ℝ} (h : a = b ∨ l a < l b) : l a ≤ l b := by
        rcases h with rfl | h
        exacts [le_rfl, h.le]
      have k1 := key e1
      have k2 := key e2
      have k3 := key e3
      have k4 := key e4
      have f1 := e1.resolve_right (by linarith)
      have f3 := e3.resolve_right (by linarith)
      have f4 := e4.resolve_right (by linarith)
      exact SlicingPoset.ext (f4.trans f1) (f1.trans (by rw [← f1, ← f4, f3]))

theorem le_def {p q : SlicingPoset P l} :
    p ≤ q ↔ p = q ∨ IncreasingPath P l p.upper q.lower := Iff.rfl

/-- The relative interior of a vertex or of an edge. -/
def cell (p : SlicingPoset P l) : Set E := openSegment ℝ (p.lower : E) p.upper

@[simp] theorem cell_vertex (v : P.extremePoints ℝ) : (vertex l v).cell = {(v : E)} :=
  openSegment_same ℝ _

end SlicingPoset

open SlicingPoset

/-- The vertices and edges whose relative interiors meet the hyperplane `{x | l x = c}`. -/
def slice (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) : Set (SlicingPoset P l) :=
  {p | (p.cell ∩ {x | l x = c}).Nonempty}

theorem mem_slice_iff {p : SlicingPoset P l} : p ∈ slice P l c ↔
    (p.lower = p.upper ∧ l p.lower = c) ∨ (l p.lower < c ∧ c < l p.upper) := by
  constructor
  · rintro ⟨x, hx, hxc⟩
    have hxc : l x = c := hxc
    rcases p.2 with h | ⟨-, h⟩
    · have h : p.lower = p.upper := h
      rw [cell, ← h, openSegment_same, mem_singleton_iff] at hx
      exact Or.inl ⟨h, hx ▸ hxc⟩
    · have h : l p.lower < l p.upper := h
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hxc
      obtain rfl : a = 1 - b := by linarith
      right
      constructor <;> nlinarith
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · refine ⟨p.lower, ?_, h'⟩
      rw [cell, ← h, openSegment_same]
      rfl
    · exact ⟨_, crossingPoint_mem_openSegment h h', apply_crossingPoint (h.trans h').ne⟩

/-- The elements that meet a hyperplane form an antichain. -/
theorem isAntichain_slice (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    IsAntichain (· ≤ ·) (slice P l c) := by
  rintro p hp q hq hne (h | h)
  · exact hne h
  · have key {a b : P.extremePoints ℝ} (h : a = b ∨ l a < l b) : l a ≤ l b := by
      rcases h with rfl | h
      exacts [le_rfl, h.le]
    have h1 := h.eq_or_lt
    have h2 := key h1
    rcases mem_slice_iff.1 hp with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
      rcases mem_slice_iff.1 hq with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rw [p1] at p2
      have h3 := h1.resolve_right (by linarith)
      exact hne (SlicingPoset.ext (by rw [p1, h3]) (by rw [h3, q1]))
    · rw [p1] at p2
      linarith
    · linarith
    · linarith

variable [FiniteDimensional ℝ E]

/-- From a vertex on or above a level that meets the polytope there is a decreasing path to an
element that meets the level. -/
theorem exists_slice_below (hP : IsPolytope P) (hne : {x ∈ P | l x = c}.Nonempty)
    (v : P.extremePoints ℝ) (hv : c ≤ l v) :
    ∃ q ∈ slice P l c, IncreasingPath P l q.upper v := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hwf : WellFounded fun a b : P.extremePoints ℝ => l a < l b := by
    have : IsTrans (P.extremePoints ℝ) fun a b => l a < l b := ⟨fun _ _ _ h h' => h.trans h'⟩
    have : Std.Irrefl fun a b : P.extremePoints ℝ => l a < l b := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | _ v ih =>
    rcases hv.eq_or_lt with h | h
    · exact ⟨SlicingPoset.vertex l v, mem_slice_iff.2 (Or.inl ⟨rfl, h.symm⟩), .refl⟩
    · obtain ⟨x, hx, hxc⟩ := hne
      obtain ⟨w, hvw, hw⟩ := exists_adj_lt_level hP ⟨x, hx, hxc.trans_lt h⟩ (v := v) rfl
      rcases lt_or_ge (l w) c with h1 | h1
      · exact ⟨edge hvw.symm hw, mem_slice_iff.2 (Or.inr ⟨h1, h⟩), .refl⟩
      · obtain ⟨q, hq, hqw⟩ := ih w hw h1
        exact ⟨q, hq, hqw.tail ⟨hvw.symm, hw⟩⟩

/-- From a vertex on or below a level that meets the polytope there is an increasing path to an
element that meets the level. -/
theorem exists_slice_above (hP : IsPolytope P) (hne : {x ∈ P | l x = c}.Nonempty)
    (v : P.extremePoints ℝ) (hv : l v ≤ c) :
    ∃ q ∈ slice P l c, IncreasingPath P l v q.lower := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hwf : WellFounded fun a b : P.extremePoints ℝ => l b < l a := by
    have : IsTrans (P.extremePoints ℝ) fun a b => l b < l a := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl fun a b : P.extremePoints ℝ => l b < l a := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | _ v ih =>
    rcases hv.eq_or_lt with h | h
    · exact ⟨SlicingPoset.vertex l v, mem_slice_iff.2 (Or.inl ⟨rfl, h⟩), .refl⟩
    · obtain ⟨x, hx, hxc⟩ := hne
      obtain ⟨w, hvw, hw⟩ := exists_adj_gt hP ⟨x, hx, h.trans_eq hxc.symm⟩ (v := v) rfl
      rcases lt_or_ge c (l w) with h1 | h1
      · exact ⟨edge hvw hw, mem_slice_iff.2 (Or.inr ⟨h, h1⟩), .refl⟩
      · obtain ⟨q, hq, hqw⟩ := ih w hw h1
        exact ⟨q, hq, hqw.head ⟨hvw, hw⟩⟩

/-- **Sections are maximal antichains** (arXiv:2412.12419, Theorem 1.2). If the hyperplane
`{x | l x = c}` meets the polytope `P`, then the vertices and edges of `P` whose relative interiors
meet the hyperplane form a maximal antichain of the slicing poset of `P` for `l`. -/
theorem isMaxAntichain_slice (hP : IsPolytope P) (hne : {x ∈ P | l x = c}.Nonempty) :
    IsMaxAntichain (· ≤ ·) (slice P l c) := by
  refine ⟨isAntichain_slice P l c, fun t ht hst => hst.antisymm fun p hp => ?_⟩
  by_contra hpc
  rcases le_or_gt c (l p.lower) with h | h
  · obtain ⟨q, hq, hqp⟩ := exists_slice_below hP hne p.lower h
    exact ht (hst hq) hp (fun h' => hpc (h' ▸ hq)) (Or.inr hqp)
  · have h1 : l p.upper ≤ c := by
      by_contra! h1
      exact hpc (mem_slice_iff.2 (Or.inr ⟨h, h1⟩))
    obtain ⟨q, hq, hqp⟩ := exists_slice_above hP hne p.upper h1
    exact ht hp (hst hq) (fun h' => hpc (h' ▸ hq)) (Or.inr hqp)

/-- The number of vertices and edges whose relative interiors meet a hyperplane is the number of
vertices of the section. -/
theorem ncard_slice (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    (slice P l c).ncard = ({x ∈ P | l x = c}.extremePoints ℝ).ncard := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hfin' : Finite (SlicingPoset P l) := inferInstanceAs (Finite {p : _ × _ // _})
  rw [ncard_extremePoints_section hP, cutNumber]
  have h1 : slice P l c = {p | p.lower = p.upper ∧ l p.lower = c} ∪
      {p | l p.lower < c ∧ c < l p.upper} := by
    ext p
    exact mem_slice_iff
  rw [h1, ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1
    · refine ncard_congr (fun p _ => p.lower) (fun p hp => hp.2)
        (fun p q hp hq h => SlicingPoset.ext h (hp.1.symm.trans (h.trans hq.1)))
        fun v hv => ⟨SlicingPoset.vertex l v, ⟨rfl, hv⟩, rfl⟩
    · refine ncard_congr (fun p _ => p.1) (fun p hp => ⟨?_, hp⟩) (fun p q _ _ h => Subtype.ext h)
        fun q hq => ⟨edge hq.1 (hq.2.1.trans hq.2.2), hq.2, rfl⟩
      refine (p.2.resolve_left fun h => ?_).1
      have h2 : l p.lower < l p.upper := hp.1.trans hp.2
      rw [show p.lower = p.upper from h] at h2
      exact lt_irrefl _ h2
  · rw [disjoint_left]
    exact fun p h h' => h'.1.ne h.2

/-- **Sections are maximal antichains**, in the form of arXiv:2412.12419, Theorem 1.2: for every
functional there is a partial order on the set of the vertices and of the edges on which the
functional is not constant, such that for every level that meets the polytope the elements whose
relative interiors meet the level form a maximal antichain. -/
theorem exists_partialOrder_isMaxAntichain (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) :
    ∃ r : PartialOrder (SlicingPoset P l), ∀ c, {x ∈ P | l x = c}.Nonempty →
      IsMaxAntichain r.le {p : SlicingPoset P l | (p.cell ∩ {x | l x = c}).Nonempty} :=
  ⟨inferInstance, fun _ hne => isMaxAntichain_slice hP hne⟩

/-- **Closed edges.** If a vertex `v` lies on a level and the polytope has a point with a larger
value, then `v` is smaller than an edge of `P` with the lower end `v`. The closed edge meets the
level in `v`. -/
theorem exists_vertex_lt_edge (hP : IsPolytope P) {v : P.extremePoints ℝ} (h : ∃ x ∈ P, l v < l x) :
    ∃ p : SlicingPoset P l, SlicingPoset.vertex l v < p ∧ p.lower ≠ p.upper ∧
      (v : E) ∈ segment ℝ (p.lower : E) p.upper := by
  obtain ⟨w, hvw, hw⟩ := exists_adj_gt hP h rfl
  refine ⟨edge hvw hw, lt_of_le_of_ne (Or.inr .refl) fun h' => ?_, hvw.1, left_mem_segment ℝ _ _⟩
  exact hvw.1 (congrArg upper h')

end TopComb.HyperplaneSections

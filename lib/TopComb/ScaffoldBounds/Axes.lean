module

public import TopComb.ScaffoldBounds.Rows

/-!
# Component computation by a graph on the coordinate axes

A pair of directions is an edge at `q` when some minimum below `q` is strictly lower
in both coordinates. A loop records a vertex and supplies a representative minimum.
A stack search in this graph suffices to choose all the incoming relations of a row.
-/

@[expose] public section

open CategoryTheory Finset

namespace TopComb.InitialScaffold.Grid

variable {d : ℕ} {Q : Set (Point d)} {q : Q}

/-- A table of witnesses for the edges, including loops. -/
abbrev Table (d : ℕ) := Fin d → Fin d → Option (Point d)

/-- A minimum witnesses the two deficits indicated by the indices. -/
def Below (M : Finset (Point d)) (p : Point d) (i j : Fin d) (m : Point d) : Prop :=
  m ∈ M ∧ m ≤ p ∧ m i < p i ∧ m j < p j

/-- The table stores one witness if there is one, and `none` otherwise. -/
structure Valid (M : Finset (Point d)) (p : Point d) (W : Table d) : Prop where
  sound : ∀ i j m, W i j = some m → Below M p i j m
  complete : ∀ i j m, Below M p i j m → (W i j).isSome

/-- The active axes. -/
def axes (W : Table d) := univ.filter fun i => (W i i).isSome

/-- Adjacency lists of the coordinate graph. -/
noncomputable def adj (W : Table d) (i : Fin d) :=
  (univ.filter fun j => (W i j).isSome).toList

/-- Pick the minimum stored on a loop. Only active axes are read. -/
def pointOf (W : Table d) (i : Fin d) := (W i i).getD 0

/-- Compute the incoming strict relations for one candidate. -/
noncomputable def readRow (W : Table d) : Finset (Point d) × ℕ :=
  let t := Search.scan (adj W) (axes W) (axes W).toList
  (t.1.image (pointOf W), t.2)

theorem readRow_cost (W : Table d) : (readRow W).2 ≤ 2 * d + d * d := by
  have ha : #(axes W) ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hc : Search.weight (adj W) (axes W) ≤ #(axes W) * d := by
    rw [← Nat.nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i _ => ?_
    rw [adj, length_toList]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine (Search.scan_cost (adj W) (axes W) _).trans ?_
  rw [length_toList]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) (hc.trans (Nat.mul_le_mul_right _ ha))

/-- The tag is determined by any point lowering the given coordinate. -/
noncomputable def axisTag (q : Q) (i : Fin d) : Option (Components q) := by
  classical
  exact if h : ∃ z : Set.Iio q, z.val.val i < q.val i then some (component h.choose) else none

theorem axisTag_eq (hQ : Q.OrdConnected) (x : Set.Iio q) (i : Fin d)
    (h : x.val.val i < q.val i) : axisTag q i = some (component x) := by
  classical
  have he : ∃ z : Set.Iio q, z.val.val i < q.val i := ⟨x, h⟩
  rw [axisTag, dite_eq_left he]
  exact congrArg some (component_shared hQ he.choose_spec h)

namespace Valid

variable {W : Table d} (v : Valid (minima Q) q.val W)

include v in
theorem edge (x : Set.Iio q) (i j : Fin d)
    (hi : x.val.val i < q.val i) (hj : x.val.val j < q.val j) : (W i j).isSome := by
  obtain ⟨m, hm, hl⟩ := exists_min_le x.val
  have hl' : m.val ≤ x.val.val := hl
  exact v.complete i j _ ⟨(mem_minima_iff _).mpr hm, le_trans hl' x.property.le,
    lt_of_le_of_lt (hl' i) hi, lt_of_le_of_lt (hl' j) hj⟩

include v in
theorem active (x : Set.Iio q) (i : Fin d) (hi : x.val.val i < q.val i) :
    i ∈ axes W := mem_filter.mpr ⟨mem_univ _, v.edge x i i hi hi⟩

include v in
theorem loop (i : Fin d) (hi : i ∈ axes W) :
    ∃ x : Set.Iio q, x.val.val = pointOf W i ∧ IsMin x.val ∧ x.val.val i < q.val i := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
  obtain ⟨hmin, hl, hx, -⟩ := v.sound i i _ hm
  let a : Q := ⟨m, (mem_minima.mp hmin).1⟩
  have ha : a < q := Pi.lt_def.mpr ⟨hl, i, hx⟩
  exact ⟨⟨a, ha⟩, by rw [pointOf, hm]; rfl, (mem_minima_iff _).mp hmin, hx⟩

include v in
theorem labels (hQ : Q.OrdConnected) : Search.Labels (adj W) (axes W) (axisTag q) := by
  constructor
  · intro i _ j hj _
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (mem_filter.mp (mem_toList.mp hj)).2
    obtain ⟨hmin, hl, hi, hj⟩ := v.sound i j _ hm
    let x : Set.Iio q := ⟨⟨m, (mem_minima.mp hmin).1⟩, Pi.lt_def.mpr ⟨hl, i, hi⟩⟩
    exact (axisTag_eq hQ x i hi).trans (axisTag_eq hQ x j hj).symm
  · intro p hp i hi j hj he hpi
    obtain ⟨x, -, -, hx⟩ := v.loop i hi
    obtain ⟨y, -, -, hy⟩ := v.loop j hj
    rw [axisTag_eq hQ x i hx, axisTag_eq hQ y j hy] at he
    let g (z : Set.Iio q) := ∃ k, z.val.val k < q.val k ∧ p k
    have hg (z : Set.Iio q) (k : Fin d) (hk : z.val.val k < q.val k) (hz : g z) : p k := by
      obtain ⟨a, ha, hpa⟩ := hz
      exact hp a (v.active z _ ha) hpa k
        (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, v.edge z a k ha hk⟩)) (v.active z _ hk)
    have step {z w : Set.Iio q} (hzw : z ≤ w) : g z = g w := by
      have hl (k) := (show z.val.val ≤ w.val.val from hzw) k
      apply propext
      constructor
      · intro hz
        obtain ⟨k, hk⟩ := exists_deficit w
        exact ⟨k, hk, hg z _ (lt_of_le_of_lt (hl k) hk) hz⟩
      · rintro ⟨k, hk, hpk⟩
        exact ⟨k, lt_of_le_of_lt (hl k) hk, hpk⟩
    exact hg y j hy ((eq_of_component_eq g step (Option.some.inj he)).mp ⟨i, hx, hpi⟩)

include v in
theorem sources (hQ : Q.OrdConnected) :
    Sources (Subtype.val : Q → Point d) q (readRow W).1 := by
  apply Sources.of_selected Subtype.val_injective ((v.labels hQ).selected (axes W).toList)
  · intro i hi _
    obtain ⟨x, hx, hm, hl⟩ := v.loop i hi
    exact ⟨x, hx, hm, axisTag_eq hQ x _ hl⟩
  · intro A
    obtain ⟨x, rfl⟩ := Quotient.exists_rep A
    obtain ⟨i, hi⟩ := exists_deficit x
    have ha := v.active x i hi
    exact ⟨i, ha, mem_toList.mpr ha, axisTag_eq hQ x i hi⟩

end Valid

end TopComb.InitialScaffold.Grid

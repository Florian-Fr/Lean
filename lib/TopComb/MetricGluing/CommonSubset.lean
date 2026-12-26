module

public import TopComb.MetricGluing.DisjointUnion

/-!
# Gluing a family of spaces along a common subset

Let `X i` be a family of extended metric spaces and let `Φ i : Z → X i` be maps with
`edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z')`: the spaces contain isometric copies of one set.
Glue them along these copies, that is, identify `Φ i z` with `Φ j z` for all `i`, `j`, `z`
(`commonRel Φ`). The distances in each space do not change (`gluingEDist_commonRel_same`), and for
points `x`, `y` of different spaces the distance is the infimum of
`edist x (Φ i z) + edist (Φ j z) y` over all `z` (`gluingEDist_commonRel_of_ne`).

If `Z` is a point, then the spaces are joined at a point (`wedgeRel`), and
the distance of points in different spaces is the sum of their distances to the base points.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.1.2.
-/

@[expose] public section

open Set TauCeti
open scoped ENNReal

namespace TopComb.MetricGluing

variable {ι Z : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)] {Φ : ∀ i, Z → X i}
  {i j k : ι}

/-- The relation on the disjoint union of the spaces `X i` that identifies the points `Φ i z` and
`Φ j z` for all `i`, `j` and `z`. -/
def commonRel (Φ : ∀ i, Z → X i) (p q : DisjointUnion X) : Prop :=
  ∃ z i j, p = .mk i (Φ i z) ∧ q = .mk j (Φ j z)

omit [∀ i, PseudoEMetricSpace (X i)] in
theorem commonRel_mk (Φ : ∀ i, Z → X i) (i j : ι) (z : Z) :
    commonRel Φ (.mk i (Φ i z)) (.mk j (Φ j z)) := ⟨z, i, j, rfl, rfl⟩

/-- The infimum of the lengths of the paths from `x` to `y` through one point of the common subset.
-/
private noncomputable def through (Φ : ∀ i, Z → X i) (x : X i) (y : X j) : ℝ≥0∞ :=
  ⨅ z, edist x (Φ i z) + edist (Φ j z) y

private theorem triangle_aux {a b c d e : ℝ≥0∞} (h : e ≤ b + c) : a + e + d ≤ a + b + (c + d) := by
  rw [add_assoc, add_assoc, ← add_assoc b]
  gcongr

private theorem through_triangle (hΦ : ∀ i j z z', edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z'))
    (x : X i) (y : X j) (w : X k) : through Φ x w ≤ through Φ x y + through Φ y w := by
  simp only [through, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun z' z => iInf_le_of_le z' ?_
  calc edist x (Φ i z') + edist (Φ k z') w
      ≤ edist x (Φ i z) + edist (Φ i z) (Φ i z') + edist (Φ k z') w := by
        gcongr
        exact edist_triangle _ _ _
    _ ≤ _ := triangle_aux (by rw [hΦ i j]; exact edist_triangle _ _ _)

private theorem edist_le_through (x y : X i) : edist x y ≤ through Φ x y :=
  le_iInf fun _ => edist_triangle _ _ _

private theorem through_le_edist_add (x x' : X i) (y : X j) :
    through Φ x y ≤ edist x x' + through Φ x' y := by
  simp only [through, ENNReal.add_iInf]
  refine iInf_mono fun z => ?_
  rw [← add_assoc]
  gcongr
  exact edist_triangle _ _ _

private theorem through_comm (x : X i) (y : X j) : through Φ x y = through Φ y x := by
  simp only [through, edist_comm x, edist_comm _ y, add_comm]

open scoped Classical in
/-- The distance in the glued space. -/
private noncomputable def commonEDist (Φ : ∀ i, Z → X i) (p q : DisjointUnion X) : ℝ≥0∞ :=
  if p.1 = q.1 then edist p q else through Φ p.2 q.2

private theorem commonEDist_same (x y : X i) :
    commonEDist Φ (.mk i x) (.mk i y) = edist x y :=
  (ite_eq_left rfl).trans (DisjointUnion.edist_mk i x y)

private theorem commonEDist_of_ne (h : i ≠ j) (x : X i) (y : X j) :
    commonEDist Φ (.mk i x) (.mk j y) = through Φ x y := ite_eq_right h

private theorem commonEDist_le_gluingEDist
    (hΦ : ∀ i j z z', edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z')) (p q : DisjointUnion X) :
    commonEDist Φ p q ≤ gluingEDist (commonRel Φ) p q := by
  have hcomm (p q : DisjointUnion X) : commonEDist Φ p q = commonEDist Φ q p := by
    induction p with | _ i x => ?_
    induction q with | _ j y => ?_
    rcases eq_or_ne i j with rfl | h
    · rw [commonEDist_same, commonEDist_same, edist_comm]
    · rw [commonEDist_of_ne h, commonEDist_of_ne h.symm, through_comm]
  refine le_gluingEDist (fun p => ?_) hcomm (fun p q s => ?_) (fun p q => ?_) (fun p q h => ?_) p q
  · induction p with | _ i x => rw [commonEDist_same, edist_self]
  · induction p with | _ i x => ?_
    induction q with | _ j y => ?_
    induction s with | _ k w => ?_
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i k with rfl | hik
      · simp only [commonEDist_same]
        exact edist_triangle _ _ _
      · rw [commonEDist_same, commonEDist_of_ne hik, commonEDist_of_ne hik]
        exact through_le_edist_add x y w
    · rcases eq_or_ne j k with rfl | hjk
      · rw [commonEDist_same, commonEDist_of_ne hij, commonEDist_of_ne hij, through_comm,
          through_comm x, add_comm, edist_comm]
        exact through_le_edist_add w y x
      · rw [commonEDist_of_ne hij, commonEDist_of_ne hjk]
        refine le_trans ?_ (through_triangle hΦ x y w)
        rcases eq_or_ne i k with rfl | hik
        · rw [commonEDist_same]
          exact edist_le_through x w
        · rw [commonEDist_of_ne hik]
  · induction p with | _ i x => ?_
    induction q with | _ j y => ?_
    rcases eq_or_ne i j with rfl | h
    · rw [commonEDist_same, DisjointUnion.edist_mk]
    · rw [DisjointUnion.edist_mk_of_ne h]
      exact le_top
  · obtain ⟨z, i, j, rfl, rfl⟩ := h
    rcases eq_or_ne i j with rfl | h
    · rw [commonEDist_same, edist_self]
    · rw [commonEDist_of_ne h]
      exact nonpos_iff_eq_zero.1 (iInf_le_of_le z (by simp))

/-- **Gluing along isometric subsets**, distances in one space: these do not change. -/
theorem gluingEDist_commonRel_same
    (hΦ : ∀ i j z z', edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z')) (x y : X i) :
    gluingEDist (commonRel Φ) (.mk i x) (.mk i y) = edist x y :=
  le_antisymm ((gluingEDist_le_edist _ _ _).trans_eq (DisjointUnion.edist_mk i x y))
    ((commonEDist_same x y).ge.trans (commonEDist_le_gluingEDist hΦ _ _))

/-- **Gluing along isometric subsets**, distances between different spaces: the infimum of the
lengths of the ways through one point of the common subset. -/
theorem gluingEDist_commonRel_of_ne
    (hΦ : ∀ i j z z', edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z')) (h : i ≠ j) (x : X i)
    (y : X j) : gluingEDist (commonRel Φ) (.mk i x) (.mk j y) =
      ⨅ z, edist x (Φ i z) + edist (Φ j z) y := by
  refine le_antisymm (le_iInf fun z => ?_)
    ((commonEDist_of_ne h x y).ge.trans (commonEDist_le_gluingEDist hΦ _ _))
  refine (gluingEDist_triangle _ _ (.mk i (Φ i z)) _).trans (add_le_add ?_ ?_)
  · exact (gluingEDist_le_edist _ _ _).trans_eq (DisjointUnion.edist_mk i _ _)
  · rw [gluingEDist_congr_left (gluingEDist_eq_zero_of_rel (commonRel_mk Φ i j z))]
    exact (gluingEDist_le_edist _ _ _).trans_eq (DisjointUnion.edist_mk j _ _)

/-- The spaces embed isometrically into the space that is obtained by gluing along isometric
subsets. -/
theorem isometry_mk_commonRel
    (hΦ : ∀ i j z z', edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z')) (i : ι) :
    Isometry fun x : X i => MetricQuotient.mk (commonRel Φ) (.mk i x) := fun x y => by
  rw [MetricQuotient.edist_mk, gluingEDist_commonRel_same hΦ]

/-! ### Joining spaces at a point -/

/-- The relation on the disjoint union of the spaces `X i` that identifies the base points `a i`. -/
def wedgeRel (a : ∀ i, X i) : DisjointUnion X → DisjointUnion X → Prop :=
  commonRel (Z := Unit) fun i _ => a i

omit [∀ i, PseudoEMetricSpace (X i)] in
theorem wedgeRel_mk (a : ∀ i, X i) (i j : ι) : wedgeRel a (.mk i (a i)) (.mk j (a j)) :=
  commonRel_mk (Z := Unit) (fun i _ => a i) i j ()

theorem gluingEDist_wedgeRel_same (a : ∀ i, X i) (x y : X i) :
    gluingEDist (wedgeRel a) (.mk i x) (.mk i y) = edist x y :=
  gluingEDist_commonRel_same (by simp) x y

theorem gluingEDist_wedgeRel_of_ne (a : ∀ i, X i) (h : i ≠ j) (x : X i) (y : X j) :
    gluingEDist (wedgeRel a) (.mk i x) (.mk j y) = edist x (a i) + edist (a j) y :=
  (gluingEDist_commonRel_of_ne (by simp) h x y).trans (iInf_const)

/-- The distance from the common point. -/
theorem gluingEDist_wedgeRel_base (a : ∀ i, X i) (i j : ι) (y : X j) :
    gluingEDist (wedgeRel a) (.mk i (a i)) (.mk j y) = edist (a j) y := by
  rw [gluingEDist_congr_left (gluingEDist_eq_zero_of_rel (wedgeRel_mk a i j)),
    gluingEDist_wedgeRel_same]

end TopComb.MetricGluing

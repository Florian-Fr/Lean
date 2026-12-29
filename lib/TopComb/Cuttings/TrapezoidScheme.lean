module

public import TopComb.Cuttings.TrapezoidCriterion
public import TopComb.Cuttings.RegionScheme
public import TopComb.Cuttings.SimplexRefinement

@[expose] public section

/-!
# The sampling theorem for lines and trapezoids

For a finite family of lines the vertical decompositions of all subfamilies form a decomposition
scheme. The conflict list `I(Δ)` of a trapezoid consists of the lines that meet its interior, and
the defining set `D(Δ)` of the lines that touch it, that is, meet it but not its interior.

General position means here that different pairs of lines cross at different abscissas and that all
lines cross. This excludes parallel lines, three lines with a common point and also two vertices on
a vertical line. The last condition is needed for (C0) and (C1): a line through a point of a
vertical side can otherwise touch a trapezoid by chance.

## Main definitions

* `DistinctCrossings l`: the condition on the lines.
* `touchingLines l Δ`: the defining set `D(Δ)`.
* `lineConflicts l Δ`: the conflict list `I(Δ)`.
* `trapezoidScheme l hl`: **the scheme of the vertical decompositions**.

## Main results

* `mem_lineDecomposition_of_touchingLines_subset`: **condition (C2)**, for arbitrary lines.
* `touchingLines_subset`, `disjoint_lineConflicts`: condition (C1).
* `card_touchingLines_le`, `ncard_touchingLines_eq_le`: **condition (C0)**: `|D(Δ)| ≤ 4`, and at
  most `23` trapezoids have a given defining set.
* `mem_touchingLines_iff_exists_extremePoint`: if `Δ` has a vertex, then `D(Δ)` consists of the
  lines through a vertex of `Δ`.
* `trapezoidScheme_sizeAtMost`: condition (C3).
* `bernoulliMean_card_trapezoids_le`: **trapezoids with large excess are rare**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Proposition 6.5.2 and pp. 156–159.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets TopComb.FiniteSample
open scoped Nat

namespace TopComb.Cuttings

variable {ι : Type*} {l : ι → ℝ × ℝ} {S S' : Finset ι} {Δ : Set (ℝ × ℝ)} {L R : Option ℝ}
  {g h : Option ι} {p : ℝ × ℝ}

/-- **Lines whose crossings have different abscissas**: the slopes are different, and different
pairs of lines cross at different abscissas. -/
def DistinctCrossings (l : ι → ℝ × ℝ) : Prop :=
  Function.Injective (fun i => (l i).1) ∧ ∀ i j i' j', i ≠ j → i' ≠ j' → ∀ x,
    lineHeight (l i) x = lineHeight (l j) x → lineHeight (l i') x = lineHeight (l j') x →
      (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')

theorem DistinctCrossings.injective (hl : DistinctCrossings l) : Function.Injective l :=
  fun _ _ h => hl.1 (congrArg Prod.fst h)

/-- Lines with different abscissas of the crossings are in general position. -/
theorem DistinctCrossings.linesInGeneralPosition (hl : DistinctCrossings l) :
    LinesInGeneralPosition l := by
  refine ⟨hl.1, fun i j k hij hik hjk x h1 h2 => ?_⟩
  rcases hl.2 i j i k hij hik x h1 h2 with ⟨-, h⟩ | ⟨h, -⟩
  exacts [hjk h, hik h]

/-- The line `l i` as a set of points. -/
def lineSet (l : ι → ℝ × ℝ) (i : ι) : Set (ℝ × ℝ) := {p | lineHeight (l i) p.1 = p.2}

open scoped Classical in
/-- **The defining set** `D(Δ)`: the lines that meet `Δ`, but not the interior of `Δ`. -/
def touchingLines [Fintype ι] (l : ι → ℝ × ℝ) (Δ : Set (ℝ × ℝ)) : Finset ι :=
  {i | (lineSet l i ∩ Δ).Nonempty ∧ ¬ (lineSet l i ∩ interior Δ).Nonempty}

/-- **The conflict list** `I(Δ)`: the lines that meet the interior of `Δ`. -/
def lineConflicts [Fintype ι] (l : ι → ℝ × ℝ) (Δ : Set (ℝ × ℝ)) : Finset ι :=
  meetingInterior (lineSet l) Finset.univ Δ

section Finite

variable [Fintype ι]

theorem mem_touchingLines {i : ι} : i ∈ touchingLines l Δ ↔
    (∃ p ∈ Δ, lineHeight (l i) p.1 = p.2) ∧ ∀ q ∈ interior Δ, lineHeight (l i) q.1 ≠ q.2 := by
  classical
  unfold touchingLines
  rw [Finset.mem_filter_univ]
  refine and_congr ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩⟩ ?_
  exact ⟨fun h q hq h' => h ⟨q, h', hq⟩, fun h ⟨q, h', hq⟩ => h q hq h'⟩

theorem mem_lineConflicts {i : ι} : i ∈ lineConflicts l Δ ↔
    ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2 := by
  rw [lineConflicts, mem_meetingInterior]
  exact ⟨fun ⟨_, p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ => ⟨Finset.mem_univ i, p, h2, h1⟩⟩

/-- The lines of the lower and the upper side touch the trapezoid. -/
theorem IsTrapezoidOf.mem_touchingLines_of_side (T : IsTrapezoidOf l S Δ L R g h) {i : ι}
    (hi : i ∈ g ∨ i ∈ h) : i ∈ touchingLines l Δ := by
  obtain ⟨x, hx⟩ := T.exists_mem_between
  exact mem_touchingLines.2 ⟨⟨_, T.side_mem hi (.inl hx), rfl⟩, T.lineHeight_ne (T.mem_of_side hi)⟩

/-- **Condition (C2)** (J. Matoušek, *Lectures on Discrete Geometry*, p. 158), for arbitrary lines:
a trapezoid of the vertical decomposition for some set of lines is present for every set `S` of
lines that contains its defining set and no line of its conflict list. -/
theorem mem_lineDecomposition_of_touchingLines_subset (hΔ : Δ ∈ lineDecomposition l S')
    (h1 : touchingLines l Δ ⊆ S) (h2 : Disjoint (lineConflicts l Δ) S) :
    Δ ∈ lineDecomposition l S := by
  obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
  refine IsTrapezoidOf.mem_lineDecomposition (L := L) (R := R) (g := g) (h := h)
    ⟨fun i hi => h1 (T.mem_touchingLines_of_side (.inl hi)),
      fun i hi => h1 (T.mem_touchingLines_of_side (.inr hi)), T.eq_trapezoid, T.nonempty, T.lt,
      fun c hc => ?_, fun i hi p hp h3 => ?_⟩
  · obtain ⟨i, hi, j, hj, hij, h3⟩ := T.exists_vertex c hc
    refine ⟨i, hi, j, h1 (mem_touchingLines.2 ⟨⟨_, T.side_mem hi (.inr hc), h3.symm⟩,
      T.lineHeight_ne hj⟩), hij, h3⟩
  · rw [← T.interior_eq] at hp
    exact Finset.disjoint_left.1 h2 (mem_lineConflicts.2 ⟨p, hp, h3⟩) hi

/-- **Condition (C1)**, second part: no line of the conflict list is present. -/
theorem disjoint_lineConflicts (hΔ : Δ ∈ lineDecomposition l S) :
    Disjoint (lineConflicts l Δ) S := by
  obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
  rw [Finset.disjoint_left]
  intro i hi hiS
  obtain ⟨p, hp, h1⟩ := mem_lineConflicts.1 hi
  exact T.lineHeight_ne hiS p hp h1

omit [Fintype ι] in
/-- **The vertices on the vertical sides**: for each vertical side at `c` there is a line `j ∈ S`
such that every line through a point of the trapezoid with the abscissa `c` on the lower or the
upper side is the line of this side or the line `j`. -/
private theorem exists_vertex_line (hl : DistinctCrossings l) (T : IsTrapezoidOf l S Δ L R g h)
    {c : ℝ} (hc : c ∈ L ∨ c ∈ R) : ∃ j ∈ S, ∀ i k, (i ∈ g ∨ i ∈ h) →
      lineHeight (l k) c = lineHeight (l i) c → k ∈ g ∨ k ∈ h ∨ k = j := by
  obtain ⟨i', hi', j, hj, hij, h1⟩ := T.exists_vertex c hc
  refine ⟨j, hj, fun i k hi h2 => ?_⟩
  by_cases hki : k = i
  · subst hki
    rcases hi with hi | hi
    exacts [.inl hi, .inr (.inl hi)]
  · rcases hl.2 k i i' j hki (fun h => hij (congrArg l h)) c h2 h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases hi' with hi' | hi'
      exacts [.inl hi', .inr (.inl hi')]
    · exact .inr (.inr rfl)

/-- The lines that touch a trapezoid: the lines of the lower and the upper side, and one line for
each vertical side. -/
private theorem exists_touching [Nonempty ι] (hl : DistinctCrossings l)
    (T : IsTrapezoidOf l S Δ L R g h) :
    ∃ f : ℝ → ι, (∀ c, c ∈ L ∨ c ∈ R → f c ∈ S) ∧ ∀ k ∈ touchingLines l Δ,
      k ∈ g ∨ k ∈ h ∨ ∃ c, (c ∈ L ∨ c ∈ R) ∧ k = f c := by
  choose! f hf hf' using fun c hc => exists_vertex_line hl T (c := c) hc
  refine ⟨f, hf, fun k hk => ?_⟩
  obtain ⟨⟨p, hp, hpk⟩, hk⟩ := mem_touchingLines.1 hk
  obtain ⟨i, hi, h1⟩ := T.exists_side hk hp hpk
  rcases T.fst_mem hp with h2 | h2
  · have h3 := hl.injective (T.eq_of_mem_between hk h2 hi (hpk.trans h1.symm))
    subst h3
    rcases hi with hi | hi
    exacts [.inl hi, .inr (.inl hi)]
  · rcases hf' p.1 h2 i k hi (hpk.trans h1.symm) with h3 | h3 | h3
    exacts [.inl h3, .inr (.inl h3), .inr (.inr ⟨p.1, h2, h3⟩)]

/-- **Condition (C1)**, first part: for lines whose crossings have different abscissas the defining
set of a trapezoid is present. -/
theorem touchingLines_subset (hl : DistinctCrossings l) (hΔ : Δ ∈ lineDecomposition l S) :
    touchingLines l Δ ⊆ S := by
  obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
  intro k hk
  have : Nonempty ι := ⟨k⟩
  obtain ⟨f, hf, h1⟩ := exists_touching hl T
  rcases h1 k hk with h2 | h2 | ⟨c, hc, rfl⟩
  exacts [T.mem_lower k h2, T.mem_upper k h2, hf c hc]

/-- **Condition (C0)**: at most four lines touch a trapezoid. -/
theorem card_touchingLines_le (hl : DistinctCrossings l) (hΔ : Δ ∈ lineDecomposition l S) :
    (touchingLines l Δ).card ≤ 4 := by
  classical
  rcases (touchingLines l Δ).eq_empty_or_nonempty with h0 | ⟨k₀, -⟩
  · simp [h0]
  have : Nonempty ι := ⟨k₀⟩
  obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
  obtain ⟨f, -, h1⟩ := exists_touching hl T
  have h2 : touchingLines l Δ ⊆
      (g.toFinset ∪ h.toFinset) ∪ (L.toFinset.image f ∪ R.toFinset.image f) := by
    intro k hk
    simp only [Finset.mem_union, Option.mem_toFinset, Finset.mem_image]
    rcases h1 k hk with h2 | h2 | ⟨c, hc | hc, rfl⟩
    exacts [.inl (.inl h2), .inl (.inr h2), .inr (.inl ⟨c, hc, rfl⟩), .inr (.inr ⟨c, hc, rfl⟩)]
  have h3 : ∀ {α : Type _} (o : Option α), o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  have h3' : ∀ o : Option ℝ, (o.toFinset.image f).card ≤ 1 := fun o =>
    Finset.card_image_le.trans (by cases o <;> simp)
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans ?_)
  have h4 := Finset.card_union_le g.toFinset h.toFinset
  have h5 := Finset.card_union_le (L.toFinset.image f) (R.toFinset.image f)
  have h6 := h3 g
  have h7 := h3 h
  have h8 := h3' L
  have h9 := h3' R
  omega

/-- **The defining set in terms of the vertices** (J. Matoušek, *Lectures on Discrete Geometry*,
p. 157): if a trapezoid has a vertex, then its defining set consists of the lines through at least
one of its vertices. A half-plane has no vertex; its defining set consists of the boundary line. -/
theorem mem_touchingLines_iff_exists_extremePoint (hl : DistinctCrossings l)
    (hΔ : Δ ∈ lineDecomposition l S) (hv : (Δ.extremePoints ℝ).Nonempty) {k : ι} :
    k ∈ touchingLines l Δ ↔ ∃ p ∈ Δ.extremePoints ℝ, lineHeight (l k) p.1 = p.2 := by
  obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
  constructor
  · intro hk
    obtain ⟨⟨p, hp, hpk⟩, hk⟩ := mem_touchingLines.1 hk
    obtain ⟨i, hi, h1⟩ := T.exists_side hk hp hpk
    rcases T.fst_mem hp with h2 | h2
    · obtain ⟨q, hq⟩ := hv
      have h3 := T.eq_of_mem_between hk h2 hi (hpk.trans h1.symm)
      exact ⟨(q.1, lineHeight (l i) q.1), T.mem_extremePoints_iff.2
        ⟨(T.mem_extremePoints_iff.1 hq).1, i, hi, rfl⟩, by rw [h3]⟩
    · exact ⟨p, T.mem_extremePoints_iff.2 ⟨h2, i, hi, h1⟩, hpk⟩
  · rintro ⟨p, hp, hpk⟩
    obtain ⟨hc, i, hi, h1⟩ := T.mem_extremePoints_iff.1 hp
    obtain ⟨j, hj, h2⟩ := exists_vertex_line hl T hc
    refine mem_touchingLines.2 ⟨⟨p, hp.1, hpk⟩, T.lineHeight_ne ?_⟩
    rcases h2 i k hi (hpk.trans h1.symm) with h3 | h3 | rfl
    exacts [T.mem_lower k h3, T.mem_upper k h3, hj]

/-- **Condition (C0)**, second part: at most `23` trapezoids have the same defining set. -/
theorem ncard_touchingLines_eq_le (hl : DistinctCrossings l) (D : Finset ι) :
    {Δ | (∃ S, Δ ∈ lineDecomposition l S) ∧ touchingLines l Δ = D}.ncard ≤ 23 := by
  rcases Set.eq_empty_or_nonempty {Δ | (∃ S, Δ ∈ lineDecomposition l S) ∧ touchingLines l Δ = D}
    with h1 | ⟨Δ₀, ⟨S₀, h2⟩, h3⟩
  · rw [h1, Set.ncard_empty]
    exact Nat.zero_le _
  have h4 : D.card ≤ 4 := h3 ▸ card_touchingLines_le hl h2
  have h5 : {Δ | (∃ S, Δ ∈ lineDecomposition l S) ∧ touchingLines l Δ = D} ⊆
      lineDecomposition l D := by
    rintro Δ ⟨⟨S, hS⟩, rfl⟩
    refine mem_lineDecomposition_of_touchingLines_subset hS subset_rfl ?_
    exact (disjoint_lineConflicts hS).mono_right (touchingLines_subset hl hS)
  refine (Set.ncard_le_ncard h5 (finite_lineDecomposition l D)).trans
    ((ncard_lineDecomposition_le hl.injective.injOn).trans ?_)
  have h6 := Nat.choose_le_choose 2 h4
  have h7 : Nat.choose 4 2 = 6 := rfl
  omega

/-! ### The scheme -/

/-- **The scheme of the vertical decompositions** of the subfamilies of a finite family of lines
whose crossings have different abscissas. -/
def trapezoidScheme (l : ι → ℝ × ℝ) (hl : DistinctCrossings l) :
    RegionScheme ι (Set (ℝ × ℝ)) where
  regions S := (finite_lineDecomposition l S).toFinset
  defining := touchingLines l
  conflict := lineConflicts l
  defining_subset h := touchingLines_subset hl ((Set.Finite.mem_toFinset _).1 h)
  disjoint_conflict h := disjoint_lineConflicts ((Set.Finite.mem_toFinset _).1 h)
  mem_regions h h1 h2 := (Set.Finite.mem_toFinset _).2
    (mem_lineDecomposition_of_touchingLines_subset ((Set.Finite.mem_toFinset _).1 h) h1 h2)

@[simp] theorem mem_trapezoidScheme_regions (hl : DistinctCrossings l) :
    Δ ∈ (trapezoidScheme l hl).regions S ↔ Δ ∈ lineDecomposition l S :=
  Set.Finite.mem_toFinset _

/-- Condition (C0) for the scheme. -/
theorem trapezoidScheme_definedByAtMost (hl : DistinctCrossings l) :
    (trapezoidScheme l hl).DefinedByAtMost 4 := fun _ _ hΔ =>
  card_touchingLines_le hl ((mem_trapezoidScheme_regions hl).1 hΔ)

/-- **Condition (C3)** for the scheme: `s` lines have at most `3/2 (s² + 1)` trapezoids. -/
theorem trapezoidScheme_sizeAtMost (hl : DistinctCrossings l) :
    (trapezoidScheme l hl).SizeAtMost (3 / 2) 2 := by
  intro S
  have h1 := ncard_lineDecomposition_le (hl.injective.injOn (s := (S : Set ι)))
  rw [Set.ncard_eq_toFinset_card _ (finite_lineDecomposition l S)] at h1
  have h2 : (((trapezoidScheme l hl).regions S).card : ℝ) ≤
      3 * (S.card.choose 2 : ℕ) + S.card + 1 := by exact_mod_cast h1
  rw [Nat.cast_choose_two] at h2
  nlinarith [sq_nonneg ((S.card : ℝ) - 1)]

/-- **Trapezoids with large excess are rare** (J. Matoušek, *Lectures on Discrete Geometry*,
Proposition 6.5.2). Let `n` lines be given whose crossings have different abscissas, let
`1 ≤ r ≤ n / 2` and `t ≥ 0`, and let `S` be a random sample in which each line occurs independently
with probability `r / n`. The expected number of the trapezoids in the vertical decomposition for
`S` whose interiors meet at least `t n / r` lines is at most `737280 · 2 ^ (-t) r²`. -/
theorem bernoulliMean_card_trapezoids_le (hl : DistinctCrossings l) {r t : ℝ} (hr : 1 ≤ r)
    (hrn : r ≤ Fintype.card ι / 2) (ht : 0 ≤ t) :
    bernoulliMean (r / Fintype.card ι) Finset.univ (fun S =>
      ({Δ ∈ lineDecomposition l S | t * (Fintype.card ι / r) ≤
        ((lineConflicts l Δ).card : ℝ)}.ncard : ℝ)) ≤ 737280 * (2 : ℝ) ^ (-t) * r ^ 2 := by
  classical
  have h1 := RegionScheme.bernoulliMean_card_conflict_le (trapezoidScheme_definedByAtMost hl)
    (trapezoidScheme_sizeAtMost hl) (V := Finset.univ) (t := t) hr hrn ht
  rw [Finset.card_univ] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · refine bernoulliMean_congr fun S _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 2
    ext Δ
    simp [trapezoidScheme]
  · have h2 : (4 ! : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h2]
    push_cast
    ring

end Finite

end TopComb.Cuttings

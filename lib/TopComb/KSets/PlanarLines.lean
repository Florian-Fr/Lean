module

public import TopComb.KSets.Duality
public import TopComb.KSets.HalvingGraph
import TopComb.OrderTypes.DeterminantForms
import TopComb.OrderTypes.PositiveFractionErdosSzekeres

/-!
# Halving edges as vertices of the middle level of lines

A line `y = a x + b` in the plane is given by the pair `(a, b)` of its slope and its intercept. It
is the dual line of the point `(a, -b)`. For finitely many lines `l i` the balance of a point is the
number of the lines above the point minus the number of the lines below it. A point in which exactly
two lines meet is a vertex of the middle level if and only if its balance is zero, and by duality
the vertices of the middle level are the halving edges of the dual points. This description is used
for the construction of sets with many halving edges: the lines are replaced by several lines that
are close to them, and the balance of a point near a vertex can be computed from the lines that are
close to this vertex.

## Main definitions

* `TopComb.KSets.lineHeight ℓ x`: the height of the line `ℓ` over the abscissa `x`.
* `TopComb.KSets.LinesInGeneralPosition l`: the slopes are different and no three lines have a
  common point.
* `TopComb.KSets.lineBalance l x y`: the number of the lines above `(x, y)` minus the number of the
  lines below `(x, y)`.
* `TopComb.KSets.MeetInMiddle l i j`: **the lines `l i` and `l j` meet in a point with as many lines
  above it as below it**.
* `TopComb.KSets.pointOfLine ℓ`: the point with the dual line `ℓ`.

## Main results

* `TopComb.KSets.linesInGeneralPosition_iff`: general position of lines and of the dual points.
* `TopComb.KSets.halvingGraph_adj_iff_meetInMiddle`: **halving edges of the dual points and vertices
  of the middle level**.
* `TopComb.KSets.ncard_meetInMiddle`: the pairs `(i, j)` of such lines count every halving edge
  twice.
* `TopComb.KSets.LinesInGeneralPosition.exists_meetInMiddle`: for an even number of lines every line
  contains a vertex of the middle level.
* `TopComb.KSets.eventually_lineBalance_eq_sum`: the balance near a balanced point of an arrangement
  after each line is replaced by `N` lines that converge to it.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
-/

@[expose] public section

noncomputable section

open Module Finset EuclideanSpace TopComb.Incidences TopComb.Vertical Filter Topology

namespace TopComb.KSets

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {ι κ : Type*}

/-! ### Lines as pairs of a slope and an intercept -/

/-- **The height of the line `y = a x + b`**, given by the pair `(a, b)`, over the abscissa `x`. -/
def lineHeight (ℓ : ℝ × ℝ) (x : ℝ) : ℝ := ℓ.1 * x + ℓ.2

/-- **Lines in general position**: the slopes are different, so any two of the lines meet, and no
three of the lines have a common point. The lines are not vertical, since they are given by slope
and intercept. -/
def LinesInGeneralPosition (l : ι → ℝ × ℝ) : Prop :=
  Function.Injective (fun i => (l i).1) ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x,
    lineHeight (l i) x = lineHeight (l j) x → lineHeight (l i) x ≠ lineHeight (l k) x

/-- **The balance of the point `(x, y)`** with respect to the lines `l i`: the number of the lines
above the point minus the number of the lines below the point. -/
def lineBalance [Fintype ι] (l : ι → ℝ × ℝ) (x y : ℝ) : ℤ :=
  ∑ k, (SignType.sign (lineHeight (l k) x - y) : ℤ)

/-- **The lines `l i` and `l j` meet in a point of the middle level**: they have different slopes,
and their common point has as many of the lines above it as below it. For lines in general position
the common point is a vertex of the arrangement. -/
def MeetInMiddle [Fintype ι] (l : ι → ℝ × ℝ) (i j : ι) : Prop :=
  (l i).1 ≠ (l j).1 ∧ ∃ x, lineHeight (l i) x = lineHeight (l j) x ∧
    lineBalance l x (lineHeight (l i) x) = 0

/-- The abscissa of the common point of two lines with different slopes. -/
def crossingAbscissa (ℓ ℓ' : ℝ × ℝ) : ℝ := (ℓ'.2 - ℓ.2) / (ℓ.1 - ℓ'.1)

theorem lineHeight_eq_iff {ℓ ℓ' : ℝ × ℝ} (h : ℓ.1 ≠ ℓ'.1) {x : ℝ} :
    lineHeight ℓ x = lineHeight ℓ' x ↔ x = crossingAbscissa ℓ ℓ' := by
  rw [crossingAbscissa, eq_div_iff (sub_ne_zero.2 h), lineHeight, lineHeight]
  constructor <;> intro h1 <;> linear_combination h1

theorem crossingAbscissa_comm (ℓ ℓ' : ℝ × ℝ) : crossingAbscissa ℓ ℓ' = crossingAbscissa ℓ' ℓ := by
  rw [crossingAbscissa, crossingAbscissa, ← neg_sub ℓ.2, ← neg_sub ℓ'.1, neg_div_neg_eq]

section Fintype

variable [Fintype ι] [Fintype κ] {l : ι → ℝ × ℝ} {i j : ι} {x y : ℝ}

theorem meetInMiddle_iff (h : (l i).1 ≠ (l j).1) : MeetInMiddle l i j ↔
    lineBalance l (crossingAbscissa (l i) (l j))
      (lineHeight (l i) (crossingAbscissa (l i) (l j))) = 0 := by
  refine ⟨?_, fun h1 => ⟨h, _, (lineHeight_eq_iff h).2 rfl, h1⟩⟩
  rintro ⟨-, x, h1, h2⟩
  rwa [← (lineHeight_eq_iff h).1 h1]

theorem MeetInMiddle.symm (h : MeetInMiddle l i j) : MeetInMiddle l j i := by
  obtain ⟨h1, x, h2, h3⟩ := h
  exact ⟨h1.symm, x, h2.symm, h2 ▸ h3⟩

theorem MeetInMiddle.ne (h : MeetInMiddle l i j) : i ≠ j := by
  rintro rfl
  exact h.1 rfl

/-- The balance is the number of the lines above minus the number of the lines below. -/
theorem lineBalance_eq_sub (l : ι → ℝ × ℝ) (x y : ℝ) : lineBalance l x y =
    ({k | y < lineHeight (l k) x}.ncard : ℤ) - {k | lineHeight (l k) x < y}.ncard := by
  classical
  have h1 : ∀ z : ℝ, ((SignType.sign z : SignType) : ℤ) =
      (if 0 < z then 1 else 0) - if z < 0 then 1 else 0 := fun z => by
    rcases lt_trichotomy z 0 with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  rw [lineBalance]
  simp only [h1, sum_sub_distrib, sum_boole, sub_pos, sub_neg]
  congr 2 <;> rw [← Set.ncard_coe_finset] <;> simp

theorem lineBalance_comp_equiv (e : κ ≃ ι) (l : ι → ℝ × ℝ) (x y : ℝ) :
    lineBalance (l ∘ e) x y = lineBalance l x y :=
  Equiv.sum_comp e fun k => (SignType.sign (lineHeight (l k) x - y) : ℤ)

theorem meetInMiddle_comp_equiv (e : κ ≃ ι) {i j : κ} :
    MeetInMiddle (l ∘ e) i j ↔ MeetInMiddle l (e i) (e j) := by
  simp only [MeetInMiddle, lineBalance_comp_equiv, Function.comp_apply]

/-- The number of the pairs `(i, j)` after a change of the indices. -/
theorem ncard_meetInMiddle_comp_equiv (e : κ ≃ ι) (l : ι → ℝ × ℝ) :
    {p : κ × κ | MeetInMiddle (l ∘ e) p.1 p.2}.ncard =
      {p : ι × ι | MeetInMiddle l p.1 p.2}.ncard := by
  rw [← Set.ncard_image_of_injective _ (e.prodCongr e).injective]
  congr 1
  ext p
  obtain ⟨q, rfl⟩ := (e.prodCongr e).surjective p
  rw [(e.prodCongr e).injective.mem_set_image]
  exact meetInMiddle_comp_equiv e

end Fintype

theorem LinesInGeneralPosition.comp_injective {l : ι → ℝ × ℝ} (hl : LinesInGeneralPosition l)
    {e : κ → ι} (he : Function.Injective e) : LinesInGeneralPosition (l ∘ e) :=
  ⟨hl.1.comp he, fun _ _ _ hij hik hjk =>
    hl.2 _ _ _ (he.ne hij) (he.ne hik) (he.ne hjk)⟩

/-! ### The dual points -/

/-- **The point `(a, -b)`**, whose dual line is the line `y = a x + b`. -/
def pointOfLine (ℓ : ℝ × ℝ) : ℝ² := !₂[ℓ.1, -ℓ.2]

/-- The dual line of `(x, y)` divides the points of the lines in the same way as the point `(x, y)`
divides the lines. -/
theorem verticalForm_pointOfLine (x y : ℝ) (ℓ : ℝ × ℝ) :
    verticalForm (d := 1) !₂[x, y] (pointOfLine ℓ) = y - lineHeight ℓ x := by
  rw [verticalForm_apply, heightOver, splitLast_apply, splitLast_apply, PiLp.inner_apply]
  simp [pointOfLine, lineHeight]
  ring

theorem verticalForm_apply_plane (ℓ : ℝ × ℝ) (v : ℝ²) :
    verticalForm (d := 1) (pointOfLine ℓ) v = v 1 - lineHeight ℓ (v 0) := by
  have h : v = !₂[v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [verticalForm_comm, h, verticalForm_pointOfLine]
  rfl

theorem signedArea_pointOfLine (ℓ ℓ' ℓ'' : ℝ × ℝ) :
    signedArea (pointOfLine ℓ) (pointOfLine ℓ') (pointOfLine ℓ'') =
      (ℓ''.1 - ℓ.1) * (ℓ'.2 - ℓ.2) - (ℓ'.1 - ℓ.1) * (ℓ''.2 - ℓ.2) := by
  simp only [signedArea, pointOfLine, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Three points are collinear if and only if the dual lines have a common point, provided that the
first two lines are not parallel. -/
theorem signedArea_pointOfLine_eq_zero_iff {ℓ ℓ' ℓ'' : ℝ × ℝ} (h : ℓ.1 ≠ ℓ'.1) :
    signedArea (pointOfLine ℓ) (pointOfLine ℓ') (pointOfLine ℓ'') = 0 ↔
      ∃ x, lineHeight ℓ x = lineHeight ℓ' x ∧ lineHeight ℓ x = lineHeight ℓ'' x := by
  rw [signedArea_pointOfLine]
  have h1 : ℓ.1 - ℓ'.1 ≠ 0 := sub_ne_zero.2 h
  constructor
  · intro h2
    refine ⟨crossingAbscissa ℓ ℓ', (lineHeight_eq_iff h).2 rfl, ?_⟩
    rw [lineHeight, lineHeight, crossingAbscissa]
    field_simp
    linear_combination -h2
  · rintro ⟨x, h2, h3⟩
    rw [lineHeight, lineHeight] at h2 h3
    linear_combination (ℓ'.1 - ℓ.1) * h3 - (ℓ''.1 - ℓ.1) * h2

/-- **General position of lines and points**: lines are in general position if and only if their
slopes are different and the dual points are in general position. -/
theorem linesInGeneralPosition_iff {l : ι → ℝ × ℝ} : LinesInGeneralPosition l ↔
    Function.Injective (fun i => (l i).1) ∧ InGeneralPosition fun i => pointOfLine (l i) := by
  classical
  refine and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 i j k hij hik hjk x hx hx' => ?_⟩
  · have hinj : Function.Injective fun i => pointOfLine (l i) := fun i j h => h1 (by
      simpa [pointOfLine] using congrArg (fun v : ℝ² => v 0) h)
    intro s hs
    have h3 : TopComb.Transversal.InGeneralPosition (s.image fun i => pointOfLine (l i)) := by
      rw [OrderTypes.inGeneralPosition_plane_iff]
      intro a ha b hb c hc hab hac hbc
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      obtain ⟨k, -, rfl⟩ := mem_image.1 hc
      have hij : i ≠ j := fun h => hab (by rw [h])
      have hik : i ≠ k := fun h => hac (by rw [h])
      have hjk : j ≠ k := fun h => hbc (by rw [h])
      rw [← affineIndependent_iff_not_collinear_set, ← OrderTypes.orientationDet_ne_zero_iff,
        OrderTypes.orientationDet_plane, Ne, signedArea_pointOfLine_eq_zero_iff (h1.ne hij)]
      rintro ⟨x, h4, h5⟩
      exact h2 i j k hij hik hjk x h4 h5
    have h4 := OrderTypes.inGeneralPosition_of_injective (ι := s) h3
      (y := fun i => pointOfLine (l i)) (hinj.comp Subtype.val_injective)
      fun i => mem_image_of_mem _ i.2
    exact h4.affineIndependent_of_card_le (by simpa using hs)
  · exact signedArea_ne_zero h2 hij hik hjk
      ((signedArea_pointOfLine_eq_zero_iff (h1.ne hij)).2 ⟨x, hx, hx'⟩)

theorem LinesInGeneralPosition.inGeneralPosition {l : ι → ℝ × ℝ} (hl : LinesInGeneralPosition l) :
    InGeneralPosition fun i => pointOfLine (l i) := (linesInGeneralPosition_iff.1 hl).2

/-! ### Halving edges -/

/-- **Halving edges and the middle level**: for lines with different slopes, two of the dual points
form a halving edge if and only if the two lines meet in a point with as many lines above it as
below it. -/
theorem halvingGraph_adj_iff_meetInMiddle [Fintype ι] [DecidableEq ι] {l : ι → ℝ × ℝ}
    (hl : Function.Injective fun i => (l i).1) {i j : ι} :
    (halvingGraph fun i => pointOfLine (l i)).Adj i j ↔ MeetInMiddle l i j := by
  rw [halvingGraph_adj]
  constructor
  · rintro ⟨hij, -, f, hf, h1, h2⟩
    have hi := h1 i (by simp)
    have hj := h1 j (by simp)
    have hup : f.linear (up 1) ≠ 0 := by
      intro h0
      have hval : ∀ v w : ℝ², f v - f w = (v 0 - w 0) * f.linear (EuclideanSpace.single 0 1) := by
        intro v w
        have h3 := f.linear_apply_vsub v w
        have h4 : v -ᵥ w = (v 0 - w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (v 1 - w 1) • up 1 := by
          ext a
          fin_cases a <;> simp [up]
        rw [h4, map_add, map_smul, map_smul, h0, smul_zero, add_zero, smul_eq_mul] at h3
        exact h3.symm
      have h3 := hval (pointOfLine (l i)) (pointOfLine (l j))
      rw [hi, hj, sub_zero, zero_eq_mul] at h3
      have h4 : f.linear (EuclideanSpace.single 0 1) = 0 := by
        refine h3.resolve_left (sub_ne_zero.2 ?_)
        simpa [pointOfLine] using hl.ne hij
      refine hf (LinearMap.ext fun v => ?_)
      have h5 := hval v 0
      rw [h4, mul_zero] at h5
      have h6 := f.linear_apply_vsub v 0
      rw [vsub_eq_sub, sub_zero] at h6
      rw [h6]
      exact h5
    obtain ⟨q, hq⟩ := exists_eq_mul_verticalForm hup
    set c := f.linear (up 1) with hc
    have h3 : ∀ k, f (pointOfLine (l k)) = c * (q 1 - lineHeight (l k) (q 0)) := fun k => by
      rw [hq, verticalForm_comm, verticalForm_apply_plane]
    have h4 : ∀ {k}, f (pointOfLine (l k)) = 0 → lineHeight (l k) (q 0) = q 1 := fun {k} h => by
      rw [h3, mul_eq_zero, or_iff_right hup, sub_eq_zero] at h
      exact h.symm
    refine ⟨hl.ne hij, q 0, (h4 hi).trans (h4 hj).symm, ?_⟩
    rw [h4 hi, lineBalance_eq_sub, sub_eq_zero, Nat.cast_inj]
    simp only [h3] at h2
    rcases hup.lt_or_gt with h | h
    · simpa [mul_pos_iff, mul_neg_iff, h, h.not_gt] using h2
    · simpa [mul_pos_iff, mul_neg_iff, h, h.not_gt] using h2.symm
  · rintro ⟨hij, x, h1, h2⟩
    have hne : i ≠ j := fun h => hij (by rw [h])
    refine ⟨hne, by rw [card_pair hne, finrank_euclideanSpace_fin],
      verticalForm (d := 1) !₂[x, lineHeight (l i) x], linear_verticalForm_ne_zero _, ?_, ?_⟩
    · intro k hk
      rw [verticalForm_pointOfLine, sub_eq_zero]
      rcases mem_insert.1 hk with rfl | hk
      · rfl
      · rw [mem_singleton.1 hk, h1]
    · rw [lineBalance_eq_sub, sub_eq_zero, Nat.cast_inj] at h2
      simpa [verticalForm_pointOfLine] using h2.symm

/-- **The number of halving edges**: the pairs `(i, j)` of lines that meet in the middle level count
every halving edge of the dual points twice. -/
theorem ncard_meetInMiddle [Fintype ι] {l : ι → ℝ × ℝ} (hl : Function.Injective fun i => (l i).1) :
    {p : ι × ι | MeetInMiddle l p.1 p.2}.ncard =
      2 * (halvingFacets fun i => pointOfLine (l i)).ncard := by
  classical
  let G := halvingGraph fun i => pointOfLine (l i)
  have h1 : Fintype.card G.Dart = 2 * #G.edgeFinset := G.dart_card_eq_twice_card_edges
  have h2 : #G.edgeFinset = (halvingFacets fun i => pointOfLine (l i)).ncard := by
    rw [← ncard_edgeSet_halvingGraph, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [← h2, ← h1, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr ⟨fun p => ⟨p.1, (halvingGraph_adj_iff_meetInMiddle hl).2 p.2⟩,
    fun d => ⟨d.toProd, (halvingGraph_adj_iff_meetInMiddle hl).1 d.adj⟩, fun _ => rfl,
    fun _ => rfl⟩)

/-- **For an even number of lines** in general position every line contains a vertex of the middle
level. -/
theorem LinesInGeneralPosition.exists_meetInMiddle [Fintype ι] {l : ι → ℝ × ℝ}
    (hl : LinesInGeneralPosition l) (hn : Even (Fintype.card ι)) (i : ι) :
    ∃ j, MeetInMiddle l i j := by
  classical
  have h1 := odd_ncard_neighborSet_halvingGraph hl.inGeneralPosition
    (by rwa [Nat.card_eq_fintype_card]) i
  obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero h1.pos.ne'
  exact ⟨j, (halvingGraph_adj_iff_meetInMiddle hl.1).1 hj⟩

/-! ### Lines that converge to the lines of an arrangement -/

section Limits

variable [Fintype ι] {τ β : Type*} [Fintype τ] {l : ι → ℝ × ℝ} {π : τ → ι} {F : Filter β}
  {L : β → τ → ℝ × ℝ} {x y : β → ℝ} {x₀ y₀ : ℝ}

theorem tendsto_lineHeight {ℓ : β → ℝ × ℝ} {ℓ₀ : ℝ × ℝ} (hℓ : Tendsto ℓ F (𝓝 ℓ₀))
    (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun e => lineHeight (ℓ e) (x e)) F (𝓝 (lineHeight ℓ₀ x₀)) :=
  (((continuous_fst.tendsto _).comp hℓ).mul hx).add ((continuous_snd.tendsto _).comp hℓ)

theorem eventually_sign_eq {f : β → ℝ} {a : ℝ} (hf : Tendsto f F (𝓝 a)) (ha : a ≠ 0) :
    ∀ᶠ e in F, SignType.sign (f e) = SignType.sign a := by
  rcases ha.lt_or_gt with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with e he
    rw [sign_neg h, sign_neg he]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with e he
    rw [sign_pos h, sign_pos he]

/-- **The balance near a balanced point.** Let the lines `L e t` converge to the lines `l (π t)`,
where every line `l i` is the limit of exactly `N` of the lines, and let the points `(x e, y e)`
converge to a point `(x₀, y₀)` with balance zero. Then the balance of `(x e, y e)` for the lines
`L e t` is eventually the sum of the contributions of the lines whose limits contain `(x₀, y₀)`. -/
theorem eventually_lineBalance_eq_sum [DecidableEq ι] {N : ℕ}
    (hπ : ∀ i, #{t | π t = i} = N)
    (hL : ∀ t, Tendsto (fun e => L e t) F (𝓝 (l (π t)))) (hx : Tendsto x F (𝓝 x₀))
    (hy : Tendsto y F (𝓝 y₀)) (h0 : lineBalance l x₀ y₀ = 0) :
    ∀ᶠ e in F, lineBalance (L e) (x e) (y e) =
      ∑ t with lineHeight (l (π t)) x₀ = y₀,
        (SignType.sign (lineHeight (L e t) (x e) - y e) : ℤ) := by
  classical
  have h1 : ∀ᶠ e in F, ∀ t, lineHeight (l (π t)) x₀ ≠ y₀ →
      SignType.sign (lineHeight (L e t) (x e) - y e) =
        SignType.sign (lineHeight (l (π t)) x₀ - y₀) := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : lineHeight (l (π t)) x₀ = y₀
    · exact .of_forall fun _ h => absurd ht h
    · filter_upwards [eventually_sign_eq ((tendsto_lineHeight (hL t) hx).sub hy)
        (sub_ne_zero.2 ht)] with e he _ using he
  have h2 : ∑ t with lineHeight (l (π t)) x₀ ≠ y₀,
      (SignType.sign (lineHeight (l (π t)) x₀ - y₀) : ℤ) = 0 := by
    have h3 : ∑ t, (SignType.sign (lineHeight (l (π t)) x₀ - y₀) : ℤ) = 0 := by
      rw [← sum_fiberwise univ π]
      have h4 : ∀ i, ∑ t with π t = i, (SignType.sign (lineHeight (l (π t)) x₀ - y₀) : ℤ) =
          N * (SignType.sign (lineHeight (l i) x₀ - y₀) : ℤ) := fun i => by
        rw [sum_congr rfl fun t ht => by rw [(mem_filter_univ t).1 ht], sum_const, hπ,
          nsmul_eq_mul]
      rw [sum_congr rfl fun i _ => h4 i, ← mul_sum]
      exact mul_eq_zero_of_right _ h0
    rw [← h3]
    refine sum_subset (filter_subset _ _) fun t _ ht => ?_
    rw [mem_filter_univ, not_not] at ht
    simp [ht]
  filter_upwards [h1] with e he
  rw [lineBalance, ← sum_filter_add_sum_filter_not univ fun t => lineHeight (l (π t)) x₀ = y₀,
    add_eq_left, ← h2]
  exact sum_congr rfl fun t ht => by rw [he t ((mem_filter_univ t).1 ht)]

end Limits

end TopComb.KSets

module

public import Mathlib.Logic.Relation
public import TopComb.Convex.Parabola
public import TopComb.KSets.Mutations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Independent
import Mathlib.Topology.Order.IntermediateValue
import TopComb.ConvexPosition.SignedAreas
import TopComb.KSets.Planar
import TopComb.KSets.PlanarLines
import TopComb.OrderTypes.ConvexPosition

/-!
# Continuous motion of planar point configurations

Any two families of `n` points in general position in the plane are connected by a finite sequence
of mutations: in each step either the order type does not change, or exactly one triple of points
changes its orientation.

The points are moved one after the other along segments to points of the parabola `y = x ^ 2`. While
the point `p i` moves on a segment, the area of the triangle with two fixed points `p j` and `p k`
is an affine function of the time. If the end of the segment avoids finitely many lines, then the
zeros of these functions for different pairs `{j, k}` are different, and so at each critical time
exactly one triple changes its orientation. Finally, points of the parabola in the same order have
the same order type.

## Main definitions

* `TopComb.KSets.MutationStep p q`: the families `p` and `q` are in general position, and they have
  the same order type or differ by a mutation.

## Main results

* `TopComb.KSets.reflTransGen_mutationStep`: **any two families in general position in the plane
  are connected by mutations**.
* `TopComb.KSets.inGeneralPosition_parabola`: points of the parabola are in general position.
* `TopComb.KSets.convexIndependent_parabola`: points of the parabola are in convex position.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

public section

open Finset EuclideanSpace TopComb.Incidences TopComb.OrderTypes SignType

namespace TopComb.KSets

variable {ι : Type*}

/-- **A step of a motion**: two families of points in general position have the same order type, or
exactly one set of `d + 1` points changes its orientation. -/
@[expose] def MutationStep {d : ℕ} (p q : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  InGeneralPosition p ∧ InGeneralPosition q ∧ (orderType p = orderType q ∨ ∃ T, IsMutation p q T)

theorem MutationStep.symm {d : ℕ} {p q : ι → EuclideanSpace ℝ (Fin d)} (h : MutationStep p q) :
    MutationStep q p :=
  ⟨h.2.1, h.1, h.2.2.imp Eq.symm fun ⟨T, hT⟩ => ⟨T, hT.symm⟩⟩

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Points of the parabola -/

/-- Points of the parabola with different abscissas are in general position. -/
theorem inGeneralPosition_parabola {s : ι → ℝ} (hs : Function.Injective s) :
    InGeneralPosition fun i => parabola (s i) := by
  have h1 : LinesInGeneralPosition fun i => (s i, -(s i) ^ 2) := by
    refine ⟨hs, fun i j k hij hik hjk x h2 h3 => ?_⟩
    simp only [lineHeight] at h2 h3
    have h4 : x = s i + s j := mul_left_cancel₀ (sub_ne_zero.2 (hs.ne hij)) (by linarith)
    have h5 : x = s i + s k := mul_left_cancel₀ (sub_ne_zero.2 (hs.ne hik)) (by linarith)
    exact hjk (hs (by linarith))
  have h2 := (linesInGeneralPosition_iff.1 h1).2
  convert h2 using 2 with i
  ext a
  fin_cases a <;> simp [pointOfLine]

/-- Points of the parabola with different abscissas are in convex position. -/
theorem convexIndependent_parabola {s : ι → ℝ} (hs : Function.Injective s) :
    ConvexIndependent ℝ fun i => parabola (s i) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i S h
  rw [show (fun i => parabola (s i)) '' (S \ {i}) = parabola '' (s '' (S \ {i})) from
    (Set.image_image _ _ _).symm, parabola_mem_convexHull_iff] at h
  obtain ⟨j, hj, hj'⟩ := h
  exact hj.2 (hs hj')

private theorem signedArea_parabola (a b c : ℝ) :
    signedArea (parabola a) (parabola b) (parabola c) = (b - a) * (c - a) * (c - b) := by
  simp only [signedArea, parabola_zero, parabola_one]
  ring

/-- Families of points are compared by the areas of triangles. -/
private theorem orderType_eq_of_sign {p q : ι → ℝ²} (h : ∀ i j k,
    sign (signedArea (p i) (p j) (p k)) = sign (signedArea (q i) (q j) (q k))) :
    orderType p = orderType q := by
  funext t
  have ht : t = ![t 0, t 1, t 2] := by
    funext a
    fin_cases a <;> rfl
  rw [ht, orderType_plane, orderType_plane, h]

/-- Points of the parabola in the same order have the same order type. -/
private theorem orderType_parabola_eq {s s' : ι → ℝ} (h : ∀ i j, s i < s j ↔ s' i < s' j) :
    orderType (fun i => parabola (s i)) = orderType fun i => parabola (s' i) := by
  have h1 : ∀ i j, sign (s j - s i) = sign (s' j - s' i) := fun i j => by
    rcases lt_trichotomy (s i) (s j) with h2 | h2 | h2
    · rw [sign_pos (sub_pos.2 h2), sign_pos (sub_pos.2 ((h i j).1 h2))]
    · have h3 : s' i = s' j :=
        le_antisymm (not_lt.1 fun h3 => ((h j i).2 h3).ne' h2)
          (not_lt.1 fun h3 => ((h i j).2 h3).ne h2)
      rw [h2, h3, sub_self, sub_self]
    · rw [sign_neg (sub_neg.2 h2), sign_neg (sub_neg.2 ((h j i).1 h2))]
  refine orderType_eq_of_sign fun i j k => ?_
  rw [signedArea_parabola, signedArea_parabola]
  simp only [sign_mul, h1]

/-- A nonzero affine function has finitely many zeros on the parabola. -/
private theorem finite_setOf_parabola {F : ℝ² → ℝ} {α β γ : ℝ}
    (hF : ∀ v, F v = α * v 0 + β * v 1 + γ) (h : ∃ v, F v ≠ 0) :
    {s : ℝ | F (parabola s) = 0}.Finite := by
  let P : Polynomial ℝ := .C β * .X ^ 2 + .C α * .X + .C γ
  have hP : P ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := h
    have h1 : ∀ x : ℝ, β * x ^ 2 + α * x + γ = 0 := fun x => by
      simpa [P] using congrArg (Polynomial.eval x) h0
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 (-1)
    refine hv ?_
    rw [hF, show α = 0 by linarith, show β = 0 by linarith, show γ = 0 by linarith]
    ring
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun s hs => ?_
  have hs : F (parabola s) = 0 := hs
  rw [hF, parabola_zero, parabola_one] at hs
  simp only [P, Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  linarith

/-! ### Moving one point -/

variable {p : ι → ℝ²} {i : ι} {b : ℝ²}

private theorem signedArea_moving (u v a b : ℝ²) (t : ℝ) :
    signedArea u v ((1 - t) • a + t • b) = (1 - t) * signedArea u v a + t * signedArea u v b := by
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem inGeneralPosition_of_signedArea [Fintype ι] (h3 : 3 ≤ Fintype.card ι) {p : ι → ℝ²}
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → signedArea (p i) (p j) (p k) ≠ 0) :
    InGeneralPosition p := by
  refine (inGeneralPosition_iff_orderType h3).2 fun t ht => ?_
  have h1 : t = ![t 0, t 1, t 2] := by
    funext a
    fin_cases a <;> rfl
  rw [h1, orderType_plane, sign_ne_zero]
  exact h _ _ _ (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide))

/-- The end `b` of the segment is generic: it does not lie on a line through two of the other
points, and at each time the moving point lies on at most one such line. -/
private structure IsGeneric (p : ι → ℝ²) (i : ι) (b : ℝ²) : Prop where
  ne_zero : ∀ j k, j ≠ k → j ≠ i → k ≠ i → signedArea (p j) (p k) b ≠ 0
  unique : ∀ j k j' k', j ≠ k → j ≠ i → k ≠ i → j' ≠ k' → j' ≠ i → k' ≠ i → ∀ t : ℝ,
    signedArea (p j) (p k) ((1 - t) • p i + t • b) = 0 →
    signedArea (p j') (p k') ((1 - t) • p i + t • b) = 0 → ({j, k} : Set ι) = {j', k'}

/-- Every infinite set of points of the parabola contains generic points. -/
private theorem exists_isGeneric [Finite ι] (hp : InGeneralPosition p) (i : ι) {J : Set ℝ}
    (hJ : J.Infinite) : ∃ s ∈ J, IsGeneric p i (parabola s) := by
  let B₁ : ι × ι → Set ℝ := fun e =>
    {s | e.1 ≠ e.2 ∧ e.1 ≠ i ∧ e.2 ≠ i ∧ signedArea (p e.1) (p e.2) (parabola s) = 0}
  let F : (ι × ι) × (ι × ι) → ℝ² → ℝ := fun e v =>
    signedArea (p e.1.1) (p e.1.2) (p i) * signedArea (p e.2.1) (p e.2.2) v -
      signedArea (p e.2.1) (p e.2.2) (p i) * signedArea (p e.1.1) (p e.1.2) v
  let B₂ : (ι × ι) × (ι × ι) → Set ℝ := fun e =>
    {s | (e.1.1 ≠ e.1.2 ∧ e.1.1 ≠ i ∧ e.1.2 ≠ i) ∧ (e.2.1 ≠ e.2.2 ∧ e.2.1 ≠ i ∧ e.2.2 ≠ i) ∧
      ({e.1.1, e.1.2} : Set ι) ≠ {e.2.1, e.2.2} ∧ F e (parabola s) = 0}
  have h1 : ∀ e, (B₁ e).Finite := by
    rintro ⟨j, k⟩
    by_cases he : j ≠ k ∧ j ≠ i ∧ k ≠ i
    · refine (finite_setOf_parabola (F := signedArea (p j) (p k)) (α := -(p k 1 - p j 1))
        (β := p k 0 - p j 0) (γ := (p k 1 - p j 1) * p j 0 - (p k 0 - p j 0) * p j 1)
        (fun v => by simp only [signedArea]; ring)
        ⟨p i, signedArea_ne_zero hp he.1 he.2.1 he.2.2⟩).subset fun s hs => hs.2.2.2
    · exact Set.finite_empty.subset fun s hs => he ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have h2 : ∀ e, (B₂ e).Finite := by
    rintro ⟨⟨j, k⟩, ⟨j', k'⟩⟩
    by_cases he : (j ≠ k ∧ j ≠ i ∧ k ≠ i) ∧ (j' ≠ k' ∧ j' ≠ i ∧ k' ≠ i) ∧
        ({j, k} : Set ι) ≠ {j', k'}
    swap
    · exact Set.finite_empty.subset fun s hs => he ⟨hs.1, hs.2.1, hs.2.2.1⟩
    obtain ⟨he1, he2, he3⟩ := he
    set u := signedArea (p j) (p k) (p i)
    set u' := signedArea (p j') (p k') (p i)
    have hu : u ≠ 0 := signedArea_ne_zero hp he1.1 he1.2.1 he1.2.2
    refine (finite_setOf_parabola (F := F ((j, k), (j', k')))
      (α := -(u * (p k' 1 - p j' 1)) + u' * (p k 1 - p j 1))
      (β := u * (p k' 0 - p j' 0) - u' * (p k 0 - p j 0))
      (γ := u * ((p k' 1 - p j' 1) * p j' 0 - (p k' 0 - p j' 0) * p j' 1) -
        u' * ((p k 1 - p j 1) * p j 0 - (p k 0 - p j 0) * p j 1))
      (fun v => by
        change u * _ - u' * _ = _
        simp only [signedArea]
        ring) ?_).subset fun s hs => hs.2.2.2
    -- a point of one pair that does not belong to the other pair
    have h3 : ∃ w, (w = j ∨ w = k) ∧ w ≠ j' ∧ w ≠ k' := by
      by_contra! h4
      have hj : j = j' ∨ j = k' := by
        by_contra! h5
        exact h5.2 (h4 j (.inl rfl) h5.1)
      have hk : k = j' ∨ k = k' := by
        by_contra! h5
        exact h5.2 (h4 k (.inr rfl) h5.1)
      apply he3
      rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
      · exact absurd rfl he1.1
      · rfl
      · exact Set.pair_comm _ _
      · exact absurd rfl he1.1
    obtain ⟨w, hw, hw1, hw2⟩ := h3
    refine ⟨p w, ?_⟩
    have h4 : signedArea (p j) (p k) (p w) = 0 := by
      rcases hw with rfl | rfl <;> simp
    change u * _ - u' * _ ≠ 0
    rw [h4, mul_zero, sub_zero]
    exact mul_ne_zero hu (signedArea_ne_zero hp he2.1 hw1.symm hw2.symm)
  obtain ⟨s, hsJ, hs⟩ := (hJ.sdiff ((Set.finite_iUnion h1).union (Set.finite_iUnion h2))).nonempty
  refine ⟨s, hsJ, fun j k h3 h4 h5 h6 => ?_, fun j k j' k' a1 a2 a3 b1 b2 b3 t h6 h7 => ?_⟩
  · exact hs (.inl (Set.mem_iUnion.2 ⟨(j, k), h3, h4, h5, h6⟩))
  · by_contra h8
    refine hs (.inr (Set.mem_iUnion.2 ⟨((j, k), (j', k')), ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, h8, ?_⟩))
    rw [signedArea_moving] at h6 h7
    change signedArea (p j) (p k) (p i) * signedArea (p j') (p k') (parabola s) -
      signedArea (p j') (p k') (p i) * signedArea (p j) (p k) (parabola s) = 0
    linear_combination (signedArea (p j) (p k) (p i) - signedArea (p j) (p k) (parabola s)) * h7 +
      (signedArea (p j') (p k') (parabola s) - signedArea (p j') (p k') (p i)) * h6

/-- An affine function without a zero between `s` and `t` has the same sign at `s` and `t`. -/
private theorem sign_eq_of_forall_ne {g : ℝ → ℝ} (hg : Continuous g) {s t : ℝ} (hst : s < t)
    (hs : g s ≠ 0) (ht : g t ≠ 0) (h : ∀ x ∈ Set.Ioo s t, g x ≠ 0) : sign (g s) = sign (g t) := by
  rcases hs.lt_or_gt with h1 | h1 <;> rcases ht.lt_or_gt with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · obtain ⟨x, hx, h3⟩ := intermediate_value_Ioo hst.le hg.continuousOn ⟨h1, h2⟩
    exact absurd h3 (h x hx)
  · obtain ⟨x, hx, h3⟩ := intermediate_value_Ioo' hst.le hg.continuousOn ⟨h2, h1⟩
    exact absurd h3 (h x hx)
  · rw [sign_pos h1, sign_pos h2]

section Move

variable [Fintype ι] [DecidableEq ι]

/-- The family at the time `t`. -/
private noncomputable def moved (p : ι → ℝ²) (i : ι) (b : ℝ²) (t : ℝ) : ι → ℝ² :=
  Function.update p i ((1 - t) • p i + t • b)

omit [Fintype ι] in
private theorem moved_self (t : ℝ) : moved p i b t i = (1 - t) • p i + t • b :=
  Function.update_self ..

omit [Fintype ι] in
private theorem moved_of_ne {j : ι} (h : j ≠ i) (t : ℝ) : moved p i b t j = p j :=
  Function.update_of_ne h ..

/-- The critical times. -/
private def critical (p : ι → ℝ²) (i : ι) (b : ℝ²) : Set ℝ :=
  {t | ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ signedArea (p j) (p k) ((1 - t) • p i + t • b) = 0}

omit [DecidableEq ι] in
private theorem finite_critical (hp : InGeneralPosition p) : (critical p i b).Finite := by
  let B : ι × ι → Set ℝ := fun e => {t | e.1 ≠ e.2 ∧ e.1 ≠ i ∧ e.2 ≠ i ∧
    signedArea (p e.1) (p e.2) ((1 - t) • p i + t • b) = 0}
  refine (Set.finite_iUnion (f := B) fun e => Set.Subsingleton.finite ?_).subset ?_
  · rintro t ⟨h1, h2, h3, h4⟩ t' ⟨-, -, -, h5⟩
    rw [signedArea_moving] at h4 h5
    have h6 := signedArea_ne_zero hp h1 h2 h3
    by_contra h7
    have h8 : (t - t') * (signedArea (p e.1) (p e.2) b - signedArea (p e.1) (p e.2) (p i)) = 0 := by
      linear_combination h4 - h5
    have h9 := (mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 h7)
    exact h6 (by linear_combination h4 - t * h9)
  · rintro t ⟨j, k, h⟩
    exact Set.mem_iUnion.2 ⟨(j, k), h⟩

omit [Fintype ι] in
/-- The orientation of a triple at two times is the same if this holds for the triples with the
moving point in the last place. -/
private theorem sign_moved_eq {s t : ℝ} {j k l : ι} (h : ∀ m n, m ≠ n → m ≠ i → n ≠ i →
      ({j, k, l} : Set ι) = {i, m, n} →
      sign (signedArea (p m) (p n) ((1 - s) • p i + s • b)) =
        sign (signedArea (p m) (p n) ((1 - t) • p i + t • b))) :
    sign (signedArea (moved p i b s j) (moved p i b s k) (moved p i b s l)) =
      sign (signedArea (moved p i b t j) (moved p i b t k) (moved p i b t l)) := by
  by_cases hjk : j = k
  · subst hjk
    simp [signedArea]
  by_cases hjl : j = l
  · subst hjl
    simp
  by_cases hkl : k = l
  · subst hkl
    simp
  by_cases hl : l = i
  · subst hl
    simp only [moved_self, moved_of_ne hjl, moved_of_ne hkl]
    refine h j k hjk hjl hkl ?_
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  by_cases hk : k = i
  · subst hk
    rw [← ConvexPosition.signedArea_rotate, ← ConvexPosition.signedArea_rotate,
      ← ConvexPosition.signedArea_rotate (moved p k b t j),
      ← ConvexPosition.signedArea_rotate (moved p k b t k)]
    simp only [moved_self, moved_of_ne hjk, moved_of_ne hl]
    refine h l j (Ne.symm hjl) hl hjk ?_
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  by_cases hj : j = i
  · subst hj
    rw [← ConvexPosition.signedArea_rotate, ← ConvexPosition.signedArea_rotate (moved p j b t j)]
    simp only [moved_self, moved_of_ne hk, moved_of_ne hl]
    exact h k l hkl hk hl rfl
  · simp only [moved_of_ne hj, moved_of_ne hk, moved_of_ne hl]

private theorem inGeneralPosition_moved (h3 : 3 ≤ Fintype.card ι) (hp : InGeneralPosition p) {t : ℝ}
    (ht : t ∉ critical p i b) : InGeneralPosition (moved p i b t) := by
  have h : ∀ m n, m ≠ n → m ≠ i → n ≠ i →
      signedArea (p m) (p n) ((1 - t) • p i + t • b) ≠ 0 := fun m n h1 h2 h4 h5 =>
    ht ⟨m, n, h1, h2, h4, h5⟩
  refine inGeneralPosition_of_signedArea h3 fun j k l hjk hjl hkl => ?_
  by_cases hl : l = i
  · subst hl
    simpa only [moved_self, moved_of_ne hjl, moved_of_ne hkl] using h j k hjk hjl hkl
  by_cases hk : k = i
  · subst hk
    rw [← ConvexPosition.signedArea_rotate, ← ConvexPosition.signedArea_rotate]
    simpa only [moved_self, moved_of_ne hjk, moved_of_ne hl] using h l j hjl.symm hl hjk
  by_cases hj : j = i
  · subst hj
    rw [← ConvexPosition.signedArea_rotate]
    simpa only [moved_self, moved_of_ne hk, moved_of_ne hl] using h k l hkl hk hl
  · simpa only [moved_of_ne hj, moved_of_ne hk, moved_of_ne hl] using
      signedArea_ne_zero hp hjk hjl hkl

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_signedArea_moving (u v a b : ℝ²) :
    Continuous fun t : ℝ => signedArea u v ((1 - t) • a + t • b) := by
  simp only [signedArea_moving]
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
private theorem injective_triple {j k l : ι} (h1 : j ≠ k) (h2 : j ≠ l) (h3 : k ≠ l) :
    Function.Injective ![j, k, l] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Between two times with at most one critical time between them there is one step. -/
private theorem mutationStep_moved (h3 : 3 ≤ Fintype.card ι) (hp : InGeneralPosition p)
    (hb : IsGeneric p i b) {s t : ℝ} (hst : s < t) (hs : s ∉ critical p i b)
    (ht : t ∉ critical p i b) (h : (critical p i b ∩ Set.Ioo s t).Subsingleton) :
    MutationStep (moved p i b s) (moved p i b t) := by
  refine ⟨inGeneralPosition_moved h3 hp hs, inGeneralPosition_moved h3 hp ht, ?_⟩
  have key : ∀ m n, m ≠ n → m ≠ i → n ≠ i →
      (∀ x ∈ Set.Ioo s t, signedArea (p m) (p n) ((1 - x) • p i + x • b) ≠ 0) →
      sign (signedArea (p m) (p n) ((1 - s) • p i + s • b)) =
        sign (signedArea (p m) (p n) ((1 - t) • p i + t • b)) := fun m n h1 h2 h4 h5 =>
    sign_eq_of_forall_ne (continuous_signedArea_moving _ _ _ _) hst
      (fun h6 => hs ⟨m, n, h1, h2, h4, h6⟩) (fun h6 => ht ⟨m, n, h1, h2, h4, h6⟩) h5
  rcases (critical p i b ∩ Set.Ioo s t).eq_empty_or_nonempty with
    h0 | ⟨z, ⟨j, k, hjk, hj, hk, hz⟩, hz'⟩
  · refine .inl (orderType_eq_of_sign fun j k l => sign_moved_eq fun m n h1 h2 h4 _ =>
      key m n h1 h2 h4 fun x hx h5 => ?_)
    have h6 : x ∈ critical p i b ∩ Set.Ioo s t := ⟨⟨m, n, h1, h2, h4, h5⟩, hx⟩
    rw [h0] at h6
    exact h6
  refine .inr ⟨{i, j, k}, card_eq_three.2 ⟨i, j, k, hj.symm, hk.symm, hjk, rfl⟩, fun u => ?_⟩
  have hu : u = ![u 0, u 1, u 2] := by
    funext a
    fin_cases a <;> rfl
  have hr : ∀ a b c : ι, Set.range ![a, b, c] = {a, b, c} := fun a b c => by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty]
    rfl
  rw [coe_insert, coe_insert, coe_singleton]
  constructor
  · intro h1
    by_contra h2
    refine h1 ?_
    rw [hu, hr] at h2
    rw [hu, orderType_plane, orderType_plane]
    refine sign_moved_eq fun m n h4 h5 h6 h7 => key m n h4 h5 h6 fun x hx h8 => h2 ?_
    have h9 : x = z := h ⟨⟨m, n, h4, h5, h6, h8⟩, hx⟩ ⟨⟨j, k, hjk, hj, hk, hz⟩, hz'⟩
    rw [h7, hb.unique m n j k h4 h5 h6 hjk hj hk x h8 (h9 ▸ hz)]
  · intro h1 h2
    have h4 : Function.Injective ![j, k, i] := injective_triple hjk hj hk
    have h5 := orderType_apply_congr_of_range_eq h4 (h1.trans (by
      rw [hr]
      ext a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto)) h2
    rw [orderType_plane, orderType_plane, moved_of_ne hj, moved_of_ne hk, moved_of_ne hj,
      moved_of_ne hk, moved_self, moved_self] at h5
    have h6 : signedArea (p j) (p k) ((1 - s) • p i + s • b) ≠ 0 := fun h6 =>
      hs ⟨j, k, hjk, hj, hk, h6⟩
    rw [signedArea_moving] at hz h5 h6
    rw [signedArea_moving] at h5
    set v := signedArea (p j) (p k) b - signedArea (p j) (p k) (p i) with hv
    have e1 : ∀ x : ℝ, (1 - x) * signedArea (p j) (p k) (p i) + x * signedArea (p j) (p k) b =
        (x - z) * v := fun x => by
      rw [hv]
      linear_combination hz
    rw [e1, e1, sign_mul, sign_mul, sign_neg (sub_neg.2 hz'.1), sign_pos (sub_pos.2 hz'.2)] at h5
    rw [e1] at h6
    rcases (right_ne_zero_of_mul h6).lt_or_gt with h7 | h7
    · rw [sign_neg h7] at h5
      exact absurd h5 (by decide)
    · rw [sign_pos h7] at h5
      exact absurd h5 (by decide)

private theorem reflTransGen_moved (h3 : 3 ≤ Fintype.card ι) (hp : InGeneralPosition p)
    (hb : IsGeneric p i b) (N : ℕ) : ∀ {s t : ℝ}, s < t → s ∉ critical p i b → t ∉ critical p i b →
      (critical p i b ∩ Set.Ioo s t).ncard = N →
      Relation.ReflTransGen MutationStep (moved p i b s) (moved p i b t) := by
  have hfin : (critical p i b).Finite := finite_critical hp
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  intro s t hst hs ht hN
  by_cases h : (critical p i b ∩ Set.Ioo s t).Subsingleton
  · exact .single (mutationStep_moved h3 hp hb hst hs ht h)
  -- choose a time between two critical times
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.1 h
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  obtain ⟨m, hm, hm'⟩ := ((Set.Ioo_infinite hlt).sdiff hfin).nonempty
  have hfin' := hfin.inter_of_left (Set.Ioo s t)
  refine .trans (ih _ ?_ (hx.2.1.trans hm.1) hs hm' rfl) (ih _ ?_ (hm.2.trans hy.2.2) hm' ht rfl)
  · rw [← hN]
    exact Set.ncard_lt_ncard ⟨fun a ha => ⟨ha.1, ha.2.1, ha.2.2.trans (hm.2.trans hy.2.2)⟩,
      fun h4 => (h4 hy).2.2.not_gt hm.2⟩ hfin'
  · rw [← hN]
    exact Set.ncard_lt_ncard ⟨fun a ha => ⟨ha.1, (hx.2.1.trans hm.1).trans ha.2.1, ha.2.2⟩,
      fun h4 => (h4 hx).2.1.not_gt hm.1⟩ hfin'

/-- **Moving one point** to a generic point. -/
private theorem reflTransGen_update (h3 : 3 ≤ Fintype.card ι) (hp : InGeneralPosition p)
    (hb : IsGeneric p i b) : InGeneralPosition (Function.update p i b) ∧
      Relation.ReflTransGen MutationStep p (Function.update p i b) := by
  have h0 : moved p i b 0 = p := by simp [moved]
  have h1 : moved p i b 1 = Function.update p i b := by simp [moved]
  have h0' : (0 : ℝ) ∉ critical p i b := by
    rintro ⟨j, k, h4, h5, h6, h7⟩
    exact signedArea_ne_zero hp h4 h5 h6 (by simpa using h7)
  have h1' : (1 : ℝ) ∉ critical p i b := by
    rintro ⟨j, k, h4, h5, h6, h7⟩
    exact hb.ne_zero j k h4 h5 h6 (by simpa using h7)
  have h2 := reflTransGen_moved h3 hp hb _ one_pos h0' h1' rfl
  rw [h0, h1] at h2
  exact ⟨h1 ▸ inGeneralPosition_moved h3 hp h1', h2⟩

/-- **Moving all points** to points of the parabola with abscissas in given infinite sets. -/
private theorem exists_reflTransGen_parabola (h3 : 3 ≤ Fintype.card ι) (hp : InGeneralPosition p)
    {J : ι → Set ℝ} (hJ : ∀ i, (J i).Infinite) : ∃ s : ι → ℝ, (∀ i, s i ∈ J i) ∧
      Relation.ReflTransGen MutationStep p fun i => parabola (s i) := by
  have key : ∀ S : Finset ι, ∃ (s : ι → ℝ) (q : ι → ℝ²), InGeneralPosition q ∧
      (∀ i ∈ S, s i ∈ J i ∧ q i = parabola (s i)) ∧ Relation.ReflTransGen MutationStep p q := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, p, hp, by simp, .refl⟩
    | insert i S hi ih =>
      obtain ⟨s, q, hq, h1, h2⟩ := ih
      obtain ⟨a, ha, hb⟩ := exists_isGeneric hq i (hJ i)
      obtain ⟨h4, h5⟩ := reflTransGen_update h3 hq hb
      refine ⟨Function.update s i a, _, h4, fun j hj => ?_, h2.trans h5⟩
      by_cases hji : j = i
      · subst hji
        simpa using ha
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact h1 j (mem_of_mem_insert_of_ne hj hji)
  obtain ⟨s, q, -, h1, h2⟩ := key univ
  exact ⟨s, fun i => (h1 i (mem_univ i)).1,
    (funext fun i => (h1 i (mem_univ i)).2 : q = _) ▸ h2⟩

end Move

/-- **Any two families of `n` points in general position in the plane are connected by a finite
sequence of mutations.** In each step the order type does not change, or exactly one triple of
points changes its orientation. -/
theorem reflTransGen_mutationStep [Finite ι] {p q : ι → ℝ²} (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) : Relation.ReflTransGen MutationStep p q := by
  classical
  have := Fintype.ofFinite ι
  rcases lt_or_ge (Fintype.card ι) 3 with h3 | h3
  · -- there is no triple of points
    refine .single ⟨hp, hq, .inl (funext fun t => ?_)⟩
    have ht : ¬ Function.Injective t := fun ht => by
      have := Fintype.card_le_of_injective t ht
      rw [Fintype.card_fin] at this
      omega
    rw [orderType_eq_zero p ht, orderType_eq_zero q ht]
  let e := Fintype.equivFin ι
  let J : ι → Set ℝ := fun i => Set.Ioo (e i : ℝ) ((e i : ℝ) + 1)
  have hJ : ∀ i, (J i).Infinite := fun i => Set.Ioo_infinite (lt_add_one _)
  obtain ⟨s, hs, h1⟩ := exists_reflTransGen_parabola h3 hp hJ
  obtain ⟨s', hs', h2⟩ := exists_reflTransGen_parabola h3 hq hJ
  -- the abscissas are in the order given by `e`
  have key : ∀ {s : ι → ℝ}, (∀ i, s i ∈ J i) → ∀ i j, s i < s j ↔ e i < e j := by
    intro s hs
    have h4 : ∀ {i j}, e i < e j → s i < s j := fun {i j} h => by
      have h5 : ((e i : ℕ) : ℝ) + 1 ≤ (e j : ℕ) := by exact_mod_cast h
      exact (hs i).2.trans_le (h5.trans (hs j).1.le)
    refine fun i j => ⟨fun h => ?_, h4⟩
    rcases lt_trichotomy (e i) (e j) with h5 | h5 | h5
    · exact h5
    · exact absurd h (by rw [e.injective h5]; exact lt_irrefl _)
    · exact absurd h (h4 h5).not_gt
  have hinj : ∀ {s : ι → ℝ}, (∀ i, s i ∈ J i) → Function.Injective s := by
    intro s hs i j h
    refine e.injective (le_antisymm (not_lt.1 fun h5 => ?_) (not_lt.1 fun h5 => ?_))
    · exact ((key hs j i).2 h5).ne' h
    · exact ((key hs i j).2 h5).ne h
  have h4 : MutationStep (fun i => parabola (s i)) fun i => parabola (s' i) :=
    ⟨inGeneralPosition_parabola (hinj hs), inGeneralPosition_parabola (hinj hs'),
      .inl (orderType_parabola_eq fun i j => (key hs i j).trans (key hs' i j).symm)⟩
  have hsymm : Std.Symm (MutationStep (ι := ι) (d := 2)) := ⟨fun _ _ h => h.symm⟩
  exact (h1.tail h4).trans (symm_of (Relation.ReflTransGen MutationStep) h2)

end TopComb.KSets

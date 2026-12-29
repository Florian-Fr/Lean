module

public import TopComb.Combinatorics.TwoColoredReversals
public import TopComb.Incidences.KSets
public import TopComb.KSets.PlanarLines
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced lines of two-colored sets of points in the plane

Let `n` red and `n` blue points in the plane be given, no three of them on a line. A line through a
red and a blue point is *balanced* if on each side of the line the number of the red points is equal
to the number of the blue points. There are at least `n` balanced lines (J. Pach, R. Pinchasi). If a
line separates the red from the blue points, then there are exactly `n` of them, so the bound is the
best possible.

The points are ordered by the heights `y - s x`, where the slope `s` increases. After a small
perturbation, which keeps the orientations of all triangles, the slopes of the lines through two
points are different. Then the order changes only at these slopes, and there it changes by an
exchange of two neighbours. An exchange of a red and a blue point with equal numbers of red and blue
points below them corresponds to a balanced line. So the result follows from the bound for reversals
of two-colored sequences (`TopComb.MarkedReversals.IsReversal.le_card_balanced`).

## Main definitions

* `TopComb.KSets.slope P u v`: the slope of the line through two points of a family.
* `TopComb.KSets.balancedPairs P`: the pairs of a red and a blue point on a balanced line, for a
  family `P` of points with the indices `(true, i)` (red) and `(false, i)` (blue).

## Main results

* `TopComb.KSets.exists_samples`: samples between the elements of a finite set of real numbers.
* `TopComb.KSets.exists_forall_slope_ne`: **perturbation to different slopes**.
* `TopComb.KSets.le_card_balancedPairs`, `TopComb.KSets.card_le_card_balanced`: **at least `n`
  balanced lines**, for families and for sets of points.

## References

* J. Pach, R. Pinchasi, *On the number of balanced lines*, Discrete Comput. Geom. 25 (2001),
  611–628.
* D. Orden, P. Ramos, G. Salazar, *Balanced lines in two-coloured point sets*, arXiv:0905.3380.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences TopComb.MarkedReversals

namespace TopComb.KSets

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Samples between the elements of a finite set -/

/-- For every finite set `S` of real numbers there are numbers `s 0 < σ 0 < s 1 < σ 1 < …` such that
`σ 0, σ 1, …` are the elements of `S`. -/
theorem exists_samples (S : Finset ℝ) : ∀ c : ℝ, (∀ r ∈ S, r < c) → ∃ s σ : ℕ → ℝ,
    s #S < c ∧ (∀ t, s t ∉ S) ∧ (∀ r ∈ S, s 0 < r) ∧ (∀ r ∈ S, r < s #S) ∧
      (∀ t < #S, σ t ∈ S ∧ s t < σ t ∧ σ t < s (t + 1) ∧
        ∀ r ∈ S, r ≠ σ t → r < s t ∨ s (t + 1) < r) ∧
      ∀ t < #S, ∀ t' < #S, σ t = σ t' → t = t' := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    exact fun c _ => ⟨fun _ => c - 1, fun _ => 0, by simp, by simp, by simp, by simp, by simp,
      by simp⟩
  | insert a S ha ih =>
    intro c hc
    obtain ⟨s, σ, h1, h2, h3, h4, h5, h6⟩ := ih a ha
    have hac := hc a (mem_insert_self _ _)
    have haS : a ∉ S := fun h => lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem haS]
    have h7 : ∀ t ≤ #S, s t < a := fun t ht => by
      rcases ht.lt_or_eq with h | rfl
      · exact (h5 t h).2.1.trans (ha _ (h5 t h).1)
      · exact h1
    refine ⟨fun t => if t ≤ #S then s t else (a + c) / 2, fun t => if t < #S then σ t else a,
      ?_, fun t => ?_, fun r hr => ?_, fun r hr => ?_, fun t ht => ?_, fun t ht t' ht' h => ?_⟩
    · dsimp only
      rw [ite_eq_right (by omega)]
      linarith
    · dsimp only
      split_ifs with h
      · rw [mem_insert, not_or]
        exact ⟨(h7 t h).ne, h2 t⟩
      · rw [mem_insert, not_or]
        exact ⟨by linarith, fun h' => by linarith [ha _ h']⟩
    · dsimp only
      rw [ite_eq_left (Nat.zero_le _)]
      rcases mem_insert.1 hr with rfl | hr
      · exact h7 0 (Nat.zero_le _)
      · exact h3 r hr
    · dsimp only
      rw [ite_eq_right (by omega)]
      rcases mem_insert.1 hr with rfl | hr
      · linarith
      · linarith [ha r hr]
    · dsimp only
      rcases (Nat.lt_succ_iff.1 ht).lt_or_eq with h | rfl
      · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
        obtain ⟨h8, h9, h10, h11⟩ := h5 t h
        refine ⟨mem_insert_of_mem h8, h9, h10, fun r hr hne => ?_⟩
        rcases mem_insert.1 hr with rfl | hr
        · exact .inr (h7 _ (Nat.succ_le_of_lt h))
        · exact h11 r hr hne
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, ite_eq_right (by omega)]
        exact ⟨mem_insert_self _ _, h1, by linarith, fun r hr hne =>
          .inl (h4 r ((mem_insert.1 hr).resolve_left hne))⟩
    · dsimp only at h
      split_ifs at h with h8 h9 h9
      · exact h6 t h8 t' h9 h
      · exact absurd (h ▸ (h5 t h8).1) haS
      · exact absurd (h ▸ (h5 t' h9).1) haS
      · omega

/-! ### The sweep -/

variable {n : ℕ}

/-- The slope of the line through the points of two indices. -/
def slope {ι : Type*} (P : ι → ℝ²) (u v : ι) : ℝ := (P v 1 - P u 1) / (P v 0 - P u 0)

/-- **Balanced pairs**: the pairs `(i, j)` such that the numbers of the red points `P (true, k)` and
of the blue points `P (false, k)` to the left of the directed line from the red point `i` to the
blue point `j` are equal. -/
def balancedPairs (P : Bool × Fin n → ℝ²) : Finset (Fin n × Fin n) :=
  {e | #{k | 0 < signedArea (P (true, e.1)) (P (false, e.2)) (P (true, k))} =
    #{k | 0 < signedArea (P (true, e.1)) (P (false, e.2)) (P (false, k))}}

private theorem signedArea_swap' (p q r : ℝ²) : -signedArea p q r = signedArea q p r := by
  unfold signedArea
  ring

/-- The height of a point in the direction of a slope. -/
private def height (P : Bool × Fin n → ℝ²) (s : ℝ) (u : Bool × Fin n) : ℝ := P u 1 - s * P u 0

private theorem height_lt_iff {P : Bool × Fin n → ℝ²} {s : ℝ} {u v : Bool × Fin n}
    (h : P u 0 < P v 0) : height P s u < height P s v ↔ s < slope P u v := by
  rw [slope, lt_div_iff₀ (sub_pos.2 h), height, height]
  constructor <;> intro h' <;> linarith

private theorem lt_height_iff {P : Bool × Fin n → ℝ²} {s : ℝ} {u v : Bool × Fin n}
    (h : P u 0 < P v 0) : height P s v < height P s u ↔ slope P u v < s := by
  rw [slope, div_lt_iff₀ (sub_pos.2 h), height, height]
  constructor <;> intro h' <;> linarith

private theorem signedArea_neg_iff {P : Bool × Fin n → ℝ²} {u v : Bool × Fin n}
    (h : P u 0 < P v 0) (w : Bool × Fin n) : signedArea (P u) (P v) (P w) < 0 ↔
      height P (slope P u v) w < height P (slope P u v) u := by
  have h1 : signedArea (P u) (P v) (P w) = (P v 0 - P u 0) *
      (height P (slope P u v) w - height P (slope P u v) u) := by
    have := (sub_pos.2 h).ne'
    rw [signedArea, slope, height, height]
    field_simp
    ring
  have h2 := sub_pos.2 h
  rw [h1, ← sub_neg]
  constructor <;> intro h3 <;> nlinarith

private theorem card_neg_add_card_pos {f : Fin n → ℝ} {i : Fin n} (h : ∀ k, f k = 0 ↔ k = i) :
    #{k | f k < 0} + #{k | 0 < f k} + 1 = n := by
  rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h1 h2 => h1.asymm h2), ← filter_or]
  have h1 : ({k | f k < 0 ∨ 0 < f k} : Finset (Fin n)) = univ.erase i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ← ne_iff_lt_or_gt, ne_eq, h]
  rw [h1, card_erase_add_one (mem_univ i), card_univ, Fintype.card_fin]

section Generic

variable {P : Bool × Fin n → ℝ²}

/-- The pair of the numbers of a red and a blue point. -/
private def pairOf (u v : Bool × Fin n) : Fin n × Fin n := if u.1 then (u.2, v.2) else (v.2, u.2)

private theorem pairOf_mem
    (hP : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → signedArea (P u) (P v) (P w) ≠ 0)
    {u v : Bool × Fin n} (h8 : u.1 ≠ v.1)
    (h9 : #{k | signedArea (P u) (P v) (P (true, k)) < 0} =
      #{k | signedArea (P u) (P v) (P (false, k)) < 0}) : pairOf u v ∈ balancedPairs P := by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  unfold pairOf
  obtain ⟨c₁, i⟩ := u
  obtain ⟨c₂, j⟩ := v
  cases c₁ <;> cases c₂
  · exact absurd rfl h8
  · simpa only [Bool.false_eq_true, ite_false, ← signedArea_swap' (P (false, i)),
      Left.neg_pos_iff] using h9
  · have h10 := card_neg_add_card_pos (i := i)
      (f := fun k => signedArea (P (true, i)) (P (false, j)) (P (true, k))) fun k => ?_
    · have h11 := card_neg_add_card_pos (i := j)
        (f := fun k => signedArea (P (true, i)) (P (false, j)) (P (false, k))) fun k => ?_
      · dsimp only at h9 h10 h11 ⊢
        simp only [ite_true]
        omega
      · refine ⟨fun h12 => ?_, fun h12 => by rw [h12, signedArea]; ring⟩
        by_contra h13
        exact hP _ _ (false, k) (by simp) (by simp) (by simpa using Ne.symm h13) h12
    · refine ⟨fun h12 => ?_, fun h12 => by rw [h12, signedArea]; ring⟩
      by_contra h13
      exact hP _ _ (true, k) (by simp) (by simpa using Ne.symm h13) (by simp) h12
  · exact absurd rfl h8

/-- **The balanced pairs of a generic two-colored set of points**: the abscissas and the slopes of
the lines through two points are different, and the points of each color are numbered from the left
to the right. -/
private theorem le_card_balancedPairs_of_strictMono (hx : Function.Injective fun u => P u 0)
    (hm : ∀ c, StrictMono fun r => P (c, r) 0)
    (hs : ∀ u v u' v', P u 0 < P v 0 → P u' 0 < P v' 0 → slope P u v = slope P u' v' →
      u = u' ∧ v = v')
    (hP : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → signedArea (P u) (P v) (P w) ≠ 0) :
    n ≤ #(balancedPairs P) := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.zero_le _
  let E : Finset ((Bool × Fin n) × (Bool × Fin n)) := {e | P e.1 0 < P e.2 0}
  let S : Finset ℝ := E.image fun e => slope P e.1 e.2
  have hS : ∀ u v, P u 0 < P v 0 → slope P u v ∈ S := fun u v h =>
    mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, ∀ r ∈ S, r < c := by
    obtain ⟨c, hc⟩ := S.bddAbove
    exact ⟨c + 1, fun r hr => (hc (mem_coe.2 hr)).trans_lt (lt_add_one c)⟩
  obtain ⟨s, σ, -, h2, h3, h4, h5, h6⟩ := exists_samples S c hc
  have hex : ∀ t, ∃ e : (Bool × Fin n) × (Bool × Fin n), t < #S →
      P e.1 0 < P e.2 0 ∧ slope P e.1 e.2 = σ t := fun t => by
    by_cases ht : t < #S
    · obtain ⟨e, he, he'⟩ := mem_image.1 (h5 t ht).1
      exact ⟨e, fun _ => ⟨(mem_filter.1 he).2, he'⟩⟩
    · exact ⟨((true, ⟨0, hn⟩), (true, ⟨0, hn⟩)), fun h => absurd h ht⟩
  choose e he using hex
  have hlt : ∀ {u v}, u ≠ v → P u 0 < P v 0 ∨ P v 0 < P u 0 := fun h => (hx.ne h).lt_or_gt
  have H : IsReversal #S (fun t => height P (s t)) (fun t => (e t).1) (fun t => (e t).2) := by
    refine ⟨fun t u v huv => ?_, fun c r r' hr => ?_, fun u v => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_, fun t ht u v h7 h8 => ?_⟩
    · by_contra hne
      have key : ∀ u v, P u 0 < P v 0 → height P (s t) u ≠ height P (s t) v :=
        fun u v h7 h8 => h2 t <| by
          have h9 := (height_lt_iff (s := s t) h7).not.1 h8.not_lt
          have h10 := (lt_height_iff (s := s t) h7).not.1 h8.not_gt
          rw [← le_antisymm (not_lt.1 h9) (not_lt.1 h10)]
          exact hS u v h7
      rcases hlt hne with h7 | h7
      · exact key u v h7 huv
      · exact key v u h7 huv.symm
    · exact (height_lt_iff (hm c hr)).2 (h3 _ (hS _ _ (hm c hr)))
    · by_cases huv : u = v
      · simp [huv]
      rcases hlt huv with h7 | h7
      · rw [height_lt_iff h7, lt_height_iff h7]
        exact iff_of_false (h4 _ (hS _ _ h7)).asymm (h3 _ (hS _ _ h7)).asymm
      · rw [height_lt_iff h7, lt_height_iff h7]
        exact iff_of_true (h4 _ (hS _ _ h7)) (h3 _ (hS _ _ h7))
    · exact (height_lt_iff (he t ht).1).2 (h3 _ (hS _ _ (he t ht).1))
    · rw [height_lt_iff (he t ht).1, (he t ht).2]
      exact (h5 t ht).2.1
    · rw [lt_height_iff (he t ht).1, (he t ht).2]
      exact (h5 t ht).2.2.1
    · by_cases huv : u = v
      · simp [huv]
      have h9 := (h5 t ht).2.1.trans (h5 t ht).2.2.1
      have h10 : ∀ u v, P u 0 < P v 0 → ¬ (u = (e t).1 ∧ v = (e t).2) →
          slope P u v < s t ∨ s (t + 1) < slope P u v := fun u v h10 h11 =>
        (h5 t ht).2.2.2 _ (hS _ _ h10) fun h12 =>
          h11 (hs _ _ _ _ h10 (he t ht).1 (h12.trans (he t ht).2.symm))
      rcases hlt huv with h11 | h11
      · rw [height_lt_iff h11, height_lt_iff h11]
        rcases h10 u v h11 h7 with h12 | h12
        · exact iff_of_false (h12.trans h9).asymm h12.asymm
        · exact iff_of_true h12 (h9.trans h12)
      · rw [lt_height_iff h11, lt_height_iff h11]
        rcases h10 v u h11 fun h' => h8 h'.symm with h12 | h12
        · exact iff_of_true (h12.trans h9) h12
        · exact iff_of_false h12.asymm (h9.trans h12).asymm
  -- the points below an exchange are the points on one side of the line
  have hbelow : ∀ t < #S, ∀ c, numBelow (fun t => height P (s t)) c t (e t).1 =
      #{k | signedArea (P (e t).1) (P (e t).2) (P (c, k)) < 0} := fun t ht c => by
    refine congrArg card (filter_congr fun k _ => ?_)
    rw [signedArea_neg_iff (he t ht).1, (he t ht).2]
    have h7 := (h5 t ht).2.1
    have h8 : ∀ u v, P u 0 < P v 0 → ¬ (u = (e t).1 ∧ v = (e t).2) →
        (slope P u v < s t ↔ slope P u v < σ t) ∧ (s t < slope P u v ↔ σ t < slope P u v) :=
      fun u v h10 h11 => by
        rcases (h5 t ht).2.2.2 _ (hS _ _ h10) fun h12 =>
          h11 (hs _ _ _ _ h10 (he t ht).1 (h12.trans (he t ht).2.symm)) with h12 | h12
        · exact ⟨iff_of_true h12 (h12.trans h7), iff_of_false h12.asymm (h12.trans h7).asymm⟩
        · have h13 := (h5 t ht).2.2.1.trans h12
          exact ⟨iff_of_false (h7.trans h13).asymm h13.asymm, iff_of_true (h7.trans h13) h13⟩
    by_cases h9 : (c, k) = (e t).1
    · simp [h9]
    by_cases h10 : (c, k) = (e t).2
    · rw [h10, lt_height_iff (he t ht).1, lt_height_iff (he t ht).1, (he t ht).2]
      exact iff_of_false h7.asymm (lt_irrefl _)
    rcases hlt h9 with h11 | h11
    · rw [height_lt_iff h11, height_lt_iff h11]
      exact (h8 _ _ h11 fun h' => h9 h'.1).2
    · rw [lt_height_iff h11, lt_height_iff h11]
      exact (h8 _ _ h11 fun h' => h10 h'.2).1
  refine H.le_card_balanced.trans ?_
  -- the pairs of the balanced exchanges
  have hrange : ∀ t ∈ balancedTimes #S (fun t => height P (s t)) (fun t => (e t).1)
      (fun t => (e t).2), t < #S ∧ (e t).1.1 ≠ (e t).2.1 ∧
        #{k | signedArea (P (e t).1) (P (e t).2) (P (true, k)) < 0} =
          #{k | signedArea (P (e t).1) (P (e t).2) (P (false, k)) < 0} := fun t ht => by
    obtain ⟨h7, h8, h9⟩ := mem_filter.1 ht
    have h7 := mem_range.1 h7
    dsimp only at h8 h9
    rw [hbelow t h7, hbelow t h7] at h9
    exact ⟨h7, h8, h9⟩
  refine card_le_card_of_injOn (fun t => pairOf (e t).1 (e t).2) (fun t ht => ?_)
    fun t ht t' ht' htt => ?_
  · obtain ⟨-, h8, h9⟩ := hrange t ht
    exact mem_coe.2 (pairOf_mem hP h8 h9)
  · obtain ⟨h7, h8, -⟩ := hrange t ht
    obtain ⟨h9, h10, -⟩ := hrange t' ht'
    obtain ⟨h11, h12⟩ := he t h7
    obtain ⟨h13, h14⟩ := he t' h9
    refine h6 t h7 t' h9 (h12.symm.trans (Eq.trans ?_ h14))
    simp only [pairOf] at htt
    generalize (e t).1 = u at *
    generalize (e t).2 = v at *
    generalize (e t').1 = u' at *
    generalize (e t').2 = v' at *
    obtain ⟨c₁, i⟩ := u
    obtain ⟨c₂, j⟩ := v
    obtain ⟨c₃, i'⟩ := u'
    obtain ⟨c₄, j'⟩ := v'
    cases c₁ <;> cases c₂ <;> cases c₃ <;> cases c₄ <;>
      simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, ite_false, ite_true,
        Prod.mk.injEq] at h8 h10 htt <;>
      obtain ⟨rfl, rfl⟩ := htt
    exacts [rfl, absurd h13 h11.asymm, absurd h13 h11.asymm, rfl]

/-- The numbers of the points of each color do not matter. -/
private theorem card_balancedPairs_perm (P : Bool × Fin n → ℝ²) (e : Bool → Equiv.Perm (Fin n)) :
    #(balancedPairs fun u => P (u.1, e u.1 u.2)) ≤ #(balancedPairs P) := by
  refine card_le_card_of_injOn (fun a => (e true a.1, e false a.2)) (fun a ha => ?_)
    fun a _ b _ hab => ?_
  · have h1 := (mem_filter.1 ha).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    dsimp only at h1 ⊢
    have h2 : ∀ c, #{k | 0 < signedArea (P (true, e true a.1)) (P (false, e false a.2))
        (P (c, e c k))} = #{k | 0 < signedArea (P (true, e true a.1)) (P (false, e false a.2))
        (P (c, k))} := fun c => by
      rw [← card_map (e c).toEmbedding]
      congr 1
      ext k
      simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    rwa [h2, h2] at h1
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext ((e true).injective h1) ((e false).injective h2)

private theorem le_card_balancedPairs_of_generic (hx : Function.Injective fun u => P u 0)
    (hs : ∀ u v u' v', P u 0 < P v 0 → P u' 0 < P v' 0 → slope P u v = slope P u' v' →
      u = u' ∧ v = v')
    (hP : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → signedArea (P u) (P v) (P w) ≠ 0) :
    n ≤ #(balancedPairs P) := by
  let e : Bool → Equiv.Perm (Fin n) := fun c => Tuple.sort fun r => P (c, r) 0
  let g : Bool × Fin n → Bool × Fin n := fun u => (u.1, e u.1 u.2)
  have hg : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨c', j⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    subst h1
    rw [(e c).injective h2]
  refine le_trans ?_ (card_balancedPairs_perm P e)
  refine le_card_balancedPairs_of_strictMono (P := P ∘ g) (hx.comp hg) (fun c => ?_)
    (fun u v u' v' h1 h2 h3 => ?_) fun u v w h1 h2 h3 =>
      hP _ _ _ (hg.ne h1) (hg.ne h2) (hg.ne h3)
  · exact (Tuple.monotone_sort fun r => P (c, r) 0).strictMono_of_injective
      (hx.comp ((Prod.mk_right_injective c).comp (e c).injective))
  · obtain ⟨h4, h5⟩ := hs _ _ _ _ h1 h2 h3
    exact ⟨hg h4, hg h5⟩

end Generic

/-! ### Perturbation -/

section Perturbation

open Filter Topology

variable {ι : Type*} [Finite ι]

/-- **Different slopes.** The points of a finite family in general position can be moved vertically
such that the slopes of all lines through two points with different abscissas are different and the
orientations of all triangles are kept. -/
theorem exists_forall_slope_ne (P : ι → ℝ²)
    (hP : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → signedArea (P u) (P v) (P w) ≠ 0) :
    ∃ Q : ι → ℝ², (∀ u, Q u 0 = P u 0) ∧
      (∀ u v u' v', P u 0 < P v 0 → P u' 0 < P v' 0 → slope Q u v = slope Q u' v' →
        u = u' ∧ v = v') ∧
      ∀ u v w, SignType.sign (signedArea (Q u) (Q v) (Q w)) =
        SignType.sign (signedArea (P u) (P v) (P w)) := by
  classical
  have := Fintype.ofFinite ι
  let J := {a : (ι × ι) × (ι × ι) // P a.1.1 0 < P a.1.2 0 ∧ P a.2.1 0 < P a.2.2 0 ∧ a.1 ≠ a.2}
  let π : ι → (ι → ℝ) →ₗ[ℝ] ℝ := fun u => LinearMap.proj u
  let φ : J → Module.Dual ℝ (ι → ℝ) := fun a =>
    (P a.1.1.2 0 - P a.1.1.1 0)⁻¹ • (π a.1.1.2 - π a.1.1.1) -
      (P a.1.2.2 0 - P a.1.2.1 0)⁻¹ • (π a.1.2.2 - π a.1.2.1)
  have hφ : ∀ a, ∃ w, φ a w ≠ 0 := by
    rintro ⟨⟨⟨u, v⟩, u', v'⟩, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have h4 : v ≠ u := fun h => h1.ne (by rw [h])
    have h5 := (sub_pos.2 h1).ne'
    by_cases h6 : u = u' ∨ u = v'
    · have h7 : v ≠ u' ∧ v ≠ v' := by
        rcases h6 with rfl | rfl
        · exact ⟨h4, fun h => h3 (by rw [h])⟩
        · exact ⟨fun h => (h ▸ h2).asymm h1, h4⟩
      refine ⟨Pi.single v 1, ?_⟩
      simp [φ, π, h7.1.symm, h7.2.symm, h4.symm, h5]
    · rw [not_or] at h6
      refine ⟨Pi.single u 1, ?_⟩
      simp [φ, π, Ne.symm h6.1, Ne.symm h6.2, h4, h5]
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists φ hφ
  let Q : ℝ → ι → ℝ² := fun ε u => !₂[P u 0, P u 1 + ε * w u]
  have hQ0 : ∀ ε u, Q ε u 0 = P u 0 := fun _ _ => rfl
  have hQ1 : ∀ ε u, Q ε u 1 = P u 1 + ε * w u := fun _ _ => rfl
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ a : J, φ a (fun u => P u 1) + ε * φ a w ≠ 0 := by
    refine eventually_all.2 fun a => ?_
    by_cases h0 : φ a (fun u => P u 1) = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h0, zero_add]
      exact mul_ne_zero hε (hw a)
    · refine Tendsto.eventually_ne (b₁ := φ a fun u => P u 1) ?_ h0
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ u v w, SignType.sign (signedArea (Q ε u) (Q ε v) (Q ε w)) =
      SignType.sign (signedArea (P u) (P v) (P w)) := by
    refine eventually_all.2 fun u => eventually_all.2 fun v => eventually_all.2 fun z => ?_
    by_cases h3 : u ≠ v ∧ u ≠ z ∧ v ≠ z
    · refine eventually_sign_eq (tendsto_nhdsWithin_of_tendsto_nhds ?_)
        (hP u v z h3.1 h3.2.1 h3.2.2)
      simp only [signedArea, hQ0, hQ1]
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · refine Eventually.of_forall fun ε => ?_
      have h4 : ∀ P : ι → ℝ², signedArea (P u) (P v) (P z) = 0 := fun P => by
        simp only [ne_eq, not_and_or, not_not] at h3
        rcases h3 with rfl | rfl | rfl <;> simp only [signedArea] <;> ring
      rw [h4, h4]
  obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
  refine ⟨Q ε, hQ0 ε, fun u v u' v' h5 h6 h7 => ?_, h4⟩
  by_contra h8
  refine h3 ⟨((u, v), u', v'), h5, h6, fun h => h8 (Prod.mk.inj h)⟩ ?_
  simp only [slope, hQ0, hQ1, div_eq_mul_inv] at h7
  simp only [φ, π, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  linear_combination h7

end Perturbation

/-- **At least `n` balanced pairs** (J. Pach, R. Pinchasi): for `n` red and `n` blue points in the
plane such that no three of the points are on a line. -/
theorem le_card_balancedPairs (P : Bool × Fin n → ℝ²) (hinj : Function.Injective P)
    (hP : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → signedArea (P u) (P v) (P w) ≠ 0) :
    n ≤ #(balancedPairs P) := by
  classical
  obtain ⟨c, hc⟩ := exists_injOn_add_mul (univ.image P)
  let P' : Bool × Fin n → ℝ² := fun u => !₂[P u 0 + c * P u 1, P u 1]
  have h1 : ∀ u v w, signedArea (P' u) (P' v) (P' w) = signedArea (P u) (P v) (P w) :=
    fun u v w => by
      simp only [signedArea, P', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hx : Function.Injective fun u => P' u 0 := fun u v h =>
    hinj (hc (by simp) (by simp) h)
  have hP' : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → signedArea (P' u) (P' v) (P' w) ≠ 0 :=
    fun u v w h2 h3 h4 => by
      rw [h1]
      exact hP u v w h2 h3 h4
  obtain ⟨Q, h2, h3, h4⟩ := exists_forall_slope_ne P' hP'
  simp only [← h2] at h3 hx
  have h5 : balancedPairs Q = balancedPairs P := by
    have h6 : ∀ u v w, 0 < signedArea (Q u) (Q v) (Q w) ↔ 0 < signedArea (P u) (P v) (P w) :=
      fun u v w => by rw [← sign_eq_one_iff, h4, h1, sign_eq_one_iff]
    simp only [balancedPairs, h6]
  rw [← h5]
  refine le_card_balancedPairs_of_generic hx h3 fun u v w h6 h7 h8 => ?_
  rw [← sign_ne_zero, h4, sign_ne_zero]
  exact hP' u v w h6 h7 h8

/-- **At least `n` balanced lines** (J. Pach, R. Pinchasi). For `n` red and `n` blue points in the
plane, no three of them on a line, there are at least `n` pairs of a red point `p` and a blue point
`q` such that the numbers of the red and of the blue points to the left of the directed line from
`p` to `q` are equal. -/
theorem card_le_card_balanced {R B : Finset ℝ²} (hRB : Disjoint R B) (hc : #B = #R)
    (h : ∀ x ∈ R ∪ B, ∀ y ∈ R ∪ B, ∀ z ∈ R ∪ B, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    #R ≤ #{e ∈ R ×ˢ B | #{r ∈ R | 0 < signedArea e.1 e.2 r} =
      #{b ∈ B | 0 < signedArea e.1 e.2 b}} := by
  classical
  let f := R.equivFin.symm
  let g := (B.equivFinOfCardEq hc).symm
  let P : Bool × Fin #R → ℝ² := fun u => if u.1 then f u.2 else g u.2
  have hP : ∀ u, P u ∈ R ∪ B := by
    rintro ⟨_ | _, i⟩
    · exact mem_union_right _ (g i).2
    · exact mem_union_left _ (f i).2
  have hinj : Function.Injective P := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij
    · exact congrArg _ (g.injective (Subtype.ext hij))
    · exact absurd hij fun h' => disjoint_left.1 hRB (f j).2 (by
        have h1 : (g i : ℝ²) = f j := h'
        exact h1 ▸ (g i).2)
    · exact absurd hij fun h' => disjoint_left.1 hRB (f i).2 (by
        have h1 : (f i : ℝ²) = g j := h'
        exact h1 ▸ (g j).2)
    · exact congrArg _ (f.injective (Subtype.ext hij))
  refine (le_card_balancedPairs P hinj fun u v w h1 h2 h3 h4 =>
    h _ (hP u) _ (hP v) _ (hP w) (hinj.ne h1) (hinj.ne h2) (hinj.ne h3)
      (collinear_of_signedArea_eq_zero (hinj.ne h1) h4)).trans ?_
  have hcount : ∀ (X : Finset ℝ²) (m : ℕ) (e : Fin m ≃ X) (p : ℝ² → Prop) [DecidablePred p],
      #{k | p (e k)} = #{r ∈ X | p r} := fun X m e p _ => by
    rw [← card_map (e.toEmbedding.trans (Function.Embedding.subtype _))]
    congr 1
    ext r
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(e k).2, hk⟩
    · rintro ⟨h1, h2⟩
      exact ⟨e.symm ⟨r, h1⟩, by simpa using h2, by simp⟩
  refine card_le_card_of_injOn (fun a => ((f a.1 : ℝ²), (g a.2 : ℝ²))) (fun a ha => ?_)
    fun a _ b _ hab => ?_
  · have h1 := (mem_filter.1 ha).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨(f a.1).2, (g a.2).2⟩, ?_⟩)
    rw [← hcount R _ f, ← hcount B _ g]
    exact h1
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext (f.injective (Subtype.ext h1)) (g.injective (Subtype.ext h2))

end TopComb.KSets

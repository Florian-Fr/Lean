module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.Incidences.CrossingLemma

@[expose] public section

/-!
# Incidences between points and curves

Let `P` be a set of `n` points in the plane, and let `γ k : ℝ → ℝ²` be `m` injective curves such
that any two of them have at most one common point. An *incidence* is a pair of a point of `P` and a
curve that contains it. By the argument of L. A. Székely for the theorem of E. Szemerédi and W. T.
Trotter, the number of incidences is at most `2^(5/3) (n m)^(2/3) + 4 n + m`.

* `TopComb.Incidences.sum_card_sub_one_pow_three_le`: if `e` is the sum over the curves of the
  number of points on the curve minus one, then `e ≤ 4 n` or `e³ ≤ 64 n² C(m, 2)`.
* `TopComb.Incidences.card_incidences_curves_le`: the bound for the number of incidences.
* `TopComb.Incidences.card_mul_pow_three_le_of_forall_le`: if every curve contains at least `r + 1`
  points of `P`, then `m r ≤ 4 n` or `m r³ ≤ 32 n²`.

For the proof, the points of `P` are the vertices of a graph, and points that are consecutive on a
curve are joined by the segment of the curve between them (`TopComb.Incidences.curveDrawing`). Two
edges on different curves cross only in the common point of the curves, so there are at most
`C(m, 2)` crossing pairs, and the crossing lemma applies.

The curves are arbitrary injective continuous curves; the conditions hold for lines, for
pseudolines, and for the translates of an open half circle.

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
* E. Szemerédi, W. T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3 (1983),
  381–392.
-/

noncomputable section

open Finset unitInterval

namespace TopComb.Incidences

variable {X κ : Type*}

section Graph

variable {γ : κ → ℝ → X} (hγ : ∀ k, Function.Injective (γ k)) (P : Finset X)

/-- The parameters of the points of `P` on the curve `γ k`. -/
def params (k : κ) : Finset ℝ :=
  P.preimage (γ k) (hγ k).injOn

theorem mem_params {k : κ} {t : ℝ} : t ∈ params hγ P k ↔ γ k t ∈ P :=
  mem_preimage

/-- The edges of the graph of consecutive points on the curves: the points of `P` on `γ k`, given by
their parameter, that are followed by another point of `P` on `γ k`. -/
def CurveEdge : Type _ :=
  Σ k, {t : ℝ // t ∈ params hγ P k ∧ ∃ s ∈ params hγ P k, t < s}

variable {hγ P}

namespace CurveEdge

/-- The first end of an edge, as a parameter. -/
def fst (e : CurveEdge hγ P) : ℝ := e.2.1

/-- The second end of an edge, as a parameter: the next point of `P` on the curve. -/
def snd (e : CurveEdge hγ P) : ℝ :=
  ((params hγ P e.1).filter (e.fst < ·)).min' (by
    obtain ⟨s, hs, h⟩ := e.2.2.2
    exact ⟨s, mem_filter.2 ⟨hs, h⟩⟩)

theorem fst_mem (e : CurveEdge hγ P) : γ e.1 e.fst ∈ P :=
  (mem_params hγ P).1 e.2.2.1

theorem snd_mem (e : CurveEdge hγ P) : γ e.1 e.snd ∈ P :=
  (mem_params hγ P).1 (mem_filter.1 (min'_mem _ _)).1

theorem fst_lt_snd (e : CurveEdge hγ P) : e.fst < e.snd :=
  (mem_filter.1 (min'_mem ((params hγ P e.1).filter (e.fst < ·)) _)).2

theorem snd_le (e : CurveEdge hγ P) {t : ℝ} (ht : γ e.1 t ∈ P) (h : e.fst < t) : e.snd ≤ t :=
  min'_le _ _ (mem_filter.2 ⟨(mem_params hγ P).2 ht, h⟩)

theorem ext {e e' : CurveEdge hγ P} (h1 : e.1 = e'.1) (h2 : e.fst = e'.fst) : e = e' := by
  obtain ⟨k, t⟩ := e
  obtain ⟨k', t'⟩ := e'
  obtain rfl : k = k' := h1
  exact congrArg _ (Subtype.ext h2)

/-- Two edges on the same curve with a common interior point are equal. -/
theorem eq_of_mem {e e' : CurveEdge hγ P} (h1 : e.1 = e'.1) {t : ℝ} (h : t ∈ Set.Ioo e.fst e.snd)
    (h' : t ∈ Set.Ioo e'.fst e'.snd) : e = e' := by
  refine ext h1 (le_antisymm ?_ ?_)
  · by_contra! hlt
    have := e'.snd_le (h1 ▸ e.fst_mem) hlt
    linarith [h.1, h'.2]
  · by_contra! hlt
    have := e.snd_le (h1 ▸ e'.fst_mem) hlt
    linarith [h'.1, h.2]

/-- The two ends of an edge. -/
def ends (e : CurveEdge hγ P) : Sym2 P :=
  s(⟨_, e.fst_mem⟩, ⟨_, e.snd_mem⟩)

theorem not_isDiag_ends (e : CurveEdge hγ P) : ¬ e.ends.IsDiag := fun h =>
  e.fst_lt_snd.ne (hγ e.1 (congrArg Subtype.val (Sym2.mk_isDiag_iff.1 h)))

theorem mem_range_of_mem_ends {e : CurveEdge hγ P} {x : P} (h : x ∈ e.ends) :
    (x : X) ∈ Set.range (γ e.1) := by
  rcases Sym2.mem_iff.1 h with rfl | rfl <;> exact ⟨_, rfl⟩

end CurveEdge

/-- Any two of the curves have at most one common point. -/
def MeetAtMostOnce (γ : κ → ℝ → X) : Prop :=
  ∀ k k', k ≠ k' → (Set.range (γ k) ∩ Set.range (γ k')).Subsingleton

theorem CurveEdge.ends_injective (hm : MeetAtMostOnce γ) :
    Function.Injective (CurveEdge.ends : CurveEdge hγ P → Sym2 P) := by
  intro e e' h
  by_cases hk : e.1 = e'.1
  · refine CurveEdge.ext hk ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have h1 : γ e.1 e.fst = γ e'.1 e'.fst := congrArg Subtype.val h1
      rw [← hk] at h1
      exact hγ _ h1
    · have h1 : γ e.1 e.fst = γ e'.1 e'.snd := congrArg Subtype.val h1
      have h2 : γ e.1 e.snd = γ e'.1 e'.fst := congrArg Subtype.val h2
      rw [← hk] at h1 h2
      have := hγ _ h1
      have := hγ _ h2
      linarith [e.fst_lt_snd, e'.fst_lt_snd]
  · have h1 : γ e.1 e.fst ∈ Set.range (γ e'.1) :=
      mem_range_of_mem_ends (x := ⟨_, e.fst_mem⟩) (h ▸ Sym2.mem_mk_left _ _)
    have h2 : γ e.1 e.snd ∈ Set.range (γ e'.1) :=
      mem_range_of_mem_ends (x := ⟨_, e.snd_mem⟩) (h ▸ Sym2.mem_mk_right _ _)
    exact (e.fst_lt_snd.ne (hγ _ (hm _ _ hk ⟨⟨_, rfl⟩, h1⟩ ⟨⟨_, rfl⟩, h2⟩))).elim

theorem lineMap_mem_Ioo {a b : ℝ} (hab : a < b) {t : I} (ht : t ∈ Set.Ioo (0 : I) 1) :
    AffineMap.lineMap a b (t : ℝ) ∈ Set.Ioo a b := by
  have h0 : (0 : ℝ) < t := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  rw [AffineMap.lineMap_apply_ring']
  constructor <;> nlinarith

instance [Finite κ] : Finite (CurveEdge hγ P) := by
  have (k : κ) : Finite {t : ℝ // t ∈ params hγ P k ∧ ∃ s ∈ params hγ P k, t < s} :=
    Finite.of_injective (β := params hγ P k) (fun t => ⟨t.1, t.2.1⟩) fun t t' h =>
      Subtype.ext (Subtype.mk.inj h)
  exact inferInstanceAs (Finite (Σ k, _))

open scoped Classical in
/-- The number of edges is at least the sum of the numbers of points on the curves minus one. -/
theorem sum_card_sub_one_le [Fintype κ] :
    ∑ k, (#{x ∈ P | x ∈ Set.range (γ k)} - 1) ≤ Nat.card (CurveEdge hγ P) := by
  have h1 : Nat.card (CurveEdge hγ P) =
      ∑ k, #{t ∈ params hγ P k | ∃ s ∈ params hγ P k, t < s} := by
    have (k : κ) : Fintype {t : ℝ // t ∈ params hγ P k ∧ ∃ s ∈ params hγ P k, t < s} :=
      Fintype.subtype {t ∈ params hγ P k | ∃ s ∈ params hγ P k, t < s} fun t => mem_filter
    rw [CurveEdge, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact sum_congr rfl fun k _ => Fintype.card_of_subtype _ fun t => mem_filter
  rw [h1]
  refine sum_le_sum fun k _ => ?_
  have h2 : #{x ∈ P | x ∈ Set.range (γ k)} = #(params hγ P k) := by
    rw [params, card_preimage]
  have h3 : #{t ∈ params hγ P k | ¬ ∃ s ∈ params hγ P k, t < s} ≤ 1 := by
    refine card_le_one.2 fun t ht t' ht' => ?_
    obtain ⟨ht, h⟩ := mem_filter.1 ht
    obtain ⟨ht', h'⟩ := mem_filter.1 ht'
    push Not at h h'
    exact le_antisymm (h' t ht) (h t' ht')
  have h4 := card_filter_add_card_filter_not (s := params hγ P k)
    (fun t => ∃ s ∈ params hγ P k, t < s)
  omega

variable [TopologicalSpace X]

/-- **The graph of consecutive points on the curves**, drawn along the curves. -/
@[simps point]
def curveDrawing (hc : ∀ k, Continuous (γ k)) :
    CrossingDrawing (CurveEdge.ends : CurveEdge hγ P → Sym2 P) X where
  point := Subtype.val
  arc e := ⟨fun t => γ e.1 (AffineMap.lineMap e.fst e.snd (t : ℝ)), by
    have := hc e.1
    fun_prop⟩
  point_injective := Subtype.val_injective
  arc_ends e := by simp [CurveEdge.ends]
  arc_injOn e t _ t' _ h := by
    have h1 := hγ _ h
    exact Subtype.ext (AffineMap.lineMap_injective ℝ e.fst_lt_snd.ne h1)
  arc_ne_point e t ht v h := by
    have h1 := lineMap_mem_Ioo e.fst_lt_snd ht
    have h2 : γ e.1 (AffineMap.lineMap e.fst e.snd (t : ℝ)) ∈ P := by
      have : γ e.1 (AffineMap.lineMap e.fst e.snd (t : ℝ)) = v := h
      rw [this]
      exact v.2
    exact (e.snd_le h2 h1.1).not_gt h1.2

variable (hc : ∀ k, Continuous (γ k))

theorem exists_of_mem_interior {e : CurveEdge hγ P} {x : X}
    (h : x ∈ (curveDrawing (P := P) hc).interior e) :
    x ∉ P ∧ ∃ t ∈ Set.Ioo e.fst e.snd, γ e.1 t = x := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨fun h => (curveDrawing (P := P) hc).arc_ne_point e t ht ⟨_, h⟩ rfl, _,
    lineMap_mem_Ioo e.fst_lt_snd ht, rfl⟩

/-- Edges that cross lie on different curves. -/
theorem ne_of_crosses {e e' : CurveEdge hγ P} (h : (curveDrawing (P := P) hc).Crosses e e') :
    e.1 ≠ e'.1 := by
  obtain ⟨hne, x, hx, hx'⟩ := h
  obtain ⟨-, t, ht, rfl⟩ := exists_of_mem_interior hc hx
  obtain ⟨-, t', ht', h⟩ := exists_of_mem_interior hc hx'
  intro hk
  rw [← hk] at h
  obtain rfl := hγ _ h
  exact hne (CurveEdge.eq_of_mem hk ht ht')

theorem isProper_curveDrawing (hm : MeetAtMostOnce γ) :
    (curveDrawing (hγ := hγ) (P := P) hc).IsProper := by
  intro e e' h v hv hv'
  have hk := ne_of_crosses hc h
  obtain ⟨-, x, hx, hx'⟩ := h
  obtain ⟨hxP, t, -, rfl⟩ := exists_of_mem_interior hc hx
  obtain ⟨-, t', -, h⟩ := exists_of_mem_interior hc hx'
  have := hm _ _ hk ⟨⟨t, rfl⟩, ⟨t', h⟩⟩
    ⟨CurveEdge.mem_range_of_mem_ends hv, CurveEdge.mem_range_of_mem_ends hv'⟩
  exact hxP (this ▸ v.2)

/-- There is at most one crossing pair for every pair of curves. -/
theorem ncard_crossingPairs_curveDrawing_le [Fintype κ] (hm : MeetAtMostOnce γ) :
    (curveDrawing (hγ := hγ) (P := P) hc).crossingPairs.ncard ≤ (Fintype.card κ).choose 2 := by
  classical
  -- an edge is determined by its curve and the common point with the other curve
  have key {e e' f f' : CurveEdge hγ P} (h : (curveDrawing (P := P) hc).Crosses e e')
      (h' : (curveDrawing (P := P) hc).Crosses f f') (h1 : e.1 = f.1) (h2 : e'.1 = f'.1) :
      e = f := by
    have hk := ne_of_crosses hc h
    obtain ⟨-, x, hx, hx'⟩ := h
    obtain ⟨-, y, hy, hy'⟩ := h'
    obtain ⟨-, t, ht, rfl⟩ := exists_of_mem_interior hc hx
    obtain ⟨-, t', -, hxt⟩ := exists_of_mem_interior hc hx'
    obtain ⟨-, s, hs, rfl⟩ := exists_of_mem_interior hc hy
    obtain ⟨-, s', -, hys⟩ := exists_of_mem_interior hc hy'
    have := hm _ _ hk ⟨⟨t, rfl⟩, ⟨t', hxt⟩⟩ ⟨⟨s, by rw [h1]⟩, ⟨s', by rw [h2]; exact hys⟩⟩
    rw [← h1] at this
    obtain rfl := hγ _ this
    exact CurveEdge.eq_of_mem h1 ht hs
  rw [← Sym2.card_subtype_not_diag, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun z => ⟨Sym2.map Sigma.fst z.1, ?_⟩) fun z z' h => ?_
  · obtain ⟨z, hz⟩ := z
    induction z using Sym2.ind with | _ e e' => ?_
    exact fun h => ne_of_crosses hc hz (Sym2.mk_isDiag_iff.1 h)
  · obtain ⟨z, hz⟩ := z
    obtain ⟨z', hz'⟩ := z'
    induction z using Sym2.ind with | _ e e' => ?_
    induction z' using Sym2.ind with | _ f f' => ?_
    refine Subtype.ext ?_
    have h : s(e.1, e'.1) = s(f.1, f'.1) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.2 (Or.inl ⟨key hz hz' h1 h2, key hz.symm hz'.symm h2 h1⟩)
    · exact Sym2.eq_iff.2 (Or.inr ⟨key hz hz'.symm h1 h2, key hz.symm hz' h2 h1⟩)

end Graph

/-! ### The number of incidences -/

section Bounds

/-- `64 C(m, 2) ≤ 32 m²`. -/
private theorem choose_two_le (n m : ℕ) : 64 * n ^ 2 * m.choose 2 ≤ 32 * n ^ 2 * m ^ 2 := by
  have : m.choose 2 * 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd, sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  nlinarith

variable [TopologicalSpace X] [Fintype κ] {γ : κ → ℝ → X} (h : X ≃ₜ ℂ) (hc : ∀ k, Continuous (γ k))
  (hγ : ∀ k, Function.Injective (γ k)) (hm : MeetAtMostOnce γ) (P : Finset X)

include h hc hγ hm

open scoped Classical in
/-- **Points on curves**, the bound from the crossing lemma. Let `γ k` be `m` injective curves in
the plane, any two with at most one common point, and let `P` be a set of `n` points. If `e` is the
sum over the curves of the number of points on the curve minus one, then `e ≤ 4 n` or
`e³ ≤ 64 n² C(m, 2)`. -/
theorem sum_card_sub_one_pow_three_le :
    ∑ k, (#{x ∈ P | x ∈ Set.range (γ k)} - 1) ≤ 4 * #P ∨
      (∑ k, (#{x ∈ P | x ∈ Set.range (γ k)} - 1)) ^ 3 ≤
        64 * #P ^ 2 * (Fintype.card κ).choose 2 := by
  have h1 := sum_card_sub_one_le (hγ := hγ) (P := P)
  rcases le_total (4 * #P) (Nat.card (CurveEdge hγ P)) with h2 | h2
  · right
    have h3 := CrossingDrawing.card_pow_three_le h (isProper_curveDrawing (hγ := hγ) (P := P) hc hm)
      (CurveEdge.ends_injective hm) CurveEdge.not_isDiag_ends (by simpa using h2)
    rw [Nat.card_eq_fintype_card (α := P), Fintype.card_coe] at h3
    exact (Nat.pow_le_pow_left h1 3).trans (h3.trans (Nat.mul_le_mul_left _
      (ncard_crossingPairs_curveDrawing_le hc hm)))
  · exact Or.inl (h1.trans h2)

open scoped Classical in
/-- **Curves with many points.** Let `γ k` be `m` injective curves in the plane, any two with at
most one common point, and let `P` be a set of `n` points. If every curve contains at least `r + 1`
points of `P`, then `m r ≤ 4 n` or `m r³ ≤ 32 n²`. -/
theorem card_mul_pow_three_le_of_forall_le {r : ℕ}
    (hr : ∀ k, r + 1 ≤ #{x ∈ P | x ∈ Set.range (γ k)}) :
    Fintype.card κ * r ≤ 4 * #P ∨ Fintype.card κ * r ^ 3 ≤ 32 * #P ^ 2 := by
  have h1 : Fintype.card κ * r ≤ ∑ k, (#{x ∈ P | x ∈ Set.range (γ k)} - 1) := by
    rw [← card_univ, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun k _ => Nat.le_sub_one_of_lt (hr k)
  refine (sum_card_sub_one_pow_three_le h hc hγ hm P).imp h1.trans fun h2 => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
  · simp [h0]
  have h3 := (Nat.pow_le_pow_left h1 3).trans (h2.trans (choose_two_le _ _))
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos h0 2)
  calc _ = (Fintype.card κ * r) ^ 3 := by ring
    _ ≤ _ := h3
    _ = _ := by ring

open scoped Classical in
/-- **Incidences between points and curves** (after L. A. Székely, *Crossing numbers and hard Erdős
problems in discrete geometry*, 1997). Let `γ k` be `m` injective curves in the plane, any two with
at most one common point, and let `P` be a set of `n` points. The number of pairs of a point of `P`
and a curve that contains it is at most `2^(5/3) (n m)^(2/3) + 4 n + m`. -/
theorem card_incidences_curves_le :
    (∑ k, #{x ∈ P | x ∈ Set.range (γ k)} : ℕ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (#P * Fintype.card κ : ℝ) ^ (2 / 3 : ℝ) + 4 * #P +
        Fintype.card κ := by
  set e := ∑ k, (#{x ∈ P | x ∈ Set.range (γ k)} - 1) with he
  have h1 : ∑ k, #{x ∈ P | x ∈ Set.range (γ k)} ≤ e + Fintype.card κ := by
    rw [he, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by omega
  have h1' : ((∑ k, #{x ∈ P | x ∈ Set.range (γ k)} : ℕ) : ℝ) ≤ e + Fintype.card κ := by
    exact_mod_cast h1
  refine h1'.trans (add_le_add ?_ le_rfl)
  rcases sum_card_sub_one_pow_three_le h hc hγ hm P with h2 | h2
  · refine le_trans (by exact_mod_cast h2) (le_add_of_nonneg_left (by positivity))
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h3 : (e : ℝ) ^ 3 ≤ 32 * (#P : ℝ) ^ 2 * (Fintype.card κ : ℝ) ^ 2 := by
      exact_mod_cast h2.trans (choose_two_le _ _)
    refine le_of_pow_le_pow_left₀ (three_ne_zero) (by positivity) (h3.trans_eq ?_)
    have h4 : ((2 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have h5 (x : ℝ) (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    rw [mul_pow, h4, h5 _ (by positivity)]
    ring

end Bounds

end TopComb.Incidences

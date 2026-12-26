module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Convex chains of k-edges

Let `n` points `(x v, y v)` in the plane be given, with different first coordinates and no three of
them on a line. A *`k`-edge* is a pair of points such that exactly `k` of the other points lie below
the line through them.

* `TopComb.Incidences.exists_convex_chains`: **decomposition into convex chains**: the `k`-edges can
  be divided into at most `k + 1` classes such that the edges of each class form a chain that is the
  graph of a convex function.
* `TopComb.Incidences.exists_concave_chains`: they can be divided into at most `n - k - 1` classes
  such that the edges of each class form a chain that is the graph of a concave function.
* `TopComb.Incidences.card_crossing_kEdges_le`: **the number of crossings of `k`-edges**: at most
  `2 (k + 1) (n - k - 1)` ordered pairs of `k`-edges cross, since a convex and a concave chain have
  at most two crossings.

## The chains

A line that turns about a point `q` passes the other points one after the other. The number of
points below the line increases by one at the points to the right of `q` and decreases by one at the
points to the left. So between two `k`-edges that end in `q` there is a `k`-edge that starts in `q`.
The relation `TopComb.Incidences.Follows` joins a `k`-edge that ends in `q` to the next `k`-edge of
larger slope that starts in `q`.

## References

* T. K. Dey, *Improved bounds for planar k-sets and related problems*, Discrete Comput. Geom. 19
  (1998), 373–382.
-/

noncomputable section

open Finset Relation

namespace TopComb.Incidences

variable {V : Type*}

/-- The slope of the line through the points of `p` and `q`. -/
def edgeSlope (x y : V → ℝ) (p q : V) : ℝ :=
  (y q - y p) / (x q - x p)

/-- Different first coordinates, and no three points on a line. -/
structure InGeneralPosition (x y : V → ℝ) : Prop where
  injective : Function.Injective x
  slope_ne : ∀ p q r, p ≠ q → r ≠ q → p ≠ r → edgeSlope x y q p ≠ edgeSlope x y q r

/-- The value over `t` of the line through the points of `p` and `q`. -/
def edgeLine (x y : V → ℝ) (p q : V) (t : ℝ) : ℝ :=
  y p + edgeSlope x y p q * (t - x p)

theorem edgeSlope_comm (x y : V → ℝ) (p q : V) : edgeSlope x y p q = edgeSlope x y q p := by
  rw [edgeSlope, edgeSlope, ← neg_sub (y p), ← neg_sub (x p), neg_div_neg_eq]

variable {x y : V → ℝ}

theorem edgeSlope_mul {p q : V} (h : x p ≠ x q) :
    edgeSlope x y p q * (x q - x p) = y q - y p :=
  div_mul_cancel₀ _ (sub_ne_zero.2 h.symm)

theorem edgeLine_left (p q : V) : edgeLine x y p q (x p) = y p := by
  simp [edgeLine]

theorem edgeLine_right {p q : V} (h : x p ≠ x q) : edgeLine x y p q (x q) = y q := by
  rw [edgeLine, edgeSlope_mul h]
  ring

/-- Only the points of `p` and `q` lie on the line through these points. -/
theorem InGeneralPosition.eq_or_eq (h : InGeneralPosition x y) {p q r : V} (hpq : p ≠ q)
    (hr : edgeLine x y p q (x r) = y r) : r = p ∨ r = q := by
  by_contra! hne
  refine h.slope_ne q p r hpq.symm hne.1 hne.2.symm ?_
  have h1 : x r - x p ≠ 0 := sub_ne_zero.2 (h.injective.ne hne.1)
  conv_rhs => rw [edgeSlope]
  rw [eq_div_iff h1, ← hr, edgeLine]
  ring

variable [Fintype V]

/-- The points below the line of slope `m` through the point of `q`. -/
def pointsBelow (x y : V → ℝ) (q : V) (m : ℝ) : Finset V :=
  {r | y r - y q < m * (x r - x q)}

theorem mem_pointsBelow {q r : V} {m : ℝ} :
    r ∈ pointsBelow x y q m ↔ y r - y q < m * (x r - x q) := by
  simp [pointsBelow]

theorem mem_pointsBelow_right {q r : V} {m : ℝ} (h : x q < x r) :
    r ∈ pointsBelow x y q m ↔ edgeSlope x y q r < m := by
  rw [mem_pointsBelow, edgeSlope, div_lt_iff₀ (sub_pos.2 h)]

theorem mem_pointsBelow_left {q r : V} {m : ℝ} (h : x r < x q) :
    r ∈ pointsBelow x y q m ↔ m < edgeSlope x y q r := by
  rw [mem_pointsBelow, edgeSlope, lt_div_iff_of_neg (sub_neg.2 h)]

theorem self_notMem_pointsBelow (q : V) (m : ℝ) : q ∉ pointsBelow x y q m := by
  simp [mem_pointsBelow]

/-- The points below a line do not depend on the choice of a point on the line. -/
theorem pointsBelow_edgeSlope {p q : V} (h : x p ≠ x q) :
    pointsBelow x y p (edgeSlope x y p q) = pointsBelow x y q (edgeSlope x y p q) := by
  ext r
  have := edgeSlope_mul (y := y) h
  rw [mem_pointsBelow, mem_pointsBelow]
  constructor <;> intro h1 <;> linarith

/-- **A `k`-edge** from `p` to `q`, where `p` is to the left of `q`: exactly `k` points lie below
the line through `p` and `q`. -/
def IsKEdge (x y : V → ℝ) (k : ℕ) (e : V × V) : Prop :=
  x e.1 < x e.2 ∧ #(pointsBelow x y e.1 (edgeSlope x y e.1 e.2)) = k

variable {k : ℕ}

theorem isKEdge_iff_right {p q : V} :
    IsKEdge x y k (p, q) ↔ x p < x q ∧ #(pointsBelow x y q (edgeSlope x y q p)) = k := by
  refine and_congr_right fun h => ?_
  rw [edgeSlope_comm x y q p, pointsBelow_edgeSlope h.ne]

/-! ### Turning a line about a point -/

section Turning

variable (h : InGeneralPosition x y) {p q : V}
include h

/-- While a line turns, the number of points below it does not jump over `k`. -/
theorem exists_isKEdge_of_le_card (hp : IsKEdge x y k (p, q)) {r : V} (hqr : x q < x r)
    (hs : edgeSlope x y q p < edgeSlope x y q r)
    (hk : k ≤ #(pointsBelow x y q (edgeSlope x y q r))) :
    ∃ r', IsKEdge x y k (q, r') ∧ edgeSlope x y q p < edgeSlope x y q r' ∧
      edgeSlope x y q r' ≤ edgeSlope x y q r := by
  classical
  obtain ⟨hpq, hpk⟩ := isKEdge_iff_right.1 hp
  have hpq' : p ≠ q := fun h' => hpq.ne (by rw [h'])
  -- the first point to the right with at least `k` points below the line
  obtain ⟨r₁, hr₁, hmin⟩ := exists_min_image
    ({r' | x q < x r' ∧ edgeSlope x y q p < edgeSlope x y q r' ∧
      k ≤ #(pointsBelow x y q (edgeSlope x y q r'))} : Finset V) (fun r' => edgeSlope x y q r')
    ⟨r, mem_filter.2 ⟨mem_univ _, hqr, hs, hk⟩⟩
  obtain ⟨-, hqr₁, hs₁, hk₁⟩ := mem_filter.1 hr₁
  refine ⟨r₁, ⟨hqr₁, le_antisymm ?_ hk₁⟩, hs₁, hmin r (mem_filter.2 ⟨mem_univ _, hqr, hs, hk⟩)⟩
  dsimp only
  rcases ({r' | x q < x r' ∧ edgeSlope x y q p < edgeSlope x y q r' ∧
      edgeSlope x y q r' < edgeSlope x y q r₁} : Finset V).eq_empty_or_nonempty with h0 | h0
  · rw [← hpk]
    refine card_le_card fun z hz => ?_
    rcases lt_trichotomy (x z) (x q) with hzq | hzq | hzq
    · rw [mem_pointsBelow_left hzq] at hz ⊢
      exact hs₁.trans hz
    · rw [h.injective hzq] at hz
      exact (self_notMem_pointsBelow _ _ hz).elim
    · rw [mem_pointsBelow_right hzq] at hz ⊢
      by_contra! hle
      refine eq_empty_iff_forall_notMem.1 h0 z (mem_filter.2 ⟨mem_univ _, hzq, ?_, hz⟩)
      refine lt_of_le_of_ne hle (h.slope_ne p q z hpq' (fun h' => hzq.ne (by rw [h'])) ?_)
      rintro rfl
      exact lt_asymm hpq hzq
  · -- the point that the line passes immediately before `r₁`
    obtain ⟨r₀, hr₀, hmax⟩ := exists_max_image _ (fun r' => edgeSlope x y q r') h0
    obtain ⟨-, hqr₀, hs₀, hs₀₁⟩ := mem_filter.1 hr₀
    have hlt : #(pointsBelow x y q (edgeSlope x y q r₀)) < k := by
      by_contra! hle
      exact absurd (hmin r₀ (mem_filter.2 ⟨mem_univ _, hqr₀, hs₀, hle⟩)) (not_le.2 hs₀₁)
    have hsub : pointsBelow x y q (edgeSlope x y q r₁) ⊆
        insert r₀ (pointsBelow x y q (edgeSlope x y q r₀)) := by
      intro z hz
      rw [mem_insert]
      by_cases hzr : z = r₀
      · exact Or.inl hzr
      right
      rcases lt_trichotomy (x z) (x q) with hzq | hzq | hzq
      · rw [mem_pointsBelow_left hzq] at hz ⊢
        exact hs₀₁.trans hz
      · rw [h.injective hzq] at hz
        exact (self_notMem_pointsBelow _ _ hz).elim
      · rw [mem_pointsBelow_right hzq] at hz ⊢
        refine lt_of_le_of_ne ?_ (h.slope_ne z q r₀ (fun h' => hzq.ne (by rw [h']))
          (fun h' => hqr₀.ne (by rw [h'])) hzr)
        by_contra! hgt
        exact absurd (hmax z (mem_filter.2 ⟨mem_univ _, hzq, hs₀.trans hgt, hz⟩)) (not_le.2 hgt)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega

/-- Between two `k`-edges that end in `q` there is a `k`-edge that starts in `q`. -/
theorem exists_isKEdge_between {p' : V} (hp : IsKEdge x y k (p, q)) (hp' : IsKEdge x y k (p', q))
    (hs : edgeSlope x y q p < edgeSlope x y q p') :
    ∃ r, IsKEdge x y k (q, r) ∧ edgeSlope x y q p < edgeSlope x y q r ∧
      edgeSlope x y q r < edgeSlope x y q p' := by
  classical
  obtain ⟨hpq, hpk⟩ := isKEdge_iff_right.1 hp
  obtain ⟨hpq', hpk'⟩ := isKEdge_iff_right.1 hp'
  have hnot : p' ∉ pointsBelow x y q (edgeSlope x y q p') := by
    rw [mem_pointsBelow_left hpq']
    exact lt_irrefl _
  rcases ({r | x q < x r ∧ edgeSlope x y q p < edgeSlope x y q r ∧
      edgeSlope x y q r < edgeSlope x y q p'} : Finset V).eq_empty_or_nonempty with h0 | h0
  · have hsub : insert p' (pointsBelow x y q (edgeSlope x y q p')) ⊆
        pointsBelow x y q (edgeSlope x y q p) := by
      refine insert_subset ((mem_pointsBelow_left hpq').2 hs) fun z hz => ?_
      rcases lt_trichotomy (x z) (x q) with hzq | hzq | hzq
      · rw [mem_pointsBelow_left hzq] at hz ⊢
        exact hs.trans hz
      · rw [h.injective hzq] at hz
        exact (self_notMem_pointsBelow _ _ hz).elim
      · rw [mem_pointsBelow_right hzq] at hz ⊢
        by_contra! hle
        refine eq_empty_iff_forall_notMem.1 h0 z (mem_filter.2 ⟨mem_univ _, hzq, ?_, hz⟩)
        refine lt_of_le_of_ne hle (h.slope_ne p q z (fun h' => hpq.ne (by rw [h']))
          (fun h' => hzq.ne (by rw [h'])) ?_)
        rintro rfl
        exact lt_asymm hpq hzq
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    omega
  · obtain ⟨r, hr, hmax⟩ := exists_max_image _ (fun r' => edgeSlope x y q r') h0
    obtain ⟨-, hqr, hs₀, hs₁⟩ := mem_filter.1 hr
    have hsub : insert p' (pointsBelow x y q (edgeSlope x y q p')) ⊆
        insert r (pointsBelow x y q (edgeSlope x y q r)) := by
      refine insert_subset (mem_insert_of_mem ((mem_pointsBelow_left hpq').2 hs₁)) fun z hz => ?_
      rw [mem_insert]
      by_cases hzr : z = r
      · exact Or.inl hzr
      right
      rcases lt_trichotomy (x z) (x q) with hzq | hzq | hzq
      · rw [mem_pointsBelow_left hzq] at hz ⊢
        exact hs₁.trans hz
      · rw [h.injective hzq] at hz
        exact (self_notMem_pointsBelow _ _ hz).elim
      · rw [mem_pointsBelow_right hzq] at hz ⊢
        refine lt_of_le_of_ne ?_ (h.slope_ne z q r (fun h' => hzq.ne (by rw [h']))
          (fun h' => hqr.ne (by rw [h'])) hzr)
        by_contra! hgt
        exact absurd (hmax z (mem_filter.2 ⟨mem_univ _, hzq, hs₀.trans hgt, hz⟩)) (not_le.2 hgt)
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_insert_of_notMem hnot] at h1
    obtain ⟨r', hr', h2, h3⟩ := exists_isKEdge_of_le_card h hp hqr hs₀ (by omega)
    exact ⟨r', hr', h2, h3.trans_lt hs₁⟩

/-- If more than `k` points lie to the right of `q`, then every `k`-edge that ends in `q` is
followed by a `k`-edge that starts in `q`. -/
theorem exists_isKEdge_of_lt_card (hp : IsKEdge x y k (p, q))
    (hq : k < #({r | x q < x r} : Finset V)) :
    ∃ r, IsKEdge x y k (q, r) ∧ edgeSlope x y q p < edgeSlope x y q r := by
  classical
  obtain ⟨hpq, hpk⟩ := isKEdge_iff_right.1 hp
  obtain ⟨r, hr, hmax⟩ := exists_max_image _ (fun r' => edgeSlope x y q r')
    (card_pos.1 (Nat.zero_lt_of_lt hq))
  have hqr := (mem_filter.1 hr).2
  have hne : p ≠ r := by
    rintro rfl
    exact lt_asymm hpq hqr
  rcases (h.slope_ne p q r (fun h' => hpq.ne (by rw [h'])) (fun h' => hqr.ne (by rw [h']))
    hne).lt_or_gt with hs | hs
  · obtain ⟨r', hr', h2, -⟩ := exists_isKEdge_of_le_card h hp hqr hs (by
      have hsub : ({r | x q < x r} : Finset V).erase r ⊆
          pointsBelow x y q (edgeSlope x y q r) := by
        intro z hz
        obtain ⟨hzr, hz⟩ := mem_erase.1 hz
        have hzq := (mem_filter.1 hz).2
        rw [mem_pointsBelow_right hzq]
        exact lt_of_le_of_ne (hmax z hz) (h.slope_ne z q r (fun h' => hzq.ne (by rw [h']))
          (fun h' => hqr.ne (by rw [h'])) hzr)
      have := card_le_card hsub
      rw [card_erase_of_mem hr] at this
      omega)
    exact ⟨r', hr', h2⟩
  · refine absurd (card_le_card (?_ : ({r | x q < x r} : Finset V) ⊆
      pointsBelow x y q (edgeSlope x y q p))) (by omega)
    intro z hz
    rw [mem_pointsBelow_right (mem_filter.1 hz).2]
    exact (hmax z hz).trans_lt hs

end Turning

/-! ### Chains -/

/-- The `k`-edges. -/
abbrev KEdge (x y : V → ℝ) (k : ℕ) : Type _ :=
  {e : V × V // IsKEdge x y k e}

namespace KEdge

/-- The slope of a `k`-edge. -/
def slope (e : KEdge x y k) : ℝ := edgeSlope x y e.1.1 e.1.2

/-- The line of a `k`-edge. -/
def line (e : KEdge x y k) (t : ℝ) : ℝ := edgeLine x y e.1.1 e.1.2 t

theorem lt (e : KEdge x y k) : x e.1.1 < x e.1.2 := e.2.1

theorem line_eq_left (e : KEdge x y k) (t : ℝ) : e.line t = y e.1.1 + e.slope * (t - x e.1.1) :=
  rfl

theorem line_eq_right (e : KEdge x y k) (t : ℝ) : e.line t = y e.1.2 + e.slope * (t - x e.1.2) := by
  have := edgeSlope_mul (y := y) e.lt.ne
  rw [line, edgeLine, slope]
  linarith

end KEdge

/-- The edge `f` *follows* the edge `e`: it starts at the end of `e` and has a larger slope, and no
edge with the same end as `e` has a slope between these two slopes. -/
def Follows (e f : KEdge x y k) : Prop :=
  e.1.2 = f.1.1 ∧ e.slope < f.slope ∧
    ∀ g : KEdge x y k, g.1.2 = e.1.2 → e.slope < g.slope → ¬ g.slope < f.slope

theorem Follows.line_le {e f : KEdge x y k} (h : Follows e f) {t : ℝ} (ht : x e.1.2 ≤ t) :
    e.line t ≤ f.line t := by
  rw [e.line_eq_right, f.line_eq_left, ← h.1]
  exact add_le_add_right (mul_le_mul_of_nonneg_right h.2.1.le (sub_nonneg.2 ht)) _

theorem Follows.le_line {e f : KEdge x y k} (h : Follows e f) {t : ℝ} (ht : t ≤ x e.1.2) :
    f.line t ≤ e.line t := by
  rw [e.line_eq_right, f.line_eq_left, ← h.1]
  exact add_le_add_right (mul_le_mul_of_nonpos_right h.2.1.le (sub_nonpos.2 ht)) _

/-- The edges of a chain are the edges of the graph of a convex function. -/
theorem chain_convex {e f : KEdge x y k} (h : ReflTransGen Follows e f) :
    (∀ t, x f.1.1 ≤ t → e.line t ≤ f.line t) ∧ (∀ t, t ≤ x e.1.2 → f.line t ≤ e.line t) ∧
      (e = f ∨ x e.1.2 ≤ x f.1.1) := by
  induction h with
  | refl => exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl, Or.inl rfl⟩
  | @tail f g _ hfg ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h4 : x e.1.2 ≤ x f.1.2 := by
      rcases h3 with rfl | h3
      · exact le_rfl
      · exact h3.trans f.lt.le
    refine ⟨fun t ht => ?_, fun t ht => ?_, Or.inr (h4.trans_eq (by rw [hfg.1]))⟩
    · rw [← hfg.1] at ht
      exact (h1 t (f.lt.le.trans ht)).trans (hfg.line_le ht)
    · exact (hfg.le_line (ht.trans h4)).trans (h2 t ht)

variable (h : InGeneralPosition x y)
include h

theorem follows_left_unique {e e' f : KEdge x y k} (h1 : Follows e f) (h2 : Follows e' f) :
    e = e' := by
  have h3 : e.1.2 = e'.1.2 := h1.1.trans h2.1.symm
  by_contra hne
  have h4 : e.1.1 ≠ e'.1.1 := fun h' => hne (Subtype.ext (Prod.ext h' h3))
  have h5 : e.slope ≠ e'.slope := by
    rw [KEdge.slope, KEdge.slope, edgeSlope_comm x y _ e.1.2, edgeSlope_comm x y _ e'.1.2, ← h3]
    exact h.slope_ne _ _ _ (fun h' => e.lt.ne (by rw [h']))
      (fun h' => e'.lt.ne (by rw [h', h3])) h4
  rcases h5.lt_or_gt with h6 | h6
  · exact h1.2.2 e' h3.symm h6 h2.2.1
  · exact h2.2.2 e h3 h6 h1.2.1

/-- An edge is followed by another one if a `k`-edge of larger slope starts at its end. -/
theorem exists_follows {e : KEdge x y k} {r : V} (hr : IsKEdge x y k (e.1.2, r))
    (hs : edgeSlope x y e.1.2 e.1.1 < edgeSlope x y e.1.2 r) : ∃ f, Follows e f := by
  classical
  obtain ⟨r₁, hr₁, hmin⟩ := exists_min_image
    ({r | x e.1.2 < x r ∧ #(pointsBelow x y e.1.2 (edgeSlope x y e.1.2 r)) = k ∧
      edgeSlope x y e.1.2 e.1.1 < edgeSlope x y e.1.2 r} : Finset V)
    (fun r => edgeSlope x y e.1.2 r) ⟨r, mem_filter.2 ⟨mem_univ _, hr.1, hr.2, hs⟩⟩
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hr₁
  refine ⟨⟨(e.1.2, r₁), h1, h2⟩, rfl, ?_, fun g hg h4 h5 => ?_⟩
  · rw [KEdge.slope, edgeSlope_comm]
    exact h3
  · obtain ⟨⟨a, b⟩, hab⟩ := g
    dsimp only at hg
    subst hg
    rw [KEdge.slope, edgeSlope_comm, KEdge.slope, edgeSlope_comm x y a] at h4
    rw [KEdge.slope, edgeSlope_comm, KEdge.slope] at h5
    obtain ⟨r₂, h6, h7, h8⟩ := exists_isKEdge_between h (p := e.1.1) e.2 hab h4
    exact absurd (hmin r₂ (mem_filter.2 ⟨mem_univ _, h6.1, h6.2, h7⟩)) (not_le.2 (h8.trans h5))

/-- An edge without a following edge ends in a point with at most `k` points to the right. -/
theorem card_right_le_of_forall_not_follows {e : KEdge x y k} (he : ∀ f, ¬ Follows e f) :
    #({r | x e.1.2 < x r} : Finset V) ≤ k := by
  by_contra! hlt
  obtain ⟨r, hr, hs⟩ := exists_isKEdge_of_lt_card h (p := e.1.1) (q := e.1.2) e.2 hlt
  obtain ⟨f, hf⟩ := exists_follows h hr hs
  exact he f hf

/-- Different edges without following edges have different ends. -/
theorem eq_of_forall_not_follows {e e' : KEdge x y k} (he : ∀ f, ¬ Follows e f)
    (he' : ∀ f, ¬ Follows e' f) (hee : e.1.2 = e'.1.2) : e = e' := by
  have key {e e' : KEdge x y k} (he : ∀ f, ¬ Follows e f) (hee : e.1.2 = e'.1.2) :
      ¬ edgeSlope x y e.1.2 e.1.1 < edgeSlope x y e'.1.2 e'.1.1 := fun hlt => by
    rw [← hee] at hlt
    obtain ⟨r, hr, hs, -⟩ := exists_isKEdge_between h (p := e.1.1) e.2 (by
      rw [hee]
      exact e'.2) hlt
    obtain ⟨f, hf⟩ := exists_follows h hr hs
    exact he f hf
  have h1 := le_antisymm (not_lt.1 (key he' hee.symm)) (not_lt.1 (key he hee))
  by_contra hne
  rw [← hee] at h1
  exact h.slope_ne _ _ _ (fun h' => e.lt.ne (by rw [h'])) (fun h' => e'.lt.ne (by rw [h', hee]))
    (fun h' => hne (Subtype.ext (Prod.ext h' hee))) h1

/-- **Decomposition of the `k`-edges into convex chains** (T. K. Dey, *Improved bounds for planar
k-sets and related problems*, 1998). There is a map `c` from the `k`-edges to a set of at most `k +
1` elements such that two edges with the same value of `c` lie on the graph of a convex function:
the line of each of them lies below the other one, and different edges lie over disjoint intervals.
-/
theorem exists_convex_chains (k : ℕ) :
    ∃ (c : KEdge x y k → V) (A : Finset V), #A ≤ k + 1 ∧ (∀ e, c e ∈ A) ∧
      ∀ e e', c e = c e' → ∀ t ∈ Set.Ioo (x e'.1.1) (x e'.1.2),
        e.line t ≤ e'.line t ∧ (t ∈ Set.Ioo (x e.1.1) (x e.1.2) → e = e') := by
  classical
  have := Fintype.ofFinite (KEdge x y k)
  -- the last edge of a chain
  have hlast (e : KEdge x y k) : ∃ f, ReflTransGen Follows e f ∧ ∀ g, ¬ Follows f g := by
    obtain ⟨f, hf, hmax⟩ := exists_max_image
      ({f | ReflTransGen Follows e f} : Finset (KEdge x y k)) (fun f => x f.1.2)
      ⟨e, mem_filter.2 ⟨mem_univ _, ReflTransGen.refl⟩⟩
    have hf := (mem_filter.1 hf).2
    refine ⟨f, hf, fun g hfg => ?_⟩
    have h1 := hmax g (mem_filter.2 ⟨mem_univ _, hf.tail hfg⟩)
    have h2 := g.lt
    rw [← hfg.1] at h2
    exact absurd h1 (not_le.2 h2)
  choose l hl hl' using hlast
  refine ⟨fun e => (l e).1.2, ({q | #({r | x q < x r} : Finset V) ≤ k} : Finset V), ?_,
    fun e => mem_filter.2 ⟨mem_univ _, card_right_le_of_forall_not_follows h (hl' e)⟩, ?_⟩
  · rcases ({q | #({r | x q < x r} : Finset V) ≤ k} : Finset V).eq_empty_or_nonempty with h0 | h0
    · rw [h0]
      simp
    · obtain ⟨q, hq, hmin⟩ := exists_min_image _ x h0
      have hsub : ({q | #({r | x q < x r} : Finset V) ≤ k} : Finset V) ⊆
          insert q ({r | x q < x r} : Finset V) := by
        intro z hz
        rcases (hmin z hz).eq_or_lt with h1 | h1
        · exact mem_insert.2 (Or.inl (h.injective h1.symm))
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h1⟩)
      exact ((card_le_card hsub).trans (card_insert_le _ _)).trans
        (Nat.succ_le_succ (mem_filter.1 hq).2)
  · intro e e' hee t ht
    have h1 : l e = l e' := eq_of_forall_not_follows h (hl' e) (hl' e') hee
    have h2 : ReflTransGen Follows e e' ∨ ReflTransGen Follows e' e := by
      have h3 := ReflTransGen.total_of_right_unique
        (r := Function.swap (Follows (x := x) (y := y) (k := k)))
        (fun a b c hab hac => follows_left_unique h hab hac) (hl e).swap (h1 ▸ (hl e').swap)
      rcases h3 with h3 | h3
      · exact Or.inr (reflTransGen_swap.1 h3)
      · exact Or.inl (reflTransGen_swap.1 h3)
    rcases h2 with h2 | h2
    · obtain ⟨h3, -, h5⟩ := chain_convex h2
      exact ⟨h3 t ht.1.le, fun ht' => h5.resolve_right (not_le.2 (ht.1.trans ht'.2))⟩
    · obtain ⟨-, h4, h5⟩ := chain_convex h2
      exact ⟨h4 t ht.2.le, fun ht' => (h5.resolve_right (not_le.2 (ht'.1.trans ht.2))).symm⟩

omit [Fintype V] h in
theorem edgeSlope_neg (p q : V) : edgeSlope x (fun v => -y v) p q = -edgeSlope x y p q := by
  rw [edgeSlope, edgeSlope, ← neg_div]
  ring

omit [Fintype V] in
theorem InGeneralPosition.neg : InGeneralPosition x fun v => -y v where
  injective := h.injective
  slope_ne p q r h1 h2 h3 := by
    rw [edgeSlope_neg, edgeSlope_neg]
    exact fun h' => h.slope_ne p q r h1 h2 h3 (neg_injective h')

/-- Reflection of the points: `n - 2 - k` points lie above the line of a `k`-edge. -/
theorem IsKEdge.neg {e : V × V} (he : IsKEdge x y k e) :
    k + 2 ≤ Fintype.card V ∧ IsKEdge x (fun v => -y v) (Fintype.card V - 2 - k) e := by
  classical
  obtain ⟨p, q⟩ := e
  obtain ⟨hpq, hk⟩ := he
  dsimp only at hpq hk
  have hne : p ≠ q := fun h' => hpq.ne (by rw [h'])
  set A := pointsBelow x y p (edgeSlope x y p q) with hA
  set B := pointsBelow x (fun v => -y v) p (edgeSlope x (fun v => -y v) p q) with hB
  have hmB (r : V) : r ∈ B ↔ edgeSlope x y p q * (x r - x p) < y r - y p := by
    rw [hB, mem_pointsBelow, edgeSlope_neg]
    constructor <;> intro h' <;> linarith
  have hAB : Disjoint A B := disjoint_left.2 fun r h1 h2 =>
    lt_asymm (mem_pointsBelow.1 h1) ((hmB r).1 h2)
  have hpqAB : Disjoint ({p, q} : Finset V) (A ∪ B) := by
    have := edgeSlope_mul (y := y) hpq.ne
    rw [disjoint_left]
    intro r hr hr'
    rcases mem_insert.1 hr with rfl | hr
    · rcases mem_union.1 hr' with h' | h'
      · exact self_notMem_pointsBelow _ _ h'
      · rw [hmB] at h'
        simp at h'
    · rw [mem_singleton] at hr
      subst hr
      rcases mem_union.1 hr' with h' | h'
      · rw [hA, mem_pointsBelow] at h'
        linarith
      · rw [hmB] at h'
        linarith
  have hun : ({p, q} : Finset V) ∪ (A ∪ B) = univ := by
    refine eq_univ_of_forall fun r => ?_
    rcases lt_trichotomy (y r - y p) (edgeSlope x y p q * (x r - x p)) with h' | h' | h'
    · exact mem_union_right _ (mem_union_left _ (mem_pointsBelow.2 h'))
    · refine mem_union_left _ ?_
      have : edgeLine x y p q (x r) = y r := by
        rw [edgeLine]
        linarith
      simpa using h.eq_or_eq hne this
    · exact mem_union_right _ (mem_union_right _ ((hmB r).2 h'))
  have hc := card_union_of_disjoint hpqAB
  rw [hun, card_union_of_disjoint hAB, card_pair hne, hk, card_univ] at hc
  refine ⟨by omega, hpq, ?_⟩
  change #B = _
  omega

/-- **Decomposition of the `k`-edges into concave chains**, at most `n - k - 1` for `n` points. -/
theorem exists_concave_chains (k : ℕ) :
    ∃ (c : KEdge x y k → V) (A : Finset V), #A ≤ Fintype.card V - 1 - k ∧ (∀ e, c e ∈ A) ∧
      ∀ e e', c e = c e' → ∀ t ∈ Set.Ioo (x e'.1.1) (x e'.1.2),
        e'.line t ≤ e.line t ∧ (t ∈ Set.Ioo (x e.1.1) (x e.1.2) → e = e') := by
  rcases isEmpty_or_nonempty (KEdge x y k) with h0 | ⟨⟨e₀⟩⟩
  · exact ⟨fun e => h0.elim e, ∅, by simp, fun e => h0.elim e, fun e => h0.elim e⟩
  have hk := (e₀.2.neg h).1
  obtain ⟨c, A, hA, hc, hcc⟩ := exists_convex_chains h.neg (Fintype.card V - 2 - k)
  let φ : KEdge x y k → KEdge x (fun v => -y v) (Fintype.card V - 2 - k) := fun e =>
    ⟨e.1, (e.2.neg h).2⟩
  have hφ (e : KEdge x y k) (t : ℝ) : (φ e).line t = -e.line t := by
    simp only [φ, KEdge.line, edgeLine, edgeSlope_neg]
    ring
  refine ⟨fun e => c (φ e), A, by omega, fun e => hc _, fun e e' hee t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hcc (φ e) (φ e') hee t ht
  rw [hφ, hφ] at h1
  exact ⟨neg_le_neg_iff.1 h1, fun ht' => Subtype.ext (congrArg (fun e => e.1) (h2 ht'))⟩

/-! ### Crossings -/

omit h in
/-- Two different `k`-edges *cross* if they have a common point over an interior point of both. -/
def KEdge.Cross (e f : KEdge x y k) : Prop :=
  e ≠ f ∧ ∃ t, t ∈ Set.Ioo (x e.1.1) (x e.1.2) ∧ t ∈ Set.Ioo (x f.1.1) (x f.1.2) ∧
    e.line t = f.line t

/-- Different `k`-edges are on different lines. -/
theorem KEdge.eq_of_line_eq {e f : KEdge x y k} (hef : ∀ t, e.line t = f.line t) : e = f := by
  have h1 : f.1.1 = e.1.1 ∨ f.1.1 = e.1.2 := h.eq_or_eq (fun h' => e.lt.ne (by rw [h']))
    ((hef _).trans (edgeLine_left _ _))
  have h2 : f.1.2 = e.1.1 ∨ f.1.2 = e.1.2 := h.eq_or_eq (fun h' => e.lt.ne (by rw [h']))
    ((hef _).trans (edgeLine_right f.lt.ne))
  have h3 := e.lt
  have h4 := f.lt
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2] at h4
    exact (lt_irrefl _ h4).elim
  · exact (Subtype.ext (Prod.ext h1 h2)).symm
  · rw [h1, h2] at h4
    exact (lt_asymm h3 h4).elim
  · rw [h1, h2] at h4
    exact (lt_irrefl _ h4).elim

open scoped Classical in
/-- **The number of crossings of `k`-edges** (T. K. Dey, *Improved bounds for planar k-sets and
related problems*, 1998). For `n` points in general position there are at most `2 (k + 1) (n - k -
1)` ordered pairs of `k`-edges that cross. -/
theorem card_crossing_kEdges_le [Fintype (KEdge x y k)] :
    #({p | p.1.Cross p.2} : Finset (KEdge x y k × KEdge x y k)) ≤
      2 * ((k + 1) * (Fintype.card V - 1 - k)) := by
  obtain ⟨c, A, hA, hc, hcc⟩ := exists_convex_chains h k
  obtain ⟨d, B, hB, hd, hdd⟩ := exists_concave_chains h k
  set Z : Finset (KEdge x y k × KEdge x y k) := {p | p.1.Cross p.2} with hZ
  have hτ (p : KEdge x y k × KEdge x y k) : ∃ t, p ∈ Z → t ∈ Set.Ioo (x p.1.1.1) (x p.1.1.2) ∧
      t ∈ Set.Ioo (x p.2.1.1) (x p.2.1.2) ∧ p.1.line t = p.2.line t := by
    by_cases hp : p ∈ Z
    · obtain ⟨-, t, ht⟩ := (mem_filter.1 hp).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => (hp h').elim⟩
  choose τ hτ using hτ
  refine (card_le_mul_card_image (f := fun p => (c p.1, d p.2)) Z 2 fun a _ => ?_).trans
    (Nat.mul_le_mul_left 2 ((card_le_card (?_ : _ ⊆ A ×ˢ B)).trans ?_))
  · by_contra! hlt
    obtain ⟨p₁, h₁, p₂, h₂, p₃, h₃, h₁₂, h₁₃, h₂₃⟩ := two_lt_card.1 hlt
    -- three crossings of a convex and a concave chain
    have key {p₁ p₂ p₃ : KEdge x y k × KEdge x y k} (h₁ : p₁ ∈ {p ∈ Z | (c p.1, d p.2) = a})
        (h₂ : p₂ ∈ {p ∈ Z | (c p.1, d p.2) = a}) (h₃ : p₃ ∈ {p ∈ Z | (c p.1, d p.2) = a})
        (h12 : τ p₁ < τ p₂) (h23 : τ p₂ < τ p₃) : False := by
      obtain ⟨hz₁, h₁⟩ := mem_filter.1 h₁
      obtain ⟨hz₂, h₂⟩ := mem_filter.1 h₂
      obtain ⟨hz₃, h₃⟩ := mem_filter.1 h₃
      have e1 := Prod.ext_iff.1 (h₂.trans h₁.symm)
      have e3 := Prod.ext_iff.1 (h₂.trans h₃.symm)
      obtain ⟨a1, a2, a3⟩ := hτ p₁ hz₁
      obtain ⟨b1, b2, b3⟩ := hτ p₂ hz₂
      obtain ⟨c1, c2, c3⟩ := hτ p₃ hz₃
      have g1 := (hcc _ _ e1.1 _ a1).1
      have g2 := (hdd _ _ e1.2 _ a2).1
      have g3 := (hcc _ _ e3.1 _ c1).1
      have g4 := (hdd _ _ e3.2 _ c2).1
      have g5 : p₂.1.line (τ p₁) ≤ p₂.2.line (τ p₁) := by linarith
      have g6 : p₂.1.line (τ p₃) ≤ p₂.2.line (τ p₃) := by linarith
      have haff (e : KEdge x y k) (t : ℝ) :
          e.line t = e.line (τ p₂) + e.slope * (t - τ p₂) := by
        simp only [KEdge.line, KEdge.slope, edgeLine]
        ring
      rw [haff p₂.1, haff p₂.2, b3] at g5 g6
      have h7 : p₂.1.slope = p₂.2.slope := by
        refine le_antisymm ?_ ?_
        · refine le_of_mul_le_mul_right ?_ (sub_pos.2 h23)
          linarith
        · refine le_of_mul_le_mul_right ?_ (sub_pos.2 h12)
          linarith
      exact (mem_filter.1 hz₂).2.1 (KEdge.eq_of_line_eq h fun t => by
        rw [haff p₂.1, haff p₂.2, b3, h7])
    have hinj {p p' : KEdge x y k × KEdge x y k} (hp : p ∈ {p ∈ Z | (c p.1, d p.2) = a})
        (hp' : p' ∈ {p ∈ Z | (c p.1, d p.2) = a}) (hne : p ≠ p') : τ p ≠ τ p' := by
      intro hττ
      obtain ⟨hz, hp⟩ := mem_filter.1 hp
      obtain ⟨hz', hp'⟩ := mem_filter.1 hp'
      have e1 := Prod.ext_iff.1 (hp.trans hp'.symm)
      obtain ⟨a1, a2, -⟩ := hτ p hz
      obtain ⟨b1, b2, -⟩ := hτ p' hz'
      rw [hττ] at a1 a2
      exact hne (Prod.ext ((hcc _ _ e1.1 _ b1).2 a1) ((hdd _ _ e1.2 _ b2).2 a2))
    rcases (hinj h₁ h₂ h₁₂).lt_or_gt with h1 | h1 <;>
      rcases (hinj h₂ h₃ h₂₃).lt_or_gt with h2 | h2 <;>
        rcases (hinj h₁ h₃ h₁₃).lt_or_gt with h3 | h3
    · exact key h₁ h₂ h₃ h1 h2
    · linarith
    · exact key h₁ h₃ h₂ h3 h2
    · exact key h₃ h₁ h₂ h3 h1
    · exact key h₂ h₁ h₃ h1 h3
    · exact key h₂ h₃ h₁ h2 h3
    · linarith
    · exact key h₃ h₂ h₁ h2 h1
  · intro z hz
    obtain ⟨p, -, rfl⟩ := mem_image.1 hz
    exact mem_product.2 ⟨hc _, hd _⟩
  · rw [card_product]
    exact Nat.mul_le_mul hA hB

end TopComb.Incidences

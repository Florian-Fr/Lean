module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Fintype.Prod
public import TopComb.DavenportSchinzel.MaximalLengths

@[expose] public section

/-!
# Davenport–Schinzel sequences along closed curves

Finitely many points of labelled intervals are read along a closed curve. The result bounds the
number of the points by the length of a Davenport–Schinzel sequence of order `3`, up to a linear
term. The hypotheses describe the situation on the boundary of a cell of an arrangement of segments
in the plane, where a label is a side of a segment.

Two pairs of positions in a cyclic order *interlace* if they are disjoint and each pair separates
the two members of the other (`TopComb.Interlaced`). The points `p` have positions `θ p` on the
curve, labels, and positions `ξ p` on the interval of the label. The hypotheses are:

* the points of one label have the same cyclic order on the curve and on the interval;
* for points `p₁`, `p₂`, `p₃` of one label with `p₂` between the others and points `q₁`, `q₂` of
  another label, the pair `q₁, q₂` does not interlace with both `p₁, p₂` and `p₂, p₃`;
* two points `p`, `q` of one label are separated on the curve from any point of the label that is
  not between them on the interval, by some further point, unless the left one of the two points
  belongs to a set `R` of exceptions.

Then there are at most `λ₃(2 ℓ) + 2 ℓ + 2 |R|` points, where `ℓ` is the number of labels
(`TopComb.DavenportSchinzel.card_le_of_interlaced`).

**Proof.** The curve is cut open. For each label the first point `m` is removed, and the other
points of the label are divided into those on the left and on the right of `m`. On each of the parts
the order along the curve is monotone or antitone in `ξ`, up to the choice of the direction, so that
an alternation `a b a b a` contradicts the second hypothesis. Equal neighbours are separated by one
of the removed points or belong to the exceptions.
-/

open Set

namespace TopComb

/-- **Interlacing pairs.** The pairs `p, q` and `r, s` interlace for the positions `θ` if exactly
one of `r` and `s` lies strictly between `p` and `q` and the other one lies outside. -/
def Interlaced {α : Type*} (θ : α → ℝ) (p q r s : α) : Prop :=
  (θ r ∈ Ioo (min (θ p) (θ q)) (max (θ p) (θ q)) ∧ θ s ∉ Icc (min (θ p) (θ q)) (max (θ p) (θ q))) ∨
    (θ s ∈ Ioo (min (θ p) (θ q)) (max (θ p) (θ q)) ∧ θ r ∉ Icc (min (θ p) (θ q)) (max (θ p) (θ q)))

namespace Interlaced

variable {α : Type*} {θ : α → ℝ} {p q r s : α}

theorem swap_left (h : Interlaced θ p q r s) : Interlaced θ q p r s := by
  simpa only [Interlaced, min_comm (θ q), max_comm (θ q)] using h

theorem swap_right (h : Interlaced θ p q r s) : Interlaced θ p q s r := Or.symm h

/-- The four positions of two interlacing pairs with `θ p < θ q`. -/
theorem lt_or_lt (h : Interlaced θ p q r s) (hpq : θ p < θ q) :
    (θ p < θ r ∧ θ r < θ q ∧ (θ s < θ p ∨ θ q < θ s)) ∨
      (θ p < θ s ∧ θ s < θ q ∧ (θ r < θ p ∨ θ q < θ r)) := by
  simp only [Interlaced, min_eq_left hpq.le, max_eq_right hpq.le, mem_Ioo, mem_Icc, not_and_or,
    not_le] at h
  tauto

theorem of_lt (h1 : θ p < θ r) (h2 : θ r < θ q) (h3 : θ s < θ p ∨ θ q < θ s) :
    Interlaced θ p q r s := by
  have hpq := h1.trans h2
  simp only [Interlaced, min_eq_left hpq.le, max_eq_right hpq.le, mem_Ioo, mem_Icc, not_and_or,
    not_le]
  exact Or.inl ⟨⟨h1, h2⟩, h3⟩

theorem ne (h : Interlaced θ p q r s) : p ≠ q := by
  rintro rfl
  simp only [Interlaced, min_self, max_self, Ioo_self, mem_empty_iff_false, false_and,
    or_false] at h

/-- Interlacing pairs have no common member. -/
theorem ne_and_ne (h : Interlaced θ p q r s) : p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
  have key (a b : ℝ) : a ∉ Ioo (min a b) (max a b) ∧ b ∉ Ioo (min a b) (max a b) := by
    rcases le_total a b with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [(key _ _).1 h1, h2 ⟨min_le_left _ _, le_max_left _ _⟩,
    h2 ⟨min_le_left _ _, le_max_left _ _⟩, (key _ _).1 h1,
    (key _ _).2 h1, h2 ⟨min_le_right _ _, le_max_right _ _⟩,
    h2 ⟨min_le_right _ _, le_max_right _ _⟩, (key _ _).2 h1]

/-- The property is symmetric in the two pairs. -/
theorem symm (h : Interlaced θ p q r s) : Interlaced θ r s p q := by
  have key {p q r s : α} (h : Interlaced θ p q r s) (hpq : θ p < θ q) : Interlaced θ r s p q := by
    rcases h.lt_or_lt hpq with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
    · exact (of_lt h3 h1 (Or.inr h2)).swap_left
    · exact (of_lt h2 h3 (Or.inl h1)).swap_right
    · exact of_lt h3 h1 (Or.inr h2)
    · exact (of_lt h2 h3 (Or.inl h1)).swap_right.swap_left
  rcases lt_trichotomy (θ p) (θ q) with hpq | hpq | hpq
  · exact key h hpq
  · simp only [Interlaced, hpq, min_self, max_self, Ioo_self, mem_empty_iff_false, false_and,
      or_false] at h
  · exact (key h.swap_left hpq).swap_right

/-- Of four different positions one can form interlacing pairs in at least one way. -/
theorem trichotomy (hθ : Function.Injective θ) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    Interlaced θ p q r s ∨ Interlaced θ p r q s ∨ Interlaced θ p s q r := by
  simp only [Interlaced, mem_Ioo, mem_Icc, not_and_or, not_le, min_lt_iff, lt_max_iff, max_lt_iff,
    lt_min_iff]
  rcases (hθ.ne hpq).lt_or_gt with h1 | h1 <;> rcases (hθ.ne hpr).lt_or_gt with h2 | h2 <;>
  rcases (hθ.ne hps).lt_or_gt with h3 | h3 <;> rcases (hθ.ne hqr).lt_or_gt with h4 | h4 <;>
  rcases (hθ.ne hqs).lt_or_gt with h5 | h5 <;> rcases (hθ.ne hrs).lt_or_gt with h6 | h6 <;>
  simp only [h1, h2, h3, h4, h5, h6, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt, h5.not_gt,
    h6.not_gt, and_true, or_true, and_false, or_false]

/-- Neighbouring pairs and nested pairs of four points in increasing order do not interlace. -/
theorem not_interlaced_of_lt (h1 : θ p < θ q) (h2 : θ q < θ r) (h3 : θ r < θ s) :
    ¬ Interlaced θ p q r s ∧ ¬ Interlaced θ p s q r := by
  constructor <;> intro h
  · rcases h.lt_or_lt h1 with ⟨h4, h5, -⟩ | ⟨h4, h5, -⟩ <;> linarith
  · rcases h.lt_or_lt (h1.trans (h2.trans h3)) with ⟨h4, h5, h6 | h6⟩ | ⟨h4, h5, h6 | h6⟩ <;>
      linarith

end Interlaced

namespace DavenportSchinzel

open List

variable {α β L : Type*}

/-- Removing equal neighbours: a list has a sublist without equal neighbours, for the values of `f`,
and the removed members `x` have a neighbour on the right with the same value. -/
theorem exists_sublist_isChain (f : α → β) (l : List α) :
    ∃ v D : List α, v <+ l ∧ D <+ l ∧ (v.map f).IsChain (· ≠ ·) ∧ l.length = v.length + D.length ∧
      ∀ x ∈ D, ∃ y l₁ l₂, l = l₁ ++ x :: y :: l₂ ∧ f x = f y := by
  classical
  suffices h : ∀ (l : List α), ∃ v D : List α, v <+ l ∧ D <+ l ∧ (v.map f).IsChain (· ≠ ·) ∧
      l.length = v.length + D.length ∧
      (∀ x ∈ D, ∃ y l₁ l₂, l = l₁ ++ x :: y :: l₂ ∧ f x = f y) ∧
      (v.map f).head? = (l.map f).head? by
    obtain ⟨v, D, h1, h2, h3, h4, h5, -⟩ := h l
    exact ⟨v, D, h1, h2, h3, h4, h5⟩
  intro l
  induction l with
  | nil => exact ⟨[], [], by simp⟩
  | cons a t ih =>
    obtain ⟨v, D, h1, h2, h3, h4, h5, h6⟩ := ih
    have h5' : ∀ x ∈ D, ∃ y l₁ l₂, a :: t = l₁ ++ x :: y :: l₂ ∧ f x = f y := by
      intro x hx
      obtain ⟨y, l₁, l₂, h7, h8⟩ := h5 x hx
      exact ⟨y, a :: l₁, l₂, by rw [h7, cons_append], h8⟩
    by_cases h : ∃ b s, t = b :: s ∧ f a = f b
    · obtain ⟨b, s, rfl, hab⟩ := h
      refine ⟨v, a :: D, h1.cons a, h2.cons_cons a, h3, by simp only [length_cons] at *; omega,
        fun x hx => ?_, by simpa [hab] using h6⟩
      rcases mem_cons.1 hx with rfl | hx
      · exact ⟨b, [], s, rfl, hab⟩
      · exact h5' x hx
    · refine ⟨a :: v, D, h1.cons_cons a, h2.cons a, ?_, by simp only [length_cons]; omega, h5',
        by simp⟩
      rw [map_cons, isChain_cons]
      refine ⟨fun y hy hay => ?_, h3⟩
      rw [h6] at hy
      cases t with
      | nil => simp at hy
      | cons b s => exact h ⟨b, s, rfl, hay.trans (by simpa using hy.symm)⟩

variable {W : Type*} [Fintype W] [Fintype L]

/-- **Labelled points along a closed curve.** The points `p : W` have different positions `θ p` on a
closed curve, labels `lab p`, and positions `ξ p` that are different for different points of one
label. Under the hypotheses `h₁`, `h₂`, `h₃` that are explained at the beginning of this file, the
number of points is at most `λ₃(2 ℓ) + 2 ℓ + 2 |R|` for `ℓ` labels. -/
theorem card_le_of_interlaced {θ : W → ℝ} (hθ : Function.Injective θ) (lab : W → L) (ξ : W → ℝ)
    (R : Finset W) (h₀ : ∀ p q, lab p = lab q → ξ p = ξ q → p = q)
    (h₁ : ∀ p q r s, lab p = lab q → lab p = lab r → lab p = lab s → ξ p < ξ q → ξ q < ξ r →
      ξ r < ξ s → Interlaced θ p r q s)
    (h₂ : ∀ p₁ p₂ p₃ q₁ q₂, lab p₁ = lab p₂ → lab p₃ = lab p₂ → lab q₁ = lab q₂ → lab p₂ ≠ lab q₁ →
      ξ p₂ ∈ uIcc (ξ p₁) (ξ p₃) → Interlaced θ p₁ p₂ q₁ q₂ → ¬ Interlaced θ p₂ p₃ q₁ q₂)
    (h₃ : ∀ p q t, lab p = lab q → lab p = lab t → ξ p < ξ q → ξ t ∉ Icc (ξ p) (ξ q) → p ∉ R →
      ∃ w, Interlaced θ p q w t) :
    Fintype.card W ≤ maxLength 3 (2 * Fintype.card L) + 2 * Fintype.card L + 2 * R.card := by
  classical
  -- the first point of each label
  have hmin (p : W) : ∃ m, lab m = lab p ∧ ∀ q, lab q = lab p → θ m ≤ θ q := by
    obtain ⟨m, hm, h⟩ := Finset.exists_min_image (Finset.univ.filter fun q => lab q = lab p) θ
      ⟨p, by simp⟩
    exact ⟨m, by simpa using hm, fun q hq => h q (by simpa using hq)⟩
  choose m hm hmle using hmin
  have hmeq {p q : W} (h : lab p = lab q) : m p = m q :=
    hθ ((hmle p (m q) ((hm q).trans h.symm)).antisymm (hmle q (m p) ((hm p).trans h)))
  let M : Finset W := Finset.univ.filter fun p => m p = p
  have hM : M.card ≤ Fintype.card L := by
    refine Finset.card_le_card_of_injOn lab (fun _ _ => Finset.mem_univ _) fun p hp q hq h => ?_
    have h1 : m p = p := (Finset.mem_filter.1 hp).2
    have h2 : m q = q := (Finset.mem_filter.1 hq).2
    rw [← h1, ← h2, hmeq h]
  have hmM (p : W) : m p ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, hmeq (hm p)⟩
  have hnotM {p : W} (hp : p ∉ M) : θ (m p) < θ p ∧ ξ (m p) ≠ ξ p := by
    have h1 : m p ≠ p := fun h => hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact ⟨lt_of_le_of_ne (hmle p p rfl) (hθ.ne h1), fun h => h1 (h₀ _ _ (hm p) h)⟩
  -- the list of the other points in the order of the curve
  obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l : List W, l.Pairwise (fun p q => θ p < θ q) ∧
      (∀ p, p ∈ l ↔ p ∉ M) ∧ l.length = (Mᶜ : Finset W).card := by
    let _ : LinearOrder W := LinearOrder.lift' θ hθ
    refine ⟨(Mᶜ : Finset W).sort (· ≤ ·), ?_, fun p => by simp,
      by rw [Finset.length_sort]; congr!⟩
    exact (Finset.sortedLT_sort (Mᶜ : Finset W)).pairwise
  let σ : W → L × Bool := fun p => (lab p, decide (ξ (m p) < ξ p))
  obtain ⟨v, D, hv, hD, hchain, hlen, hdup⟩ := exists_sublist_isChain σ l
  have hside {p q : W} (hp : p ∉ M) (hq : q ∉ M) (h : σ p = σ q) :
      lab p = lab q ∧ ((ξ (m p) < ξ p ∧ ξ (m p) < ξ q) ∨ (ξ p < ξ (m p) ∧ ξ q < ξ (m p))) := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1 : lab p = lab q := h1
    have h3 : ξ (m p) < ξ p ↔ ξ (m p) < ξ q := by
      have := decide_eq_decide.1 h2
      rwa [← hmeq h1] at this
    refine ⟨h1, ?_⟩
    rcases (hnotM hp).2.lt_or_gt with h4 | h4
    · exact Or.inl ⟨h4, h3.1 h4⟩
    · refine Or.inr ⟨h4, lt_of_le_of_ne (not_lt.1 fun h5 => h4.not_gt (h3.2 h5)) ?_⟩
      rw [hmeq h1]
      exact (hnotM hq).2.symm
  -- three points with one symbol are in the order of the interval
  have hbetween {p₁ p₂ p₃ : W} (h1 : p₁ ∉ M) (h2 : p₂ ∉ M) (h3 : p₃ ∉ M) (h12 : σ p₁ = σ p₂)
      (h23 : σ p₂ = σ p₃) (hlt : θ p₁ < θ p₂) (hlt' : θ p₂ < θ p₃) :
      ξ p₂ ∈ uIcc (ξ p₁) (ξ p₃) := by
    obtain ⟨hl12, hs12⟩ := hside h1 h2 h12
    obtain ⟨hl13, hs13⟩ := hside h1 h3 (h12.trans h23)
    have hm1 := (hnotM h1).1
    have hlm := hm p₁
    have hno := Interlaced.not_interlaced_of_lt hm1 hlt hlt'
    have hne12 : ξ p₁ ≠ ξ p₂ := fun h => hlt.ne (congrArg θ (h₀ _ _ hl12 h))
    have hne23 : ξ p₂ ≠ ξ p₃ := fun h => hlt'.ne (congrArg θ (h₀ _ _ (hl12.symm.trans hl13) h))
    have hne13 : ξ p₁ ≠ ξ p₃ := fun h => (hlt.trans hlt').ne (congrArg θ (h₀ _ _ hl13 h))
    -- three points on one side of the first point `m`
    have key {x y z : W} (hx : lab p₁ = lab x) (hy : lab p₁ = lab y) (hz : lab p₁ = lab z)
        (h : (ξ (m p₁) < ξ x ∧ ξ x < ξ y ∧ ξ y < ξ z) ∨
          (ξ z < ξ y ∧ ξ y < ξ x ∧ ξ x < ξ (m p₁))) : Interlaced θ (m p₁) y x z := by
      rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · exact h₁ _ _ _ _ (hlm.trans hx) (hlm.trans hy) (hlm.trans hz) a1 a2 a3
      · exact (h₁ _ _ _ _ (hz.symm.trans hy) (hz.symm.trans hx) (hz.symm.trans hlm.symm)
          a1 a2 a3).symm.swap_left.swap_right
    by_contra hnot
    rw [mem_uIcc, not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at hnot
    rcases hs12 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hs13 with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;>
      try exact absurd a1 a3.not_gt
    · rcases hne12.lt_or_gt with c1 | c1
      · have c2 : ξ p₃ < ξ p₂ := hnot.1.resolve_left c1.not_gt
        rcases hne13.lt_or_gt with c3 | c3
        · exact hno.2 (key rfl hl13 hl12 (Or.inl ⟨a1, c3, c2⟩))
        · exact hno.1 (key hl13 rfl hl12 (Or.inl ⟨a4, c3, c1⟩)).swap_right
      · have c2 : ξ p₂ < ξ p₃ := hnot.2.resolve_right c1.not_gt
        rcases hne13.lt_or_gt with c3 | c3
        · exact hno.1 (key hl12 rfl hl13 (Or.inl ⟨a2, c1, c3⟩))
        · exact hno.2 (key hl12 hl13 rfl (Or.inl ⟨a2, c2, c3⟩)).swap_right
    · rcases hne12.lt_or_gt with c1 | c1
      · have c2 : ξ p₃ < ξ p₂ := hnot.1.resolve_left c1.not_gt
        rcases hne13.lt_or_gt with c3 | c3
        · exact hno.2 (key hl12 hl13 rfl (Or.inr ⟨c3, c2, a2⟩)).swap_right
        · exact hno.1 (key hl12 rfl hl13 (Or.inr ⟨c3, c1, a2⟩))
      · have c2 : ξ p₂ < ξ p₃ := hnot.2.resolve_right c1.not_gt
        rcases hne13.lt_or_gt with c3 | c3
        · exact hno.1 (key hl13 rfl hl12 (Or.inr ⟨c1, c3, a4⟩)).swap_right
        · exact hno.2 (key rfl hl13 hl12 (Or.inr ⟨c2, c3, a1⟩))
  -- the symbols form a Davenport–Schinzel sequence
  have hDS : IsDavenportSchinzel 3 (v.map σ) := by
    refine ⟨hchain, fun s s' hss hsub => ?_⟩
    obtain ⟨u, hu, hu'⟩ := sublist_map_iff.1 hsub
    have hsorted := hl1.sublist (hu.trans hv)
    have hnot (p : W) (hp : p ∈ u) : p ∉ M := (hl2 p).1 ((hu.trans hv).subset hp)
    obtain ⟨p₁, q₁, p₂, q₂, p₃, rfl⟩ : ∃ p₁ q₁ p₂ q₂ p₃, u = [p₁, q₁, p₂, q₂, p₃] := by
      have h := congrArg length hu'
      rw [length_alternating, length_map] at h
      match u, h with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    simp only [alternating_succ, alternating_zero, map_cons, map_nil, cons_eq_cons, and_true] at hu'
    obtain ⟨e1, e2, e3, e4, e5⟩ := hu'
    simp only [mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnot
    obtain ⟨n1, n2, n3, n4, n5⟩ := hnot
    simp only [pairwise_cons, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      IsEmpty.forall_iff, implies_true, Pairwise.nil, and_true] at hsorted
    obtain ⟨⟨t1, -, -, -⟩, ⟨t2, -, -⟩, ⟨t3, -⟩, t4⟩ := hsorted
    have hp12 := e1.symm.trans e3
    have hp23 := e3.symm.trans e5
    have hq12 := e2.symm.trans e4
    have hb := hbetween n1 n3 n5 hp12 hp23 (t1.trans t2) (t3.trans t4)
    have hI1 : Interlaced θ p₁ p₂ q₁ q₂ := Interlaced.of_lt t1 t2 (Or.inr t3)
    have hI2 : Interlaced θ p₂ p₃ q₁ q₂ := (Interlaced.of_lt t3 t4 (Or.inl t2)).swap_right
    obtain ⟨g1, g2⟩ := hside n1 n3 hp12
    obtain ⟨g3, g4⟩ := hside n2 n4 hq12
    have g5 : lab p₃ = lab p₂ := (congrArg Prod.fst hp23).symm
    by_cases hlab : lab p₂ = lab q₁
    · -- one label, two sides of the first point
      have hmm : m p₁ = m q₁ := hmeq (g1.trans hlab)
      have hbool : ¬ (ξ (m p₁) < ξ p₁ ↔ ξ (m q₁) < ξ q₁) := by
        intro h
        refine hss ?_
        rw [e1, e2]
        exact Prod.ext (g1.trans hlab) (decide_eq_decide.2 h)
      rw [← hmm] at g4 hbool
      have hno1 := Interlaced.not_interlaced_of_lt t1 t2 t3
      have hpq : ξ p₁ ≠ ξ p₂ := fun h => (t1.trans t2).ne (congrArg θ (h₀ _ _ g1 h))
      have hqq : ξ q₁ ≠ ξ q₂ := fun h => (t2.trans t3).ne (congrArg θ (h₀ _ _ g3 h))
      -- two points on the left, `a`, `b`, and two points on the right, `c`, `d`
      have key {a b c d : W} (hab : lab a = lab b) (hac : lab a = lab c) (hcd : lab c = lab d)
          (hne : ξ a ≠ ξ b) (hne' : ξ c ≠ ξ d) (h1 : ξ a < ξ (m p₁)) (h2 : ξ b < ξ (m p₁))
          (h3 : ξ (m p₁) < ξ c) (h4 : ξ (m p₁) < ξ d) :
          Interlaced θ a c b d ∨ Interlaced θ a d b c := by
        rcases hne.lt_or_gt with c1 | c1 <;> rcases hne'.lt_or_gt with c2 | c2
        · exact Or.inl (h₁ _ _ _ _ hab hac (hac.trans hcd) c1 (h2.trans h3) c2)
        · exact Or.inr (h₁ _ _ _ _ hab (hac.trans hcd) hac c1 (h2.trans h4) c2)
        · exact Or.inr (h₁ _ _ _ _ hab.symm (hab.symm.trans hac)
            (hab.symm.trans (hac.trans hcd)) c1 (h1.trans h3) c2).symm
        · exact Or.inl (h₁ _ _ _ _ hab.symm (hab.symm.trans (hac.trans hcd))
            (hab.symm.trans hac) c1 (h1.trans h4) c2).symm
      rcases g2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases g4 with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · exact hbool (by simp [a1, a3])
      · rcases key g3 (hlab.symm.trans g1.symm) g1 hqq hpq a3 a4 a1 a2 with h | h
        · exact hno1.1 h.swap_left.swap_right
        · exact hno1.2 h.symm.swap_left
      · rcases key g1 (g1.trans hlab) g3 hpq hqq a1 a2 a3 a4 with h | h
        · exact hno1.1 h
        · exact hno1.2 h.swap_right
      · exact hbool (by simp [a1.not_gt, a3.not_gt])
    · exact h₂ p₁ p₂ p₃ q₁ q₂ g1 g5 g3 hlab hb hI1 hI2
  have hv' : v.length ≤ maxLength 3 (2 * Fintype.card L) := by
    simpa [Fintype.card_prod, mul_comm] using hDS.length_le_maxLength_card
  -- the removed points
  have hDcard : D.length ≤ M.card + 2 * R.card := by
    have hnext : ∀ x ∈ D, ∃ y, θ x < θ y ∧ σ x = σ y ∧ x ∉ M ∧ y ∉ M ∧
        ∀ z ∉ M, θ z ≤ θ x ∨ θ y ≤ θ z := by
      intro x hx
      obtain ⟨y, l₁, l₂, hl, hxy⟩ := hdup x hx
      have hsort := hl1
      rw [hl, pairwise_append, pairwise_cons, pairwise_cons] at hsort
      obtain ⟨-, ⟨h1, h2, -⟩, h3⟩ := hsort
      refine ⟨y, h1 y mem_cons_self, hxy, (hl2 x).1 (by simp [hl]), (hl2 y).1 (by simp [hl]),
        fun z hz => ?_⟩
      have hz' := (hl2 z).2 hz
      rw [hl, mem_append, mem_cons, mem_cons] at hz'
      rcases hz' with hz' | rfl | rfl | hz'
      · exact Or.inl (h3 z hz' x mem_cons_self).le
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
      · exact Or.inr (h2 z hz').le
    choose! nx hn1 hn2 hn3 hn4 hn5 using hnext
    -- a removed point belongs to a first point of a label or to an exception
    have hex : ∀ x ∈ D, ∃ e : W ⊕ W × Bool, e ∈ M.disjSum (R ×ˢ (Finset.univ : Finset Bool)) ∧
        Sum.elim (fun w => θ x < θ w ∧ θ w < θ (nx x))
          (fun r => r.1 = if r.2 then nx x else x) e := by
      intro x hx
      by_cases hxR : x ∈ R
      · exact ⟨Sum.inr (x, false), by simp [hxR], by simp⟩
      by_cases hyR : nx x ∈ R
      · exact ⟨Sum.inr (nx x, true), by simp [hyR], by simp⟩
      obtain ⟨h1, h2⟩ := hside (hn3 x hx) (hn4 x hx) (hn2 x hx)
      have hmx := (hnotM (hn3 x hx)).1
      have hw : ∃ w, Interlaced θ x (nx x) w (m x) := by
        have h3 : ξ x ≠ ξ (nx x) := fun h => (hn1 x hx).ne (congrArg θ (h₀ _ _ h1 h))
        rcases h3.lt_or_gt with h3 | h3
        · refine h₃ x (nx x) (m x) h1 (hm x).symm h3 (fun h => ?_) hxR
          rcases h2 with h2 | h2
          exacts [h2.1.not_ge h.1, h2.2.not_ge h.2]
        · obtain ⟨w, hw⟩ := h₃ (nx x) x (m x) h1.symm (h1.symm.trans (hm x).symm) h3 (fun h => by
            rcases h2 with h2 | h2
            exacts [h2.2.not_ge h.1, h2.1.not_ge h.2]) hyR
          exact ⟨w, hw.swap_left⟩
      obtain ⟨w, hw⟩ := hw
      have hw' : θ x < θ w ∧ θ w < θ (nx x) := by
        rcases hw.lt_or_lt (hn1 x hx) with h | h
        exacts [⟨h.1, h.2.1⟩, absurd h.1 hmx.not_gt]
      refine ⟨Sum.inl w, ?_, hw'⟩
      rw [Finset.inl_mem_disjSum]
      by_contra hwM
      rcases hn5 x hx w hwM with h | h
      exacts [h.not_gt hw'.1, h.not_gt hw'.2]
    choose! e he1 he2 using hex
    have hinj : ∀ x ∈ D, ∀ x' ∈ D, θ x < θ x' → e x ≠ e x' := by
      intro x hx x' hx' hlt heq
      have h1 := he2 x hx
      have h2 := he2 x' hx'
      have h3 := (hn5 x hx x' (hn3 x' hx')).resolve_left hlt.not_ge
      have h4 := hn1 x' hx'
      rw [heq] at h1
      generalize e x' = r at h1 h2
      rcases r with w | ⟨r, b⟩
      · simp only [Sum.elim_inl] at h1 h2
        linarith
      · cases b
        · simp only [Sum.elim_inr, Bool.false_eq_true, ite_false] at h1 h2
          rw [← h1, ← h2] at hlt
          exact lt_irrefl _ hlt
        · simp only [Sum.elim_inr, ite_true] at h1 h2
          rw [← h1, h2] at h3
          exact h3.not_gt h4
    have hnd : D.Nodup := (hl1.sublist hD).imp fun h h' => h.ne (congrArg θ h')
    calc D.length = D.toFinset.card := (toFinset_card_of_nodup hnd).symm
      _ ≤ (M.disjSum (R ×ˢ (Finset.univ : Finset Bool))).card := by
        refine Finset.card_le_card_of_injOn e (fun x hx => he1 x (by simpa using hx)) ?_
        intro x hx x' hx' h
        have hx : x ∈ D := by simpa using hx
        have hx' : x' ∈ D := by simpa using hx'
        by_contra hne
        rcases (hθ.ne hne).lt_or_gt with hlt | hlt
        exacts [hinj x hx x' hx' hlt h, hinj x' hx' x hx hlt h.symm]
      _ = M.card + 2 * R.card := by
        rw [Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          mul_comm]
  have h1 : Fintype.card W = M.card + (Mᶜ : Finset W).card := (Finset.card_add_card_compl M).symm
  omega

end DavenportSchinzel

end TopComb

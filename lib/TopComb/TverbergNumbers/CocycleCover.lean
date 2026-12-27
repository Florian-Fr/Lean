module

public import TopComb.TverbergNumbers.CocycleCarry
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Lifts of label differences from an equivariant cover

Let `ZMod p` act on a set `X` by `act`, and let `φ i g`, `i < 2 M`, `g : ZMod p`, be real functions
on `X`, thought of as the coordinates of an equivariant map to the join of `2 M` copies of `ZMod p`:
for every `i` and `x` at most one `φ i g x` is not zero. For every pair of indices `2 j`, `2 j + 1`
the labeling `g` of the join gives an integral lift of the label differences on `X` whose carry
cocycle is zero on all triples of close points at which `φ (2 j)` or `φ (2 j + 1)` is large.

* `LabelCover`: the assumptions on the functions `φ`;
* `coverLift`: the lifts, with `isLift_coverLift` and the invariance `coverLift_act`;
* `coverLift_add`: a lift is additive on close points;
* `carryCup_coverLift_eq_zero`: the cup product of all `M` carry cocycles is zero on all sequences
  of close points.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset Classical

variable {E : Type*} {p : ℕ}

/-- The functions `φ i g`, `i < 2 M`, are coordinates of an equivariant map from `X` to a join of
`2 M` copies of `ZMod p`, and at every point one of them is at least `2 t`. -/
structure LabelCover (X : Set E) (act : ZMod p → E → E) (M : ℕ) (t : ℝ)
    (φ : ℕ → ZMod p → E → ℝ) : Prop where
  pos : 0 < t
  unique : ∀ x ∈ X, ∀ i g h, φ i g x ≠ 0 → φ i h x ≠ 0 → g = h
  equivariant : ∀ x ∈ X, ∀ i g h, φ i (g + h) (act h x) = φ i g x
  cover : ∀ x ∈ X, ∃ i < 2 * M, ∃ g, 2 * t ≤ φ i g x

variable (φ : ℕ → ZMod p → E → ℝ) (ℓ : E → ZMod p) (t : ℝ)

/-- The label `g` with `φ i g x ≠ 0`, and `ℓ x` if there is none. -/
def coverLabel (i : ℕ) (x : E) : ZMod p := if h : ∃ g, φ i g x ≠ 0 then h.choose else ℓ x

/-- The points at which some `φ (2 j) g` is at least `t`. -/
def IsEvenPoint (j : ℕ) (x : E) : Prop := ∃ g, t ≤ φ (2 * j) g x

/-- The label for the pair `2 j`, `2 j + 1` of indices. -/
def pairLabel (j : ℕ) (x : E) : ZMod p :=
  if IsEvenPoint φ t j x then coverLabel φ ℓ (2 * j) x else coverLabel φ ℓ (2 * j + 1) x

/-- The integral lift of the label differences for the pair `2 j`, `2 j + 1` of indices. -/
def coverLift (j : ℕ) (u x : E) : ℤ :=
  (if ¬ IsEvenPoint φ t j u ∧ IsEvenPoint φ t j x then
      -((pairLabel φ ℓ t j x - pairLabel φ ℓ t j u).val : ℤ)
    else ((pairLabel φ ℓ t j u - pairLabel φ ℓ t j x).val : ℤ)) +
    ((ℓ u - pairLabel φ ℓ t j u).val : ℤ) - ((ℓ x - pairLabel φ ℓ t j x).val : ℤ)

theorem isLift_coverLift [NeZero p] (j : ℕ) : IsLift ℓ (coverLift φ ℓ t j) := by
  intro u x
  unfold coverLift
  split_ifs <;> push_cast <;> simp only [ZMod.natCast_val, ZMod.cast_id', id] <;> ring

variable {φ ℓ t} {X : Set E} {act : ZMod p → E → E} {M : ℕ}

theorem LabelCover.coverLabel_eq (h : LabelCover X act M t φ) {x : E} (hx : x ∈ X) {i : ℕ}
    {g : ZMod p} (hg : φ i g x ≠ 0) : coverLabel φ ℓ i x = g := by
  have hex : ∃ g, φ i g x ≠ 0 := ⟨g, hg⟩
  rw [coverLabel, dite_eq_left hex]
  exact h.unique x hx i _ _ hex.choose_spec hg

theorem LabelCover.coverLabel_act (h : LabelCover X act M t φ) (hact : ∀ x ∈ X, ∀ g, act g x ∈ X)
    (hℓ : ∀ x ∈ X, ∀ g, ℓ (act g x) = ℓ x + g) {x : E} (hx : x ∈ X) (g : ZMod p) (i : ℕ) :
    coverLabel φ ℓ i (act g x) = coverLabel φ ℓ i x + g := by
  by_cases hex : ∃ a, φ i a x ≠ 0
  · obtain ⟨a, ha⟩ := hex
    rw [h.coverLabel_eq hx ha, h.coverLabel_eq (hact x hx g) (g := a + g)]
    rwa [h.equivariant x hx]
  · have hex' : ¬ ∃ a, φ i a (act g x) ≠ 0 := by
      rintro ⟨a, ha⟩
      refine hex ⟨a - g, ?_⟩
      rwa [← h.equivariant x hx i (a - g) g, sub_add_cancel]
    rw [coverLabel, dite_eq_right hex', coverLabel, dite_eq_right hex, hℓ x hx]

theorem LabelCover.isEvenPoint_act (h : LabelCover X act M t φ) {x : E} (hx : x ∈ X)
    (g : ZMod p) (j : ℕ) : IsEvenPoint φ t j (act g x) ↔ IsEvenPoint φ t j x := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a - g, ?_⟩
    rwa [← h.equivariant x hx (2 * j) (a - g) g, sub_add_cancel]
  · rintro ⟨a, ha⟩
    exact ⟨a + g, by rwa [h.equivariant x hx]⟩

theorem LabelCover.pairLabel_act (h : LabelCover X act M t φ) (hact : ∀ x ∈ X, ∀ g, act g x ∈ X)
    (hℓ : ∀ x ∈ X, ∀ g, ℓ (act g x) = ℓ x + g) {x : E} (hx : x ∈ X) (g : ZMod p) (j : ℕ) :
    pairLabel φ ℓ t j (act g x) = pairLabel φ ℓ t j x + g := by
  simp only [pairLabel, h.isEvenPoint_act hx, h.coverLabel_act hact hℓ hx]
  split_ifs <;> rfl

/-- The lifts are invariant under the action. -/
theorem LabelCover.coverLift_act (h : LabelCover X act M t φ) (hact : ∀ x ∈ X, ∀ g, act g x ∈ X)
    (hℓ : ∀ x ∈ X, ∀ g, ℓ (act g x) = ℓ x + g) {u x : E} (hu : u ∈ X) (hx : x ∈ X)
    (g : ZMod p) (j : ℕ) : coverLift φ ℓ t j (act g u) (act g x) = coverLift φ ℓ t j u x := by
  simp only [coverLift, h.isEvenPoint_act hu, h.isEvenPoint_act hx, h.pairLabel_act hact hℓ hu,
    h.pairLabel_act hact hℓ hx, hℓ u hu, hℓ x hx, add_sub_add_right_eq_sub]

/-- On a set `S` of points that are close to a point at which `φ (2 j)` or `φ (2 j + 1)` is large,
the label of the pair takes one value on the even points and one value on the other points. -/
theorem LabelCover.exists_pairLabel (h : LabelCover X act M t φ) {S : Set E} (hS : S ⊆ X)
    (hclose : ∀ x ∈ S, ∀ y ∈ S, ∀ i < 2 * M, ∀ g, φ i g x - φ i g y < t) {w : E} (hw : w ∈ S)
    {j i : ℕ} (hj : j < M) (hi : i = 2 * j ∨ i = 2 * j + 1) {g : ZMod p} (hg : 2 * t ≤ φ i g w) :
    ∃ a b, ∀ x ∈ S, (IsEvenPoint φ t j x → pairLabel φ ℓ t j x = a) ∧
      (¬ IsEvenPoint φ t j x → pairLabel φ ℓ t j x = b) := by
  have ht := h.pos
  have hbig : ∀ x ∈ S, t < φ i g x := fun x hx => by linarith [hclose w hw x hx i (by omega) g]
  rcases hi with rfl | rfl
  · refine ⟨g, 0, fun x hx => ⟨fun he => ?_, fun he => (he ⟨g, (hbig x hx).le⟩).elim⟩⟩
    rw [pairLabel, ite_eq_left he]
    exact h.coverLabel_eq (hS hx) (ht.trans (hbig x hx)).ne'
  · have hodd : ∀ x ∈ S, ¬ IsEvenPoint φ t j x → pairLabel φ ℓ t j x = g := fun x hx he => by
      rw [pairLabel, ite_eq_right he]
      exact h.coverLabel_eq (hS hx) (ht.trans (hbig x hx)).ne'
    by_cases hex : ∃ v ∈ S, IsEvenPoint φ t j v
    · obtain ⟨v, hv, a, ha⟩ := hex
      refine ⟨a, g, fun x hx => ⟨fun he => ?_, hodd x hx⟩⟩
      rw [pairLabel, ite_eq_left he]
      exact h.coverLabel_eq (hS hx) (by linarith [hclose v hv x hx (2 * j) (by omega) a] :
        0 < φ (2 * j) a x).ne'
    · exact ⟨0, g, fun x hx => ⟨fun he => (hex ⟨x, hx, he⟩).elim, hodd x hx⟩⟩

/-- The lifts are additive on close points. -/
theorem LabelCover.coverLift_add (h : LabelCover X act M t φ) {S : Set E} (hS : S ⊆ X)
    (hclose : ∀ x ∈ S, ∀ y ∈ S, ∀ i < 2 * M, ∀ g, φ i g x - φ i g y < t) {w : E} (hw : w ∈ S)
    {j i : ℕ} (hj : j < M) (hi : i = 2 * j ∨ i = 2 * j + 1) {g : ZMod p}
    (hg : 2 * t ≤ φ i g w) {u x y : E}
    (hu : u ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    coverLift φ ℓ t j u x + coverLift φ ℓ t j x y = coverLift φ ℓ t j u y := by
  obtain ⟨a, b, hab⟩ := h.exists_pairLabel (ℓ := ℓ) hS hclose hw hj hi hg
  have key : ∀ v ∈ S, ∀ v' ∈ S, coverLift φ ℓ t j v v' =
      ((if IsEvenPoint φ t j v then ((a - b).val : ℤ) else 0) +
        ((ℓ v - pairLabel φ ℓ t j v).val : ℤ)) -
      ((if IsEvenPoint φ t j v' then ((a - b).val : ℤ) else 0) +
        ((ℓ v' - pairLabel φ ℓ t j v').val : ℤ)) := by
    intro v hv v' hv'
    unfold coverLift
    by_cases h1 : IsEvenPoint φ t j v <;> by_cases h2 : IsEvenPoint φ t j v'
    · simp [h1, h2, (hab v hv).1 h1, (hab v' hv').1 h2]
    · simp only [h1, h2, not_true, false_and, ite_false, ite_true, (hab v hv).1 h1,
        (hab v' hv').2 h2]
      ring
    · simp only [h1, h2, not_false_iff, true_and, ite_false, ite_true, (hab v hv).2 h1,
        (hab v' hv').1 h2]
      ring
    · simp [h1, h2, (hab v hv).2 h1, (hab v' hv').2 h2]
  rw [key u hu x hx, key x hx y hy, key u hu y hy]
  ring

/-- The cup product of the carry cocycles of the lifts is zero on close points. -/
theorem LabelCover.carryCup_coverLift_eq_zero (h : LabelCover X act M t φ) {y : ℕ → E}
    (hy : ∀ i ≤ 2 * M, y i ∈ X)
    (hclose : ∀ a ≤ 2 * M, ∀ b ≤ 2 * M, ∀ i < 2 * M, ∀ g, φ i g (y a) - φ i g (y b) < t) :
    carryCup p (coverLift φ ℓ t) M y = 0 := by
  obtain ⟨i, hi, g, hg⟩ := h.cover (y 0) (hy 0 (by omega))
  have hj : i / 2 < M := by omega
  have hmem : ∀ a ≤ 2 * M, y a ∈ y '' Set.Iic (2 * M) := fun a ha => ⟨a, ha, rfl⟩
  refine prod_eq_zero (mem_range.mpr hj) (carryOf_eq_zero ?_)
  refine h.coverLift_add (S := y '' Set.Iic (2 * M)) ?_ ?_ (hmem 0 (by omega)) (i := i) hj
    (by omega) hg (hmem _ (by omega)) (hmem _ (by omega)) (hmem _ (by omega))
  · rintro _ ⟨a, ha, rfl⟩
    exact hy a ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hclose a ha b hb

end TopComb.TverbergNumbers

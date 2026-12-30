module

public import TopComb.ManyNeighborly.Pattern
public import Mathlib.Data.Finset.Sort

/-!
# Coordinate order on sets of starts

The tail cardinalities recover the componentwise order on increasing tuples.
The sum of the entries strictly increases on proper comparisons.
-/

@[expose] public section

open Finset TopComb.ManyNeighborly

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- Starts at or beyond a threshold. -/
def tail (X : Finset ℕ) (a : ℕ) := X.filter fun i => a ≤ i

@[simp] theorem mem_tail {a i : ℕ} : i ∈ tail X a ↔ i ∈ X ∧ a ≤ i := mem_filter

/-- Coordinatewise comparison of the increasing lists of domino starts. -/
def Below (X Y : Finset ℕ) := ∀ a, (tail X a).card ≤ (tail Y a).card

theorem same (X : Finset ℕ) : Below X X := fun _ => le_rfl

theorem Below.trans (h : Below X Y) (g : Below Y Z) : Below X Z :=
  fun a => (h a).trans (g a)

theorem Below.of_map (f : ℕ → ℕ) (hi : Set.InjOn f X) (hs : ∀ i ∈ X, f i ∈ Y)
    (hl : ∀ i ∈ X, i ≤ f i) : Below X Y := by
  intro a
  refine card_le_card_of_injOn f (fun i h => ?_) (hi.mono ?_)
  · obtain ⟨hx,ha⟩ := mem_tail.mp h
    exact mem_tail.mpr ⟨hs i hx,ha.trans (hl i hx)⟩
  · exact fun _ h => (mem_tail.mp h).1

theorem below_up (X : Finset ℕ) : Below X (up X) :=
  Below.of_map Nat.succ Nat.succ_injective.injOn (fun _ h => mem_up.mpr h) (fun _ _ => by omega)

theorem tail_up (X : Finset ℕ) (a : ℕ) : tail (up X) (a+1) = up (tail X a) := by
  ext i
  cases i <;> simp

theorem below_shift : Below (up X) (up Y) ↔ Below X Y := by
  constructor
  · intro h a
    simpa [tail_up] using h (a+1)
  intro h a
  cases a with
  | zero => simpa [tail] using h 0
  | succ a => simpa [tail_up] using h a

theorem tail_ord (h : X.card = k) (a : ℕ) :
    tail X a = (univ.filter fun i => a ≤ X.orderEmbOfFin h i).image (X.orderEmbOfFin h) := by
  have he := X.image_orderEmbOfFin_univ h
  unfold tail
  rw [← filter_image, he]

theorem below_iff (h : X.card = k) (g : Y.card = k) :
    Below X Y ↔ ∀ i, X.orderEmbOfFin h i ≤ Y.orderEmbOfFin g i := by
  constructor
  · intro hp i
    by_contra! hlt
    have hs := hp (X.orderEmbOfFin h i)
    rw [tail_ord h, tail_ord g,card_image_of_injective _ (X.orderEmbOfFin h).injective,
      card_image_of_injective _ (Y.orderEmbOfFin g).injective] at hs
    apply (not_lt_of_ge hs)
    apply card_lt_card
    constructor
    · intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have he := hlt.trans_le (mem_filter.mp hj).2
      exact ((X.orderEmbOfFin h).strictMono ((Y.orderEmbOfFin g).lt_iff_lt.mp he)).le
    exact fun hh => hlt.not_ge (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i, le_rfl⟩))).2
  intro hp a
  rw [tail_ord h,tail_ord g,card_image_of_injective _ (X.orderEmbOfFin h).injective,
    card_image_of_injective _ (Y.orderEmbOfFin g).injective]
  exact card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (hp i)⟩

theorem Below.strict (h : Below X Y) (hc : X.card = Y.card) (hne : X ≠ Y) :
    weight X < weight Y := by
  have hh := (below_iff hc rfl).mp h
  have he (Z : Finset ℕ) (hz : Z.card = Y.card) :
      weight Z = ∑ i, Z.orderEmbOfFin hz i := by
    have hi := sum_image (f := id) (s := univ) (Z.orderEmbOfFin hz).injective.injOn
    rw [image_orderEmbOfFin_univ] at hi
    exact hi
  rw [he X hc, he Y rfl]
  refine sum_lt_sum (fun i _ => hh i) ?_
  by_contra! hno
  have eq := image_congr (s := univ) (fun i hi => (hh i).antisymm (hno i hi))
  rw [image_orderEmbOfFin_univ, image_orderEmbOfFin_univ] at eq
  exact hne eq

end TopComb.RelativeSqueezed

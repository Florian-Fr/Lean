module

public import TopComb.Redistricting.Plans
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Balanced exchanges in two horizontal bands

For a grid of width `2*h + s` with `s = 0` or `s = 1`, each band has height `h`. Initially each
district in a band occupies two columns. Across each boundary exchange `k` cells of the upper
`2*k` rows with `k` cells below row `2*k`. The left column of each district through this row
and the right column from this row down remain in place. These two segments meet and connect
the district. When the width is odd, the middle grid row extends their outer ends.
-/

@[expose] public section

namespace TopComb.Redistricting.Bands

open Finset

/-- Independent pairs of subsets for each band and each internal boundary. -/
abbrev Choices (h k : ℕ) :=
  (Bool × Fin (h - 1)) →
    ↥((range (2 * k)).powersetCard k) × ↥((Ico (2 * k + 1) (4 * k + 1)).powersetCard k)

variable {h k : ℕ}

/-- Each of the two row selections contributes a central binomial coefficient. -/
theorem card_choices (h k : ℕ) :
    Fintype.card (Choices h k) = k.centralBinom ^ (4 * (h - 1)) := by
  simp only [Choices, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, card_powersetCard,
    card_range, Nat.card_Ico, Fintype.card_bool, Fintype.card_fin]
  rw [show 4 * k + 1 - (2 * k + 1) = 2 * k by omega, ← sq, ← pow_mul, ← mul_assoc]
  rfl

/-- Boundary `i` separates districts `i - 1` and `i`. No cells move at an outer boundary. -/
def exchange (c : Choices h k) (b : Bool) (i : ℕ) : Finset ℕ × Finset ℕ :=
  if hi : 0 < i ∧ i < h then
    let t := c (b, ⟨i - 1, by omega⟩)
    (t.1.val, t.2.val)
  else (∅, ∅)

/-- Rows in which the district to the right receives a cell. -/
abbrev upper (c : Choices h k) (b : Bool) (i : ℕ) := (exchange c b i).1

/-- Rows in which the district to the left receives a cell. -/
abbrev lower (c : Choices h k) (b : Bool) (i : ℕ) := (exchange c b i).2

variable (c : Choices h k) (b : Bool) (i : ℕ)

theorem card_upper_eq_lower : #(upper c b i) = #(lower c b i) := by
  unfold upper lower exchange
  split
  · exact (mem_powersetCard.mp (c _).1.property).2.trans
      (mem_powersetCard.mp (c _).2.property).2.symm
  · rfl

variable {c b i} {r : ℕ}

theorem of_upper (hr : r ∈ upper c b i) : 0 < i ∧ i < h ∧ r < 2 * k := by
  unfold upper exchange at hr
  split at hr
  · rename_i hi
    exact ⟨hi.1, hi.2,
      mem_range.mp ((mem_powersetCard.mp (c (b, ⟨i - 1, by omega⟩)).1.property).1 hr)⟩
  · exact False.elim (notMem_empty _ hr)

theorem of_lower (hr : r ∈ lower c b i) : 0 < i ∧ i < h ∧ 2 * k < r ∧ r < 4 * k + 1 := by
  unfold lower exchange at hr
  split at hr
  · rename_i hi
    exact ⟨hi.1, hi.2,
      mem_Ico.mp ((mem_powersetCard.mp (c (b, ⟨i - 1, by omega⟩)).2.property).1 hr)⟩
  · exact False.elim (notMem_empty _ hr)

/-- A column of height `h` starting at row `y`, with rows `u` transferred out and rows `v`
transferred in from column `z`. -/
def side (h y x z : ℕ) (u v : Finset ℕ) : Finset Cell :=
  ((range h \ u).image fun r => (y + r, x)) ∪ (v.image fun r => (y + r, z))

variable {y x z : ℕ} {u v : Finset ℕ} {p : Cell}

theorem mem_side : p ∈ side h y x z u v ↔
    (∃ r, r < h ∧ r ∉ u ∧ (y + r, x) = p) ∨ (∃ r ∈ v, (y + r, z) = p) := by
  simp only [side, mem_union, mem_image, mem_sdiff, mem_range, and_assoc]

theorem card_side (hu : u ⊆ range h) (hv : #u = #v)
    (hx : ∀ r ∈ v, x ≠ z) : #(side h y x z u v) = h := by
  unfold side
  rw [card_union_of_disjoint]
  · have hmap (a : Finset ℕ) (j : ℕ) :
        #(a.image fun r => (y + r, j)) = #a :=
      card_image_of_injective _ fun m n he => Nat.add_left_cancel (Prod.mk.inj he).1
    rw [hmap, hmap, card_sdiff_of_subset hu, ← hv]
    exact (Nat.sub_add_cancel (card_le_card hu)).trans (card_range _)
  · refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨d, hd, he⟩ := mem_image.mp hq
    exact hx d hd (Prod.mk.inj he).2.symm

/-- Start row of one of the two bands. -/
def start (h s : ℕ) (b : Bool) := if b then h + s else 0

/-- The cells assigned to a district in its own band. -/
def body (c : Choices h k) (s : ℕ) (b : Bool) (i : ℕ) : Finset Cell :=
  side h (start h s b) (2 * i) (2 * i - 1) (lower c b i) (upper c b i) ∪
  side h (start h s b) (2 * i + 1) (2 * i + 2) (upper c b (i + 1)) (lower c b (i + 1))

/-- At odd width the band above the middle row takes the odd columns of that row.
The band below takes the even columns. -/
def tip (h : ℕ) (b : Bool) (i : ℕ) : Cell :=
  (h, if b then 2 * i else 2 * i + 1)

/-- A two-column district after the exchanges and the extension at odd width. -/
def district (c : Choices h k) (s : ℕ) (b : Bool) (i : ℕ) : Finset Cell :=
  if s = 0 then body c s b i else insert (tip h b i) (body c s b i)

variable {s : ℕ}

theorem mem_body : p ∈ body c s b i ↔
    ((∃ r, r < h ∧ r ∉ lower c b i ∧ (start h s b + r, 2 * i) = p) ∨
      (∃ r ∈ upper c b i, (start h s b + r, 2 * i - 1) = p)) ∨
    ((∃ r, r < h ∧ r ∉ upper c b (i + 1) ∧ (start h s b + r, 2 * i + 1) = p) ∨
      (∃ r ∈ lower c b (i + 1), (start h s b + r, 2 * i + 2) = p)) := by
  rw [body, mem_union, mem_side, mem_side]

theorem mem_district : p ∈ district c s b i ↔
    (s ≠ 0 ∧ p = tip h b i) ∨ p ∈ body c s b i := by
  by_cases hs : s = 0 <;> simp [district, hs]

theorem card_body (hk : 4 * k < h) :
    #(body c s b i) = 2 * h := by
  have hu (j : ℕ) : upper c b j ⊆ range h := by
    intro r hr
    exact mem_range.mpr (by have := of_upper hr; omega)
  have hl (j : ℕ) : lower c b j ⊆ range h := by
    intro r hr
    exact mem_range.mpr (by have := of_lower hr; omega)
  rw [body, card_union_of_disjoint]
  · rw [card_side (hl _) (card_upper_eq_lower _ _ _).symm
          (fun _ hr => by have := of_upper hr; omega),
        card_side (hu _) (card_upper_eq_lower _ _ _) (fun _ _ => by omega), two_mul]
  · refine disjoint_left.mpr ?_
    intro p hp hq
    rcases mem_side.mp hp with ⟨r, _, _, rfl⟩ | ⟨r, _, rfl⟩ <;>
      rcases mem_side.mp hq with ⟨t, _, _, he⟩ | ⟨t, _, he⟩ <;>
      have := (Prod.mk.inj he).2 <;> omega

theorem body_row (hk : 4 * k < h) (hp : p ∈ body c s b i) :
    start h s b ≤ p.1 ∧ p.1 < start h s b + h := by
  rcases mem_body.mp hp with
    ((⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩) | (⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩))
  · dsimp; omega
  · have := of_upper hr
    dsimp; omega
  · dsimp; omega
  · have := of_lower hr
    dsimp; omega

theorem card_district (hk : 4 * k < h) (hs : s ≤ 1) :
    #(district c s b i) = 2 * h + s := by
  rw [district]
  split
  · subst s
    exact card_body hk
  · rw [card_insert_of_notMem, card_body hk]
    · omega
    · intro hp
      have := body_row hk hp
      cases b <;> simp [start, tip] at this
      omega

end TopComb.Redistricting.Bands

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith

/-!
# Arrangements of beads in boxes

The induction in the proof of Theorem 4.7 of arXiv:2612.09956. The beads are the elements of a
finite set `S` in a linear order, and every color that occurs in `S` occurs exactly twice. An
arrangement is a monotone map `ρ` from the beads to the boxes `lo, …, hi` such that two beads of
the same color lie in boxes of different parity (`IsArrangement`). A sequence of arrangements in
which each step moves the two beads of one color to adjacent boxes, and every color of the set `T`
is moved exactly once, is a `BoxPath`. The main result is `exists_boxPath`: with `k` colors and `k
+ 2` boxes there is such a sequence that moves all colors.
-/

@[expose] public section

open Finset

namespace ValuedNecklaces

variable {X κ : Type*} [LinearOrder X] [DecidableEq κ] {b : X → κ} {S S' : Finset X} {lo hi : ℕ}

/-- **Arrangements** of the beads `S` in the boxes `lo, …, hi` such that the two beads of each color
lie in boxes of different parity (proof of Theorem 4.7 of arXiv:2612.09956). -/
structure IsArrangement (b : X → κ) (S : Finset X) (lo hi : ℕ) (ρ : X → ℕ) : Prop where
  /-- The order of the beads is preserved. -/
  mono : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ρ x ≤ ρ y
  /-- The boxes have at least the number `lo`. -/
  le : ∀ x ∈ S, lo ≤ ρ x
  /-- The boxes have at most the number `hi`. -/
  ge : ∀ x ∈ S, ρ x ≤ hi
  /-- Beads of the same color lie in boxes of different parity. -/
  parity : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → b x = b y → ρ x % 2 ≠ ρ y % 2

/-- The move from `ρ` to `ρ'` of the beads of the color `c` to adjacent boxes. -/
def IsMove (b : X → κ) (S : Finset X) (c : κ) (ρ ρ' : X → ℕ) : Prop :=
  ∀ x ∈ S, (b x ≠ c → ρ' x = ρ x) ∧ (b x = c → ρ' x = ρ x + 1 ∨ ρ x = ρ' x + 1)

/-- **Sequences of arrangements** from `ρ` to `ρ'` that move the two beads of every color of `T`
exactly once, one color in each step. -/
inductive BoxPath (b : X → κ) (S : Finset X) (lo hi : ℕ) : Finset κ → (X → ℕ) → (X → ℕ) → Prop
  | nil {ρ : X → ℕ} (h : IsArrangement b S lo hi ρ) : BoxPath b S lo hi ∅ ρ ρ
  | cons {ρ σ τ : X → ℕ} {c : κ} {T : Finset κ} (h : IsArrangement b S lo hi ρ)
      (hm : IsMove b S c ρ σ) (hc : c ∉ T) (hp : BoxPath b S lo hi T σ τ) :
      BoxPath b S lo hi (insert c T) ρ τ

theorem BoxPath.isArrangement {T : Finset κ} {ρ τ : X → ℕ} (h : BoxPath b S lo hi T ρ τ) :
    IsArrangement b S lo hi ρ := by
  cases h <;> assumption

/-! ### Insertion of two beads -/

/-- The box `lo` or `lo + 1` of parity different from the parity of `v`. -/
def lowBox (lo v : ℕ) : ℕ := if lo % 2 = v % 2 then lo + 1 else lo

theorem lowBox_spec (lo v : ℕ) :
    (lowBox lo v = lo ∨ lowBox lo v = lo + 1) ∧ lowBox lo v % 2 ≠ v % 2 := by
  rw [lowBox]
  split_ifs <;> omega

/-- The extension of an arrangement `ρ` in which the bead `t` is put in the box `v`, and the first
bead `x₁` in one of the boxes `lo` and `lo + 1`. -/
def extend (x₁ t : X) (lo v : ℕ) (ρ : X → ℕ) : X → ℕ :=
  fun x => if x = t then v else if x = x₁ then lowBox lo v else ρ x

section Extend

variable {x₁ t y : X} {ρ σ : X → ℕ} {v v' : ℕ} {c : κ}

theorem extend_right : extend x₁ t lo v ρ t = v := ite_eq_left rfl

theorem extend_left (h : x₁ ≠ t) : extend x₁ t lo v ρ x₁ = lowBox lo v := by
  rw [extend, ite_eq_right h, ite_eq_left rfl]

theorem extend_of_ne {x : X} (h : x ≠ t) (h' : x ≠ x₁) : extend x₁ t lo v ρ x = ρ x := by
  rw [extend, ite_eq_right h, ite_eq_right h']

/-- The beads `S` arise from the beads `S'` by the insertion of two beads `x₁`, `t` of one color
that does not occur in `S'`, and `x₁` is the first bead. -/
structure IsInsertion (b : X → κ) (S S' : Finset X) (x₁ t : X) : Prop where
  /-- The beads of `S` are `x₁`, `t` and the beads of `S'`. -/
  mem_iff : ∀ x, x ∈ S ↔ x = x₁ ∨ x = t ∨ x ∈ S'
  /-- The first bead precedes `t`. -/
  lt : x₁ < t
  /-- The first bead precedes the beads of `S'`. -/
  lt_of_mem : ∀ x ∈ S', x₁ < x
  /-- The bead `t` does not belong to `S'`. -/
  notMem : t ∉ S'
  /-- The two beads have the same color. -/
  color : b x₁ = b t
  /-- The color does not occur in `S'`. -/
  ne : ∀ x ∈ S', b x ≠ b t

omit [DecidableEq κ] in
theorem IsInsertion.isArrangement (h : IsInsertion b S S' x₁ t)
    (hρ : IsArrangement b S' (lo + 1) hi ρ) (h1 : lo + 1 ≤ v) (h2 : v ≤ hi)
    (h3 : ∀ s ∈ S', s < t → ρ s ≤ v) (h4 : ∀ s ∈ S', t < s → v ≤ ρ s) :
    IsArrangement b S lo hi (extend x₁ t lo v ρ) := by
  have hne : x₁ ≠ t := h.lt.ne
  have hbox := lowBox_spec lo v
  have hS' : ∀ x ∈ S', extend x₁ t lo v ρ x = ρ x := fun x hx =>
    extend_of_ne (fun h' => h.notMem (h' ▸ hx)) (h.lt_of_mem x hx).ne'
  have hlow : ∀ x ∈ S', lo + 1 ≤ ρ x := hρ.le
  refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy hb => ?_⟩
  · rcases (h.mem_iff x).1 hx with rfl | rfl | hx <;> rcases (h.mem_iff y).1 hy with rfl | rfl | hy
    · exact le_rfl
    · rw [extend_left hne, extend_right]; omega
    · rw [extend_left hne, hS' y hy]; have := hlow y hy; omega
    · exact absurd hxy (not_le.2 h.lt)
    · exact le_rfl
    · rw [extend_right, hS' y hy]
      exact h4 y hy (lt_of_le_of_ne hxy fun h' => h.notMem (h' ▸ hy))
    · exact absurd hxy (not_le.2 (h.lt_of_mem x hx))
    · rw [extend_right, hS' x hx]
      exact h3 x hx (lt_of_le_of_ne hxy fun h' => h.notMem (h' ▸ hx))
    · rw [hS' x hx, hS' y hy]
      exact hρ.mono x hx y hy hxy
  · rcases (h.mem_iff x).1 hx with rfl | rfl | hx
    · rw [extend_left hne]; omega
    · rw [extend_right]; omega
    · rw [hS' x hx]; have := hlow x hx; omega
  · rcases (h.mem_iff x).1 hx with rfl | rfl | hx
    · rw [extend_left hne]; omega
    · rw [extend_right]; exact h2
    · rw [hS' x hx]; exact hρ.ge x hx
  · rcases (h.mem_iff x).1 hx with rfl | rfl | hx <;> rcases (h.mem_iff y).1 hy with rfl | rfl | hy
    · exact absurd rfl hxy
    · rw [extend_left hne, extend_right]; exact hbox.2
    · exact absurd (hb.symm.trans h.color) (h.ne y hy)
    · rw [extend_left hne, extend_right]; exact hbox.2.symm
    · exact absurd rfl hxy
    · exact absurd hb.symm (h.ne y hy)
    · exact absurd (hb.trans h.color) (h.ne x hx)
    · exact absurd hb (h.ne x hx)
    · rw [hS' x hx, hS' y hy]
      exact hρ.parity x hx y hy hxy hb

omit [DecidableEq κ] in
/-- A move of a color of `S'` is a move of the extensions with the same box of `t`. -/
theorem IsInsertion.isMove (h : IsInsertion b S S' x₁ t) (hm : IsMove b S' c ρ σ) (hc : c ≠ b t) :
    IsMove b S c (extend x₁ t lo v ρ) (extend x₁ t lo v σ) := by
  intro x hx
  rcases (h.mem_iff x).1 hx with rfl | rfl | hx
  · rw [extend_left h.lt.ne, extend_left h.lt.ne]
    exact ⟨fun _ => rfl, fun h' => absurd (h'.symm.trans h.color) hc⟩
  · rw [extend_right, extend_right]
    exact ⟨fun _ => rfl, fun h' => absurd h'.symm hc⟩
  · have h1 : x ≠ t := fun h' => h.notMem (h' ▸ hx)
    have h2 := (h.lt_of_mem x hx).ne'
    rw [extend_of_ne h1 h2, extend_of_ne h1 h2]
    exact hm x hx

omit [DecidableEq κ] in
/-- The move of the two inserted beads. -/
theorem IsInsertion.isMove_self (h : IsInsertion b S S' x₁ t) (hv : v' = v + 1 ∨ v = v' + 1) :
    IsMove b S (b t) (extend x₁ t lo v ρ) (extend x₁ t lo v' ρ) := by
  intro x hx
  rcases (h.mem_iff x).1 hx with rfl | rfl | hx
  · rw [extend_left h.lt.ne, extend_left h.lt.ne]
    have h1 := lowBox_spec lo v
    have h2 := lowBox_spec lo v'
    exact ⟨fun h' => absurd h.color h', fun _ => by omega⟩
  · rw [extend_right, extend_right]
    exact ⟨fun h' => absurd rfl h', fun _ => hv⟩
  · have h1 : x ≠ t := fun h' => h.notMem (h' ▸ hx)
    have h2 := (h.lt_of_mem x hx).ne'
    rw [extend_of_ne h1 h2, extend_of_ne h1 h2]
    exact ⟨fun _ => rfl, fun h' => absurd h' (h.ne x hx)⟩

/-- The bead `y` of `S'` is a neighbor of `t`: no bead of `S'` lies between `t` and `y`. -/
def IsNeighbor (S' : Finset X) (t y : X) : Prop :=
  y ∈ S' ∧ ((t < y ∧ ∀ s ∈ S', t < s → y ≤ s) ∨ y < t ∧ ∀ s ∈ S', s ≤ y)

omit [DecidableEq κ] in
/-- The extension in which `t` lies in the box of its neighbor is an arrangement. -/
theorem IsInsertion.isArrangement_neighbor (h : IsInsertion b S S' x₁ t) (hy : IsNeighbor S' t y)
    (hρ : IsArrangement b S' (lo + 1) hi ρ) :
    IsArrangement b S lo hi (extend x₁ t lo (ρ y) ρ) := by
  refine h.isArrangement hρ (hρ.le y hy.1) (hρ.ge y hy.1) (fun s hs hst => ?_) fun s hs hst => ?_
  · refine hρ.mono s hs y hy.1 ?_
    rcases hy.2 with h1 | h1
    exacts [(hst.trans h1.1).le, h1.2 s hs]
  · refine hρ.mono y hy.1 s hs ?_
    rcases hy.2 with h1 | h1
    exacts [h1.2 s hs hst, (h1.1.trans hst).le]

omit [DecidableEq κ] in
/-- The step in which the neighbor `y` of `t` moves: with one additional arrangement, first the
beads of one of the two colors move and then the beads of the other one. -/
theorem IsInsertion.exists_isMove (h : IsInsertion b S S' x₁ t) (hy : IsNeighbor S' t y)
    (hρ : IsArrangement b S' (lo + 1) hi ρ) (hσ : IsArrangement b S' (lo + 1) hi σ)
    (hm : IsMove b S' (b y) ρ σ) :
    ∃ τ, IsArrangement b S lo hi τ ∧
      ((IsMove b S (b t) (extend x₁ t lo (ρ y) ρ) τ ∧
          IsMove b S (b y) τ (extend x₁ t lo (σ y) σ)) ∨
        (IsMove b S (b y) (extend x₁ t lo (ρ y) ρ) τ ∧
          IsMove b S (b t) τ (extend x₁ t lo (σ y) σ))) := by
  have hc : b y ≠ b t := h.ne y hy.1
  have hjump := (hm y hy.1).2 rfl
  have hother : ∀ s ∈ S', b s ≠ b y → σ s = ρ s := fun s hs => (hm s hs).1
  have hpρ : ∀ s ∈ S', s ≠ y → b s = b y → ρ s % 2 ≠ ρ y % 2 := fun s hs => hρ.parity s hs y hy.1
  have hpσ : ∀ s ∈ S', s ≠ y → b s = b y → σ s % 2 ≠ σ y % 2 := fun s hs => hσ.parity s hs y hy.1
  have hyt : y ≠ t := fun h' => h.notMem (h' ▸ hy.1)
  -- first the color of `t`, then the color of `y`
  have first : (∀ s ∈ S', s < t → ρ s ≤ σ y) → (∀ s ∈ S', t < s → σ y ≤ ρ s) → ∃ τ,
      IsArrangement b S lo hi τ ∧ IsMove b S (b t) (extend x₁ t lo (ρ y) ρ) τ ∧
        IsMove b S (b y) τ (extend x₁ t lo (σ y) σ) := fun h1 h2 =>
    ⟨_, h.isArrangement hρ (hσ.le y hy.1) (hσ.ge y hy.1) h1 h2, h.isMove_self hjump,
      h.isMove hm hc⟩
  -- first the color of `y`, then the color of `t`
  have second : (∀ s ∈ S', s < t → σ s ≤ ρ y) → (∀ s ∈ S', t < s → ρ y ≤ σ s) → ∃ τ,
      IsArrangement b S lo hi τ ∧ IsMove b S (b y) (extend x₁ t lo (ρ y) ρ) τ ∧
        IsMove b S (b t) τ (extend x₁ t lo (σ y) σ) := fun h1 h2 =>
    ⟨_, h.isArrangement hσ (hρ.le y hy.1) (hρ.ge y hy.1) h1 h2, h.isMove hm hc,
      h.isMove_self hjump⟩
  have bound : ∀ s ∈ S', s ≠ y → b s ≠ b y ∨ (ρ s % 2 ≠ ρ y % 2 ∧ σ s % 2 ≠ σ y % 2) :=
    fun s hs hsy => by
      by_cases hb : b s = b y
      · exact Or.inr ⟨hpρ s hs hsy hb, hpσ s hs hsy hb⟩
      · exact Or.inl hb
  rcases hy.2 with ⟨hty, hmin⟩ | ⟨hty, hmax⟩
  · rcases hjump with hj | hj
    · obtain ⟨τ, h1, h2⟩ := second (fun s hs hst => by
        have h3 := hσ.mono s hs y hy.1 (hst.trans hty).le
        have h4 := hρ.mono s hs y hy.1 (hst.trans hty).le
        rcases bound s hs (hst.trans hty).ne with h5 | h5
        · rw [hother s hs h5]; exact h4
        · omega) fun s hs hst => by
        have := hσ.mono y hy.1 s hs (hmin s hs hst)
        omega
      exact ⟨τ, h1, Or.inr h2⟩
    · obtain ⟨τ, h1, h2⟩ := first (fun s hs hst => by
        have h3 := hσ.mono s hs y hy.1 (hst.trans hty).le
        have h4 := hρ.mono s hs y hy.1 (hst.trans hty).le
        rcases bound s hs (hst.trans hty).ne with h5 | h5
        · rw [← hother s hs h5]; exact h3
        · omega) fun s hs hst => by
        have := hρ.mono y hy.1 s hs (hmin s hs hst)
        omega
      exact ⟨τ, h1, Or.inl h2⟩
  · have hnone : ∀ s ∈ S', ¬ t < s := fun s hs hst => absurd (hmax s hs) (not_le.2 (hty.trans hst))
    rcases hjump with hj | hj
    · obtain ⟨τ, h1, h2⟩ := first (fun s hs _ => by
        have := hρ.mono s hs y hy.1 (hmax s hs)
        omega) fun s hs hst => absurd hst (hnone s hs)
      exact ⟨τ, h1, Or.inl h2⟩
    · obtain ⟨τ, h1, h2⟩ := second (fun s hs _ => by
        have := hσ.mono s hs y hy.1 (hmax s hs)
        omega) fun s hs hst => absurd hst (hnone s hs)
      exact ⟨τ, h1, Or.inr h2⟩

/-- The extension of a sequence of arrangements. -/
theorem IsInsertion.boxPath (h : IsInsertion b S S' x₁ t) (hy : IsNeighbor S' t y) {T : Finset κ}
    (hp : BoxPath b S' (lo + 1) hi T ρ σ) (hT : b t ∉ T) :
    BoxPath b S lo hi (if b y ∈ T then insert (b t) T else T) (extend x₁ t lo (ρ y) ρ)
      (extend x₁ t lo (σ y) σ) := by
  induction hp with
  | nil hρ =>
    rw [ite_eq_right (notMem_empty _)]
    exact .nil (h.isArrangement_neighbor hy hρ)
  | @cons ρ σ τ c T hρ hm hc hp ih =>
    rw [mem_insert, not_or] at hT
    have ih := ih hT.2
    have hρ' := h.isArrangement_neighbor hy hρ
    by_cases hcy : c = b y
    · subst hcy
      rw [ite_eq_right hc] at ih
      rw [ite_eq_left (mem_insert_self _ _)]
      obtain ⟨τ', h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.exists_isMove hy hρ hp.isArrangement hm
      · refine .cons hρ' h2 ?_ (.cons h1 h3 hc ih)
        rw [mem_insert, not_or]
        exact hT
      · rw [insert_comm]
        refine .cons hρ' h2 ?_ (.cons h1 h3 hT.2 ih)
        rw [mem_insert, not_or]
        exact ⟨Ne.symm hT.1, hc⟩
    · have hm' : IsMove b S c (extend x₁ t lo (ρ y) ρ) (extend x₁ t lo (σ y) σ) := by
        rw [(hm y hy.1).1 (Ne.symm hcy)]
        exact h.isMove hm (Ne.symm hT.1)
      by_cases hyT : b y ∈ T
      · rw [ite_eq_left hyT] at ih
        rw [ite_eq_left (mem_insert_of_mem hyT), insert_comm]
        refine .cons hρ' hm' ?_ ih
        rw [mem_insert, not_or]
        exact ⟨Ne.symm hT.1, hc⟩
      · rw [ite_eq_right hyT] at ih
        rw [ite_eq_right (by simp [Ne.symm hcy, hyT])]
        exact .cons hρ' hm' hc ih

end Extend

/-! ### The induction -/

/-- **Theorem 4.7** of arXiv:2612.09956, for arrangements: if `S` contains beads of `k` colors, each
occurring exactly twice, then there is a sequence of arrangements in `k + 2` boxes that moves the
beads of every color exactly once. -/
theorem exists_boxPath (k : ℕ) : ∀ (S : Finset X) (lo : ℕ), #(S.image b) = k →
    (∀ x ∈ S, #{y ∈ S | b y = b x} = 2) →
      ∃ ρ τ, BoxPath b S lo (lo + k + 1) (S.image b) ρ τ := by
  induction k with
  | zero =>
    intro S lo hk _
    obtain rfl : S = ∅ := image_eq_empty.1 (card_eq_zero.1 hk)
    exact ⟨fun _ => 0, _, .nil ⟨by simp, by simp, by simp, by simp⟩⟩
  | succ k ih =>
    intro S lo hk htwo
    have hS : S.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hk
    -- the first bead and the other bead of its color
    let x₁ := S.min' hS
    have hx₁ : x₁ ∈ S := min'_mem S hS
    obtain ⟨p, q, hpq, hpair⟩ := card_eq_two.1 (htwo x₁ hx₁)
    have hx₁' : x₁ ∈ ({p, q} : Finset X) := hpair ▸ mem_filter.2 ⟨hx₁, rfl⟩
    obtain ⟨t, hne, hpair⟩ : ∃ t, t ≠ x₁ ∧ ({y ∈ S | b y = b x₁} : Finset X) = {x₁, t} := by
      rcases mem_insert.1 hx₁' with h | h
      · exact ⟨q, h ▸ hpq.symm, h ▸ hpair⟩
      · rw [mem_singleton] at h
        exact ⟨p, h ▸ hpq, by rw [hpair, h, pair_comm]⟩
    obtain ⟨ht, hbt⟩ := mem_filter.1 (hpair ▸ mem_insert_of_mem (mem_singleton_self t) :
      t ∈ ({y ∈ S | b y = b x₁} : Finset X))
    let S' : Finset X := {y ∈ S | b y ≠ b x₁}
    have hmem : ∀ y, y ∈ S' ↔ y ∈ S ∧ b y ≠ b x₁ := fun y => mem_filter
    have hins : IsInsertion b S S' x₁ t := by
      refine ⟨fun y => ?_, lt_of_le_of_ne (min'_le S t ht) hne.symm, fun y hy => ?_,
        fun h => ((hmem t).1 h).2 hbt, hbt.symm, fun y hy => hbt ▸ ((hmem y).1 hy).2⟩
      · by_cases hy : b y = b x₁
        · have h1 : y ∈ S ↔ y = x₁ ∨ y = t := by
            have : y ∈ ({y ∈ S | b y = b x₁} : Finset X) ↔ y ∈ ({x₁, t} : Finset X) := by rw [hpair]
            simpa [hy] using this
          rw [h1, hmem]
          simp [hy]
        · rw [hmem]
          constructor
          · exact fun h => Or.inr (Or.inr ⟨h, hy⟩)
          · rintro (rfl | rfl | h)
            exacts [hx₁, ht, h.1]
      · exact lt_of_le_of_ne (min'_le S y ((hmem y).1 hy).1) fun h => ((hmem y).1 hy).2 (h ▸ rfl)
    have himage : S'.image b = (S.image b).erase (b x₁) := by
      ext c
      simp only [mem_image, mem_erase, hmem]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        exact ⟨h2, y, h1, rfl⟩
      · rintro ⟨h1, y, h2, rfl⟩
        exact ⟨y, ⟨h2, h1⟩, rfl⟩
    have hb₁ : b x₁ ∈ S.image b := mem_image_of_mem b hx₁
    have hk' : #(S'.image b) = k := by rw [himage, card_erase_of_mem hb₁, hk, Nat.add_sub_cancel]
    have htwo' : ∀ x ∈ S', #{y ∈ S' | b y = b x} = 2 := fun x hx => by
      rw [← htwo x ((hmem x).1 hx).1]
      congr 1
      ext y
      simp only [mem_filter, hmem]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ ((hmem x).1 hx).2⟩, h.2⟩⟩
    obtain ⟨ρ, τ, hp⟩ := ih S' (lo + 1) hk' htwo'
    rw [show lo + 1 + k + 1 = lo + (k + 1) + 1 by omega] at hp
    have himage' : S.image b = insert (b t) (S'.image b) := by
      rw [himage, hbt, insert_erase hb₁]
    have hbt' : b t ∉ S'.image b := by rw [himage, hbt]; exact notMem_erase _ _
    rcases S'.eq_empty_or_nonempty with hS' | hS'
    · -- one color
      have hk0 : k = 0 := by rw [← hk', hS', image_empty, card_empty]
      subst hk0
      have harr : ∀ v, lo + 1 ≤ v → v ≤ lo + 2 →
          IsArrangement b S lo (lo + (0 + 1) + 1) (extend x₁ t lo v fun _ => 0) := fun v h1 h2 => by
        refine hins.isArrangement (hi := lo + (0 + 1) + 1) ?_ h1 (by omega) ?_ ?_ <;> rw [hS']
        · exact ⟨by simp, by simp, by simp, by simp⟩
        · simp
        · simp
      rw [himage', hS', image_empty]
      exact ⟨_, _, .cons (harr (lo + 1) le_rfl (by omega)) (hins.isMove_self (Or.inl rfl))
        (notMem_empty _) (.nil (harr (lo + 1 + 1) (by omega) (by omega)))⟩
    · -- a neighbor of `t`
      obtain ⟨y, hy⟩ : ∃ y, IsNeighbor S' t y := by
        rcases ({s ∈ S' | t < s} : Finset X).eq_empty_or_nonempty with h | h
        · refine ⟨S'.max' hS', max'_mem S' hS', Or.inr ⟨?_, fun s hs => le_max' S' s hs⟩⟩
          refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' =>
            hins.notMem (h' ▸ max'_mem S' hS')
          exact notMem_empty _ (h ▸ mem_filter.2 ⟨max'_mem S' hS', h'⟩)
        · obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ h)
          exact ⟨_, h1, Or.inl ⟨h2, fun s hs hst => min'_le _ s (mem_filter.2 ⟨hs, hst⟩)⟩⟩
      have := hins.boxPath hy hp hbt'
      rw [ite_eq_left (mem_image_of_mem b hy.1), ← himage'] at this
      exact ⟨_, _, this⟩

end ValuedNecklaces

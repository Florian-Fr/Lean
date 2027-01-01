module

public import TopComb.LadderGroup.Triples

/-!
# Deleted edge indices in the height-two presentation

In (12) the allowed deleted edges form an interval. The square
relations (10) identify successive values and kill the terminal
value when the middle parameter vanishes. A pair of deleted edges
in (13) exists precisely under the bounds in (15) when t is positive.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids

variable {p n i j a b c r s t u v : ℕ} {A : Type*} [Group A]

/-- Inequalities (12) for a letter with deleted edge i. -/
def Level (p n i a b c : ℕ) :=
  1 ≤ i ∧ i ≤ p-1 ∧ a+b+c = n-1 ∧ a ≤ i-1 ∧ c ≤ i-1 ∧ b ≤ 2*(p-i)

/-- Parameter range (13) for two deleted edges. -/
def Pairing (p n i j r s t u v : ℕ) :=
  1 ≤ i ∧ i < j ∧ j ≤ p-1 ∧ r+s+t+u+v = n-2 ∧ r ≤ i-1 ∧ v ≤ i-1 ∧
    s ≤ j-i-1 ∧ u ≤ j-i-1 ∧ t ≤ 2*(p-j)

/-- Assignments of values to the four indices on a generator. -/
abbrev Labels (A : Type*) := ℕ → ℕ → ℕ → ℕ → A

/-- Relations (7) and (10) in the two-row case. -/
structure Indexed (p n : ℕ) (e : Labels A) : Prop where
  adjacent : ∀ i a b c, Level p n i a b c → Level p n (i+1) a b c →
    e i a b c = e (i+1) a b c
  terminal : ∀ a c, Level p n (p-1) a 0 c → e (p-1) a 0 c = 1
  boundary : ∀ i j r s t u v, Pairing p n i j r s t u v →
    e i r (s+t+u+1) v * e j (r+s) t (u+v+1) * (e i r (s+t+u+1) v)⁻¹ =
      e j (r+s+1) t (u+v)

theorem allowed_iff : Allowed p n a b c ↔ 1 ≤ b ∧ Level p n (max a c+1) a b c := by
  unfold Allowed Level
  omega

theorem Level.low (h : Level p n i a b c) : Level p n (max a c+1) a b c := by
  unfold Level at *
  omega

theorem Level.between (h : Level p n i a b c) (h' : Level p n j a b c) {k : ℕ}
    (hi : i ≤ k) (hj : k ≤ j) : Level p n k a b c := by
  unfold Level at *
  omega

theorem valid_iff : Valid p n r s t u v ↔
    1 ≤ t ∧ ∃ i j, Pairing p n i j r s t u v := by
  dsimp only [Valid,Pairing]
  constructor
  · intro h
    exact ⟨h.1,max r v + 1,max r v + 1 + (max s u + 1),by omega⟩
  rintro ⟨_,i,j,h⟩
  omega

theorem Pairing.faces (hn : 2 ≤ n) (h : Pairing p n i j r s t u v) :
    Level p n i r (s+t+u+1) v ∧ Level p n j (r+s) t (u+v+1) ∧
      Level p n j (r+s+1) t (u+v) := by
  unfold Pairing at h
  unfold Level
  constructor
  · omega
  constructor <;> omega

variable {e : Labels A}

/-- Lemma 6.1, equality over the interval of allowed indices. -/
theorem Indexed.equal (he : Indexed p n e) (hi : Level p n i a b c)
    (hj : Level p n j a b c) (hij : i ≤ j) : e i a b c = e j a b c := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    have h' := hi.between hj h (Nat.le_succ _)
    exact (ih h').trans (he.adjacent _ _ _ _ h' hj)

theorem Indexed.zero (he : Indexed p n e) (h : Level p n i a 0 c) : e i a 0 c = 1 := by
  have hm : Level p n (p-1) a 0 c := by unfold Level at *; omega
  exact (he.equal h hm h.2.1).trans (he.terminal _ _ hm)

/-- Value at the first allowed deleted edge. -/
def lowValue (n : ℕ) (e : Labels A) (a b : ℕ) :=
  let c := n-1-a-b
  e (max a c + 1) a b c

theorem Indexed.low_eq (he : Indexed p n e) (h : Level p n i a b c) :
    lowValue n e a b = e i a b c := by
  dsimp only [lowValue]
  rw [show n-1-a-b = c by unfold Level at h; omega]
  exact he.equal h.low h (by unfold Level at h; omega)

theorem Indexed.unified (hn : 2 ≤ n) (he : Indexed p n e) : Unified p n (lowValue n e) := by
  intro r s t u v ha
  obtain ⟨_,i,j,h⟩ := valid_iff.mp ha
  obtain ⟨h₁,h₂,h₃⟩ := h.faces hn
  rw [he.low_eq h₁,he.low_eq h₂,he.low_eq h₃]
  exact he.boundary _ _ _ _ _ _ _ h

/-- Extend values to every allowed edge, with trivial values at b = 0. -/
def spread (f : ℕ → ℕ → A) : Labels A :=
  fun _ a b _ => if b = 0 then 1 else f a b

theorem spread_indexed {f : ℕ → ℕ → A} (hf : Unified p n f) : Indexed p n (spread f) := by
  refine ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro i j r s t u v h
  by_cases ht : t = 0
  · simp [spread,ht]
  simpa only [spread,ite_eq_right ht,ite_eq_right (Nat.succ_ne_zero _)] using
    hf r s t u v (valid_iff.mpr ⟨by omega,i,j,h⟩)

theorem indexed_congr (hn : 2 ≤ n) (he : Indexed p n e) {f : Labels A}
    (h : ∀ i a b c, Level p n i a b c → e i a b c = f i a b c) : Indexed p n f := by
  constructor
  · intro i a b c hi hj
    rw [← h _ _ _ _ hi,← h _ _ _ _ hj]
    exact he.adjacent _ _ _ _ hi hj
  · intro a c hi
    rw [← h _ _ _ _ hi]
    exact he.terminal _ _ hi
  intro i j r s t u v hp
  obtain ⟨h₁,h₂,h₃⟩ := hp.faces hn
  rw [← h _ _ _ _ h₁,← h _ _ _ _ h₂,← h _ _ _ _ h₃]
  exact he.boundary _ _ _ _ _ _ _ hp

end TopComb.LadderGroup

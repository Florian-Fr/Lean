module

public import TopComb.ZigzagDistance.Window

/-!
# Level-set sweeps

The indexing poset of the level-set zigzag of arXiv:1903.08298, Section 3.
An even index represents one regular value. An odd index represents
the closed interval between two successive regular values.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.BoundaryZigzag
open scoped Classical

universe u

namespace TopComb.ZigzagDistance

variable {P : Type} [PartialOrder P] {τ : P → ℝ}
  {a b c : P} {S : Set P} {k : Type u} [Field k] {M : P ⥤ ModuleCat.{u} k}

/-- The `2n + 1` positions of a sweep through `n` critical levels. -/
structure Band (n : ℕ) where
  /-- Position in order of traversal. -/
  index : ℕ
  bound : index ≤ 2 * n

namespace Band

variable {n : ℕ}

/-- Left regular-value index. -/
def left (p : Band n) := p.index / 2

/-- Right regular-value index. -/
def right (p : Band n) := (p.index + 1) / 2

@[ext] theorem ext {p q : Band n} (h : p.index = q.index) : p = q := by
  cases p
  cases q
  congr

instance : Finite (Band n) :=
  Finite.of_injective (fun p : Band n => (⟨p.index, by have := p.bound; omega⟩ : Fin (2*n+1)))
    (fun _ _ h => ext (congrArg Fin.val h))

instance : PartialOrder (Band n) where
  le p q := q.left ≤ p.left ∧ p.right ≤ q.right
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩
  le_antisymm p q h g := by
    apply ext
    simp only [left, right] at h g
    omega

theorem le_iff (p q : Band n) : p ≤ q ↔ q.left ≤ p.left ∧ p.right ≤ q.right := Iff.rfl

theorem edge {p q : Band n} (h : q.index = p.index + 1) : p ≤ q ∨ q ≤ p := by
  rw [le_iff, le_iff]
  unfold left right
  omega

theorem route_suffix (t : ℕ → ℝ) (ht : StrictMono t) (i : ℕ) (hi : i ≤ 2*n) :
    Route (fun p : Band n => t p.index) {p | i ≤ p.index} ⟨i, hi⟩ := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have he : {p : Band n | 2*n ≤ p.index} = {(⟨2*n, le_rfl⟩ : Band n)} := by
      ext p
      change (2*n ≤ p.index ↔ p = _)
      exact ⟨fun hp => ext (le_antisymm p.bound hp), fun h => h ▸ le_rfl⟩
    rw [he]
    exact .single _
  | of_succ i hi ih =>
    have he : {p : Band n | i ≤ p.index} =
        insert (⟨i, by omega⟩ : Band n) {p | i+1 ≤ p.index} := by
      ext p
      change (i ≤ p.index ↔ p = _ ∨ i+1 ≤ p.index)
      constructor
      · intro h
        rcases h.eq_or_lt with he | hl
        · exact .inl (ext he.symm)
        exact .inr hl
      rintro (rfl | h)
      · exact le_rfl
      omega
    rw [he]
    refine .cons ih (fun p hp => ht (show i < p.index from hp)) (edge rfl) ?_
    intro p hp
    change i+1 ≤ p.index at hp
    simp only [le_iff, left, right]
    omega

/-- The alternating sequence of level sets and interlevel sets is a zigzag. -/
theorem axis (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) :
    Axis (fun p : Band n => t p.index) := by
  refine .inr ⟨⟨0, Nat.zero_le _⟩, ?_⟩
  simpa using route_suffix (n := n) t ht 0 (Nat.zero_le _)

/-- The interval at the indicated position of the level-set sweep. -/
def slab (s : ℕ → ℝ) (p : Band n) := Set.Icc (s p.left) (s p.right)

theorem slab_mono {s : ℕ → ℝ} (hs : Monotone s) : Monotone (slab (n := n) s) :=
  fun _ _ h => Set.Icc_subset_Icc (hs h.1) (hs h.2)

theorem slab_even (s : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    slab s (⟨2*i, by omega⟩ : Band n) = {s i} := by
  simp only [slab, left, right, show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
    Set.Icc_self]

theorem slab_odd (s : ℕ → ℝ) (i : ℕ) (hi : i < n) :
    slab s (⟨2*i+1, by omega⟩ : Band n) = Set.Icc (s i) (s (i+1)) := by
  simp only [slab, left, right, show (2*i+1)/2 = i by omega, show (2*i+1+1)/2 = i+1 by omega]

end Band

end TopComb.ZigzagDistance

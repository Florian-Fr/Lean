module

public import Mathlib.Topology.Closure
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# Pruning chains of approximating sets

The proof of Theorem 2.1 builds sets `S₀, S₁, …, S_n` in which every point of `S_a` is a limit of
points of `S_{a+1}` (the paper's sequences `(p_s, q_s)` indexed by `ℕ^{a}`, each converging to the
point one level below). When the points of the top level are colored by finitely many colors,
the paper passes, by pigeonhole, to subsequences on which the color is constant; all properties
still hold for subsequences. This file proves that step in the form used below: there are a
color and smaller sets with the same closure property, the bottom set still nonempty, whose top
level has that color.
-/

open Set

namespace GeodesicComplexity

variable {α C : Type*} [TopologicalSpace α]

/-- **Pruning.** Let `S₀ ⊆ cl S₁, …, S_{n-1} ⊆ cl S_n` with `S₀` nonempty, and let every point of
`S_n` have one of finitely many colors (a point may have several). Then there are a color `c`
and sets `S'_a ⊆ S_a` with `S'₀` nonempty and `S'_a ⊆ cl S'_{a+1}` for `a < n`, all of whose top
points have color `c`. -/
theorem exists_subchain_closure [Finite C] (S : ℕ → Set α) (n : ℕ) (h0 : (S 0).Nonempty)
    (hS : ∀ a < n, S a ⊆ closure (S (a + 1))) (P : α → C → Prop)
    (hP : ∀ x ∈ S n, ∃ c, P x c) :
    ∃ c, ∃ S' : ℕ → Set α, (∀ a, S' a ⊆ S a) ∧ (S' 0).Nonempty ∧
      (∀ a < n, S' a ⊆ closure (S' (a + 1))) ∧ ∀ x ∈ S' n, P x c := by
  induction n generalizing P with
  | zero =>
    obtain ⟨x, hx⟩ := h0
    obtain ⟨c, hc⟩ := hP x hx
    refine ⟨c, fun a => S a ∩ {x}, fun a => inter_subset_left, ⟨x, hx, rfl⟩,
      fun a ha => absurd ha (Nat.not_lt_zero a), ?_⟩
    rintro y ⟨-, rfl⟩
    exact hc
  | succ n ih =>
    set P' : α → C → Prop := fun x c => x ∈ closure (S (n + 1) ∩ {y | P y c})
    have hP' : ∀ x ∈ S n, ∃ c, P' x c := by
      intro x hx
      have hcov : S (n + 1) ⊆ ⋃ c, S (n + 1) ∩ {y | P y c} := by
        intro y hy
        obtain ⟨c, hc⟩ := hP y hy
        exact mem_iUnion.mpr ⟨c, hy, hc⟩
      have := closure_mono hcov (hS n (Nat.lt_succ_self n) hx)
      rw [closure_iUnion_of_finite] at this
      exact mem_iUnion.mp this
    obtain ⟨c, S'', hsub, hne, hch, htop⟩ :=
      ih (fun a ha => hS a (Nat.lt_succ_of_lt ha)) P' hP'
    refine ⟨c, fun a => if a ≤ n then S'' a else S a ∩ {y | P y c}, fun a => ?_, ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hsub a
      · exact inter_subset_left
    · simpa using hne
    · intro a ha
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
      · rw [ite_eq_left ha.le, ite_eq_left (Nat.succ_le_of_lt ha)]
        exact hch a ha
      · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self a)]
        exact fun x hx => htop x hx
    · intro x hx
      dsimp only at hx
      rw [ite_eq_right (Nat.not_succ_le_self n)] at hx
      exact hx.2

/-- In a chain `S_a ⊆ cl S_{a+1}` (`a < n`), every level lies in the closure of every higher
level. -/
lemma chain_subset_closure (S : ℕ → Set α) {n : ℕ} (hS : ∀ a < n, S a ⊆ closure (S (a + 1)))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : S a ⊆ closure (S b) := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_closure
  | succ b hab ih =>
    refine (ih (Nat.le_of_succ_le hb)).trans ?_
    simpa only [closure_closure] using closure_mono (hS b (Nat.lt_of_succ_le hb))

/-- In a chain `S_a ⊆ cl S_{a+1}` (`a < n`) with `S₀` nonempty, every level up to `n` is
nonempty. -/
lemma chain_nonempty (S : ℕ → Set α) {n : ℕ} (h0 : (S 0).Nonempty)
    (hS : ∀ a < n, S a ⊆ closure (S (a + 1))) {a : ℕ} (ha : a ≤ n) : (S a).Nonempty := by
  obtain ⟨x, hx⟩ := h0
  have := chain_subset_closure S hS (Nat.zero_le a) ha hx
  exact closure_nonempty_iff.mp ⟨x, this⟩

end GeodesicComplexity

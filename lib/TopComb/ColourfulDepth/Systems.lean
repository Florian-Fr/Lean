module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith

/-!
# Octahedral systems

The mod-two sum of umbrellas is encoded by closing the functions independent of one
coordinate under addition. Dependence on an uncovered colour can be removed by taking
the difference with the slice at an isolated vertex (arXiv:1402.3413, §2).
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

/-- A choice of one vertex of each colour. -/
abbrev Tuple (n : ℕ) := Fin n → Fin n
/-- A binary edge indicator. -/
abbrev System (n : ℕ) := Tuple n → ZMod 2

variable {n : ℕ} {i j a b : Fin n} {x y : Tuple n} {f : System n} {s : Finset (Fin n)}

/-- Equality off a specified coordinate. -/
def Agree (i : Fin n) (x y : Tuple n) := ∀ k, k ≠ i → x k = y k

/-- Independence of the vertex chosen in the given colour. -/
def Ignores (i : Fin n) (f : System n) := ∀ ⦃x y⦄, Agree i x y → f x = f y

/-- Sums of umbrellas whose colours are in the set `s`. -/
inductive Oct (s : Finset (Fin n)) : System n → Prop
  | zero : Oct s 0
  | part {i : Fin n} {f : System n} : i ∈ s → Ignores i f → Oct s f
  | add {f g : System n} : Oct s f → Oct s g → Oct s (f + g)

/-- The support of the edge indicator. -/
def edges (f : System n) : Finset (Tuple n) := univ.filter fun x => f x ≠ 0

/-- Colour classes for which each vertex occurs in at least one edge. -/
def covered (f : System n) : Finset (Fin n) :=
  univ.filter fun i => ∀ a, ∃ x, f x ≠ 0 ∧ x i = a

/-- Restrict to edges through vertex `a` of colour `i`. -/
def slice (f : System n) (i a : Fin n) : System n :=
  fun x => if x i = a then f x else 0

/-- Subtract the indicator obtained by fixing the `i`th coordinate at `a`. -/
def diff (f : System n) (i a : Fin n) : System n :=
  fun x => f x - f (update x i a)

/-- The piece at `b` in the decomposition based at vertex `a` of colour `i`. -/
def piece (f : System n) (i a b : Fin n) : System n :=
  slice (diff f i a) i b

@[simp] theorem mem_edges : x ∈ edges f ↔ f x ≠ 0 := by simp [edges]

@[simp] theorem mem_covered :
    i ∈ covered f ↔ ∀ a, ∃ x, f x ≠ 0 ∧ x i = a := by simp [covered]

theorem mem_slice :
    x ∈ edges (slice f i a) ↔ f x ≠ 0 ∧ x i = a := by
  by_cases h : x i = a <;> simp [slice, h]

theorem mem_piece :
    x ∈ edges (piece f i a b) ↔ f x ≠ f (update x i a) ∧ x i = b := by
  simp only [piece, mem_slice, diff, sub_ne_zero]

theorem agree_update (x : Tuple n) (i a : Fin n) : Agree i x (update x i a) :=
  fun _ h => (update_of_ne h _ _).symm

theorem Agree.update_eq (h : Agree i x y) (a : Fin n) : update x i a = update y i a := by
  ext k
  by_cases hk : k = i
  · rw [hk, update_self, update_self]
  · rw [update_of_ne hk, update_of_ne hk, h k hk]

theorem Agree.rewrite (h : Agree i x y) (he : x i = y i) : x = y := by
  funext k
  by_cases hk : k = i
  · exact hk ▸ he
  exact h _ hk

theorem Oct.sum {α : Type} (t : Finset α) {g : α → System n}
    (h : ∀ k ∈ t, Oct s (g k)) : Oct s (∑ k ∈ t, g k) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert k t hk ih =>
    rw [sum_insert hk]
    exact add (h k (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Oct.cut (ho : Oct s f) (hi : i ∉ s) (a : Fin n) : Oct s (slice f i a) := by
  induction ho with
  | zero => rw [show slice 0 i a = 0 by ext; simp [slice]]; exact zero
  | @part j f hj hf =>
    refine part hj fun x y h => ?_
    have hne : i ≠ j := by rintro rfl; contradiction
    simp only [slice, h i hne, hf h]
  | @add f g _ _ hf hg =>
    have e : slice (f + g) i a = slice f i a + slice g i a := by
      funext x
      by_cases h : x i = a <;> simp [slice, h]
    exact e.symm ▸ hf.add hg

theorem Oct.remove (ho : Oct s f) (i a : Fin n) : Oct (s.erase i) (diff f i a) := by
  induction ho with
  | zero => rw [show diff 0 i a = 0 by ext; simp [diff]]; exact zero
  | @part j f hj hf =>
    by_cases hji : j = i
    · subst j
      have e : diff f i a = 0 := by
        funext x
        exact sub_eq_zero.mpr (hf (agree_update x i a))
      rw [e]
      exact zero
    refine part (mem_erase.mpr ⟨hji, hj⟩) fun x y h => ?_
    have h' : Agree j (update x i a) (update y i a) := by
      intro k hk
      by_cases hki : k = i
      · rw [hki, update_self, update_self]
      rw [update_of_ne hki, update_of_ne hki, h _ hk]
    exact congrArg₂ (· - ·) (hf h) (hf h')
  | @add f g _ _ hf hg =>
    have e : diff (f + g) i a = diff f i a + diff g i a := by
      funext x
      exact add_sub_add_comm _ _ _ _
    exact e.symm ▸ hf.add hg

theorem Oct.mono (ho : Oct s f) {t : Finset (Fin n)} (h : s ⊆ t) : Oct t f := by
  induction ho with
  | zero => exact zero
  | part hi hf => exact part (h hi) hf
  | add _ _ hf hg => exact hf.add hg

theorem Oct.reduce (ho : Oct s f) : Oct (covered f) f := by
  induction s using Finset.strongInductionOn generalizing f
  rename_i s ih
  ·
    by_cases h : s ⊆ covered f
    · exact ho.mono h
    obtain ⟨i, hi, hi'⟩ := not_subset.mp h
    simp only [mem_covered] at hi'
    push Not at hi'
    obtain ⟨a, ha⟩ := hi'
    have e : diff f i a = f := by
      funext x
      unfold diff
      exact sub_eq_self.mpr (by_contra fun hn => ha _ hn (update_self ..))
    exact ih _ (erase_ssubset hi) (e ▸ ho.remove i a)

theorem Oct.ignores (ho : Oct s f) (h : s ⊆ {i}) : Ignores i f := by
  induction ho with
  | zero => exact fun _ _ _ => rfl
  | part hj hf => exact (mem_singleton.mp (h hj)) ▸ hf
  | add _ _ hf hg => exact fun _ _ e => congrArg₂ (· + ·) (hf e) (hg e)

theorem Oct.nonempty (ho : Oct s f) (hn : f ≠ 0) : (covered f).Nonempty := by
  have aux {t : Finset (Fin n)} {g : System n} (h : Oct t g) (ht : t = ∅) : g = 0 := by
    induction h with
    | zero => rfl
    | part hj => simp [ht] at hj
    | add _ _ a b => simp [a, b]
  exact nonempty_iff_ne_empty.mpr fun he => hn (aux ho.reduce he)

end TopComb.ColourfulDepth

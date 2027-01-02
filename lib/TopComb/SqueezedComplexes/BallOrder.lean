module

public import TopComb.SqueezedComplexes.Slices

/-!
# An order of the facets of a relative squeezed ball

Let `D` be an initial set of tuples `a : Fin t → ℕ`. The set `lowered D` consists of the `a ∈ D`
such that `D` contains `a` with all entries raised by one.

* `TopComb.Squeezed.ballLT`: **the order of the facets.** The members of `D` outside `lowered D`
  come first. They are ordered by their first entry, and for equal first entries recursively by the
  other pairs. The members of `lowered D` follow, from larger to smaller, in a total order that
  extends the order of the entries.
* `TopComb.Squeezed.IsCompatible`: the condition on the total orders that are used at all levels of
  the recursion.
* `TopComb.Squeezed.isStrictTotalOrder_ballLT`: this is a strict total order on `D`.

## References

* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Definition 4.7.
-/

@[expose] public section

open Finset

namespace TopComb.Squeezed

/-- **The order of the facets of a relative squeezed ball.** The relation `ballLT t tot D b a` means
that `b` comes before `a`. The total order of the tuples of length `s` that is used after pairs with
the left elements `k₁, k₂, …` have been removed is `tot [k₁, k₂, …] s`. -/
def ballLT : ∀ t : ℕ, (List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop) →
    Finset (Fin t → ℕ) → (Fin t → ℕ) → (Fin t → ℕ) → Prop
  | 0, _, _, _, _ => False
  | t + 1, tot, D, b, a =>
    (b ∉ lowered D ∧ a ∈ lowered D) ∨
    (b ∈ lowered D ∧ a ∈ lowered D ∧ tot [] (t + 1) a b) ∨
    (b ∉ lowered D ∧ a ∉ lowered D ∧ b 0 < a 0) ∨
    (b ∉ lowered D ∧ a ∉ lowered D ∧ b 0 = a 0 ∧
      ballLT t (fun l => tot (a 0 :: l)) (slice D (a 0)) (shiftTail b) (shiftTail a))

/-- The relations `tot l s` are strict total orders that extend the order of the entries, on all the
sets on which the recursion in `ballLT` uses them. -/
def IsCompatible : ∀ t : ℕ, (List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop) →
    Finset (Fin t → ℕ) → Prop
  | 0, _, _ => True
  | t + 1, tot, D => IsLinearExtension (lowered D) (tot [] (t + 1)) ∧
      ∀ k, IsCompatible t (fun l => tot (k :: l)) (slice D k)

variable {t : ℕ} {tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop}

/-- The same total orders can be used for a smaller set. -/
theorem IsCompatible.of_forall {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D)
    (h : ∀ l s (S : Finset (Fin s → ℕ)), IsInitialSet S → IsLinearExtension S (tot l s)) :
    IsCompatible t tot D := by
  induction t generalizing tot with
  | zero => trivial
  | succ t ih => exact ⟨h _ _ _ hD.lowered, fun k => ih (hD.slice k) fun l => h (k :: l)⟩

section Cases

variable {D : Finset (Fin (t + 1) → ℕ)} {a b : Fin (t + 1) → ℕ}

theorem ballLT_of_mem_of_mem (ha : a ∈ lowered D) (hb : b ∈ lowered D) :
    ballLT (t + 1) tot D b a ↔ tot [] (t + 1) a b := by
  simp [ballLT, ha, hb]

theorem ballLT_of_notMem_of_mem (ha : a ∈ lowered D) (hb : b ∉ lowered D) :
    ballLT (t + 1) tot D b a := .inl ⟨hb, ha⟩

theorem not_ballLT_of_mem_of_notMem (ha : a ∉ lowered D) (hb : b ∈ lowered D) :
    ¬ ballLT (t + 1) tot D b a := by
  simp [ballLT, ha, hb]

theorem ballLT_of_notMem_of_notMem (ha : a ∉ lowered D) (hb : b ∉ lowered D) :
    ballLT (t + 1) tot D b a ↔ b 0 < a 0 ∨ b 0 = a 0 ∧
      ballLT t (fun l => tot (a 0 :: l)) (slice D (a 0)) (shiftTail b) (shiftTail a) := by
  simp [ballLT, ha, hb]

end Cases

theorem ballLT_irrefl {D : Finset (Fin t → ℕ)} (h : IsCompatible t tot D) {a : Fin t → ℕ}
    (ha : a ∈ D) : ¬ ballLT t tot D a a := by
  induction t generalizing tot with
  | zero => exact id
  | succ t ih =>
    intro hlt
    by_cases hL : a ∈ lowered D
    · exact h.1.irrefl a hL ((ballLT_of_mem_of_mem hL hL).1 hlt)
    · rcases (ballLT_of_notMem_of_notMem hL hL).1 hlt with h1 | ⟨-, h1⟩
      · exact lt_irrefl _ h1
      · exact ih (h.2 (a 0)) (shiftTail_mem_slice ha) h1

theorem ballLT_trans {D : Finset (Fin t → ℕ)} (h : IsCompatible t tot D) {a b c : Fin t → ℕ}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hab : ballLT t tot D a b) (hbc : ballLT t tot D b c) :
    ballLT t tot D a c := by
  induction t generalizing tot with
  | zero => exact hab
  | succ t ih =>
    by_cases hcL : c ∈ lowered D
    · by_cases haL : a ∈ lowered D
      · have hbL : b ∈ lowered D := by
          by_contra hbL
          exact not_ballLT_of_mem_of_notMem hbL haL hab
        rw [ballLT_of_mem_of_mem hbL haL] at hab
        rw [ballLT_of_mem_of_mem hcL hbL] at hbc
        exact (ballLT_of_mem_of_mem hcL haL).2 (h.1.trans _ hcL _ hbL _ haL hbc hab)
      · exact ballLT_of_notMem_of_mem hcL haL
    · have hbL : b ∉ lowered D := fun hbL => not_ballLT_of_mem_of_notMem hcL hbL hbc
      have haL : a ∉ lowered D := fun haL => not_ballLT_of_mem_of_notMem hbL haL hab
      rw [ballLT_of_notMem_of_notMem hbL haL] at hab
      rw [ballLT_of_notMem_of_notMem hcL hbL] at hbc
      rw [ballLT_of_notMem_of_notMem hcL haL]
      rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
      · exact .inl (h1.trans h3)
      · exact .inl (h1.trans_eq h3)
      · exact .inl (h1.trans_lt h3)
      · rw [h3] at h1 h2
        exact .inr ⟨h1, ih (h.2 (c 0)) (h1 ▸ shiftTail_mem_slice ha) (h3 ▸ shiftTail_mem_slice hb)
          (shiftTail_mem_slice hc) h2 h4⟩

theorem ballLT_total {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D) (h : IsCompatible t tot D)
    {a b : Fin t → ℕ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    ballLT t tot D a b ∨ ballLT t tot D b a := by
  induction t generalizing tot with
  | zero => exact absurd (funext fun q => q.elim0) hab
  | succ t ih =>
    by_cases haL : a ∈ lowered D <;> by_cases hbL : b ∈ lowered D
    · rw [ballLT_of_mem_of_mem hbL haL, ballLT_of_mem_of_mem haL hbL]
      exact (h.1.total _ haL _ hbL hab).symm
    · exact .inr (ballLT_of_notMem_of_mem haL hbL)
    · exact .inl (ballLT_of_notMem_of_mem hbL haL)
    · rw [ballLT_of_notMem_of_notMem hbL haL, ballLT_of_notMem_of_notMem haL hbL]
      rcases lt_trichotomy (a 0) (b 0) with h1 | h1 | h1
      · exact .inl (.inl h1)
      · have h2 : shiftTail a ≠ shiftTail b := fun e => hab (by
          rw [← consShift_shiftTail (hD.isAdmissible a ha).isSpaced,
            ← consShift_shiftTail (hD.isAdmissible b hb).isSpaced, h1, e])
        rw [h1]
        exact (ih (hD.slice _) (h.2 (b 0)) (h1 ▸ shiftTail_mem_slice ha) (shiftTail_mem_slice hb)
          h2).imp (fun h3 => .inr ⟨rfl, h3⟩) fun h3 => .inr ⟨rfl, h3⟩
      · exact .inr (.inl h1)

/-- **The order of the facets is a strict total order** on every subset of `D`. -/
theorem isStrictTotalOrder_ballLT {D S : Finset (Fin t → ℕ)} (hD : IsInitialSet D)
    (h : IsCompatible t tot D) (hS : S ⊆ D) :
    IsStrictTotalOrder S fun b a => ballLT t tot D b.1 a.1 where
  irrefl := fun a => ballLT_irrefl h (hS a.2)
  trans := fun a b c => ballLT_trans h (hS a.2) (hS b.2) (hS c.2)
  trichotomous := fun a b h1 h2 => by
    by_contra hne
    exact (ballLT_total hD h (hS a.2) (hS b.2) fun e => hne (Subtype.ext e)).elim h1 h2

end TopComb.Squeezed

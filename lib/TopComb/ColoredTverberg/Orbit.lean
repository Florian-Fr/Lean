module

public import TopComb.Basic.Action
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Free permutation actions on tuples

An invariant integer-valued sum over a finite union of free permutation orbits is divisible
by the order of the permutation group. The proof removes one orbit at a time, so no quotient
or choice of a transversal is needed in the statement.
-/

noncomputable section

open Finset

namespace TopComb

variable {r : ℕ} {α : Type*}

/-- Pairwise disjoint nonempty factors have no nontrivial stabilizer under permutation. -/
theorem tupAct_eq_self_imp_eq_one {μ : Fin r → Finset α}
    (hne : ∀ i, (μ i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    {π : Equiv.Perm (Fin r)} (hπ : tupAct π μ = μ) : π = 1 := by
  have hi : ∀ i, π.symm i = i := by
    intro i
    by_contra hne'
    obtain ⟨v, hv⟩ := hne (π.symm i)
    have he : μ (π.symm i) = μ i := congrFun hπ i
    exact Finset.disjoint_left.mp (hd _ _ hne') hv (he ▸ hv)
  apply Equiv.ext
  intro i
  have h := hi (π i)
  simpa using h.symm

/-- Free orbits of `S_r` have `r!` elements; hence an invariant sum is divisible by `r!`. -/
theorem factorial_dvd_sum_of_invariant {s : Finset (Fin r → Finset α)}
    (hs : ∀ π x, x ∈ s → tupAct π x ∈ s)
    (hfree : ∀ π x, x ∈ s → tupAct π x = x → π = 1)
    {g : (Fin r → Finset α) → ℤ}
    (hg : ∀ π x, x ∈ s → g (tupAct π x) = g x) :
    (r.factorial : ℤ) ∣ ∑ x ∈ s, g x := by
  classical
  have aux : ∀ t : Finset (Fin r → Finset α),
      (∀ π x, x ∈ t → tupAct π x ∈ t) →
      (∀ π x, x ∈ t → tupAct π x = x → π = 1) →
      (∀ π x, x ∈ t → g (tupAct π x) = g x) →
      (r.factorial : ℤ) ∣ ∑ x ∈ t, g x := by
    intro t
    refine Finset.strongInductionOn t (fun t ih => ?_)
    intro ht hfree hg
    obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
    · simp
    let o : Finset (Fin r → Finset α) := univ.image (fun π : Equiv.Perm (Fin r) => tupAct π x)
    have hxo : x ∈ o := by
      exact mem_image.mpr ⟨1, mem_univ _, by simp⟩
    have ho : o ⊆ t := by
      intro y hy
      obtain ⟨π, _, rfl⟩ := mem_image.mp hy
      exact ht π x hx
    have hoact : ∀ π y, y ∈ o → tupAct π y ∈ o := by
      intro π y hy
      obtain ⟨ρ, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨π * ρ, mem_univ _, tupAct_mul π ρ x⟩
    have hinj : Function.Injective (fun π : Equiv.Perm (Fin r) => tupAct π x) := by
      intro π ρ he
      change tupAct π x = tupAct ρ x at he
      have hfix : tupAct (ρ⁻¹ * π) x = x := by
        rw [tupAct_mul, he, tupAct_inv_tupAct]
      have hh := hfree (ρ⁻¹ * π) x hx hfix
      exact (inv_mul_eq_one.mp hh).symm
    have hsum : ∑ y ∈ o, g y = (r.factorial : ℤ) * g x := by
      rw [show o = univ.image (fun π : Equiv.Perm (Fin r) => tupAct π x) from rfl,
        sum_image (fun _ _ _ _ h => hinj h)]
      simp [hg _ _ hx, Fintype.card_perm]
    have hrest : (r.factorial : ℤ) ∣ ∑ y ∈ t \ o, g y := by
      apply ih (t \ o) (sdiff_ssubset ho ⟨x, hxo⟩)
      · intro π y hy
        refine mem_sdiff.mpr ⟨ht π y (mem_sdiff.mp hy).1, ?_⟩
        intro hpy
        have hyo := hoact π⁻¹ (tupAct π y) hpy
        exact (mem_sdiff.mp hy).2 (by simpa using hyo)
      · intro π y hy
        exact hfree π y (mem_sdiff.mp hy).1
      · intro π y hy
        exact hg π y (mem_sdiff.mp hy).1
    have hsplit : (∑ y ∈ t \ o, g y) + (∑ y ∈ o, g y) = ∑ y ∈ t, g y :=
      sum_sdiff ho
    rw [← hsplit, hsum]
    exact dvd_add hrest (dvd_mul_right _ _)
  exact aux s hs hfree hg

end TopComb

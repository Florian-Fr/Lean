module

public import TopComb.ColoredTverberg.Orbit

@[expose] public section

/-!
# Divisibility of sums over free subgroup orbits

An integer-valued function invariant under a subgroup of the permutation group has an orbit
sum divisible by the subgroup's order whenever the action is free. This supplies the cyclic
orbit count for Lemma 4.3 of arXiv:1806.02484.
-/

noncomputable section

open Finset

namespace TopComb

variable {r : ℕ} {α : Type*}

/-- An invariant sum over free orbits is divisible by the subgroup's order, as used in the
cyclic obstruction of Lemma 4.3 of arXiv:1806.02484. -/
theorem subgroup_card_dvd_sum_of_invariant (G : Subgroup (Equiv.Perm (Fin r)))
    {s : Finset (Fin r → Finset α)}
    (hs : ∀ π : G, ∀ x, x ∈ s → tupAct π x ∈ s)
    (hfree : ∀ π : G, ∀ x, x ∈ s → tupAct π x = x → π = 1)
    {g : (Fin r → Finset α) → ℤ}
    (hg : ∀ π : G, ∀ x, x ∈ s → g (tupAct π x) = g x) :
    (Nat.card G : ℤ) ∣ ∑ x ∈ s, g x := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have aux : ∀ t : Finset (Fin r → Finset α),
      (∀ π : G, ∀ x, x ∈ t → tupAct π x ∈ t) →
      (∀ π : G, ∀ x, x ∈ t → tupAct π x = x → π = 1) →
      (∀ π : G, ∀ x, x ∈ t → g (tupAct π x) = g x) →
      (Nat.card G : ℤ) ∣ ∑ x ∈ t, g x := by
    intro t
    refine Finset.strongInductionOn t (fun t ih => ?_)
    intro ht hfree hg
    obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
    · simp
    let o : Finset (Fin r → Finset α) := univ.image (fun π : G => tupAct π x)
    have hxo : x ∈ o := by
      exact mem_image.mpr ⟨1, mem_univ _, by simp⟩
    have ho : o ⊆ t := by
      intro y hy
      obtain ⟨π, _, rfl⟩ := mem_image.mp hy
      exact ht π x hx
    have hoact : ∀ π : G, ∀ y, y ∈ o → tupAct π y ∈ o := by
      intro π y hy
      obtain ⟨ρ, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨π * ρ, mem_univ _, tupAct_mul π ρ x⟩
    have hinj : Function.Injective (fun π : G => tupAct π x) := by
      intro π ρ he
      change tupAct (π : Equiv.Perm (Fin r)) x = tupAct (ρ : Equiv.Perm (Fin r)) x at he
      have hfix : tupAct (ρ⁻¹ * π : G) x = x := by
        change tupAct ((ρ : Equiv.Perm (Fin r))⁻¹ * (π : Equiv.Perm (Fin r))) x = x
        rw [tupAct_mul, he, tupAct_inv_tupAct]
      have hh := hfree (ρ⁻¹ * π) x hx hfix
      exact (inv_mul_eq_one.mp hh).symm
    have hsum : ∑ y ∈ o, g y = (Nat.card G : ℤ) * g x := by
      rw [show o = univ.image (fun π : G => tupAct π x) from rfl,
        sum_image (fun _ _ _ _ h => hinj h)]
      simp [hg _ _ hx, Nat.card_eq_fintype_card]
    have hrest : (Nat.card G : ℤ) ∣ ∑ y ∈ t \ o, g y := by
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

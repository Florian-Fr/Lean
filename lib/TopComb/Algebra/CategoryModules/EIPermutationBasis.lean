module

public import TopComb.Algebra.CategoryModules.EIPermutation

/-!
# A permutation basis for a free module

Suppose two permutation modules are isomorphic and the first has a free
permutation basis. In the second basis every stabilizer is finite, since it
permutes the finite nonempty support of its vector in the free basis.
Multiplying all the stabilizer orders gives a common denominator for the
orbit weights. Equality of the weighted ranks will force every order to be one.
-/

@[expose] public section

noncomputable section

open MulAction

universe u

namespace TopComb.PermutationLift

variable {R G X Y I J : Type u} [CommRing R] [Nontrivial R]
  [Group G] [MulAction G X] [MulAction G Y]

omit [Nontrivial R] in
/-- A nonzero equivariant column supported on a free action has finite stabilizer. -/
theorem finite_stabilizer_of_column (x : I → X)
    (hx : Function.Bijective (fun p : I × G => p.2 • x p.1))
    (V : Y → X →₀ R) (hv : Equivariant G V) (b : Y) (hb : V b ≠ 0) :
    Finite (stabilizer G b) := by
  have he : ∃ a, V b a ≠ 0 := by
    by_contra! h
    exact hb (Finsupp.ext h)
  obtain ⟨a, ha⟩ := he
  obtain ⟨⟨i, k⟩, rfl⟩ := hx.2 a
  have hm (g : stabilizer G b) : g.val • k • x i ∈ (V b).support := by
    apply Finsupp.mem_support_iff.mpr
    have h := hv g.val b (k • x i)
    rw [show g.val • b = b from g.property] at h
    exact h.symm ▸ ha
  apply Finite.of_injective (fun g => (⟨_, hm g⟩ : (V b).support))
  intro g h eq
  have he : g.val • k • x i = h.val • k • x i := congrArg Subtype.val eq
  rw [← mul_smul, ← mul_smul] at he
  have e : (i, g.val * k) = (i, h.val * k) := hx.1 he
  exact Subtype.ext (mul_right_cancel (congrArg Prod.snd e))

/-- The inverse isomorphism sends every permutation basis vector to a
nonzero vector, so the preceding support argument applies to every orbit. -/
theorem finite_stabilizer_of_inverse (x : I → X)
    (hx : Function.Bijective (fun p : I × G => p.2 • x p.1))
    (U : X → Y →₀ R) (V : Y → X →₀ R) (hv : Equivariant G V)
    (hvu : ∀ b, Finsupp.linearCombination R U (V b) = Finsupp.single b 1)
    (b : Y) : Finite (stabilizer G b) := by
  apply finite_stabilizer_of_column x hx V hv b
  intro h
  have e := hvu b
  rw [h, map_zero] at e
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) e.symm

variable [Fintype I] [Fintype J]

/-- Clear the denominators of the orbit weights by a common positive integer. -/
theorem common_weights (s : J → ℕ) (hs : ∀ j, 0 < s j) :
    ∃ (d : ℕ) (n : J → ℕ), 0 < d ∧ ∀ j, d = n j * s j := by
  classical
  refine ⟨∏ j, s j, fun j => ∏ k ∈ Finset.univ.erase j, s k,
    Finset.prod_pos (fun j _ => hs j), ?_⟩
  exact fun j => (Finset.prod_erase_mul _ s (Finset.mem_univ j)).symm

/-- Each weight is bounded above by the common denominator, and a strict
inequality anywhere would give a strict inequality of total weights. -/
theorem unit_orders_of_equal_weight (s : J → ℕ) (hs : ∀ j, 0 < s j)
    (hcount : Fintype.card J ≤ Fintype.card I)
    (d : ℕ) (n : J → ℕ) (hd : 0 < d) (hn : ∀ j, d = n j * s j)
    (he : (∑ _ : I, d) = ∑ j, n j) (j : J) : s j = 1 := by
  have hle (k : J) : n k ≤ d := (hn k).symm ▸ Nat.le_mul_of_pos_right (n k) (hs k)
  have hge : d ≤ n j := by
    by_contra! h
    have hlt : ∑ k, n k < ∑ _ : J, d := Finset.sum_lt_sum (fun k _ => hle k)
      ⟨j, Finset.mem_univ j, h⟩
    have he' : (∑ _ : J, d) ≤ ∑ _ : I, d := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcount
    exact (not_lt_of_ge (he'.trans_eq he)) hlt
  have eq := hn j
  rw [le_antisymm (hle j) hge] at eq
  exact Nat.eq_of_mul_eq_mul_left hd (eq.symm.trans (Nat.mul_one d).symm)

omit [Fintype J] in
/-- Trivial representative stabilizers force a free action. -/
theorem free_of_orders (y : J → Y) (hy : ∀ b, ∃ j, ∃ g : G, g • y j = b)
    (h : ∀ j, Nat.card (stabilizer G (y j)) = 1)
    (b : Y) (g : G) (hg : g • b = b) : g = 1 := by
  obtain ⟨j, k, rfl⟩ := hy b
  have hm : k⁻¹ * g * k ∈ stabilizer G (y j) := by
    change (k⁻¹ * g * k) • y j = y j
    rw [mul_smul, mul_smul, hg, inv_smul_smul]
  rw [Subgroup.card_eq_one.mp (h j), Subgroup.mem_bot] at hm
  exact mul_right_cancel (b := k) (by
    simpa [mul_assoc] using congrArg (k * ·) hm)

end TopComb.PermutationLift

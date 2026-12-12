module

public import TopComb.Cohomology.DoubleCover.Characters
public import TopComb.Cohomology.ModTwo.Monomials

@[expose] public section

/-!
# Borsuk–Ulam for products of free `ℤ/2`-spaces with character targets

Let `pᵢ : Eᵢ → Bᵢ`, `i < k`, be principal double covers whose characteristic classes `w₁(pᵢ)` have
exact cup-heights `hᵢ`: `w₁(pᵢ)^{hᵢ} ≠ 0 = w₁(pᵢ)^{hᵢ+1}`. The group `(ℤ/2)^k` acts on
`∏ Eᵢ`, generator `i` by the deck transformation of factor `i`. Let `ℝ^N`, `N = ∑ hᵢ`, be the sum
of the one-dimensional representations given by characters `χ_j ⊆ {0, …, k-1}`: coordinate `j`
changes sign under generator `i` if and only if `i ∈ χ_j`. If the number `choiceCount h χ` of
choice functions is odd (equivalently, the coefficient of `u₀^{h₀} ⋯ u_{k-1}^{h_{k-1}}` in
`∏ⱼ ∑_{i ∈ χ_j} uᵢ` is odd, `choiceCount_eq_coeff`), every continuous equivariant map
`∏ Eᵢ → ℝ^N` has a zero (`Products.exists_zero_of_heights`).

The proof: if `F` has no zero, the images `V_j` of the invariant open sets `{F_j ≠ 0}` cover
`∏ Bᵢ`, and the class of `χ_j` restricts to zero on `V_j` (`res_charClass_eq_zero`). Relative cup
products give `∏ⱼ w_{χ_j} = 0` (`prod_zero_of_cover`), while the Künneth theorem gives
`∏ⱼ w_{χ_j} = choiceCount h χ · u^h ≠ 0` (`prod_sum_pull_ne_zero`).

For `k = 1` and spheres this is the Borsuk–Ulam theorem; for products of spheres and all
characters full it is Hopf's theorem on maps odd in each variable (see
`Index/Products/Hopf.lean`). With all characters full and exact heights it is Proposition 3.2 of
arXiv:2010.11996; for two spheres and the characters `{0,1}`, `{0}`, `{1}` it is Lemma 3.3 of
arXiv:2010.11996 (Lemma 4.2 of arXiv:2107.09816). The cohomological argument is the standard one;
see for example E. Fadell, S. Husseini, *An ideal-valued cohomological index theory with
applications to Borsuk–Ulam and Bourgin–Yang theorems*, Ergodic Theory Dynam. Systems 8* (1988),
73–85.
-/

noncomputable section

namespace TopComb.Products

open Height Height.DoubleCover TopologicalSpace

/-- **Borsuk–Ulam for products of free `ℤ/2`-spaces of given cup-heights, with character
targets.** Let `pᵢ : Eᵢ → Bᵢ` be principal double covers with `w₁(pᵢ)` of exact height `hᵢ`,
let `χ : Fin N → Finset (Fin k)` with `N = ∑ hᵢ`, and suppose `choiceCount h χ` is odd. Then
every continuous `F : ∏ Eᵢ → ℝ^N` whose coordinate `j` changes sign under the deck
transformation of factor `i` exactly when `i ∈ χ j` has a zero. -/
theorem exists_zero_of_heights {k N : ℕ} {E B : Fin k → Type}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [∀ i, MulAction ℤˣ (E i)]
    {p : ∀ i, C(E i, B i)} (hp : ∀ i, IsQuotientCoveringMap (p i) ℤˣ) (h : Fin k → ℕ)
    (htop : ∀ i, mono (w₁ (hp i)) (h i) ≠ 0) (hvan : ∀ i, mono (w₁ (hp i)) (h i + 1) = 0)
    (χ : Fin N → Finset (Fin k)) (hN : N = ∑ i, h i) (hodd : Odd (choiceCount h χ))
    (F : (∀ i, E i) → Fin N → ℝ) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i ((-1 : ℤˣ) • x i)) j =
      (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 := by
  by_contra! hno
  -- The open cover of the base by the images of `{F_j ≠ 0}`.
  let S (j : Fin N) : Set (∀ i, E i) := {x | F x j ≠ 0}
  let U (j : Fin N) : Opens (∀ i, B i) :=
    ⟨piProj p '' S j, isOpenMap_piProj hp _
      (isOpen_ne_fun ((continuous_apply j).comp hF) continuous_const)⟩
  have hc : ∀ b, ∃ j, b ∈ U j := by
    intro b
    obtain ⟨x, rfl⟩ := surjective_piProj hp b
    obtain ⟨j, hj⟩ : ∃ j, F x j ≠ 0 := by
      by_contra! h0
      exact hno x (funext h0)
    exact ⟨j, x, hj, rfl⟩
  have hres (j : Fin N) : res (U j : Set (∀ i, B i)) (charClass hp (χ j)) = 0 := by
    refine res_charClass_eq_zero hp (χ j) (fun x => F x j) ((continuous_apply j).comp hF)
      (fun x i => heq x i j) _ fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := hx
    exact (eq_of_piProj_eq hp (S j) (fun _ => ()) (fun z i hz => by
      change F (flip z i) j ≠ 0
      rw [heq]
      exact mul_ne_zero (by split_ifs <;> norm_num) hz) (fun _ _ _ => rfl) hyx.symm hy).1
  exact prod_sum_pull_ne_zero (fun i => w₁ (hp i)) h htop hvan χ hN hodd
    (prod_zero_of_cover _ U hc hres)

end TopComb.Products

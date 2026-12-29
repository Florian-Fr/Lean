module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Diagonal functions and a common space of functions of one variable

Let `f` be a function of `k` variables in a set `U` that is diagonal on a finite subset `V`: for
points in `V` its value is nonzero if and only if all points are equal. Suppose that `f` is a sum
of functions each of which, as a function of one of the variables with an index different from `i₀`,
lies in the same finite-dimensional space `W` of functions on `U`. Then `|V| ≤ dim W`.

* `TopComb.PolynomialMethod.card_le_finrank_of_diagonal`: this inequality.

The slice rank gives the bound `(k - 1) dim W` in this situation. The factor `k - 1` does not occur
since the space `W` is the same for all variables: there is a nonzero function on `V` that is
orthogonal to `W`, and it can be used for all variables at once.

## References

* M. Bucić, F. He, H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*, arXiv:2610.26686.
-/

@[expose] public section

open Finset Module

namespace TopComb.PolynomialMethod

variable {K U ι τ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- If the sum of the values of `g` on the points of `V` with the weights `w` vanishes in one
variable, then the sum over all variables vanishes. -/
private theorem sum_mul_prod_eq_zero {V : Finset U} (i : ι) (g : (ι → U) → K) (w : ι → V → K)
    (h : ∀ x : ι → U, ∑ v : V, w i v * g (Function.update x i v) = 0) :
    ∑ x : ι → V, g (fun j => x j) * ∏ j, w j (x j) = 0 := by
  classical
  rw [← (Equiv.funSplitAt i V).symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun y _ => ?_
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact sum_eq_zero fun v => hV.elim v
  let x : ι → U := fun j => ((Equiv.funSplitAt i V).symm (v₀, y) j : V)
  have h1 : ∀ v : V, (fun j => (((Equiv.funSplitAt i V).symm (v, y) j : V) : U)) =
      Function.update x i v := by
    intro v
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [x, hj]
  have h2 : ∀ v : V, ∏ j, w j ((Equiv.funSplitAt i V).symm (v, y) j) =
      w i v * ∏ j : {j // j ≠ i}, w j (y j) := by
    intro v
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · rw [prod_subtype (univ.erase i) (p := fun j => j ≠ i) (by simp)]
      exact prod_congr rfl fun j _ => by simp [j.2]
  simp only [h1, h2]
  have h3 := congrArg (· * ∏ j : {j // j ≠ i}, w j (y j)) (h x)
  simp only [zero_mul, sum_mul] at h3
  rw [← h3]
  exact sum_congr rfl fun v _ => by ring

/-- **Lemma 3 of M. Bucić, F. He and H. Lee**, *Proof of the Erdős–Szemerédi sunflower conjecture*,
arXiv:2610.26686. Let `f` be a function of finitely many variables in `U` that is diagonal on the
finite subset `V`: for points in `V` the value is nonzero if and only if all points are equal. If
`f` is a sum of functions each of which lies in the finite-dimensional space `W` as a function of
some variable with an index different from `i₀`, then `V` has at most `dim W` elements. -/
theorem card_le_finrank_of_diagonal {V : Finset U} (W : Submodule K (U → K))
    [FiniteDimensional K W] (i₀ : ι) (s : Finset τ) (g : τ → (ι → U) → K)
    (hg : ∀ t ∈ s, ∃ i ≠ i₀, ∀ x : ι → U, (fun y => g t (Function.update x i y)) ∈ W)
    (hdiag : ∀ x : ι → U, (∀ i, x i ∈ V) → (∑ t ∈ s, g t x ≠ 0 ↔ ∀ i j, x i = x j)) :
    #V ≤ finrank K W := by
  classical
  by_contra! hlt
  -- a function on `V` that is orthogonal to `W`
  let L : (V → K) →ₗ[K] Dual K W :=
    { toFun := fun h =>
        { toFun := fun p => ∑ v : V, h v * p.1 v
          map_add' := fun p q => by simp [mul_add, sum_add_distrib]
          map_smul' := fun c p => by simp [mul_sum, mul_left_comm] }
      map_add' := fun h h' => by ext; simp [add_mul, sum_add_distrib]
      map_smul' := fun c h => by ext; simp [mul_sum, mul_assoc] }
  have hL : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Subspace.dual_finrank_eq]
    simpa using hlt)
  obtain ⟨h, hh, h0⟩ := (Submodule.ne_bot_iff _).1 hL
  have horth : ∀ p ∈ W, ∑ v : V, h v * p v = 0 := fun p hp =>
    LinearMap.congr_fun (LinearMap.mem_ker.1 hh) ⟨p, hp⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  let w (i : ι) (v : V) : K := if i = i₀ then (if v = a then 1 else 0) else h v
  have h1 : ∑ x : ι → V, (∑ t ∈ s, g t fun j => x j) * ∏ j, w j (x j) = 0 := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨i, hi, hW⟩ := hg t ht
    refine sum_mul_prod_eq_zero i (g t) w fun x => ?_
    simpa only [w, hi, ite_false] using horth _ (hW x)
  rw [sum_eq_single (fun _ => a) (fun x _ hx => ?_) (by simp)] at h1
  · refine mul_ne_zero ((hdiag _ fun _ => a.2).2 fun _ _ => rfl)
      (prod_ne_zero_iff.2 fun j _ => ?_) h1
    by_cases hj : j = i₀
    · simp [w, hj]
    · simpa [w, hj] using ha
  · by_contra hne
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hne
    have h4 := (hdiag _ fun i => (x i).2).1 h2
    have h5 : x i₀ = a := by simpa [w] using prod_ne_zero_iff.1 h3 i₀ (mem_univ _)
    exact hx (funext fun i => (Subtype.ext (h4 i i₀)).trans h5)

end TopComb.PolynomialMethod

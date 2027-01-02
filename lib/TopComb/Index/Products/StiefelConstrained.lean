module

public import TopComb.Index.Products.StiefelExtension

@[expose] public section

/-!
# Borsuk–Ulam theorems for frames with linear conditions

Let `(ℤ/2)^k` act on the Stiefel manifold `V_k(ℝ^n)` by the signs of the vectors of a frame.

* `TopComb.Products.exists_zero_stiefel_perm`: the theorem of Y. H. Chan, S. Chen, F. Frick and
  J. T. Hull (arXiv:1902.00935, Theorem 1.1) with the coordinates distributed to the vectors of
  the frame in an arbitrary order.
* `TopComb.Products.exists_zero_stiefel_orthogonal`: let `s` be the set of the frames `v` such that
  `v i`, for `i ≠ i₀`, is orthogonal to `c i` given vectors. A continuous map `s → ℝ^{c i₀}` that is
  odd in `v i₀` and invariant under the signs of the other vectors has a zero, if the numbers `c i`
  are at most `n - 1, n - 2, …, n - k` in some order. The map is extended to all frames, and the
  conditions are the other coordinates of a map to which the first theorem applies. This is the
  argument for Lemma 1 of arXiv:2612.31138.
-/

noncomputable section

open Finset

namespace TopComb

namespace Z2.Stiefel

variable {k n : ℕ}

/-- The frame `(v (e 0), …, v (e (k - 1)))`. -/
def reindex (e : Equiv.Perm (Fin k)) (f : Stiefel k n) : Stiefel k n :=
  (⟨fun i => f.vec (e i), f.orthonormal.comp e e.injective⟩ :
    TauCeti.finiteOrthonormalFrame ℝ k n)

theorem vec_reindex (e : Equiv.Perm (Fin k)) (f : Stiefel k n) (i : Fin k) :
    (f.reindex e).vec i = f.vec (e i) := rfl

theorem continuous_reindex (e : Equiv.Perm (Fin k)) : Continuous (reindex (n := n) e) :=
  (continuous_pi fun i => (continuous_apply (e i)).comp (continuous_vec k n)).subtype_mk _

theorem reindex_negAt (e : Equiv.Perm (Fin k)) (f : Stiefel k n) (i : Fin k) :
    (f.negAt (e i)).reindex e = (f.reindex e).negAt i := by
  refine ext (funext fun l => ?_)
  simp only [vec_reindex, vec_negAt, Function.update_apply, e.injective.eq_iff]

theorem negAt_vec_self (f : Stiefel k n) (i : Fin k) : (f.negAt i).vec i = -f.vec i := by
  simp [vec_negAt]

theorem negAt_vec_of_ne (f : Stiefel k n) {i l : Fin k} (h : l ≠ i) :
    (f.negAt i).vec l = f.vec l := by
  simp [vec_negAt, h]

end Z2.Stiefel

namespace Products

/-- **Borsuk–Ulam for Stiefel manifolds, coordinates in any order.** Let `e` be a permutation of the
`k` vectors of a frame and let `c j + e j + 1 ≤ n` for all `j`. Every continuous map
`F : V_k(ℝ^n) → ℝ^{c 0} ⊕ ⋯ ⊕ ℝ^{c (k-1)}` for which the sign of the `i`-th vector acts by `-1`
exactly on the summand `ℝ^{c i}` has a zero. -/
theorem exists_zero_stiefel_perm {k n : ℕ} (e : Equiv.Perm (Fin k)) (c : Fin k → ℕ)
    (hc : ∀ j, c j + e j + 1 ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (c j)) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 := by
  obtain ⟨f, hf⟩ := exists_zero_stiefel_le (fun j => c (e.symm j))
    (fun j => by simpa using hc (e.symm j))
    (fun f p => F (f.reindex e) ⟨e.symm p.1, p.2⟩)
    (continuous_pi fun p => (continuous_apply _).comp (hF.comp (Z2.Stiefel.continuous_reindex e)))
    (fun f i p => by
      have h := Z2.Stiefel.reindex_negAt e f (e.symm i)
      rw [e.apply_symm_apply] at h
      simp only [h, heq, e.symm.injective.eq_iff])
  refine ⟨f.reindex e, funext fun p => ?_⟩
  obtain ⟨j, l⟩ := p
  have h := congrFun hf ⟨e j, Fin.cast (by simp) l⟩
  have key : ∀ (j' : Fin k) (_ : j' = j) (l' : Fin (c j')), (l' : ℕ) = l →
      F (f.reindex e) ⟨j', l'⟩ = F (f.reindex e) ⟨j, l⟩ := by
    rintro j' rfl l' h
    rw [Fin.ext h]
  rw [Pi.zero_apply, ← key (e.symm (e j)) (e.symm_apply_apply j)
    (Fin.cast (by rw [e.symm_apply_apply]) l) rfl]
  exact h

/-- **Borsuk–Ulam for frames with linear conditions.** Let `i₀` be one of the `k` vectors of a
frame, let `c i + e i + 1 ≤ n` for all `i`, for a permutation `e`, and let `a i l`, `l < c i`, be
vectors of `ℝ^n`. Let `s` be a closed set of frames that is invariant under all signs and contains
all frames `v` with `⟪v i, a i l⟫ = 0` for all `i ≠ i₀` and `l`. Every continuous map
`F : s → ℝ^{c i₀}` that is odd in the vector `v i₀` and invariant under the signs of the other
vectors has a zero `v` with `⟪v i, a i l⟫ = 0` for all `i ≠ i₀` and `l`. -/
theorem exists_zero_stiefel_orthogonal {k n : ℕ} (e : Equiv.Perm (Fin k)) (c : Fin k → ℕ)
    (hc : ∀ j, c j + e j + 1 ≤ n) (i₀ : Fin k) (a : ∀ i, Fin (c i) → Fin n → ℝ)
    {s : Set (Z2.Stiefel k n)} (hs : IsClosed s) (hinv : ∀ f ∈ s, ∀ i, f.negAt i ∈ s)
    (ha : ∀ f : Z2.Stiefel k n, (∀ i ≠ i₀, ∀ l, f.vec i ⬝ᵥ a i l = 0) → f ∈ s)
    (F : s → Fin (c i₀) → ℝ) (hF : Continuous F)
    (heq : ∀ (f : s) i j, F ⟨f.1.negAt i, hinv _ f.2 i⟩ j = (if i = i₀ then -1 else 1) * F f j) :
    ∃ f : s, F f = 0 ∧ ∀ i ≠ i₀, ∀ l, f.1.vec i ⬝ᵥ a i l = 0 := by
  classical
  obtain ⟨G, hG, hGeq, hGF⟩ := Z2.Stiefel.exists_equivariant_extension hs hinv
    (fun _ i => if i = i₀ then -1 else 1) (fun _ i => by split_ifs <;> norm_num) F hF heq
  let H : Z2.Stiefel k n → (Σ j : Fin k, Fin (c j)) → ℝ := fun f p =>
    if h : p.1 = i₀ then G f (h ▸ p.2) else f.vec p.1 ⬝ᵥ a p.1 p.2
  have hH : Continuous H := by
    refine continuous_pi fun p => ?_
    by_cases h : p.1 = i₀
    · rw [show (fun f => H f p) = fun f => G f (h ▸ p.2) from funext fun f => dite_eq_left h]
      exact (continuous_apply _).comp hG
    · simp only [H, h, ↓reduceDIte]
      exact continuous_finsetSum _ fun t _ => ((continuous_apply t).comp
        ((continuous_apply p.1).comp (Z2.Stiefel.continuous_vec k n))).mul continuous_const
  obtain ⟨f, hf⟩ := exists_zero_stiefel_perm e c hc H hH fun f i p => by
    by_cases h : p.1 = i₀
    · simp only [H, h, ↓reduceDIte, hGeq]
    · simp only [H, h, ↓reduceDIte]
      by_cases hi : i = p.1
      · subst hi; simp [Z2.Stiefel.negAt_vec_self]
      · simp [hi, Z2.Stiefel.negAt_vec_of_ne f (Ne.symm hi)]
  have hcond : ∀ i ≠ i₀, ∀ l, f.vec i ⬝ᵥ a i l = 0 := fun i hi l => by
    simpa [H, hi] using congrFun hf ⟨i, l⟩
  refine ⟨⟨f, ha f hcond⟩, ?_, hcond⟩
  rw [← hGF]
  exact funext fun l => by simpa [H] using congrFun hf ⟨i₀, l⟩

end Products

end TopComb

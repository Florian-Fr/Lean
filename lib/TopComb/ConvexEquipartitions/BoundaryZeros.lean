module

public import TopComb.ConvexEquipartitions.TopChainValue
public import TopComb.TopObstruction.Necessity

@[expose] public section

/-!
# Zeros of equivariant maps on the suspension of the complex of cells

Let `n` be a power of a prime, and let `V` be the sum of `W_n^{⊕c}`, `c ≥ 1`, and a line with the
trivial action of the permutations. **An equivariant map from the suspension of the complex of cells
of `F(ℝ^{c+1}, n)` to `V` that is negative on the line at one pole and positive at the other has a
zero** (`exists_eq_zero_of_suspComplex`).

The proof combines the chain of the maximal chains above a minimal cell (`exists_suspValue`) with
the necessity of the primary obstruction (`TopObstruction.exists_isEqv_cobdry_eq_obs`). It is the
common part of the nonexistence half of Theorem 1.2 of Blagojević and Ziegler and of its form for
maps on `F(ℝ^d, n) × [0, 1]` with prescribed ends.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of
  pieces*, Adv. Math. (2026), arXiv:1804.03057.
-/

noncomputable section

open Finset TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

open SuspCell

variable {c d n : ℕ}

/-- The suspension is free outside of the poles. -/
theorem relFreeCx_suspComplex (d n : ℕ) :
    RelFreeCx (Equiv.Perm (Fin n)) (suspComplex d n) (poleComplex d n) where
  nonempty _ hc := suspComplex_nonempty hc
  down _ hc _ h hne := suspComplex_down hc h hne
  inv g _ hc := suspComplex_inv g hc
  left_subset := poleComplex_subset
  left_down _ hc _ h hne := poleComplex_down hc h hne
  left_inv g _ hc := poleComplex_inv g hc
  free _ _ hc hc' hg := eq_one_of_mem_suspComplex hc hc' hg

/-- The realization of the complex of the poles consists of the two poles. -/
theorem exists_eq_single_of_mem_poleComplex {q : SuspCell d n → ℝ}
    (hq : q ∈ Realization (poleComplex d n)) : ∃ s, q = Pi.single (pole s) 1 := by
  obtain ⟨-, hq1, s, hs⟩ := hq
  have h0 : ∀ x, x ≠ pole s → q x = 0 := fun x hx =>
    notMem_supp.1 fun h => hx (mem_singleton.1 (hs ▸ h))
  refine ⟨s, funext fun x => ?_⟩
  by_cases hx : x = pole s
  · rw [hx, Pi.single_eq_same, ← hq1, Finset.sum_eq_single _ (fun y _ hy => h0 y hy) (by simp)]
  · rw [Pi.single_eq_of_ne hx, h0 x hx]

/-- **Zeros of equivariant maps on the suspension.** Let `n` be a power of the prime `p`, let
`c ≥ 1`, and let the permutations act on `V ≅ W_n^{⊕c} × ℝ` by the given action on `W_n^{⊕c}` and
trivially on the line. A continuous equivariant map from the suspension of the complex of cells of
`F(ℝ^{c+1}, n)` to `V` with the values `(0, -s)` and `(0, t)`, `s, t > 0`, at the poles has a
zero. -/
theorem exists_eq_zero_of_suspComplex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hn : n = p ^ k) (hc : 1 ≤ c)
    (ρ : Equiv.Perm (Fin n) →* (V ≃L[ℝ] V)) (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V)
    (hT : ∀ g w t, ρ g (T (w, t)) = T (AKS.wsubRep g w, t))
    {f : (SuspCell (c + 1) n → ℝ) → V} (hf : ContinuousOn f (Realization (suspComplex (c + 1) n)))
    (hfe : ∀ g, ∀ q ∈ Realization (suspComplex (c + 1) n), f (AKS.pAct g q) = ρ g (f q))
    (h0 : ∃ s : ℝ, 0 < s ∧ f (Pi.single (pole false) 1) = T (0, -s))
    (h1 : ∃ t : ℝ, 0 < t ∧ f (Pi.single (pole true) 1) = T (0, t)) :
    ∃ q ∈ Realization (suspComplex (c + 1) n), f q = 0 := by
  by_contra! hne
  have hn2 : 2 ≤ n := hn ▸ hp.two_le.trans (Nat.le_self_pow hk p)
  obtain ⟨m, hm⟩ : ∃ m, (n - 1) * c = m + 1 :=
    ⟨(n - 1) * c - 1, (Nat.sub_add_cancel (Nat.mul_pos (by omega) hc)).symm⟩
  have hV : Module.finrank ℝ V = m + 2 := by
    rw [← T.finrank_eq, Module.finrank_prod, Module.finrank_self, finrank_Wsub (by omega), hm]
  let b : Module.Basis (Fin (m + 2)) ℝ V := Module.finBasisOfFinrankEq ℝ V hV
  obtain ⟨y, hy, hy0, hy1, hyne, hcob⟩ := exists_suspValue hp hn b ρ T hT
  -- a segment between two points on the same side of the line misses `0`
  have hseg : ∀ a a' : ℝ, 0 < a * a' → (0 : V) ∉ segment ℝ (T (0, a)) (T (0, a')) := by
    rintro a a' ha ⟨r, r', hr, hr', hrr, h⟩
    rw [← map_smul, ← map_smul, ← map_add, LinearEquiv.map_eq_zero_iff] at h
    have h2 : r * a + r' * a' = 0 := by simpa using congrArg Prod.snd h
    rcases mul_pos_iff.1 ha with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hr.eq_or_lt with rfl | h5 <;> nlinarith
  obtain ⟨e, he, -, -, -, hec⟩ := exists_isEqv_cobdry_eq_obs b (relFreeCx_suspComplex (c + 1) n) ρ
    (continuous_linMap y).continuousOn hf (fun g q _ => linMap_pAct ρ hy g q) hfe hyne hne
    (fun q hq => by
      obtain ⟨s, rfl⟩ := exists_eq_single_of_mem_poleComplex hq
      rw [linMap_single]
      cases s with
      | false =>
        obtain ⟨s, hs, h2⟩ := h0
        rw [hy0, h2]
        exact hseg _ _ (by linarith)
      | true =>
        obtain ⟨t, ht, h2⟩ := h1
        rw [hy1, h2]
        exact hseg _ _ (by linarith))
  exact hcob e he hec

end TopComb.ConvexEquipartitions

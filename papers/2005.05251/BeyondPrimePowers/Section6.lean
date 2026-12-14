module

public import BeyondPrimePowers.Section3
public import TopComb.Tverberg.Constraints.Ambient

@[expose] public section

/-!
# Section 6: colorful variants

* `theorem_6_1_of`: Theorem 6.1 from Theorem 1.1 in dimension `d + c`, by the constraint method
  (`TopComb.exists_tverberg_of_unavoidable`): a face with at most one vertex in `Cⱼ` is
  unavoidable for `q` pairwise disjoint faces when `|Cⱼ| ≤ 2q − 1`; `theorem_6_1` for the `q` of
  §3;
* `theorem_6_2_of`: Theorem 6.2 from Theorem 1.1 in dimension `d + q(d+1)`, applied to
  `x ↦ (f(x), (∑_{v ∈ Cⱼ} x_v)ⱼ)`; `theorem_6_2` for the `q` of §3.

Conjecture 6.3 is the definition `Conjecture_6_3` (`BeyondPrimePowers/Basic.lean`).
-/

noncomputable section

open Finset TopComb

namespace BeyondPrimePowers

variable {q d c : ℕ}

/-- The faces of `Δ_N` with at most one vertex in `C`. -/
def atMostOneIn {N : ℕ} (C : Finset (Fin (N + 1))) : Cx N where
  faces := {σ | σ.Nonempty ∧ (σ ∩ C).card ≤ 1}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hτ hne := ⟨hne, (card_le_card (inter_subset_inter_right hτ)).trans h.2⟩

/-- For `|C| ≤ 2q − 1`, among `q` pairwise disjoint faces one has at most one vertex in `C`. -/
theorem cxUnavoidable_atMostOneIn (hq : 1 ≤ q) {N : ℕ} {C : Finset (Fin (N + 1))}
    (hC : C.card ≤ 2 * q - 1) :
    CxUnavoidable q (Cx.full N) (atMostOneIn C) := by
  classical
  intro σ hσ hdisj
  by_contra h
  push Not at h
  have h2 : ∀ i, 2 ≤ (σ i ∩ C).card := fun i => by
    by_contra h'
    exact h i ⟨hσ i, by omega⟩
  have hsum : ∑ i, (σ i ∩ C).card ≤ C.card := by
    rw [← card_biUnion fun i _ j _ hij => (hdisj i j hij).mono inter_subset_left inter_subset_left]
    exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
  have h3 : ∑ _i : Fin q, 2 ≤ ∑ i, (σ i ∩ C).card := sum_le_sum fun i _ => h2 i
  have h4 : q * 2 ≤ C.card := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h3.trans hsum
  omega

/-- **Theorem 6.1** of arXiv:2005.05251, from Theorem 1.1 for `q` and `d + c`: let
`q ≥ 2` and let `C₁, …, C_c` be sets of at most `2q − 1` vertices of `Δ_{q(d+c+1)−1}`. Every map
`f : Δ_{q(d+c+1)−1} → ℝ^d` maps some `q` pairwise disjoint faces, each with at most one vertex in
every `Cⱼ`, to sets with a common point. -/
theorem theorem_6_1_of (hq : 2 ≤ q) (h : Theorem11 q (d + c))
    (C : Fin c → Finset (Fin (q * (d + c + 1) - 1 + 1))) (hC : ∀ j, (C j).card ≤ 2 * q - 1)
    {f : (Fin (q * (d + c + 1) - 1 + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex (q * (d + c + 1) - 1))) :
    ∃ σ : Fin q → Finset (Fin (q * (d + c + 1) - 1 + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ ∧ ∀ i j, (σ i ∩ C j).card ≤ 1 := by
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := exists_tverberg_of_unavoidable (tverbergCx_full_iff.2 h)
    (fun j => atMostOneIn (C j)) (fun j => cxUnavoidable_atMostOneIn (by omega) (hC j)) f
    (hf.mono fun x hx => ⟨hx.1, hx.2.1⟩)
  exact ⟨σ, fun i => (hσ i).1, hdisj, hmeet, fun i j => ((hσ i).2 j).2⟩

/-- **Theorem 6.1** of arXiv:2005.05251 for `q` or `q + 1` a prime power or `2q + 1` a prime,
in particular for `2 ≤ q ≤ 33` (`isKnownCase_of_le_33`). -/
theorem theorem_6_1 (hq : 2 ≤ q) (hcase : IsKnownCase q) (_hd : 1 ≤ d)
    (C : Fin c → Finset (Fin (q * (d + c + 1) - 1 + 1))) (hC : ∀ j, (C j).card ≤ 2 * q - 1)
    {f : (Fin (q * (d + c + 1) - 1 + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex (q * (d + c + 1) - 1))) :
    ∃ σ : Fin q → Finset (Fin (q * (d + c + 1) - 1 + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ ∧ ∀ i j, (σ i ∩ C j).card ≤ 1 :=
  theorem_6_1_of hq (theorem_1_1_of_isKnownCase (by omega) hcase (d + c)) C hC hf

/-- **Theorem 6.2** of arXiv:2005.05251, from Theorem 1.1 for `q` and `d + q(d+1)`: let
`C₁ ⊔ ⋯ ⊔ C_{q(d+1)}` be a partition of the vertex set of `Δ_{q(q+1)(d+1)−1}` into sets of size
`q + 1`. For every map `f : Δ_{q(q+1)(d+1)−1} → ℝ^d` there are points `x₁, …, x_q` in `q` pairwise
disjoint faces with `f(x₁) = ⋯ = f(x_q)` and the same barycentric coordinate sums over every
`Cⱼ`. -/
theorem theorem_6_2_of (h : Theorem11 q (d + q * (d + 1)))
    (C : Fin (q * (d + 1)) → Finset (Fin (q * (q + 1) * (d + 1) - 1 + 1)))
    (_hpart : ∀ v, ∃! j, v ∈ C j) (_hcard : ∀ j, (C j).card = q + 1)
    {f : (Fin (q * (q + 1) * (d + 1) - 1 + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex (q * (q + 1) * (d + 1) - 1))) :
    ∃ σ : Fin q → Finset (Fin (q * (q + 1) * (d + 1) - 1 + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      ∃ x : Fin q → Fin (q * (q + 1) * (d + 1) - 1 + 1) → ℝ, (∀ i, x i ∈ face (σ i)) ∧
        (∀ i i', f (x i) = f (x i')) ∧ ∀ i i' j, ∑ v ∈ C j, x i v = ∑ v ∈ C j, x i' v := by
  have hN : q * (d + q * (d + 1) + 1) - 1 = q * (q + 1) * (d + 1) - 1 := by ring_nf
  have h' : TverbergAt q (d + q * (d + 1)) (q * (q + 1) * (d + 1) - 1) := by
    rw [← hN]
    exact h
  obtain ⟨g, hg, hgf⟩ := exists_continuous_extension (isClosed_Simplex _) hf
  let F : (Fin (q * (q + 1) * (d + 1) - 1 + 1) → ℝ) → Fin (d + q * (d + 1)) → ℝ :=
    fun x => Fin.append (g x) fun j => ∑ v ∈ C j, x v
  have hF : Continuous F := by
    refine continuous_pi fun k => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [F, Fin.append_left]
      exact (continuous_apply j).comp hg
    · simp only [F, Fin.append_right]
      fun_prop
  obtain ⟨σ, hne, hdisj, y, hy⟩ := h' F hF.continuousOn
  choose x hx hxy using hy
  refine ⟨σ, hne, hdisj, x, hx, fun i i' => ?_, fun i i' j => ?_⟩
  · rw [← hgf (hx i).1, ← hgf (hx i').1]
    funext k
    have h1 := congrFun (hxy i) (Fin.castAdd _ k)
    have h2 := congrFun (hxy i') (Fin.castAdd _ k)
    simp only [F, Fin.append_left] at h1 h2
    rw [h1, h2]
  · have h1 := congrFun (hxy i) (Fin.natAdd d j)
    have h2 := congrFun (hxy i') (Fin.natAdd d j)
    simp only [F, Fin.append_right] at h1 h2
    rw [h1, h2]

/-- **Theorem 6.2** of arXiv:2005.05251 for `q` or `q + 1` a prime power or `2q + 1` a prime,
in particular for `2 ≤ q ≤ 33` (`isKnownCase_of_le_33`). -/
theorem theorem_6_2 (hq : 2 ≤ q) (hcase : IsKnownCase q) (_hd : 1 ≤ d)
    (C : Fin (q * (d + 1)) → Finset (Fin (q * (q + 1) * (d + 1) - 1 + 1)))
    (hpart : ∀ v, ∃! j, v ∈ C j) (hcard : ∀ j, (C j).card = q + 1)
    {f : (Fin (q * (q + 1) * (d + 1) - 1 + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex (q * (q + 1) * (d + 1) - 1))) :
    ∃ σ : Fin q → Finset (Fin (q * (q + 1) * (d + 1) - 1 + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      ∃ x : Fin q → Fin (q * (q + 1) * (d + 1) - 1 + 1) → ℝ, (∀ i, x i ∈ face (σ i)) ∧
        (∀ i i', f (x i) = f (x i')) ∧ ∀ i i' j, ∑ v ∈ C j, x i v = ∑ v ∈ C j, x i' v :=
  theorem_6_2_of (theorem_1_1_of_isKnownCase (by omega) hcase _) C hpart hcard hf

end BeyondPrimePowers

end

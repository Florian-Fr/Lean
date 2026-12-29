module

public import TopComb.SimonProductTverberg.TensorHull
public import TopComb.Tverberg.VanKampenFlores

@[expose] public section

/-!
# Auxiliary results for arbitrary label families
Simon, arXiv:2608.02979v2, Corollary 1.6 and the cited simplex theorem (Theorem 1.8).
-/

noncomputable section

open Set Finset

namespace TopComb.SimonProductTverberg

/-- Any rectangular admissibility theorem implies the tensor-hull partition conclusion
of Corollary 1.6 for arbitrary nonempty finite label sets. Unused vertices are assigned
to a distinguished label in each factor. -/
theorem Admissible.tensor_partition_general {k d : ℕ} {n : Fin k → ℕ} {A : Fin k → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (h : Admissible A d n)
    (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ) :
    ∃ σ : ∀ i, A i → Finset (Fin (n i + 1)),
      (∀ i b, (σ i b).Nonempty) ∧
      (∀ i b c, b ≠ c → Disjoint (σ i b) (σ i c)) ∧
      (∀ i v, ∃ b, v ∈ σ i b) ∧
      ∃ y, ∀ b : (∀ i, A i), y ∈ tensorHull a (fun i => σ i (b i)) := by
  classical
  obtain ⟨σ, hn, hd, y, hy⟩ := h (tensorEval a) (continuous_tensorEval a).continuousOn
  let b₀ : ∀ i, A i := fun i => Classical.choice inferInstance
  let S (i : Fin k) := (Finset.univ.biUnion (σ i))ᶜ
  let τ (i : Fin k) (b : A i) := if b = b₀ i then σ i b ∪ S i else σ i b
  have hs (i : Fin k) (b : A i) : σ i b ⊆ τ i b := by
    by_cases hb : b = b₀ i <;> simp [τ, hb]
  have hS (i : Fin k) (b : A i) : Disjoint (S i) (σ i b) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact Finset.mem_compl.mp hv (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hv'⟩)
  refine ⟨τ, fun i b => (hn i b).mono (hs i b), ?_, ?_, y, fun b =>
    tensorHull_mono a (fun i => hs i (b i)) (hy b)⟩
  · intro i b c hbc
    by_cases hb : b = b₀ i
    · have hc : c ≠ b₀ i := fun hc => hbc (hb.trans hc.symm)
      simp only [τ, hb, hc, ↓reduceIte, Finset.disjoint_union_left]
      exact ⟨hb ▸ hd i b c hbc, hS i c⟩
    · by_cases hc : c = b₀ i
      · simp only [τ, hb, hc, ↓reduceIte, Finset.disjoint_union_right]
        exact ⟨hc ▸ hd i b c hbc, (hS i b).symm⟩
      · simpa only [τ, hb, hc, ↓reduceIte] using hd i b c hbc
  · intro i v
    by_cases hv : v ∈ Finset.univ.biUnion (σ i)
    · obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.mp hv
      exact ⟨b, hs i b hb⟩
    · exact ⟨b₀ i, by simp [τ, S, hv]⟩

/-- The dimension-constrained prime-power simplex theorem (Theorem 1.8 in the paper).
It is the generalized van Kampen–Flores theorem, with the bound written as a floor. -/
theorem simplex_small_faces {r d : ℕ} (hr : IsPrimePow r) :
    TopPrescribableAt r d ((d + 2) * (r - 1)) (fun _ => ((d + 1) * (r - 1)) / r) := by
  rw [mul_comm (d + 2)]
  apply van_kampen_flores_general hr
  have hrpos : 0 < r := by have := hr.two_le; omega
  have hmod := Nat.mod_lt ((d + 1) * (r - 1)) hrpos
  have hdiv := Nat.mod_add_div ((d + 1) * (r - 1)) r
  have he : (d + 1) * (r - 1) = (r - 1) * d + (r - 1) := by ring
  rw [he] at hdiv hmod ⊢
  omega

end TopComb.SimonProductTverberg

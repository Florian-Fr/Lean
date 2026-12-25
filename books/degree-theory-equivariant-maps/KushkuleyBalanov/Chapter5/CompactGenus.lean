module

public import KushkuleyBalanov.Chapter5.Genus
public import TopComb.Index.CompactSubsetGenus

/-!
# Chapter 5, §5.2.3. Compact subsets of the free part of a `G`-sphere

The proof of Theorem 5.2 (pp. 96–97) is reduced to the existence of an invariant compact set
`K ⊆ Sⁿ ∖ A` with `gen(K) ≥ p`, where `p = ⌈(n - k) / (1 + m)⌉`. This statement is proved here under
the conditions of Theorem 5.2. The genus of `Sⁿ ∖ A` is at least the genus of `K`.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction TopComb Topology
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (n : ℕ) [Fact (finrank ℝ V = n + 1)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
  [MulAction G (sphere (0 : V) 1)] [ContMDiffSMul J (𝓡 n) ∞ G (sphere (0 : V) 1)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N] [CompactSpace N]
  {f : N → sphere (0 : V) 1}

include J

/-- **Theorem 5.2, the compact set of the proof** (p. 96). Under the conditions of Theorem 5.2 there
is a compact invariant set `K ⊆ Sⁿ ∖ A` with `gen(K) ≥ (n - k) / (1 + m)`. -/
theorem theorem_5_2_compact [Nontrivial G] (hf : ContMDiff J' (𝓡 n) ∞ f)
    (A : SubMulAction G (sphere (0 : V) 1)) (hA : (A : Set (sphere (0 : V) 1)) = range f)
    (hfree : IsFreeAction G ↥Aᶜ) :
    ∃ K : SubMulAction G (sphere (0 : V) 1), IsCompact (K : Set (sphere (0 : V) 1)) ∧
      Disjoint (K : Set (sphere (0 : V) 1)) A ∧
      (⌈((n : ℚ) - finrank ℝ E') / (1 + finrank ℝ E)⌉₊ : ℕ∞) ≤ gen G K := by
  have hV : finrank ℝ V = n + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  have : IsManifold J' 1 N := IsManifold.of_le (n := ∞) (by simp)
  have hd : IsDiffImage (finrank ℝ E' + 1) (linearCone (A : Set (sphere (0 : V) 1))) := by
    rw [hA]
    refine IsDiffImage.linearCone ?_
    rw [← range_comp]
    exact isDiffImage_range (I := J')
      (((contMDiff_coe_sphere (E := V) (n := n) (m := ∞)).comp hf).mdifferentiable (by simp))
  rcases hp : ⌈((n : ℚ) - finrank ℝ E') / (1 + finrank ℝ E)⌉₊ with _ | r
  · exact ⟨⊥, isCompact_empty, empty_disjoint _, by simp⟩
  · have h := Nat.lt_ceil.1 ((Nat.lt_succ_self r).trans_eq hp.symm)
    rw [lt_div_iff₀ (by positivity), lt_sub_iff_add_lt] at h
    have h1 : r * (1 + finrank ℝ E) + finrank ℝ E' < n := by exact_mod_cast h
    obtain ⟨K, hK, hKA, hg⟩ := PrincipalGenus.exists_isCompact_lt_genus_of_sphere J (C := Aᶜ) rfl
      hfree (hA ▸ (isCompact_range hf.continuous).isClosed) hd (r := r)
      (by rw [hV, add_comm (finrank ℝ E) 1]; omega)
    exact ⟨K, hK, hKA, by push_cast; exact Order.add_one_le_of_lt hg⟩

end KushkuleyBalanov

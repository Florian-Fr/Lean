import TopComb.Embedding.TestMap
import TopComb.Index.Height

/-!
# The coindex obstruction from a coloring of the nonface graph

Theorem 1.5, Proposition 3.2, Lemma 3.3, Theorem 4.1, and Lemma 4.2 of arXiv:2010.11996.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Proposition 3.2 of arXiv:2010.11996: for free `ℤ/2`-spaces `Xᵢ` of Stiefel–Whitney height
`hᵢ` whose heights have pairwise disjoint binary digits, every map `∏ Xᵢ → ℝ^{∑ hᵢ}` that is odd
in each factor has a zero. This is `TopComb.hopf_heights` for the orbit covers. -/
theorem proposition_3_2 {k : ℕ} {X : Fin k → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, MulAction ℤˣ (X i)] (h : Fin k → ℕ)
    (hht : ∀ i, Z2.HeightGE (X i) (h i) ∧ Z2.HeightLE (X i) (h i))
    (hbits : Pairwise fun i j => DisjointBits (h i) (h j))
    (F : (∀ i, X i) → Fin (∑ i, h i) → ℝ) (hF : Continuous F)
    (hodd : ∀ x i, F (Function.update x i ((-1 : ℤˣ) • x i)) = -F x) : ∃ x, F x = 0 := by
  refine hopf_heights (p := fun i => Z2.orbitMap (X i))
    (fun i => (hht i).1.isQuotientCoveringMap) h (fun i => ?_) (fun i => (hht i).2 _) hbits
    F hF hodd
  obtain ⟨hp, hne, hpow⟩ := (hht i).1
  change Height.mono (Height.DoubleCover.w₁ hp) (h i) ≠ 0
  cases hi : h i with
  | zero =>
    have : Nonempty (Z2.Orbits (X i)) := hne.map (Z2.orbitMap (X i))
    exact Height.one_ne_zero
  | succ j => exact hpow j (by omega)

/-- Lemma 3.3 of arXiv:2010.11996, Ramos's mixed-character zero theorem. -/
alias lemma_3_3 := TopComb.ramos_mixed

/-- Theorem 4.1 of arXiv:2010.11996, with the intended constraint target `ℝ^(c+1)`. -/
theorem theorem_4_1 {N d ℓ c m : ℕ} (K : Cx N) (hℓ : ℓ ≤ d)
    (hm : m + (N+1) = d+c+2) (hmℓ : m ≤ ℓ) (hbits : DisjointBits m (ℓ-m))
    (Ψ : C(↥(J 2 N), E (c+1))) (hodd : ∀ z, Ψ (deletedJoinSwap z) = -Ψ z)
    (hzero : ∀ z, Ψ z = 0 → tw z.val 0 = 1/2 ∧ tw z.val 1 = 1/2 ∧
      (2 : ℝ) • z.val 0 ∈ K.space ∧ (2 : ℝ) • z.val 1 ∈ K.space) :
    ¬ CoindexGE (aembFlip K d ℓ) m :=
  aemb_coindex_obstruction K hℓ hm hmℓ hbits Ψ hodd hzero

/-- Lemma 4.2 of arXiv:2010.11996, with the intended constraint target `ℝ^(c+1)`.
A proper coloring gives one nonface-detection coordinate per color. -/
theorem lemma_4_2 {N c : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) :
    ∃ Ψ : C(↥(J 2 N), E (c+1)), (∀ z, Ψ (deletedJoinSwap z) = -Ψ z) ∧
      ∀ z, Ψ z = 0 → tw z.val 0 = 1/2 ∧ tw z.val 1 = 1/2 ∧
        (2 : ℝ) • z.val 0 ∈ K.space ∧ (2 : ℝ) • z.val 1 ∈ K.space :=
  exists_constraint_map K hc

/-- The coloring form of Theorem 1.5 of arXiv:2010.11996. -/
theorem theorem_1_5_coloring {N d ℓ c m : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) (hℓ : ℓ ≤ d)
    (hm : m + (N+1) = d+c+2) (hmℓ : m ≤ ℓ) (hbits : DisjointBits m (ℓ-m)) :
    ¬ CoindexGE (aembFlip K d ℓ) m := by
  obtain ⟨Ψ, hodd, hzero⟩ := lemma_4_2 K hc
  exact theorem_4_1 K hℓ hm hmℓ hbits Ψ hodd hzero

/-- Theorem 1.5 of arXiv:2010.11996, using the chromatic number of the Kneser graph
of all nonfaces. The equation for `m` expresses the paper's integer dimension balance. -/
theorem theorem_1_5 {N d ℓ c m : ℕ} (K : Cx N)
    (hχ : (kneserGraph K.nonfaces).chromaticNumber = c) (hℓ : ℓ ≤ d)
    (hm : m + (N+1) = d+c+2) (hmℓ : m ≤ ℓ) (hbits : DisjointBits m (ℓ-m)) :
    ¬ CoindexGE (aembFlip K d ℓ) m := by
  apply theorem_1_5_coloring K _ hℓ hm hmℓ hbits
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ.le

/-- The embedding-space conclusion of Theorem 1.5 of arXiv:2010.11996. -/
theorem theorem_1_5_emb {N d ℓ c m : ℕ} (K : Cx N)
    (hχ : (kneserGraph K.nonfaces).chromaticNumber = c) (hℓ : ℓ ≤ d)
    (hm : m + (N+1) = d+c+2) (hmℓ : m ≤ ℓ) (hbits : DisjointBits m (ℓ-m)) :
    ¬ CoindexGE (embFlip K.space d ℓ) m :=
  fun h => theorem_1_5 K hχ hℓ hm hmℓ hbits (coindexGE_aemb_of_emb K h)

end SpacesOfEmbeddings

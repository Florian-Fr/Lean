module

public import NeuralCodes.Examples
public import NeuralCodes.Graphs

/-!
# Sharp sparsity and dimension bounds for local greatness

The implication from local goodness to local greatness on all `(d+2)`-sparse codes is equivalent
to collapsibility of every contractible finite complex of dimension at most `d`. One direction
uses links of missing faces, the other the cone codes of Theorems 4.3 and 5.18. Proposition 4.4
and the cone over Bing's house in Example 5.14 determine the exact sparsity threshold.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset TauCeti

namespace NeuralCodes

/-- A face of a link over `σ` uses at most the remaining `k - |σ|` vertices. -/
theorem Code.IsSparse.card_add_card_le_of_mem_link {n k : ℕ} {C : Code n} (hC : C.IsSparse k)
    {σ τ : Finset (Fin n)} (hτ : τ ∈ link C.complex σ) : τ.card + σ.card ≤ k := by
  obtain ⟨-, hdisj, hu⟩ := mem_link.mp hτ
  obtain ⟨-, c, hc, huc⟩ := Code.mem_complex.mp hu
  rw [← card_union_of_disjoint hdisj]
  exact (card_le_card huc).trans (hC c hc)

/-- The dimension bound on contractible complexes corresponds to a sparsity bound two larger
on codes. -/
theorem contractible_implies_collapsible_iff_good_implies_great (d : ℕ) :
    (∀ (m : ℕ) (K : _root_.PreAbstractSimplicialComplex (Fin m)),
      (∀ τ ∈ K, τ.card ≤ d + 1) → IsContractible K → PaperCollapsible K) ↔
    (∀ (n : ℕ) (C : Code n), C.IsSparse (d + 2) → C.LocallyGood → C.LocallyGreat) := by
  classical
  constructor
  · intro h n C hC hg σ hσ hmiss
    apply h n (link C.complex σ)
    · intro τ hτ
      have hle := hC.card_add_card_le_of_mem_link hτ
      have hpos := (Code.mem_complex.mp hσ).1.card_pos
      omega
    · by_contra hn
      exact hmiss (proposition_2_18.mp hg ⟨hσ, hn⟩)
  · intro h m K hK hc
    have hne : K ≠ ⊥ := by
      have : ContractibleSpace (TopComb.Nerve.Poly K) := hc
      obtain ⟨x, hx⟩ := Classical.arbitrary (TopComb.Nerve.Poly K)
      intro he
      rw [he] at hx
      exact hx
    exact (theorem_5_18_reduction hne).mp (h (m + 1) (coneCode K) (coneCode_isSparse hK)
      ((theorem_4_3_reduction hne).mpr hc))

/-- The code in Example 5.14 has a largest codeword of size four. -/
theorem coneCode_bing_isSparse_iff (k : ℕ) : (coneCode bing).IsSparse k ↔ 4 ≤ k := by
  constructor
  · intro h
    have ht : ({0, 1, 3} : Finset (Fin 11)) ∈ bing :=
      mem_bingsHouse_of_mem_bingsHouseTriangles (by rw [bingsHouseTriangles_def]; simp)
    obtain ⟨σ, hσ, he⟩ := exists_card_eq_of_mem (d := 2) ht (by decide)
    exact he.ge.trans (h σ hσ)
  · intro hk
    have hdim : ∀ τ ∈ bing, τ.card ≤ 2 + 1 := by
      intro τ hτ
      obtain ⟨-, t, ht, hsub⟩ := mem_bingsHouse.mp hτ
      exact (card_le_card hsub).trans (card_of_mem_bingsHouseTriangles ht).le
    exact fun σ hσ => (coneCode_isSparse hdim σ hσ).trans hk

/-- The implication of Proposition 4.4 holds uniformly in the number of neurons precisely up
to sparsity three. -/
theorem good_implies_great_iff_sparsity_le_three (k : ℕ) :
    (∀ (n : ℕ) (C : Code n), C.IsSparse k → C.LocallyGood → C.LocallyGreat) ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra! hk
    exact example_5_14.2 (h 12 (coneCode bing) ((coneCode_bing_isSparse_iff k).mpr hk)
      example_5_14.1)
  · intro hk n C hC
    exact (proposition_4_4 (C := C) fun σ hσ => (hC σ hσ).trans hk).mp

/-- Contractibility implies collapsibility for all finite complexes of dimension at most `d`
precisely when `d ≤ 1`. -/
theorem contractible_implies_collapsible_iff_dimension_le_one (d : ℕ) :
    (∀ (m : ℕ) (K : _root_.PreAbstractSimplicialComplex (Fin m)),
      (∀ τ ∈ K, τ.card ≤ d + 1) → IsContractible K → PaperCollapsible K) ↔ d ≤ 1 := by
  rw [contractible_implies_collapsible_iff_good_implies_great,
    good_implies_great_iff_sparsity_le_three]
  omega

end NeuralCodes

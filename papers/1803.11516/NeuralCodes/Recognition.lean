module

public import NeuralCodes.ExactDimension
public import NeuralCodes.GoodRealization

/-!
# Uniform recognition of neural codes

All inputs are finite lists of lists of natural numbers. The same program applies to every
number of neurons. The representation lemmas allow arbitrary injective labels, reordered
words and repetitions. Theorem 3.13 also gives the good-cover formulation of Theorem 4.3.
-/

@[expose] public section

namespace NeuralCodes

/-- The link test of Theorem 5.18 on a list of codewords. -/
def recognizeGreat (L : Rows) : Bool :=
  (missingFaces L).all fun s =>
    let F := linkFaces L s
    collapsibleSearch F.length (wordSet F)

private theorem recognizeGreat_spec (L : Rows) : recognizeGreat L = true ↔ greatLists L := by
  rw [recognizeGreat, List.all_eq_true, greatLists_iff]
  rfl

/-- **Theorem 5.18**, the program is primitive recursive in the entire input. -/
theorem theorem_5_18_primrec : Primrec recognizeGreat := by
  classical
  exact primrec_greatLists.decide.of_eq fun L =>
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (recognizeGreat_spec L).symm)

/-- **Theorem 5.18**, correctness for all numberings of a code. -/
theorem recognizeGreat_iff {n : ℕ} {C : Code n} {L : Rows} (e : Fin n ↪ ℕ)
    (h : wordSet L = C.image (Finset.image e)) : recognizeGreat L = true ↔ C.LocallyGreat :=
  (recognizeGreat_spec L).trans (greatLists_iff_locallyGreat e h)

/-- **Proposition 4.4**, the same test recognizes local goodness on three-sparse codes. -/
theorem recognizeGreat_iff_locallyGood {n : ℕ} {C : Code n} {L : Rows} (e : Fin n ↪ ℕ)
    (h : wordSet L = C.image (Finset.image e)) (hs : C.IsSparse 3) :
    recognizeGreat L = true ↔ C.LocallyGood :=
  (recognizeGreat_iff e h).trans (proposition_4_4 hs).symm

/-- Good-cover recognition at sparsity at most `k`, with the input labels in `ℕ`. -/
def sparseGoodCover (k : ℕ) (L : Rows) : Prop :=
  ∃ (n : ℕ) (C : Code n) (e : Fin n ↪ ℕ),
    wordSet L = C.image (Finset.image e) ∧ C.IsSparse k ∧ C.IsGoodCover

theorem sparseGoodCover_iff (k : ℕ) (L : Rows) : sparseGoodCover k L ↔ sparseGood k L := by
  constructor
  · rintro ⟨n, C, e, h, hs, hc⟩
    exact ⟨(sparseLists_iff e h k).mpr hs, (goodLists_iff e h).mpr (theorem_3_13.mpr hc)⟩
  · obtain ⟨n, C, h⟩ := exists_numbering L
    rintro ⟨hs, hg⟩
    exact ⟨n, C, Fin.valEmbedding, h, (sparseLists_iff _ h k).mp hs,
      theorem_3_13.mp ((goodLists_iff _ h).mp hg)⟩

/-- **Theorem 4.3**, the good-cover problem and contractibility in the corresponding
dimension have the same many-one degree. -/
theorem theorem_4_3_goodCover (d : ℕ) :
    ManyOneEquiv (exactContractible d) (sparseGoodCover (d + 2)) := by
  rw [show sparseGoodCover (d + 2) = sparseGood (d + 2) from
    funext fun L => propext (sparseGoodCover_iff _ L)]
  exact exactContractible_manyOneEquiv_sparseGood d

end NeuralCodes

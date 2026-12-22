module

public import NeuralCodes.AcyclicCompletion
public import NeuralCodes.GridResolution
public import NeuralCodes.PresentationReduction
import Mathlib.Computability.Halting

/-!
# Consequences of contractibility hardness in dimension three

A dimension check transfers the lower bound to every larger dimension.
The reductions of Section 4 then give completeness for recursively enumerable
predicates, both for local goodness and for good covers. The same lower bound
rules out computable bounds on the grid resolution of contractions.
-/

@[expose] public section

namespace NeuralCodes

/-- The construction works with the given family, including its presentation
of the fundamental group before the final search. -/
theorem Rabin.Family.realized_three {I : Type} [Fintype I] [DecidableEq I] [Primcodable I]
    {k : ℕ} (F : Rabin.Family Counter.Halts I k) : Rabin.RealizedAt F 3 := by
  obtain ⟨g, hg, h⟩ := Cells.family_reduction F
  exact ⟨g, hg, fun c => ⟨(h c).1, (h c).2.2.trans (F.trivial c).symm⟩⟩

namespace Hardness

variable {X : Type} [Primcodable X] {p : X → Prop}

/-- Reject inputs exceeding the original dimension limit before raising the bound. -/
theorem raise_bound {m d : ℕ} (hd : m ≤ d) : contractibleDim m ≤₀ contractibleDim d := by
  classical
  have hf := Primrec.ite (primrec_sparseLists (m + 1)) Primrec.id (Primrec.const [])
  refine ⟨_, hf.to_comp, fun L => ?_⟩
  by_cases hs : sparseLists (m + 1) L
  · have hl : sparseLists (d + 1) L :=
      fun t ht => (hs t ht).trans (Nat.add_le_add_right hd 1)
    simp [contractibleDim, hs, hl]
  · have hb : listComplex [] = ⊥ := JoinQueries.bot_of_flatten rfl
    simp [contractibleDim, hs, hb, not_contractible_bot]

private theorem re_preimage {q : Rows → Prop} (h : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, he⟩ := h
  rw [show p = fun x => q (f x) from funext fun x => propext (he x)]
  exact Partrec.comp hq hf

private theorem bound_re (d : ℕ) : REPred (contractibleDim d) :=
  re_preimage (exactContractible_manyOneEquiv d).2 (Grid.exactContractible_re d)

private theorem complement {q : Rows → Prop} (hq : REPred q) (h : ¬ ComputablePred q) :
    ¬ REPred (fun L => ¬ q L) :=
  fun hc => h (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hq, hc⟩)

/-- Every recursively enumerable predicate reduces to contractibility of complexes
of dimension at most three. -/
theorem three (hp : REPred p) : p ≤₀ contractibleDim 3 := by
  obtain ⟨g, hg, h⟩ := Cells.contractible_reduction hp
  exact ⟨g, hg, fun x => by rw [contractibleDim, and_iff_right (h x).1, (h x).2.2]⟩

variable (d : ℕ) (hd : 3 ≤ d)

include hd

theorem reduces_bound (hp : REPred p) : p ≤₀ contractibleDim d :=
  (three hp).trans (raise_bound hd)

theorem reduces (hp : REPred p) : p ≤₀ exactContractible d :=
  (reduces_bound d hd hp).trans (exactContractible_manyOneEquiv d).2

theorem reduces_good (hp : REPred p) : p ≤₀ sparseGood (d + 2) :=
  (reduces_bound d hd hp).trans (contractibleDim_reduces d)

theorem reduces_cover (hp : REPred p) : p ≤₀ sparseGoodCover (d + 2) :=
  (reduces d hd hp).trans (theorem_4_3_goodCover d).1

/-- Completeness for contractibility on generating lists with dimension at most `d`. -/
theorem complete_bound : REPred p ↔ p ≤₀ contractibleDim d :=
  ⟨reduces_bound d hd, fun r => re_preimage r (bound_re d)⟩

/-- Completeness for Lemma 4.2 on full face lists of complexes of dimension exactly `d`. -/
theorem complete : REPred p ↔ p ≤₀ exactContractible d :=
  ⟨reduces d hd, fun r => re_preimage r (Grid.exactContractible_re d)⟩

/-- Completeness for recognition of locally good codes at sparsity `d + 2`. -/
theorem complete_good : REPred p ↔ p ≤₀ sparseGood (d + 2) :=
  ⟨reduces_good d hd, fun r => re_preimage r (Grid.sparseGood_re d)⟩

/-- Completeness for recognition of good-cover codes at sparsity `d + 2`. -/
theorem complete_cover : REPred p ↔ p ≤₀ sparseGoodCover (d + 2) :=
  ⟨reduces_cover d hd, fun r => re_preimage r (Grid.sparseGoodCover_re d)⟩

theorem undecidable_bound : ¬ ComputablePred (contractibleDim d) :=
  fun hc => ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    (reduces_bound d hd (ComputablePred.halting_problem_re 0)) hc)

theorem undecidable : ¬ ComputablePred (exactContractible d) :=
  fun hc => undecidable_bound d hd (ComputablePred.computable_of_manyOneReducible
    (exactContractible_manyOneEquiv d).2 hc)

theorem undecidable_good : ¬ ComputablePred (sparseGood (d + 2)) :=
  fun hc => undecidable_bound d hd ((computable_contractibility_iff_localGoodness d).mpr hc)

theorem undecidable_cover : ¬ ComputablePred (sparseGoodCover (d + 2)) :=
  fun hc => undecidable d hd (ComputablePred.computable_of_manyOneReducible
    (theorem_4_3_goodCover d).1 hc)

theorem not_re_bound : ¬ REPred (fun L => ¬ contractibleDim d L) :=
  complement (bound_re d) (undecidable_bound d hd)

theorem not_re : ¬ REPred (fun L => ¬ exactContractible d L) :=
  complement (Grid.exactContractible_re d) (undecidable d hd)

theorem not_re_good : ¬ REPred (fun L => ¬ sparseGood (d + 2) L) :=
  complement (Grid.sparseGood_re d) (undecidable_good d hd)

theorem not_re_cover : ¬ REPred (fun L => ¬ sparseGoodCover (d + 2) L) :=
  complement (Grid.sparseGoodCover_re d) (undecidable_cover d hd)

/-- No computable function of the number of vertices bounds contraction grids. -/
theorem no_bound (b : ℕ → ℕ) (hb : Computable b) : ¬ Grid.Bounds d b :=
  fun hh => undecidable_bound d hd (Grid.decidable_of_bound hb hh)

/-- Every computable resolution bound misses a contractible complex. -/
theorem unbounded (b : ℕ → ℕ) (hb : Computable b) :
    ∃ (n : ℕ) (K : Grid.Complex n), (∀ σ ∈ K, σ.card ≤ d + 1) ∧
      IsContractible K ∧ ∀ m ≤ b n, ¬ Grid.Witness K m := by
  simpa only [Grid.Bounds, not_forall, exists_prop, not_exists, not_and] using
    no_bound d hd b hb

end Hardness

/-- Lemma 4.2, with a complete face list of dimension exactly four. -/
theorem lemma_4_2 : ¬ ComputablePred (exactContractible 4) :=
  Hardness.undecidable 4 (by decide)

/-- Theorem 4.3 at the printed sparsity, using dimension three. -/
theorem theorem_4_3 : ¬ ComputablePred (sparseGood 5) :=
  Hardness.undecidable_good 3 le_rfl

/-- The bound obtained by applying the cone construction to Lemma 4.2. -/
theorem theorem_4_3_six : ¬ ComputablePred (sparseGood 6) :=
  Hardness.undecidable_good 4 (by decide)

/-- The good-cover formulation of Theorem 4.3. -/
theorem theorem_4_3_cover : ¬ ComputablePred (sparseGoodCover 5) :=
  Hardness.undecidable_cover 3 le_rfl

end NeuralCodes

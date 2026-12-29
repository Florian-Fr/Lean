module

public import TopComb.AlgebraicHelly.ShatterBottomPageZero
public import TopComb.Leray.ShatterVandermondeBasis

/-! # Quantitative arbitrary-set fractional Helly conclusion -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology Module Finset
open TopComb.Leray ShatterKoszul

namespace TopComb.AlgebraicHelly

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι]

/-- Maximum size of a nonempty intersection, defined on all finite families. -/
def shatterDepth (A : ι → Set E) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset ι => (familyIntersection (TopCat.of E) A S).Nonempty).sup Finset.card

omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem shatterDepth_le (A : ι → Set E) : shatterDepth A ≤ Fintype.card ι := by
  classical
  apply Finset.sup_le
  intro S _
  exact Finset.card_le_univ _

omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem card_le_shatterDepth (A : ι → Set E) (S : Finset ι)
    (hS : (familyIntersection (TopCat.of E) A S).Nonempty) : S.card ≤ shatterDepth A := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩

omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem exists_shatterDepth (A : ι → Set E) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧ S.card=shatterDepth A := by
  classical
  let s := Finset.univ.filter fun S : Finset ι => (familyIntersection (TopCat.of E) A S).Nonempty
  have hs : s.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [familyIntersection]⟩⟩
  obtain ⟨S,hS,he⟩ := Finset.exists_mem_eq_sup s hs Finset.card
  exact ⟨S,(Finset.mem_filter.mp hS).2,he.symm⟩

omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem shatterDepth_eq_of_nerve_eq {A U : ι → Set E}
    (h : nerveFaces U = nerveFaces A) : shatterDepth U = shatterDepth A := by
  classical
  unfold shatterDepth
  congr 1
  ext S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact Set.ext_iff.mp h S

variable (K : Type) [Field K] [CharP K 2] (A : ι → Set E) (d B : ℕ)

/-- Quantitative fractional Helly for arbitrary sets once the
Vandermonde Koszul total vanishing has been supplied for the finite-ball
approximations. No other geometric or spectral rank premise remains. -/
theorem shatter_fractionalHelly_of_totalZero (a : ι → K) (α : ℝ)
    (hd : 0 < d) (hBpos : 0 < B) (hα : 0 ≤ α)
    (hn : 2*(d+1) ≤ Fintype.card ι)
    (hfaces : α * ((Fintype.card ι).choose (d+1) : ℝ) ≤ (intersectingFaces A d).card)
    (hBfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.Finite K (intersectionHomology (TopCat.of E) K A S q))
    (hB : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.finrank K (intersectionHomology (TopCat.of E) K A S q) ≤ B)
    (hz : ∀ U : ι → Set E,
      (∀ i, ∃ c : Set E, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε) →
      shatterDepth U = shatterDepth A →
      Subsingleton (((OpenSource K U).linearKoszulBicomplex
        (vandermondeRows a (shatterDepth A)) (d+1)).total.homology 0)) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧
      α * (Fintype.card ι) ≤ (B:ℝ) * d * 2^(d+1) * (d+1).factorial * S.card := by
  obtain ⟨S,hS,he⟩ := exists_shatterDepth A
  refine ⟨S,hS,?_⟩
  rw [he]
  apply shatter_fractional_depth _ _ d B (intersectingFaces A d).card α
    hd hn (shatterDepth_le A) hBpos hα hfaces
  have h := shatter_arbitrary_faces_bound K A d B (vandermondeRows a (shatterDepth A))
    hBfinite hB (fun U hball hnerve => openSourcePageZero_of_totalZero K U _ d
      (hz U hball (shatterDepth_eq_of_nerve_eq hnerve)))
  simpa only [Fintype.card_fin, Nat.mul_assoc] using h

end TopComb.AlgebraicHelly

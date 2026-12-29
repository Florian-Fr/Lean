module

public import TopComb.AlgebraicHelly.ShatterOpenSupportVanishing
public import TopComb.AlgebraicHelly.ShatterSquarefreeTotal
public import TopComb.AlgebraicHelly.ShatterVandermondeWeight
public import Mathlib.FieldTheory.RatFunc.Basic

/-! # Fractional Helly from bounded low-order Betti numbers

Only intersections of s sets in homological degree q with s+q≤d enter
the bound. In particular polynomial homological shatter growth of exponent
d implies the Kalai–Meshulam fractional Helly conclusion. The result is
for arbitrary sets, not just open or semialgebraic sets. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex Module TopologicalSpace
open TopComb.Leray ShatterKoszul

namespace TopComb.AlgebraicHelly

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype ι] [LinearOrder ι]
variable (K : Type) [Field K] [CharP K 2]

/-- The open-family Vandermonde Koszul weight theorem, obtained
by the checked local-support filtration, basis-change, concatenated
Koszul maximum-weight survivor, and Čech singular cohomology. -/
theorem openSource_vandermonde_weight (U : ι → Set E) (hu : ∀ i, IsOpen (U i))
    (d : ℕ) (hd : Module.finrank ℝ E = d) (hd0 : 0 < d)
    (a : ι → K) (ha : Function.Injective a) (N : ℕ) (q : ℤ) (hwt : (d:ℤ) < N+q) :
    Subsingleton (((OpenSource K U).linearKoszulBicomplex
      (vandermondeRows a (shatterDepth U)) N).total.homology q) := by
  apply (OpenSource K U).vandermonde_weight_acyclic ha (shatterDepth_le U)
    (Q := (d:ℤ)-1) (d:ℤ)
  · intro q S hs
    exact openSource_support_zero_above_depth K U S hs q
  · intro S q hq
    exact openSource_support_high_zero K U hu d hd hd0 S q (by omega)
  · intro N q hw
    let A : ι → Opens (TopCat.of E) := fun i => ⟨U i,hu i⟩
    exact coordinateTotal_open_weight_acyclic (K := K) A hd hd0 N q (by omega)
  · exact hwt

/-- Quantitative fractional Helly for arbitrary sets with finite
low-order Betti numbers in characteristic two. -/
theorem shatter_fractionalHelly_charTwo (A : ι → Set E) (d B : ℕ)
    (hd : Module.finrank ℝ E = d) (hd0 : 0 < d) (hBpos : 0 < B)
    (a : ι → K) (ha : Function.Injective a) (α : ℝ) (hα : 0 ≤ α)
    (hn : 2*(d+1) ≤ Fintype.card ι)
    (hfaces : α * ((Fintype.card ι).choose (d+1) : ℝ) ≤ (intersectingFaces A d).card)
    (hBfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.Finite K (intersectionHomology (TopCat.of E) K A S q))
    (hB : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.finrank K (intersectionHomology (TopCat.of E) K A S q) ≤ B) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧
      α * (Fintype.card ι) ≤ (B:ℝ) * d * 2^(d+1) * (d+1).factorial * S.card := by
  apply shatter_fractionalHelly_of_totalZero K A d B a α hd0 hBpos hα hn hfaces hBfinite hB
  intro U hball hdepth
  have hu (i : ι) : IsOpen (U i) := by
    obtain ⟨c,hc,ε,hε,hU⟩ := hball i
    rw [hU]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  rw [← hdepth]
  exact openSource_vandermonde_weight K U hu d hd hd0 a ha (d+1) 0 (by omega)

/-- The mod-two Betti-number theorem. Infinite characteristic-two
Vandermonde parameters are obtained by the verified extension to the
rational-function field over the field of two elements, preserving the
singular Betti numbers. -/
theorem shatter_fractionalHelly_modTwo (A : ι → Set E) (d B : ℕ)
    (hd : Module.finrank ℝ E = d) (hd0 : 0 < d) (hBpos : 0 < B)
    (α : ℝ) (hα : 0 ≤ α) (hn : 2*(d+1) ≤ Fintype.card ι)
    (hfaces : α * ((Fintype.card ι).choose (d+1) : ℝ) ≤ (intersectingFaces A d).card)
    (hBfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.Finite (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S q))
    (hB : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.finrank (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S q) ≤ B) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧
      α * (Fintype.card ι) ≤ (B:ℝ) * d * 2^(d+1) * (d+1).factorial * S.card := by
  let L := RatFunc (ZMod 2)
  have : Infinite L := (RatFunc.transcendental_X (K := ZMod 2)).infinite
  let a : ι → L := fun i => Infinite.natEmbedding L ((Fintype.equivFin ι i).val)
  have ha : Function.Injective a :=
    (Infinite.natEmbedding L).injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  apply shatter_fractionalHelly_charTwo L A d B hd hd0 hBpos a ha α hα hn hfaces
  · intro S hs q hq
    let _ := hBfinite S hs q hq
    exact shatter_finite_baseChange (ZMod 2) L (TopCat.of (familyIntersection (TopCat.of E) A S)) q
  · intro S hs q hq
    rw [show Module.finrank L (intersectionHomology (TopCat.of E) L A S q) =
        Module.finrank (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S q) from
        shatter_finrank_baseChange (ZMod 2) L (TopCat.of (familyIntersection (TopCat.of E) A S)) q]
    exact hB S hs q hq

end TopComb.AlgebraicHelly

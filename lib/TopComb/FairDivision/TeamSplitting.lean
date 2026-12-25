module

public import TopComb.FairDivision.ConsensusHalving
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Consensus halving: signed measures, the number of cuts, and splitting a team

Further statements of F. W. Simmons and F. E. Su, *Consensus-halving via theorems of Borsuk–Ulam and
Tucker*, Math. Social Sci. 45 (2003), 15–25. The existence part of their Theorem 1 is
`TopComb.FairDivision.consensus_halving`.

* `consensus_halving_signedMeasures`: the case of finite signed measures; the object may have parts
  that some participants find undesirable.
* `exists_measures_card_le_of_halving`: `n` cuts are necessary. For the uniform distributions on `n`
  disjoint intervals every division for which both portions have a positive share of each measure
  has at least `n` cuts.
* `team_splitting`: Theorem 2. If `2 n` people come in `n` pairs, then `n` cuts divide a territory
  into two portions such that from each pair one person can be assigned to each portion and
  everybody likes the assigned portion at least as much as the other one.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open TopComb.FairDivision.Halving

namespace TopComb.FairDivision

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

theorem ContinuousValuation.add {V W : Set X → ℝ} (hV : ContinuousValuation μ V)
    (hW : ContinuousValuation μ W) : ContinuousValuation μ fun A => V A + W A :=
  fun A B ha hb h => (hV A B ha hb h).add (hW A B ha hb h)

/-- A finite signed measure that is absolutely continuous with respect to `μ` is a continuous
valuation. -/
theorem continuousValuation_signedMeasure {ν : SignedMeasure X}
    (hν : ν ≪ᵥ μ.toENNRealVectorMeasure) :
    ContinuousValuation μ ν := by
  have h := (SignedMeasure.absolutelyContinuous_ennreal_iff ν _).1 hν
  rw [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
    SignedMeasure.totalVariation_absolutelyContinuous_iff] at h
  intro A B ha hb hAB
  have key (C : Set X) (hC : MeasurableSet C) : ν C =
      ν.toJordanDecomposition.posPart.real C - ν.toJordanDecomposition.negPart.real C := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition ν]
    simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply, hC]
  rw [key A ha]
  simp only [fun i => key (B i) (hb i)]
  exact (continuousValuation_measure h.1 A B ha hb hAB).sub
    (continuousValuation_measure h.2 A B ha hb hAB)

/-- **Consensus halving for signed measures** (F. W. Simmons and F. E. Su (2003), Theorem 1). For
`n` finite signed measures that are absolutely continuous with respect to a measure with null level
sets of the height `h`, at most `n` level cuts give two portions of equal value for all
measures. -/
theorem consensus_halving_signedMeasures {h : X → ℝ} (hh : Measurable h)
    (hn : ∀ t : ℝ, μ {z | h z = t} = 0) (ν : Fin n → SignedMeasure X)
    (hν : ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure) :
    ∃ (c : Finset ℝ) (S : Set ℕ), c.card ≤ n ∧
      ∀ i, ν i (cutPortion h c S) = ν i (cutPortion h c S)ᶜ :=
  consensus_halving hh hn (fun i => ν i) fun i => continuousValuation_signedMeasure (hν i)

/-- Two points without a cut between them belong to the same piece. -/
theorem piece_eq_of_forall_notMem_Ioc {c : Finset ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ c, r ∉ Ioc s t) : piece c s = piece c t := by
  unfold piece
  congr 1
  refine Finset.filter_congr fun r hr => ⟨fun hrs => hrs.trans hst, fun hrt => ?_⟩
  by_contra hrs
  exact h r hr ⟨not_le.1 hrs, hrt⟩

/-- **The number of cuts is best possible** (F. W. Simmons and F. E. Su (2003), Theorem 1). There
are `n` probability measures on the line with densities, the uniform distributions on `n` disjoint
intervals, such that a division of the line by the cuts `c` for which both portions have a positive
share of each measure has at least `n` cuts. This applies to all divisions into portions of equal
value, and to all approximate ones up to an error less than one. -/
theorem exists_measures_card_le_of_halving (n : ℕ) :
    ∃ ν : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (ν i)) ∧ (∀ i, ν i ≪ volume) ∧
      ∀ (c : Finset ℝ) (S : Set ℕ),
        (∀ i, ν i (cutPortion id c S) ≠ 0 ∧ ν i (cutPortion id c S)ᶜ ≠ 0) → n ≤ c.card := by
  refine ⟨fun i => volume.restrict (Ioo (i : ℝ) (i + 1)), fun i => ⟨by simp⟩,
    fun i => Measure.absolutelyContinuous_of_le Measure.restrict_le_self, fun c S h => ?_⟩
  have hcut (i : Fin n) : ∃ r ∈ c, r ∈ Ioo (i : ℝ) (i + 1) := by
    by_contra! hno
    have hpiece {s t : ℝ} (hs : s ∈ Ioo (i : ℝ) (i + 1)) (ht : t ∈ Ioo (i : ℝ) (i + 1)) :
        piece c s = piece c t := by
      rcases le_total s t with hst | hst
      · exact piece_eq_of_forall_notMem_Ioc hst fun r hr hrst =>
          hno r hr ⟨hs.1.trans hrst.1, hrst.2.trans_lt ht.2⟩
      · exact (piece_eq_of_forall_notMem_Ioc hst fun r hr hrst =>
          hno r hr ⟨ht.1.trans hrst.1, hrst.2.trans_lt hs.2⟩).symm
    have hmem {A : Set ℝ} (hA : volume.restrict (Ioo (i : ℝ) (i + 1)) A ≠ 0) :
        ∃ t ∈ A, t ∈ Ioo (i : ℝ) (i + 1) := by
      by_contra! hne
      rw [Measure.restrict_apply' measurableSet_Ioo,
        disjoint_iff_inter_eq_empty.1 (disjoint_left.2 hne), measure_empty] at hA
      exact hA rfl
    obtain ⟨s, hsA, hs⟩ := hmem (h i).1
    obtain ⟨t, htA, ht⟩ := hmem (h i).2
    refine htA ?_
    change piece c t ∈ S
    rw [← hpiece hs ht]
    exact hsA
  choose r hr hri using hcut
  have hinj : Function.Injective r := fun i j hij => by
    have h1 := hri i
    have h2 := hri j
    rw [hij] at h1
    have h3 : (i : ℝ) < j + 1 := h1.1.trans h2.2
    have h4 : (j : ℝ) < i + 1 := h2.1.trans h1.2
    have h5 : (i : ℕ) < j + 1 := by exact_mod_cast h3
    have h6 : (j : ℕ) < i + 1 := by exact_mod_cast h4
    exact Fin.ext (by omega)
  simpa using Finset.card_le_card_of_injOn r (s := Finset.univ) (t := c) (fun i _ => hr i)
    hinj.injOn

/-- **Team splitting** (F. W. Simmons and F. E. Su (2003), Theorem 2). Let `V i b`, for `i < n` and
`b : Bool`, be the valuations of `2 n` people, two of each of `n` types. Then at most `n` level cuts
divide the territory into the portions `Q true` and `Q false`, and for each type `i` one person can
be assigned to each portion, `b` to `Q (τ i b)`, such that everybody values the assigned portion at
least as much as the other one. The valuations need not be additive. -/
theorem team_splitting {h : X → ℝ} (hh : Measurable h) (hn : ∀ t : ℝ, μ {z | h z = t} = 0)
    (V : Fin n → Bool → Set X → ℝ) (hV : ∀ i b, ContinuousValuation μ (V i b)) :
    ∃ (c : Finset ℝ) (Q : Bool → Set X), c.card ≤ n ∧ (∃ S, Q true = cutPortion h c S) ∧
      Q false = (Q true)ᶜ ∧ ∃ τ : Fin n → Equiv.Perm Bool,
        ∀ i b, V i b (Q (!τ i b)) ≤ V i b (Q (τ i b)) := by
  obtain ⟨c, S, hc, he⟩ := consensus_halving hh hn (fun i A => V i true A + V i false A)
    fun i => (hV i true).add (hV i false)
  refine ⟨c, fun b => cond b (cutPortion h c S) (cutPortion h c S)ᶜ, hc, ⟨S, rfl⟩, rfl, ?_⟩
  have key (i) : ∃ τ : Equiv.Perm Bool, ∀ b,
      V i b (cond (!τ b) (cutPortion h c S) (cutPortion h c S)ᶜ) ≤
        V i b (cond (τ b) (cutPortion h c S) (cutPortion h c S)ᶜ) := by
    have hi := he i
    rcases le_total (V i true (cutPortion h c S)ᶜ) (V i true (cutPortion h c S)) with h1 | h1
    · refine ⟨Equiv.refl _, fun b => ?_⟩
      cases b
      · simp only [Equiv.refl_apply, Bool.not_false, Bool.cond_true,
          Bool.cond_false]; linarith
      · simpa using h1
    · have hτ : ∀ b, Equiv.swap true false b = !b := by decide
      refine ⟨Equiv.swap true false, fun b => ?_⟩
      cases b
      · simp only [hτ, Bool.not_false, Bool.not_true, Bool.cond_true,
          Bool.cond_false]
        linarith
      · simpa [hτ] using h1
  exact ⟨fun i => (key i).choose, fun i => (key i).choose_spec⟩

end TopComb.FairDivision

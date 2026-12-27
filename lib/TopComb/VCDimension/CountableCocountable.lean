module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.SetTheory.Cardinal.Aleph
public import TopComb.VCDimension.Basic

/-!
# A family of dimension 1 without countable ε-nets

The epsilon net theorem needs a condition on the family of sets besides the bound for its dimension.
Let `X` be an uncountable linearly ordered set with countable initial segments, such as the set of
the countable ordinal numbers. The countable sets and their complements form a `σ`-algebra, and the
measure that is `0` on the countable sets and `1` on their complements is a probability measure. The
final segments `{x | a < x}` have measure `1` and Vapnik–Chervonenkis dimension at most `1`, since
they form a chain. No countable set meets all of them.

* `TopComb.VCDimension.exists_vcDimLE_one_forall_countable_inter_eq_empty`: this example.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 10.2.4.
-/

@[expose] public section

open Finset MeasureTheory TopComb.AbstractConvexity

open scoped ENNReal

namespace TopComb.VCDimension

variable {X : Type*}

variable (X) in
/-- The `σ`-algebra of the countable sets and their complements. -/
@[instance_reducible]
def countableCocountable : MeasurableSpace X where
  MeasurableSet' S := S.Countable ∨ Sᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl S h := by
    rw [compl_compl]
    exact h.symm
  measurableSet_iUnion f h := by
    by_cases hc : ∀ n, (f n).Countable
    · exact Or.inl (Set.countable_iUnion hc)
    · push Not at hc
      obtain ⟨n, hn⟩ := hc
      exact Or.inr (((h n).resolve_left hn).mono
        (Set.compl_subset_compl.2 (Set.subset_iUnion f n)))

open scoped Classical in
variable (X) in
/-- The measure that is `0` on the countable sets and, if `X` is uncountable, `1` on their
complements. -/
noncomputable def cocountableMeasure : @Measure X (countableCocountable X) :=
  letI := countableCocountable X
  Measure.ofMeasurable (fun S _ => if S.Countable then 0 else 1) (by simp) (by
    intro f hf hd
    by_cases hc : ∀ n, (f n).Countable
    · simp [hc, Set.countable_iUnion hc]
    · push Not at hc
      obtain ⟨n, hn⟩ := hc
      have h1 (m : ℕ) (hm : m ≠ n) : (f m).Countable := by
        have h3 : (f n)ᶜ.Countable := (hf n).resolve_left hn
        exact h3.mono (Set.subset_compl_iff_disjoint_right.2 (hd hm))
      have h2 : ¬ (⋃ i, f i).Countable := fun h => hn (h.mono (Set.subset_iUnion f n))
      rw [ite_eq_right h2, tsum_eq_single n fun m hm => ite_eq_left (h1 m hm), ite_eq_right hn])

open scoped Classical in
theorem cocountableMeasure_apply {S : Set X} (hS : S.Countable ∨ Sᶜ.Countable) :
    letI := countableCocountable X
    cocountableMeasure X S = if S.Countable then 0 else 1 :=
  letI := countableCocountable X
  Measure.ofMeasurable_apply (m := fun S _ => if S.Countable then 0 else 1) S hS

/-- A chain of sets has Vapnik–Chervonenkis dimension at most `1`. -/
theorem vcDimLE_one_of_isChain {𝓕 : Set (Set X)} (h : IsChain (· ⊆ ·) 𝓕) : VCDimLE 𝓕 1 := by
  classical
  rw [vcDimLE_iff]
  intro A hA
  by_contra! hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hlt
  rw [isShattered_iff] at hA
  obtain ⟨S, hS, hS'⟩ := hA {x} (singleton_subset_iff.2 hx)
  obtain ⟨T, hT, hT'⟩ := hA {y} (singleton_subset_iff.2 hy)
  have h1 : x ∈ S := (hS' x hx).2 (mem_singleton_self x)
  have h2 : y ∈ T := (hT' y hy).2 (mem_singleton_self y)
  rcases h.total hS hT with hST | hTS
  · exact hxy (mem_singleton.1 ((hT' x hx).1 (hST h1)))
  · exact hxy (mem_singleton.1 ((hS' y hy).1 (hTS h2))).symm

/-- In an uncountable linearly ordered set with countable initial segments no countable set meets
all final segments. -/
theorem exists_forall_mem_lt_of_countable [LinearOrder X] [Uncountable X]
    (hX : ∀ a : X, (Set.Iic a).Countable) {N : Set X} (hN : N.Countable) : ∃ a, ∀ x ∈ N, x < a := by
  by_contra! h
  refine Set.not_countable_univ ((hN.biUnion fun a _ => hX a).mono fun a _ => ?_)
  obtain ⟨x, hx, hax⟩ := h a
  exact Set.mem_iUnion₂.2 ⟨x, hx, hax⟩

/-- **The epsilon net theorem does not hold for all families of measurable sets.** There are a
probability measure on a set `X` and a family of measurable sets of dimension at most `1` and
measure `1` such that no countable set meets all members of the family. The set `X` is the set of
the countable ordinal numbers, and the family consists of the final segments. -/
theorem exists_vcDimLE_one_forall_countable_inter_eq_empty :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (𝓕 : Set (Set X)),
      IsProbabilityMeasure μ ∧ VCDimLE 𝓕 1 ∧ (∀ S ∈ 𝓕, MeasurableSet S ∧ μ S = 1) ∧
      ∀ N : Set X, N.Countable → ∃ S ∈ 𝓕, N ∩ S = ∅ := by
  classical
  let X := (Ordinal.omega 1).ToType
  have h1 : Uncountable X := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    simp [X]
  have hX (a : X) : (Set.Iic a).Countable := by
    have h2 : (Set.Iio a).Countable := by
      have h3 := Cardinal.countable_Iio_of_lt_omega_one (Ordinal.ToType.mk.symm a).2
      refine (h3.preimage_of_injOn (f := fun x : X => ((Ordinal.ToType.mk.symm x : Set.Iio _) :
        Ordinal)) ?_).mono fun x hx => ?_
      · exact (Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective).injOn
      · exact Subtype.coe_lt_coe.2 (Ordinal.ToType.mk.symm.lt_iff_lt.2 hx)
    exact (h2.insert a).mono fun x hx => (le_iff_eq_or_lt.1 hx)
  let := countableCocountable X
  have hS (a : X) : MeasurableSet (Set.Ioi a) ∧ cocountableMeasure X (Set.Ioi a) = 1 := by
    have h2 : (Set.Ioi a)ᶜ.Countable := by
      rw [Set.compl_Ioi]
      exact hX a
    refine ⟨Or.inr h2, (cocountableMeasure_apply (Or.inr h2)).trans (ite_eq_right fun h3 => ?_)⟩
    exact Set.not_countable_univ ((h3.union h2).mono (Set.union_compl_self _).ge)
  refine ⟨X, countableCocountable X, cocountableMeasure X, Set.range Set.Ioi, ⟨?_⟩, ?_, ?_, ?_⟩
  · refine (cocountableMeasure_apply (Or.inr (by simp))).trans (ite_eq_right Set.not_countable_univ)
  · refine vcDimLE_one_of_isChain ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact (le_total a b).symm.imp Set.Ioi_subset_Ioi Set.Ioi_subset_Ioi
  · rintro _ ⟨a, rfl⟩
    exact hS a
  · intro N hN
    obtain ⟨a, ha⟩ := exists_forall_mem_lt_of_countable hX hN
    refine ⟨_, ⟨a, rfl⟩, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
    exact lt_asymm (ha x hx.1) hx.2

end TopComb.VCDimension

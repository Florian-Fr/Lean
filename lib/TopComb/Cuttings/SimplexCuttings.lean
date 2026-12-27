module

public import TopComb.Cuttings.SimplexRefinement
public import TopComb.Cuttings.TwoLevelSamples

@[expose] public section

/-!
# Cuttings of optimal order from triangulations

Let `H i`, `i ∈ V`, be hyperplanes (or arbitrary sets) in a real vector space of dimension `d`.
Suppose that a decomposition scheme assigns to each `S ⊆ V` a finite set of `d`-dimensional
simplices that cover a set `Y`, and that a simplex is in conflict with every `i` for which `H i`
meets its interior.

* `TopComb.Cuttings.exists_simplices_card_le_of_scheme`: under the axioms (C0)–(C3) with the
  exponent `k`, for every `r ≥ 1` the set `Y` is covered by at most `K r ^ k` simplices, the
  interior of each of which is met by at most `|V| / r` of the `H i`. The constant `K` depends only
  on `d` and on the constants in the axioms.

For the triangulations of the arrangements of hyperplanes one has `k = d`, and this is the cutting
lemma. The set `Y` has to be contained in the closure of its interior, for example a large simplex
or box; simplices without a common interior point are left out of the refinement.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 154–161.
* B. Chazelle, J. Friedman, *A deterministic view of random sampling and its use in geometry*,
  Combinatorica 10 (1990).
-/

noncomputable section

open Set Module

universe u v w

namespace TopComb.Cuttings

/-- **Cuttings of optimal order from a decomposition scheme with simplices.** Under (C0)–(C3), if
the simplices of every `S ⊆ V` cover `Y ⊆ closure (interior Y)`, then for `r ≥ 1` the set `Y` is
covered by at most `K r ^ k` simplices whose interiors are met by at most `|V| / r` of the sets
`H i`, `i ∈ V`, each. Each of these simplices is contained in a simplex of the scheme for a subset
of `V`. -/
theorem exists_simplices_card_le_of_scheme (d m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E], finrank ℝ E = d → ∀ {α : Type v} {R : Type w} [DecidableEq α]
      (𝒯 : RegionScheme α R), 𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k →
      ∀ (H : α → Set E) (V : Finset α) (β : R → AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)
        (Y : Set E),
      Y ⊆ closure (interior Y) →
      (∀ S ⊆ V, Y ⊆ ⋃ Δ ∈ 𝒯.regions S, convexHull ℝ (range (β Δ))) →
      (∀ Δ ∈ 𝒯.allRegions V, ∀ i ∈ V, (H i ∩ interior (convexHull ℝ (range (β Δ)))).Nonempty →
        i ∈ 𝒯.conflict Δ) →
      ∀ r : ℝ, 1 ≤ r → ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
        (ℱ.card : ℝ) ≤ K * r ^ k ∧ Y ⊆ ⋃ f ∈ ℱ, convexHull ℝ (range f) ∧
        (∀ f ∈ ℱ, ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤ V.card / r) ∧
        ∀ f ∈ ℱ, ∃ Δ ∈ 𝒯.allRegions V, convexHull ℝ (range f) ⊆ convexHull ℝ (range (β Δ)) := by
  obtain ⟨K, hK, h⟩ := RegionScheme.exists_two_level_sample.{v, w} m k hA
  have hN : 0 < refinementConstant d :=
    Nat.choose_pos (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  refine ⟨refinementConstant d * K, mul_pos (by exact_mod_cast hN) hK, ?_⟩
  intro E _ _ _ hd α R _ 𝒯 h0 h3 H V β Y hY hcov hconf r hr
  classical
  obtain ⟨S, hS, S', hS', h1, h2⟩ := h 𝒯 h0 h3 V r hr
  have hV : ∀ Δ, S' Δ ⊆ V := fun Δ => (hS' Δ).trans Finset.inter_subset_right
  have hΔ : ∀ Δ ∈ 𝒯.regions S, Δ ∈ 𝒯.allRegions V := fun Δ h =>
    RegionScheme.mem_allRegions.2 ⟨S, hS, h⟩
  have hΓ : ∀ Δ, ∀ Γ ∈ 𝒯.regions (S' Δ), Γ ∈ 𝒯.allRegions V := fun Δ Γ h =>
    RegionScheme.mem_allRegions.2 ⟨S' Δ, hV Δ, h⟩
  let F : R × R → Set E := fun q => convexHull ℝ (range (β q.1)) ∩ convexHull ℝ (range (β q.2))
  have hsub : ∀ q : R × R, ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℬ.card ≤ refinementConstant d ∧ (∀ f ∈ ℬ, convexHull ℝ (range f) ⊆ F q) ∧
        ((interior (F q)).Nonempty → F q ⊆ ⋃ f ∈ ℬ, convexHull ℝ (range f)) := by
    intro q
    by_cases hi : (interior (F q)).Nonempty
    · obtain ⟨ℬ, h4, h5⟩ := exists_simplices_inter_pair (β q.1) (β q.2) hi
      exact ⟨ℬ, hd ▸ h4, fun f hf => (subset_biUnion_of_mem
        (u := fun f : AffineBasis _ ℝ E => convexHull ℝ (range f)) hf).trans h5.subset,
        fun _ => h5.symm.subset⟩
    · exact ⟨∅, by simp, by simp, fun h => absurd h hi⟩
  choose ℬ h4 h5 h6 using hsub
  let I : Finset (R × R) :=
    (𝒯.regions S).biUnion fun Δ => (𝒯.regions (S' Δ)).image fun Γ => (Δ, Γ)
  have hI : ∀ q ∈ I, q.1 ∈ 𝒯.regions S ∧ q.2 ∈ 𝒯.regions (S' q.1) := by
    intro q hq
    obtain ⟨Δ, h7, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨Γ, h8, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h7, h8⟩
  refine ⟨I.biUnion ℬ, ?_, ?_, fun f hf => ?_, fun f hf => ?_⟩
  · have h7 : I.card ≤ ∑ Δ ∈ 𝒯.regions S, (𝒯.regions (S' Δ)).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    have h8 : (I.card : ℝ) ≤ K * r ^ k :=
      le_trans (by exact_mod_cast h7) h1
    calc ((I.biUnion ℬ).card : ℝ) ≤ I.card * refinementConstant d := by
          exact_mod_cast Finset.card_biUnion_le_card_mul _ _ _ fun q _ => h4 q
      _ ≤ K * r ^ k * refinementConstant d :=
          mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg _)
      _ = _ := by ring
  · have h7 : Y ⊆ ⋃ q ∈ I, F q := by
      intro y hy
      obtain ⟨Δ, h8, hyΔ⟩ := mem_iUnion₂.1 (hcov S hS hy)
      obtain ⟨Γ, h9, hyΓ⟩ := mem_iUnion₂.1 (hcov (S' Δ) (hV Δ) hy)
      exact mem_iUnion₂.2 ⟨(Δ, Γ), Finset.mem_biUnion.2
        ⟨Δ, h8, Finset.mem_image_of_mem _ h9⟩, hyΔ, hyΓ⟩
    have h8 := subset_biUnion_of_interior_nonempty hY I
      (fun q _ => ((isCompact_simplex _).inter (isCompact_simplex _)).isClosed) h7
    intro y hy
    obtain ⟨q, ⟨hq, hi⟩, hyq⟩ := mem_iUnion₂.1 (h8 hy)
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 (h6 q hi hyq)
    exact mem_iUnion₂.2 ⟨f, Finset.mem_biUnion.2 ⟨q, hq, hf⟩, hyf⟩
  · obtain ⟨q, hq, hf⟩ := Finset.mem_biUnion.1 hf
    obtain ⟨h7, h8⟩ := hI q hq
    refine le_trans ?_ (h2 q.1 h7 q.2 h8)
    refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
    obtain ⟨hiV, hi⟩ := mem_meetingInterior.1 hi
    have h9 := h5 q f hf
    exact Finset.mem_inter.2 ⟨Finset.mem_inter.2
      ⟨hconf q.1 (hΔ _ h7) i hiV (hi.mono (inter_subset_inter_right _
        (interior_mono (h9.trans inter_subset_left)))),
      hconf q.2 (hΓ _ _ h8) i hiV (hi.mono (inter_subset_inter_right _
        (interior_mono (h9.trans inter_subset_right))))⟩, hiV⟩
  · obtain ⟨q, hq, hf⟩ := Finset.mem_biUnion.1 hf
    exact ⟨q.1, hΔ _ (hI q hq).1, (h5 q f hf).trans inter_subset_left⟩

end TopComb.Cuttings

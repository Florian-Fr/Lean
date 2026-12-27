module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TopComb.MatroidGeometry.UniformMatroid
import TopComb.SelectionStructures.Caratheodory
import TopComb.SelectionStructures.Matroid

/-!
# The sparse colorful Carathéodory theorem

* `exists_injective_zero_mem_convexHull`: let `X i`, for `n` colors `i`, be sets in a real space of
  dimension `k - 1` such that `0 ∈ conv ⋃ X i`, `i ∈ I`, for every set `I` of `n - k + 1` colors.
  Then there are distinct colors `π 0, …, π (k - 1)` and points `x j ∈ X (π j)` with
  `0 ∈ conv {x 0, …, x (k - 1)}`.

For `n = k` this is the colorful Carathéodory theorem of I. Bárány. The statement is Theorem 1.11
of D. McGinnis and S. Zerbib, *A sparse colorful polytopal KKM theorem*, arXiv:2112.14421, where it
is attributed to A. F. Holmsen and to P. Soberón. In this module it is Carathéodory's theorem for
selection structures (`SelectionStructures.IsSelectionStructure.exists_zero_mem_convexHull`) for the
uniform matroid of rank `k`: this theorem gives a set of at most `k` colors, and since at most
`n - k` of the sets `X i` are empty, it can be enlarged to `k` colors.
-/

@[expose] public section

open Module Set

namespace TopComb.SparseKomiya

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ}

/-- **The sparse colorful Carathéodory theorem** (A. F. Holmsen; P. Soberón; Theorem 1.11 of
arXiv:2112.14421). Let `E` be a real normed space of dimension `k - 1`, and let `X i ⊆ E` be sets,
for `n ≥ k - 1` colors `i`, such that `0` lies in the convex hull of `⋃ i ∈ I, X i` for every set
`I` of `n - k + 1` colors. Then there are distinct colors `π 0, …, π (k - 1)` and points
`x j ∈ X (π j)` such that `0` lies in the convex hull of the points `x j`. The sets `X i` need not
be finite. For `n = k - 1` the hypothesis does not hold, since `I = ∅` has `n - k + 1` elements. -/
theorem exists_injective_zero_mem_convexHull (hE : finrank ℝ E + 1 = k) {X : ι → Set E}
    (hX : ∀ I : Finset ι, I.card + k = Fintype.card ι + 1 →
      (0 : E) ∈ convexHull ℝ (⋃ i ∈ I, X i)) (hk : k ≤ Fintype.card ι + 1) :
    ∃ (π : Fin k → ι) (x : Fin k → E), Function.Injective π ∧ (∀ j, x j ∈ X (π j)) ∧
      (0 : E) ∈ convexHull ℝ (range x) := by
  classical
  -- there are at least `k` colors
  have hk' : k ≤ Fintype.card ι := by
    by_contra hlt
    simpa using hX ∅ (by rw [Finset.card_empty]; omega)
  subst hE
  have hr : finrank ℝ E + 1 ≤ Nat.card ι := by rwa [Nat.card_eq_fintype_card]
  -- reduction to finite sets
  have hfin : ∀ I : Finset ι, ∃ S : Finset E, I.card + (finrank ℝ E + 1) = Fintype.card ι + 1 →
      (S : Set E) ⊆ ⋃ i ∈ I, X i ∧ (0 : E) ∈ convexHull ℝ (S : Set E) := fun I => by
    by_cases hI : I.card + (finrank ℝ E + 1) = Fintype.card ι + 1
    · have := hX I hI
      rw [convexHull_eq_union_convexHull_finite_subsets] at this
      obtain ⟨S, hS, h0⟩ := mem_iUnion₂.1 this
      exact ⟨S, fun _ => ⟨hS, h0⟩⟩
    · exact ⟨∅, fun h => absurd h hI⟩
  choose S hS using hfin
  let Y : ι → Set E := fun i => X i ∩ (Finset.univ.biUnion S : Finset E)
  have hYX : ∀ i, Y i ⊆ X i := fun i => inter_subset_left
  have hY : ∀ I : Finset ι, Fintype.card ι ≤ I.card + finrank ℝ E →
      (0 : E) ∈ convexHull ℝ (⋃ i ∈ I, Y i) := fun I hI => by
    obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := I)
      (n := Fintype.card ι - finrank ℝ E) (by omega)
    obtain ⟨h1, h2⟩ := hS J (by omega)
    refine convexHull_mono (fun z hz => ?_) h2
    obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.1 (h1 hz)
    exact mem_iUnion₂.2 ⟨i, hJ hi, hz', Finset.mem_coe.2
      (Finset.mem_biUnion.2 ⟨J, Finset.mem_univ _, hz⟩)⟩
  -- the theorem for the uniform matroid
  let M := MatroidGeometry.uniformMatroid ι (finrank ℝ E + 1) hr
  obtain ⟨I, hIK, x, hxI, h0⟩ := (SelectionStructures.isSelectionStructure_matroidComplex M
    (d := finrank ℝ E) MatroidGeometry.eRank_uniformMatroid.ge).exists_zero_mem_convexHull
    (X := Y) (fun i => (Finset.finite_toSet _).inter_of_right _) fun W' hW' => by
      refine hY W' ?_
      by_contra hlt
      refine hW' ?_
      obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := W'ᶜ) (n := finrank ℝ E + 1)
        (by rw [Finset.card_compl]; omega)
      have h1 := (MatroidGeometry.indep_uniformMatroid (hr := hr) (I := (J : Set ι))).2
        (by rw [ncard_coe_finset, hJc])
      have h2 := h1.eRk_eq_encard ▸ M.eRk_mono (Finset.coe_subset.2 hJ)
      rw [encard_coe_eq_coe_finsetCard, hJc] at h2
      exact h2
  have hIc : I.card ≤ finrank ℝ E + 1 := by
    have := (mem_matroidComplex.1 (PreAbstractSimplicialComplex.mem_skeleton.1 hIK).1).2
    rw [MatroidGeometry.indep_uniformMatroid, ncard_coe_finset] at this
    exact this
  -- enlargement of `I` by colors with nonempty sets
  let U : Finset ι := Finset.univ.filter fun i => (Y i).Nonempty
  have hU : finrank ℝ E + 1 ≤ U.card := by
    by_contra hlt
    have h1 := hY Uᶜ (by rw [Finset.card_compl]; omega)
    have h2 : ⋃ i ∈ Uᶜ, Y i = ∅ := by
      simp only [iUnion_eq_empty]
      intro i hi
      simpa [U, not_nonempty_iff_eq_empty] using hi
    rw [h2, convexHull_empty] at h1
    exact h1
  have hIU : I ⊆ U := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, _, hxI i hi⟩
  obtain ⟨B, hIB, hBU, hBc⟩ := Finset.exists_subsuperset_card_eq hIU hIc hU
  have hz : ∀ i, ∃ z : E, (i ∈ I → z = x i) ∧ (i ∈ B → z ∈ X i) := fun i => by
    by_cases hi : i ∈ I
    · exact ⟨x i, fun _ => rfl, fun _ => hYX i (hxI i hi)⟩
    · by_cases hB : i ∈ B
      · obtain ⟨z, hz⟩ := (Finset.mem_filter.1 (hBU hB)).2
        exact ⟨z, fun h => absurd h hi, fun _ => hYX i hz⟩
      · exact ⟨0, fun h => absurd h hi, fun h => absurd h hB⟩
  choose z hzI hzB using hz
  let e := (B.equivFinOfCardEq hBc).symm
  refine ⟨fun j => e j, fun j => z (e j), Subtype.val_injective.comp e.injective,
    fun j => hzB _ (e j).2, convexHull_mono ?_ h0⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨e.symm ⟨i, hIB hi⟩, by simpa using hzI i hi⟩

end TopComb.SparseKomiya

module

public import TopComb.TropicalConvexity.Hull
public import Mathlib.Data.Set.Card

/-!
# Tropical support complexes

The tropical support complex of points `V e`, `e ∈ E`, consists of the sets `σ ⊆ E` such that `0` is
not in the tropical convex hull of the points `V e`, `e ∈ σ`. In contrast to the support complexes
of vectors, there are no restrictions on these complexes:

* `exists_tropicalSupportComplex_eq`: **every simplicial complex with `m` facets is the tropical
  support complex of points with `m` coordinates.**
* `exists_tropicalSupportComplex_eq_iff`: a simplicial complex with `m` facets is the tropical
  support complex of points with `m - 1` coordinates if and only if no element is in all facets,
  that is, if the complex is not a cone.

By the tropical Farkas lemma the maximal simplices of a tropical support complex are among the sets
of the elements that are not adjacent to a given sector in the covector graph.

A simplicial complex is a set of subsets of `E` that is closed under taking subsets and contains the
empty set.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262.
-/

@[expose] public section

open Set

namespace TopComb.TropicalConvexity

variable {ι E : Type*} {V : E → ι → WithBot ℝ} {σ : Set E} {Δ : Set (Set E)}

/-- **The tropical support complex** of points `V e`: the sets `σ` of indices such that `0` is not
in the tropical convex hull of `V(σ)`. -/
def tropicalSupportComplex (V : E → ι → WithBot ℝ) : Set (Set E) :=
  {σ | 0 ∉ tropicalConvexHull (V '' σ)}

/-- The tropical support complex consists of the sets that do not have all sectors as neighbors in
the covector graph (Section 2.4 of arXiv:1912.11262). -/
theorem mem_tropicalSupportComplex_iff [Finite ι] :
    σ ∈ tropicalSupportComplex V ↔ ⋃ e ∈ σ, sectorIndices 0 (V e) ≠ univ := by
  rw [tropicalSupportComplex, mem_ofPred_eq, zero_mem_tropicalConvexHull_iff, ne_eq,
    eq_univ_iff_forall]
  simp only [exists_mem_image, mem_iUnion₂, exists_prop]

private theorem mem_tropicalSupportComplex_iff_exists [Finite ι] :
    σ ∈ tropicalSupportComplex V ↔ ∃ i, σ ⊆ {e | i ∉ sectorIndices 0 (V e)} := by
  rw [mem_tropicalSupportComplex_iff, ne_univ_iff_exists_notMem]
  simp only [mem_iUnion₂, exists_prop, not_exists, not_and]
  rfl

theorem isLowerSet_tropicalSupportComplex (V : E → ι → WithBot ℝ) :
    IsLowerSet (tropicalSupportComplex V) :=
  fun _ _ h hσ h0 => hσ (tropicalConvexHull_mono (image_mono h) h0)

/-- If every element is outside some set `T i`, then the subsets of the sets `T i` form a tropical
support complex. -/
private theorem exists_tropicalSupportComplex_eq_of_forall [Finite ι] (T : Option ι → Set E)
    (hT : ∀ e, ∃ i, e ∉ T i) :
    ∃ V : E → ι → WithBot ℝ, tropicalSupportComplex V = {σ | ∃ i, σ ⊆ T i} := by
  choose V hV using fun e => exists_sectorIndices_zero_eq (N := {i | e ∉ T i}) (hT e)
  refine ⟨V, ?_⟩
  ext σ
  simp only [mem_tropicalSupportComplex_iff_exists, hV, mem_ofPred_eq, not_not]
  rfl

private theorem mem_iff_exists_maximal [Finite E] (hΔ : IsLowerSet Δ) :
    σ ∈ Δ ↔ ∃ τ, Maximal (· ∈ Δ) τ ∧ σ ⊆ τ := by
  constructor
  · intro h
    obtain ⟨τ, hτ, hm⟩ := (toFinite Δ).exists_le_maximal h
    exact ⟨τ, hm, hτ⟩
  · rintro ⟨τ, hτ, h⟩
    exact hΔ h hτ.prop

/-- **Every simplicial complex with `m` facets is a tropical support complex of points with `m`
coordinates** (Proposition 2.12 of arXiv:1912.11262, there with `m - 1` coordinates; see
`exists_tropicalSupportComplex_eq_iff`). -/
theorem exists_tropicalSupportComplex_eq [Fintype ι] [Finite E] (hΔ : IsLowerSet Δ)
    (hne : Δ.Nonempty) (hm : {σ | Maximal (· ∈ Δ) σ}.ncard = Fintype.card ι) :
    ∃ V : E → ι → WithBot ℝ, tropicalSupportComplex V = Δ := by
  have := Fintype.ofFinite {σ | Maximal (· ∈ Δ) σ}
  obtain ⟨f⟩ : Nonempty (ι ≃ {σ | Maximal (· ∈ Δ) σ}) := by
    rw [← Fintype.card_eq, ← hm, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  obtain ⟨V, hV⟩ := exists_tropicalSupportComplex_eq_of_forall
    (fun i : Option ι => i.elim ∅ fun i => (f i : Set E)) fun e => ⟨none, notMem_empty e⟩
  refine ⟨V, hV.trans ?_⟩
  ext σ
  rw [mem_iff_exists_maximal hΔ]
  constructor
  · rintro ⟨_ | i, hi⟩
    · obtain ⟨τ, hτ⟩ := hne
      obtain ⟨τ', hτ', -⟩ := (mem_iff_exists_maximal hΔ).1 hτ
      exact ⟨τ', hτ', hi.trans (empty_subset _)⟩
    · exact ⟨_, (f i).2, hi⟩
  · rintro ⟨τ, hτ, h⟩
    refine ⟨some (f.symm ⟨τ, hτ⟩), ?_⟩
    simpa using h

/-- **Tropical support complexes of points with `m - 1` coordinates** (Proposition 2.12 of
arXiv:1912.11262). A simplicial complex with `m ≥ 1` facets is the tropical support complex of
points with `m - 1` coordinates if and only if no element is contained in all facets. -/
theorem exists_tropicalSupportComplex_eq_iff [Fintype ι] [Finite E] (hΔ : IsLowerSet Δ)
    (hm : {σ | Maximal (· ∈ Δ) σ}.ncard = Fintype.card ι + 1) :
    (∃ V : E → ι → WithBot ℝ, tropicalSupportComplex V = Δ) ↔
      ⋂₀ {σ | Maximal (· ∈ Δ) σ} = ∅ := by
  have := Fintype.ofFinite {σ | Maximal (· ∈ Δ) σ}
  have hcard : Fintype.card (Option ι) = Fintype.card {σ | Maximal (· ∈ Δ) σ} := by
    rw [Fintype.card_option, ← hm, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨V, hV⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    let T : Option ι → Set E := fun i => {e | i ∉ sectorIndices 0 (V e)}
    have hT : ∀ i, T i ∈ Δ := fun i =>
      hV ▸ mem_tropicalSupportComplex_iff_exists.2 ⟨i, Subset.rfl⟩
    -- every facet is one of the sets `T i`
    have h1 : ∀ F : {σ | Maximal (· ∈ Δ) σ}, ∃ i, T i = F := fun F => by
      have hF : (F : Set E) ∈ tropicalSupportComplex V := by
        rw [hV]
        exact F.2.prop
      obtain ⟨i, hi⟩ := mem_tropicalSupportComplex_iff_exists.1 hF
      exact ⟨i, (F.2.eq_of_subset (hT i) hi).symm⟩
    choose f hf using h1
    have hinj : f.Injective := fun F G h => Subtype.ext (by rw [← hf F, ← hf G, h])
    have hbij := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard.symm⟩
    obtain ⟨i, hi⟩ := sectorIndices_zero_nonempty (V e)
    obtain ⟨F, rfl⟩ := hbij.surjective i
    have h2 : e ∈ T (f F) := hf F ▸ he F F.2
    exact h2 hi
  · intro h
    obtain ⟨f⟩ := Fintype.card_eq.1 hcard
    obtain ⟨V, hV⟩ := exists_tropicalSupportComplex_eq_of_forall
      (fun i : Option ι => (f i : Set E)) fun e => by
        by_contra! hcon
        refine (eq_empty_iff_forall_notMem.1 h) e fun F hF => ?_
        simpa using hcon (f.symm ⟨F, hF⟩)
    refine ⟨V, hV.trans ?_⟩
    ext σ
    rw [mem_iff_exists_maximal hΔ]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, (f i).2, hi⟩
    · rintro ⟨τ, hτ, hs⟩
      exact ⟨f.symm ⟨τ, hτ⟩, by simpa using hs⟩

end TopComb.TropicalConvexity

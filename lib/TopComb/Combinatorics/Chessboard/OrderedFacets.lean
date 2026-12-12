module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Shellings indexed by finite ordered types

The finite exchange criterion underlying Theorem 3.1 of arXiv:1702.05466 can be checked on
any finite linearly ordered family of facets. An increasing enumeration transfers the
criterion to the `Fin`-indexed definition of shellability. An injective ordered key gives
the same criterion without requiring an order on the facet type in advance.
-/

namespace TopComb

open PreAbstractSimplicialComplex

/-- The finite facet exchange criterion for shellability, as used in Theorem 3.1 of
arXiv:1702.05466, with the facets indexed by an arbitrary finite linear order. -/
theorem isShellable_of_ordered_facets
    {α ι : Type*} [Finite α] [LinearOrder α] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (F : α → Finset ι)
    (hcard : ∀ a, (F a).card = d + 1)
    (hfaces : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ a, σ ⊆ F a)
    (hex : ∀ a b, a < b →
      ∃ c < b, ∃ x ∈ F b \ F a, F c ∩ F b = (F b).erase x) :
    K.IsShellable d := by
  classical
  let := Fintype.ofFinite α
  let e := Fintype.orderIsoFinOfCardEq α rfl
  refine isShellable_iff.mpr ⟨Fintype.card α, fun i ↦ F (e i), ?_, ?_⟩
  · refine isShellingOrder_iff_finset.mpr ⟨fun i ↦ hcard (e i), ?_⟩
    intro i j hij
    obtain ⟨c, hcb, x, hx, hcx⟩ := hex (e i) (e j) (e.strictMono hij)
    refine ⟨e.symm c, x, ?_, (Finset.mem_sdiff.mp hx).1, ?_, ?_⟩
    · simpa using e.symm.strictMono hcb
    · rw [e.apply_symm_apply, hcx]
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hy).2⟩
      intro hyx
      exact (Finset.mem_sdiff.mp hx).2 (hyx ▸ (Finset.mem_inter.mp hy).1)
    · simpa using hcx
  · refine SetLike.ext fun σ ↦ ?_
    rw [hfaces, mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, a, ha⟩
      exact ⟨hne, e.symm a, by simpa using ha⟩
    · rintro ⟨hne, i, hi⟩
      exact ⟨hne, e i, hi⟩

/-- The finite facet exchange criterion for Theorem 3.1 of arXiv:1702.05466, with the
ordering specified by an injective key in a linear order. -/
theorem isShellable_of_keyed_facets
    {α β ι : Type*} [Finite α] [LinearOrder β] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (F : α → Finset ι) (key : α → β) (hkey : Function.Injective key)
    (hcard : ∀ a, (F a).card = d + 1)
    (hfaces : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ a, σ ⊆ F a)
    (hex : ∀ a b, key a < key b →
      ∃ c, key c < key b ∧ ∃ x ∈ F b \ F a, F c ∩ F b = (F b).erase x) :
    K.IsShellable d := by
  let := LinearOrder.lift' key hkey
  exact isShellable_of_ordered_facets F hcard hfaces hex

end TopComb

module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Order.Preorder.Finite
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Families of sets that are shelled by the colexicographic order

Let `𝒢` be a finite family of sets with `d + 1` elements in a linearly ordered set. Suppose that for
`G ∈ 𝒢` and `x ∈ G`, if some `y < x` is not in `G`, then some set `G \ {x} ∪ {z}` with `z < x` and
`z ∉ G` is in `𝒢`. Then the colexicographic order of `𝒢` is a shelling, and the restriction set of
`G` consists of the elements `x ∈ G` such that some `y < x` is not in `G`.

* `TopComb.Shelling.exists_colex_enumeration`: the enumeration of a finite family in this order.
* `TopComb.Shelling.isShellingOrder_of_strictMono_toColex`: the shelling.
* `TopComb.Shelling.mem_restrictionSet_iff_of_strictMono_toColex`: the restriction sets.
* `TopComb.Shelling.maximal_mem_ofFacets_iff`: the facets of a complex with facets of the same
  dimension.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Shelling

/-- If the sets `F i` have the same number `d + 1` of elements, they are the maximal faces of the
complex `ofFacets F`. -/
theorem maximal_mem_ofFacets_iff {ι : Type*} {d m : ℕ} {F : Fin m → Finset ι}
    (hF : ∀ i, (F i).card = d + 1) {σ : Finset ι} :
    Maximal (· ∈ ofFacets F) σ ↔ ∃ i, F i = σ := by
  have hmem : ∀ i, F i ∈ ofFacets F := fun i =>
    mem_ofFacets_iff.2 ⟨card_pos.1 (by rw [hF i]; exact Nat.succ_pos d), i, Subset.rfl⟩
  constructor
  · intro h
    obtain ⟨-, i, hi⟩ := mem_ofFacets_iff.1 h.prop
    exact ⟨i, (h.eq_of_le (hmem i) hi).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨hmem i, fun τ hτ hle => ?_⟩
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 hτ
    have h1 : F i = F j := eq_of_subset_of_card_le (hle.trans hj) (by rw [hF i, hF j])
    exact hj.trans h1.ge

variable {α : Type*} [LinearOrder α]

/-- The members of a finite family of finite sets in the colexicographic order. -/
theorem exists_colex_enumeration (𝒢 : Finset (Finset α)) {n : ℕ} (hn : 𝒢.card = n) :
    ∃ F : Fin n → Finset α, StrictMono (fun i => toColex (F i)) ∧
      ∀ G, G ∈ 𝒢 ↔ ∃ i, F i = G := by
  classical
  let S : Finset (Colex (Finset α)) := 𝒢.map toColex.toEmbedding
  have hS : S.card = n := (card_map _).trans hn
  refine ⟨fun i => ofColex (S.orderEmbOfFin hS i), fun i j hij => ?_, fun G => ?_⟩
  · exact (S.orderEmbOfFin hS).strictMono hij
  · have h1 : G ∈ 𝒢 ↔ toColex G ∈ S := by simp [S]
    rw [h1, ← mem_coe, ← range_orderEmbOfFin S hS, Set.mem_range]
    exact exists_congr fun i => ⟨fun h => congrArg ofColex h, fun h => congrArg toColex h⟩

variable {d m : ℕ} {F : Fin m → Finset α}

/-- An earlier set in the colexicographic order omits an element `x` of a later one such that some
`y < x` is not in the later one. -/
private theorem exists_notMem (hF : StrictMono fun i => toColex (F i))
    (hc : ∀ i, (F i).card = d + 1) {i j : Fin m} (hij : i < j) :
    ∃ x ∈ F j, x ∉ F i ∧ ∃ y < x, y ∉ F j := by
  obtain ⟨x, hx, hxi, h⟩ := Colex.toColex_lt_toColex_iff_exists_forall_lt.1 (hF hij)
  refine ⟨x, hx, hxi, ?_⟩
  obtain ⟨y, hy⟩ : (F i \ F j).Nonempty := by
    rw [sdiff_nonempty]
    intro hsub
    rw [eq_of_subset_of_card_le hsub (by rw [hc, hc])] at hxi
    exact hxi hx
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
  exact ⟨y, h y h1 h2, h2⟩

private theorem toColex_insert_erase_lt {G : Finset α} {x z : α} (hx : x ∈ G) (hz : z < x)
    (hzG : z ∉ G) : toColex (insert z (G.erase x)) < toColex G := by
  refine Colex.toColex_lt_toColex_iff_exists_forall_lt.2 ⟨x, hx, fun h => ?_, fun b hb hbG => ?_⟩
  · rcases mem_insert.1 h with rfl | h
    · exact lt_irrefl _ hz
    · exact notMem_erase x G h
  · rcases mem_insert.1 hb with rfl | hb
    · exact hz
    · exact absurd (mem_of_mem_erase hb) hbG

section

variable (hF : StrictMono fun i => toColex (F i)) (hc : ∀ i, (F i).card = d + 1)
  (h : ∀ i, ∀ x ∈ F i, ∀ y < x, y ∉ F i → ∃ z < x, z ∉ F i ∧ ∃ j, F j = insert z ((F i).erase x))
include hF h

omit h in
private theorem lt_of_eq_insert {i j : Fin m} {x z : α} (hx : x ∈ F i) (hz : z < x)
    (hzi : z ∉ F i) (hj : F j = insert z ((F i).erase x)) : j < i := by
  refine hF.lt_iff_lt.1 ?_
  rw [hj]
  exact toColex_insert_erase_lt hx hz hzi

include hc

/-- **Shellings by the colexicographic order.** If one can always replace an element `x` of a set
`G` of the family by some smaller element that is not in `G`, unless `G` contains all smaller
elements, then the colexicographic order is a shelling. -/
theorem isShellingOrder_of_strictMono_toColex : IsShellingOrder d F := by
  refine isShellingOrder_iff_finset.2 ⟨hc, fun i j hij => ?_⟩
  obtain ⟨x, hx, hxi, y, hy, hyj⟩ := exists_notMem hF hc hij
  obtain ⟨z, hz, hzj, l, hl⟩ := h j x hx y hy hyj
  have h1 : F l ∩ F j = (F j).erase x := by
    ext w
    rw [hl, mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | h2, h3⟩
      · exact absurd h3 hzj
      · exact h2
    · exact fun h2 => ⟨.inr h2, h2.2⟩
  refine ⟨l, x, lt_of_eq_insert hF hx hz hzj hl, hx, ?_, h1⟩
  rw [h1]
  intro w hw
  obtain ⟨h2, h3⟩ := mem_inter.1 hw
  exact mem_erase.2 ⟨fun h4 => hxi (h4 ▸ h2), h3⟩

/-- **The restriction sets** of the shelling by the colexicographic order: they consist of the
elements that have a gap below them. -/
theorem mem_restrictionSet_iff_of_strictMono_toColex {j : Fin m} {x : α} :
    x ∈ restrictionSet F j ↔ x ∈ F j ∧ ∃ y < x, y ∉ F j := by
  rw [mem_restrictionSet_iff_erase_subset]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨i, hij, hi⟩
    obtain ⟨w, hw, hwi, hy⟩ := exists_notMem hF hc hij
    have : w = x := by
      by_contra hne
      exact hwi (hi (mem_erase.2 ⟨hne, hw⟩))
    exact this ▸ hy
  · rintro ⟨y, hy, hyj⟩
    obtain ⟨z, hz, hzj, l, hl⟩ := h j x hx y hy hyj
    exact ⟨l, lt_of_eq_insert hF hx hz hzj hl, hl ▸ subset_insert _ _⟩

end

end TopComb.Shelling

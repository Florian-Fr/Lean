module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# The isolated pentagon incidence pattern

Join a fixed face C of cardinality d-2 to the five edges and five consecutive
triples of a cyclically indexed pentagon. This gives five distinguished ridges
and five distinguished d-facets. Each of the latter contains exactly its two
neighboring distinguished ridges. Any other d-facet incident to a distinguished
ridge is forbidden. The forbidden families at distinct ridges are disjoint,
and their total cardinality is exactly 5(n-d-2).

This file proves the finite combinatorics only, not the probability or arithmetic
rank consequences of isolating this pattern.
-/

noncomputable section

open Finset
open scoped Classical

namespace TopComb.RandomGraph

/-- Two consecutive pentagon indices. -/
def pentagonPair (i : Fin 5) : Finset (Fin 5) := {i,i+1}

/-- Three consecutive pentagon indices. -/
def pentagonTriple (i : Fin 5) : Finset (Fin 5) := {i,i+1,i+2}

/-- The four indices forbidden for an extra coface vertex of ridge i. -/
def pentagonQuad (i : Fin 5) : Finset (Fin 5) := {i,i+1,i+2,i+4}

theorem card_pentagonPair (i : Fin 5) : (pentagonPair i).card = 2 := by
  have h : ∀ j : Fin 5, (pentagonPair j).card = 2 := by decide
  exact h i

theorem card_pentagonTriple (i : Fin 5) : (pentagonTriple i).card = 3 := by
  have h : ∀ j : Fin 5, (pentagonTriple j).card = 3 := by decide
  exact h i

theorem card_pentagonQuad (i : Fin 5) : (pentagonQuad i).card = 4 := by
  have h : ∀ j : Fin 5, (pentagonQuad j).card = 4 := by decide
  exact h i

theorem pentagonPair_injective : Function.Injective pentagonPair := by decide

theorem pentagonTriple_injective : Function.Injective pentagonTriple := by decide

theorem pentagonPair_subset_triple (i j : Fin 5) :
    pentagonPair i ⊆ pentagonTriple j ↔ i = j ∨ i = j+1 := by
  have h : ∀ i j : Fin 5, pentagonPair i ⊆ pentagonTriple j ↔ i = j ∨ i = j+1 := by decide
  exact h i j

theorem pentagon_adjacent_pair_union (i : Fin 5) :
    pentagonPair i ∪ pentagonPair (i+1) = pentagonTriple i := by
  have h : ∀ i : Fin 5, pentagonPair i ∪ pentagonPair (i+1) = pentagonTriple i := by decide
  exact h i

theorem card_pentagon_nonadjacent_pair_union {i j : Fin 5}
    (hne : i ≠ j) (hij : j ≠ i+1) (hji : i ≠ j+1) :
    (pentagonPair i ∪ pentagonPair j).card = 4 := by
  have h : ∀ i j : Fin 5, i ≠ j → j ≠ i+1 → i ≠ j+1 →
      (pentagonPair i ∪ pentagonPair j).card = 4 := by decide
  exact h i j hne hij hji

private theorem pentagon_triple_succ (i : Fin 5) :
    pentagonTriple i = insert (i+2) (pentagonPair i) := by
  have h : ∀ i : Fin 5, pentagonTriple i = insert (i+2) (pentagonPair i) := by decide
  exact h i

private theorem pentagon_triple_prev (i : Fin 5) :
    pentagonTriple (i+4) = insert (i+4) (pentagonPair i) := by
  have h : ∀ i : Fin 5, pentagonTriple (i+4) = insert (i+4) (pentagonPair i) := by decide
  exact h i

private theorem pentagon_quad_insert (i : Fin 5) :
    pentagonQuad i = insert (i+2) (insert (i+4) (pentagonPair i)) := by
  have h : ∀ i : Fin 5, pentagonQuad i = insert (i+2) (insert (i+4) (pentagonPair i)) := by decide
  exact h i

private theorem pentagon_prev_eq {i j : Fin 5} (h : i = j+1) : j = i+4 := by
  have hh : ∀ i j : Fin 5, i = j+1 → j = i+4 := by decide
  exact hh i j h

private theorem pentagon_extra_not_mem_pair (i : Fin 5) :
    i+2 ∉ pentagonPair i ∧ i+4 ∉ pentagonPair i := by
  have h : ∀ i : Fin 5, i+2 ∉ pentagonPair i ∧ i+4 ∉ pentagonPair i := by decide
  exact h i

variable {V : Type*} [DecidableEq V]

/-- Adjoin to C an indexed collection of cyclic vertices. -/
def pentagonJoin (C : Finset V) (v : Fin 5 → V) (I : Finset (Fin 5)) : Finset V :=
  C ∪ I.image v

/-- The distinguished ridge with cyclic index i. -/
def pentagonRidge (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : Finset V :=
  pentagonJoin C v (pentagonPair i)

/-- The distinguished d-facet with cyclic index i. -/
def pentagonFacet (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : Finset V :=
  pentagonJoin C v (pentagonTriple i)

variable {C : Finset V} {v : Fin 5 → V}

/-- Disjointness from C and injectivity preserve the combinatorics of index subsets. -/
theorem pentagonJoin_subset_iff (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (I J : Finset (Fin 5)) :
    pentagonJoin C v I ⊆ pentagonJoin C v J ↔ I ⊆ J := by
  constructor
  · intro h i hi
    have hm := h (mem_union_right C (mem_image_of_mem v hi))
    rcases mem_union.1 hm with hci | hiJ
    · exact (hC i hci).elim
    · obtain ⟨j,hj,hij⟩ := mem_image.1 hiJ
      exact (hv hij) ▸ hj
  · intro h x hx
    rcases mem_union.1 hx with hc | hi
    · exact mem_union_left _ hc
    · obtain ⟨j,hj,hjx⟩ := mem_image.1 hi
      rw [← hjx]
      exact mem_union_right _ (mem_image_of_mem v (h hj))

/-- Cardinality of a color-index subset joined to C. -/
theorem card_pentagonJoin (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (I : Finset (Fin 5)) :
    (pentagonJoin C v I).card = C.card+I.card := by
  unfold pentagonJoin
  rw [card_union_of_disjoint,card_image_of_injective _ hv]
  exact disjoint_left.2 fun x hx hx' => by
    obtain ⟨i,_,rfl⟩ := mem_image.1 hx'
    exact hC i hx

theorem pentagonJoin_union (I J : Finset (Fin 5)) :
    pentagonJoin C v I ∪ pentagonJoin C v J = pentagonJoin C v (I∪J) := by
  simp only [pentagonJoin,image_union]
  ext x
  simp only [mem_union]
  tauto

theorem card_pentagonRidge (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    (pentagonRidge C v i).card = C.card+2 := by
  rw [pentagonRidge,card_pentagonJoin hv hC,card_pentagonPair]

theorem card_pentagonFacet (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    (pentagonFacet C v i).card = C.card+3 := by
  rw [pentagonFacet,card_pentagonJoin hv hC,card_pentagonTriple]

theorem pentagonRidge_injective (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) :
    Function.Injective (pentagonRidge C v) := by
  intro i j h
  apply pentagonPair_injective
  exact subset_antisymm ((pentagonJoin_subset_iff hv hC _ _).1 h.le)
    ((pentagonJoin_subset_iff hv hC _ _).1 h.ge)

theorem pentagonFacet_injective (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) :
    Function.Injective (pentagonFacet C v) := by
  intro i j h
  apply pentagonTriple_injective
  exact subset_antisymm ((pentagonJoin_subset_iff hv hC _ _).1 h.le)
    ((pentagonJoin_subset_iff hv hC _ _).1 h.ge)

/-- Exactly the two neighboring distinguished ridges lie in a distinguished facet. -/
theorem pentagonRidge_subset_facet_iff (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (i j : Fin 5) : pentagonRidge C v i ⊆ pentagonFacet C v j ↔ i = j ∨ i = j+1 :=
  (pentagonJoin_subset_iff hv hC _ _).trans (pentagonPair_subset_triple i j)

theorem pentagon_adjacent_ridge_union (i : Fin 5) :
    pentagonRidge C v i ∪ pentagonRidge C v (i+1) = pentagonFacet C v i := by
  rw [pentagonRidge,pentagonRidge,pentagonJoin_union,pentagon_adjacent_pair_union]
  rfl

/-- Adjacent distinguished ridges have only their designated d-dimensional coface. -/
theorem pentagon_common_adjacent_coface (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (i : Fin 5) {U : Finset V} (hU : U.card = C.card+3)
    (h1 : pentagonRidge C v i ⊆ U) (h2 : pentagonRidge C v (i+1) ⊆ U) :
    U = pentagonFacet C v i := by
  have hs := union_subset h1 h2
  rw [pentagon_adjacent_ridge_union] at hs
  exact (eq_of_subset_of_card_le hs (by rw [hU,card_pentagonFacet hv hC])).symm

/-- Nonadjacent distinct distinguished ridges have no common d-dimensional coface. -/
theorem pentagon_no_common_nonadjacent_coface (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) {i j : Fin 5} (hne : i ≠ j) (hij : j ≠ i+1) (hji : i ≠ j+1)
    {U : Finset V} (hU : U.card = C.card+3)
    (h1 : pentagonRidge C v i ⊆ U) (h2 : pentagonRidge C v j ⊆ U) : False := by
  have h := card_mono (union_subset h1 h2)
  rw [pentagonRidge,pentagonRidge,pentagonJoin_union,card_pentagonJoin hv hC,
    card_pentagon_nonadjacent_pair_union hne hij hji,hU] at h
  omega

/-- Any nonempty collection of k distinguished ridges uses at least k+|C|
vertices. This is the overlap bound needed when counting embeddings. -/
theorem card_pentagon_ridge_biUnion_le_lower (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (I : Finset (Fin 5)) (hI : I.Nonempty) :
    C.card+I.card ≤ (I.biUnion (pentagonRidge C v)).card := by
  rw [← card_pentagonJoin hv hC I]
  apply card_mono
  intro x hx
  rcases mem_union.1 hx with hxc | hxi
  · obtain ⟨i,hi⟩ := hI
    exact mem_biUnion.2 ⟨i,hi,mem_union_left _ hxc⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.1 hxi
    exact mem_biUnion.2 ⟨i,hi,mem_union_right _ (mem_image_of_mem v (by simp [pentagonPair]))⟩

/-- The same overlap bound for any nonempty collection of distinguished facets.
In fact, the cyclic triples cover at least min(5,k+2) cyclic vertices. -/
theorem card_pentagon_facet_biUnion_lower (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (I : Finset (Fin 5)) (hI : I.Nonempty) :
    C.card+min 5 (I.card+2) ≤ (I.biUnion (pentagonFacet C v)).card := by
  have he : I.biUnion (pentagonFacet C v) = pentagonJoin C v (I.biUnion pentagonTriple) := by
    ext x
    simp only [pentagonFacet,pentagonJoin,mem_biUnion,mem_union,mem_image]
    constructor
    · rintro ⟨i,hi,hxc | ⟨j,hj,rfl⟩⟩
      · exact Or.inl hxc
      · right
        exact ⟨j,⟨i,hi,hj⟩,rfl⟩
    · rintro (hxc | ⟨j,⟨i,hi,hj⟩,rfl⟩)
      · obtain ⟨i,hi⟩ := hI
        exact ⟨i,hi,Or.inl hxc⟩
      · exact ⟨i,hi,Or.inr ⟨j,hj,rfl⟩⟩
  rw [he,card_pentagonJoin hv hC]
  have hh : ∀ I : Finset (Fin 5), I.Nonempty →
      min 5 (I.card+2) ≤ (I.biUnion pentagonTriple).card := by decide
  exact Nat.add_le_add_left (hh I hI) _

/-- In particular, k distinguished facets have at least k+|C| vertices in their union. -/
theorem card_pentagon_facet_biUnion_le_lower (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (I : Finset (Fin 5)) (hI : I.Nonempty) :
    C.card+I.card ≤ (I.biUnion (pentagonFacet C v)).card := by
  have hcard : I.card ≤ 5 := by simpa using card_le_univ I
  exact (Nat.add_le_add_left (le_min hcard (by omega)) _).trans
    (card_pentagon_facet_biUnion_lower hv hC I hI)

section Forbidden

variable [Fintype V]

/-- All cofaces of the indicated ridge except for its two designated facets. -/
def pentagonForbiddenAt (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : Finset (Finset V) :=
  univ.filter fun U => U.card = C.card+3 ∧ pentagonRidge C v i ⊆ U ∧
    ∀ j, U ≠ pentagonFacet C v j

/-- The union of all forbidden d-facets. -/
def pentagonForbidden (C : Finset V) (v : Fin 5 → V) : Finset (Finset V) :=
  univ.biUnion (pentagonForbiddenAt C v)

/-- Membership in the total forbidden set is precisely incidence to at least one
distinguished ridge, with the five designated facets excluded. -/
theorem mem_pentagonForbidden {U : Finset V} : U ∈ pentagonForbidden C v ↔
    U.card = C.card+3 ∧ (∃ i, pentagonRidge C v i ⊆ U) ∧
      ∀ j, U ≠ pentagonFacet C v j := by
  simp only [pentagonForbidden,mem_biUnion,mem_univ,true_and,pentagonForbiddenAt,mem_filter]
  constructor
  · rintro ⟨i,⟨h1,h2,h3⟩⟩
    exact ⟨h1,⟨i,h2⟩,h3⟩
  · rintro ⟨h1,⟨i,h2⟩,h3⟩
    exact ⟨i,h1,h2,h3⟩

omit [Fintype V] in
/-- A designated facet is obtained by adjoining its third cyclic vertex. -/
theorem pentagonFacet_insert_next (i : Fin 5) :
    pentagonFacet C v i = insert (v (i+2)) (pentagonRidge C v i) := by
  unfold pentagonFacet pentagonRidge pentagonJoin
  rw [pentagon_triple_succ,image_insert,union_insert]

omit [Fintype V] in
/-- The other designated facet containing a ridge is obtained by adjoining
the preceding cyclic vertex. -/
theorem pentagonFacet_insert_prev (i : Fin 5) :
    pentagonFacet C v (i+4) = insert (v (i+4)) (pentagonRidge C v i) := by
  unfold pentagonFacet pentagonRidge pentagonJoin
  rw [pentagon_triple_prev,image_insert,union_insert]

omit [Fintype V] in
private theorem pentagonJoin_quad (i : Fin 5) :
    pentagonJoin C v (pentagonQuad i) =
      insert (v (i+2)) (insert (v (i+4)) (pentagonRidge C v i)) := by
  unfold pentagonRidge pentagonJoin
  rw [pentagon_quad_insert,image_insert,image_insert,union_insert,union_insert]

omit [Fintype V] in
private theorem extras_not_mem_ridge (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    v (i+2) ∉ pentagonRidge C v i ∧ v (i+4) ∉ pentagonRidge C v i := by
  have haux (j : Fin 5) (hj : j ∉ pentagonPair i) : v j ∉ pentagonRidge C v i := by
    intro h
    rcases mem_union.1 h with hc | hm
    · exact hC j hc
    · obtain ⟨k,hk,hkj⟩ := mem_image.1 hm
      exact hj (hv hkj ▸ hk)
  exact ⟨haux _ (pentagon_extra_not_mem_pair i).1,haux _ (pentagon_extra_not_mem_pair i).2⟩

/-- The forbidden cofaces at a ridge are parametrized by vertices outside
C and the four indicated cyclic vertices. -/
theorem pentagonForbiddenAt_eq_image (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (i : Fin 5) :
    pentagonForbiddenAt C v i =
      (univ \ pentagonJoin C v (pentagonQuad i)).image (fun w => insert w (pentagonRidge C v i)) := by
  classical
  ext U
  rw [pentagonForbiddenAt,mem_filter,mem_image]
  simp only [mem_univ,true_and]
  constructor
  · rintro ⟨hc,hs,hne⟩
    have hd : (U \ pentagonRidge C v i).card = 1 := by
      rw [card_sdiff_of_subset hs,hc,card_pentagonRidge hv hC]
      omega
    obtain ⟨w,hw⟩ := card_eq_one.mp hd
    have hws : w ∉ pentagonRidge C v i := by
      have : w ∈ U \ pentagonRidge C v i := by rw [hw]; simp
      exact (mem_sdiff.1 this).2
    have hUi : U = insert w (pentagonRidge C v i) := by
      rw [← sdiff_union_of_subset hs,hw,singleton_union]
    have h2 : w ≠ v (i+2) := fun h => hne i (by rw [hUi,h,← pentagonFacet_insert_next])
    have h4 : w ≠ v (i+4) := fun h => hne (i+4) (by rw [hUi,h,← pentagonFacet_insert_prev])
    refine ⟨w,?_,hUi.symm⟩
    rw [mem_sdiff,pentagonJoin_quad]
    exact ⟨mem_univ _,by simp [h2,h4,hws]⟩
  · rintro ⟨w,hw,rfl⟩
    rw [mem_sdiff,pentagonJoin_quad] at hw
    have hws : w ∉ pentagonRidge C v i := fun h => hw.2 (mem_insert_of_mem (mem_insert_of_mem h))
    have h2 : w ≠ v (i+2) := fun h => hw.2 (h ▸ mem_insert_self _ _)
    have h4 : w ≠ v (i+4) := fun h => hw.2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
    refine ⟨by rw [card_insert_of_notMem hws,card_pentagonRidge hv hC],subset_insert _ _,?_⟩
    intro j hj
    have hsub : pentagonRidge C v i ⊆ pentagonFacet C v j := hj ▸ subset_insert _ _
    rcases (pentagonRidge_subset_facet_iff hv hC i j).1 hsub with hij | hij
    · subst j
      rw [pentagonFacet_insert_next] at hj
      have hm : w ∈ insert (v (i+2)) (pentagonRidge C v i) := hj ▸ mem_insert_self _ _
      exact (mem_insert.1 hm).elim h2 hws
    · rw [pentagon_prev_eq hij,pentagonFacet_insert_prev] at hj
      have hm : w ∈ insert (v (i+4)) (pentagonRidge C v i) := hj ▸ mem_insert_self _ _
      exact (mem_insert.1 hm).elim h4 hws

/-- Each ridge has exactly n-|C|-4 forbidden cofaces. -/
theorem card_pentagonForbiddenAt (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    (pentagonForbiddenAt C v i).card = Fintype.card V-(C.card+4) := by
  rw [pentagonForbiddenAt_eq_image hv hC i,card_image_of_injOn]
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pentagonJoin hv hC,card_pentagonQuad]
  · intro w hw z hz he
    have hws : w ∉ pentagonRidge C v i := by
      have hw' := (mem_sdiff.1 (Finset.mem_coe.1 hw)).2
      rw [pentagonJoin_quad] at hw'
      exact fun h => hw' (mem_insert_of_mem (mem_insert_of_mem h))
    change insert w (pentagonRidge C v i) = insert z (pentagonRidge C v i) at he
    have hm : w ∈ insert z (pentagonRidge C v i) := he ▸ mem_insert_self _ _
    exact (mem_insert.1 hm).resolve_right hws

/-- No forbidden facet belongs to the forbidden families of two distinct ridges. -/
theorem pentagonForbiddenAt_disjoint (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    {i j : Fin 5} (hne : i ≠ j) :
    Disjoint (pentagonForbiddenAt C v i) (pentagonForbiddenAt C v j) := by
  rw [disjoint_left]
  intro U hi hj
  obtain ⟨hc,hsi,hUi⟩ := (mem_filter.1 hi).2
  obtain ⟨_,hsj,_⟩ := (mem_filter.1 hj).2
  by_cases hij : j = i+1
  · subst j
    exact hUi i (pentagon_common_adjacent_coface hv hC i hc hsi hsj)
  by_cases hji : i = j+1
  · subst i
    exact hUi j (pentagon_common_adjacent_coface hv hC j hc hsj hsi)
  exact pentagon_no_common_nonadjacent_coface hv hC hne hij hji hc hsi hsj

/-- For |C|=d-2 and n≥d+3 (forced by the five distinct cyclic vertices),
the number of forbidden d-facets is exactly 5(n-d-2). -/
theorem card_pentagonForbidden (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) {d : ℕ}
    (hCd : C.card+2 = d) :
    (pentagonForbidden C v).card = 5*(Fintype.card V-d-2) := by
  rw [pentagonForbidden,card_biUnion]
  · simp_rw [card_pentagonForbiddenAt hv hC,show C.card+4 = d+2 by omega]
    simp [sum_const,Nat.sub_sub]
  · exact fun i _ j _ hij => pentagonForbiddenAt_disjoint hv hC hij

end Forbidden

end TopComb.RandomGraph

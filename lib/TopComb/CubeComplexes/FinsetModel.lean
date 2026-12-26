module

public import TopComb.CubeComplexes.MedianGraph
public import TopComb.Hom.ProductFlag
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic.Tauto

/-!
# A criterion for median graphs, and discrete median algebras

A map `φ` from the vertices of a graph to finite sets is an embedding into a cube if adjacent
vertices go to sets that differ in one element.

* `TopComb.CubeComplexes.isMedianGraph_of_finset`: if one can decrease the symmetric difference to
  any other vertex along an edge, then the graph is connected and the distance is the number of
  elements of the symmetric difference; if the image is also closed under majorities, the graph is a
  median graph.
* `TopComb.CubeComplexes.isMedianGraph_hammingGraph_bool`: the `1`-skeleton of a cube is a median
  graph.
* `TopComb.CubeComplexes.medGraph M`: the graph of a median algebra; `x ≠ y` are adjacent if there
  is no other point in the interval `[x, y]`.
* `TopComb.CubeComplexes.isMedianGraph_medGraph`: **Avann's theorem.** If all intervals of a median
  algebra are finite, its graph is a median graph with the same medians
  (`median_isMedianGraph_medGraph`). `IsMedianGraph.medGraph_eq`: every median graph is the graph of
  its median algebra.

## References

* S. P. Avann, *Metric ternary distributive semi-lattices*, Proc. Amer. Math. Soc. 12 (1961).
* M. Roller, *Poc sets, median algebras and group actions*, arXiv:1607.07747.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace TopComb.CubeComplexes

/-! ### The criterion -/

section Criterion

variable {V W : Type*} [DecidableEq W] {G : SimpleGraph V}

/-- A finite set `C` lies between `A` and `B` if and only if the symmetric differences add up. -/
theorem card_symmDiff_add_card_symmDiff_eq_iff {A B C : Finset W} :
    #(A ∆ C) + #(C ∆ B) = #(A ∆ B) ↔ A ∩ B ⊆ C ∧ C ⊆ A ∪ B := by
  have h : #(A ∆ C) + #(C ∆ B) = #(A ∆ B) + 2 * #((A ∆ C) ∩ (C ∆ B)) := by
    have h₁ : A ∆ B = (A ∆ C ∪ C ∆ B) \ (A ∆ C ∩ C ∆ B) := by
      ext a; simp only [mem_symmDiff, mem_sdiff, mem_union, mem_inter]; tauto
    have h₂ := card_union_add_card_inter (A ∆ C) (C ∆ B)
    have h₃ := card_sdiff_add_card_eq_card
      (inter_subset_union (s := A ∆ C) (t := C ∆ B))
    rw [← h₁] at h₃
    omega
  rw [h]
  constructor
  · intro h0
    have h0' : (A ∆ C) ∩ (C ∆ B) = ∅ := card_eq_zero.1 (by omega)
    constructor <;> intro a ha <;> by_contra hc <;>
      have := notMem_empty a <;> rw [← h0'] at this <;>
      simp only [mem_symmDiff, mem_union, mem_inter] at * <;> tauto
  · rintro ⟨h₁, h₂⟩
    have h0 : (A ∆ C) ∩ (C ∆ B) = ∅ := by
      ext a
      have h₁ := @h₁ a
      have h₂ := @h₂ a
      simp only [mem_symmDiff, mem_union, mem_inter, notMem_empty, iff_false] at *
      tauto
    rw [h0, card_empty, mul_zero, add_zero]

/-- If adjacent vertices go to finite sets that differ in at most one element, and every vertex has
a neighbour closer to a given other vertex, then the distance is the number of elements of the
symmetric difference. -/
theorem connected_and_dist_eq_card_symmDiff [Nonempty V] (φ : V → Finset W)
    (h₁ : ∀ x y, G.Adj x y → #(φ x ∆ φ y) ≤ 1)
    (h₂ : ∀ x y, x ≠ y → ∃ x', G.Adj x x' ∧ #(φ x' ∆ φ y) < #(φ x ∆ φ y)) :
    G.Connected ∧ ∀ x y, G.dist x y = #(φ x ∆ φ y) := by
  have hle (n : ℕ) : ∀ x y, #(φ x ∆ φ y) = n → ∃ p : G.Walk x y, p.length ≤ n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn
      rcases eq_or_ne x y with rfl | hne
      · exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨x', hadj, hlt⟩ := h₂ x y hne
      obtain ⟨p, hp⟩ := ih _ (hn ▸ hlt) x' y rfl
      exact ⟨.cons hadj p, by rw [SimpleGraph.Walk.length_cons]; omega⟩
  have hge {x y : V} (p : G.Walk x y) : #(φ x ∆ φ y) ≤ p.length := by
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      rw [SimpleGraph.Walk.length_cons]
      have h := (card_le_card (symmDiff_triangle (φ a) (φ b) (φ c))).trans (card_union_le _ _)
      have := h₁ a b hab
      omega
  have hc : G.Connected := ⟨fun x y => (hle _ x y rfl).choose.reachable⟩
  refine ⟨hc, fun x y => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hle _ x y rfl
    exact (SimpleGraph.dist_le p).trans hp
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    exact hp ▸ hge p

/-- The interval between two vertices of a graph as in `connected_and_dist_eq_card_symmDiff`. -/
theorem mem_geodInterval_iff_of_finset [Nonempty V] (φ : V → Finset W)
    (h₁ : ∀ x y, G.Adj x y → #(φ x ∆ φ y) ≤ 1)
    (h₂ : ∀ x y, x ≠ y → ∃ x', G.Adj x x' ∧ #(φ x' ∆ φ y) < #(φ x ∆ φ y)) {x y z : V} :
    z ∈ geodInterval G x y ↔ φ x ∩ φ y ⊆ φ z ∧ φ z ⊆ φ x ∪ φ y := by
  obtain ⟨-, hd⟩ := connected_and_dist_eq_card_symmDiff φ h₁ h₂
  rw [mem_geodInterval, hd, hd, hd, card_symmDiff_add_card_symmDiff_eq_iff]

/-- The three conditions on intervals determine the majority. -/
theorem eq_majority_iff {A B C D : Finset W} : D = A ∩ B ∪ B ∩ C ∪ A ∩ C ↔
    (A ∩ B ⊆ D ∧ D ⊆ A ∪ B) ∧ (B ∩ C ⊆ D ∧ D ⊆ B ∪ C) ∧ A ∩ C ⊆ D ∧ D ⊆ A ∪ C := by
  constructor
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> intro a <;> simp only [mem_union, mem_inter] <;> tauto
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩
    ext a
    have a₁ := @a₁ a
    have a₂ := @a₂ a
    have b₁ := @b₁ a
    have b₂ := @b₂ a
    have c₁ := @c₁ a
    have c₂ := @c₂ a
    simp only [mem_union, mem_inter] at *
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> by_cases hC : a ∈ C <;> simp_all

/-- **A criterion for median graphs.** Let `φ` be a map from the vertices to finite sets such that
the image is closed under majorities, adjacent vertices go to sets that differ in at most one
element, and every vertex has a neighbour closer to a given other vertex. Then the graph is a median
graph. -/
theorem isMedianGraph_of_finset [Nonempty V] (φ : V → Finset W)
    (h₁ : ∀ x y, G.Adj x y → #(φ x ∆ φ y) ≤ 1)
    (h₂ : ∀ x y, x ≠ y → ∃ x', G.Adj x x' ∧ #(φ x' ∆ φ y) < #(φ x ∆ φ y))
    (h₃ : ∀ x y z, ∃ m, φ m = φ x ∩ φ y ∪ φ y ∩ φ z ∪ φ x ∩ φ z) : IsMedianGraph G := by
  obtain ⟨hc, hd⟩ := connected_and_dist_eq_card_symmDiff φ h₁ h₂
  refine ⟨hc, fun x y z => ?_⟩
  obtain ⟨m, hm⟩ := h₃ x y z
  simp only [mem_geodInterval_iff_of_finset φ h₁ h₂, ← eq_majority_iff]
  refine ⟨m, hm, fun m' hm' => ?_⟩
  rw [← hc.dist_eq_zero_iff, hd, hm', hm, symmDiff_self]
  rfl

end Criterion

/-! ### Cubes -/

/-- **Cubes are median graphs**: the `1`-skeleton of a finite-dimensional cube. -/
theorem isMedianGraph_hammingGraph_bool (ι : Type*) [Finite ι] :
    IsMedianGraph (hammingGraph fun _ : ι => Bool) := by
  classical
  have := Fintype.ofFinite ι
  let φ (f : ι → Bool) : Finset ι := {i | f i = true}
  have hφ (f g : ι → Bool) : φ f ∆ φ g = univ.filter fun i => f i ≠ g i := by
    ext i; simp only [φ, mem_symmDiff, mem_filter, mem_univ, true_and]
    cases f i <;> cases g i <;> simp
  refine isMedianGraph_of_finset φ (fun f g => ?_) (fun f g hne => ?_) fun f g k => ?_
  · rintro ⟨i, -, hi⟩
    rw [hφ, card_le_one]
    simp only [mem_filter, mem_univ, true_and]
    intro a ha b hb
    rw [not_imp_comm.1 (hi a) ha, not_imp_comm.1 (hi b) hb]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨Function.update f i (g i), hammingGraph_adj_update hi.symm, ?_⟩
    rw [hφ, hφ]
    refine card_lt_card ⟨fun j => ?_, fun hs => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rcases eq_or_ne j i with rfl | hj <;> simp_all
    · simpa using hs (show i ∈ _ by simpa using hi)
  · refine ⟨fun i => (f i && g i) || (g i && k i) || (f i && k i), ?_⟩
    ext i; simp [φ, or_assoc]

/-! ### Discrete median algebras -/

section Discrete

variable (M : Type*) [MedianAlgebra M]

/-- The graph of a median algebra: two points are adjacent if the interval between them contains no
other points. -/
def medGraph : SimpleGraph M where
  Adj x y := x ≠ y ∧ medInterval x y ⊆ {x, y}
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [medInterval_comm, Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {M}

theorem medGraph_adj {x y : M} : (medGraph M).Adj x y ↔ x ≠ y ∧ medInterval x y ⊆ {x, y} := Iff.rfl

/-- If the interval `[x, y]` is finite, only finitely many halfspaces separate `x` from `y`. -/
theorem finite_isMedHalfspace_separating {x y : M} (h : (medInterval x y).Finite) :
    {H : Set M | IsMedHalfspace H ∧ x ∈ H ∧ y ∉ H}.Finite := by
  refine Set.Finite.of_finite_image (f := fun H => H ∩ medInterval x y)
    (h.finite_subsets.subset ?_) ?_
  · rintro _ ⟨H, -, rfl⟩; exact Set.inter_subset_right
  · rintro H ⟨hH, hx, hy⟩ K ⟨hK, hx', hy'⟩ hHK
    ext z
    have := Set.ext_iff.1 hHK (med x y z)
    simp only [Set.mem_inter_iff, med_mem_medInterval, and_true, hH.med_mem_iff,
      hK.med_mem_iff] at this
    tauto

theorem eq_of_mem_medInterval_of_mem {x y z : M} (h : y ∈ medInterval x z)
    (h' : z ∈ medInterval x y) : y = z := by
  refine eq_of_forall_isMedHalfspace fun H hH hy => ?_
  rw [mem_medInterval] at h h'
  by_contra hz
  by_cases hx : x ∈ H
  · rw [← h', hH.med_mem_iff] at hz; tauto
  · rw [← h, hH.med_mem_iff] at hy; tauto

/-- At most one halfspace separates adjacent points. -/
theorem subset_of_medGraph_adj {x y : M} (h : (medGraph M).Adj x y) {H K : Set M}
    (hH : IsMedHalfspace H) (hK : IsMedHalfspace K) (hxH : x ∈ H) (hyH : y ∉ H) (hxK : x ∈ K)
    (hyK : y ∉ K) : H ⊆ K := by
  intro z hz
  have h₁ := (hH.med_mem_iff x y z).2 (Or.inr (Or.inr ⟨hxH, hz⟩))
  rcases h.2 (med_mem_medInterval x y z) with h₂ | h₂
  · have h₃ := (hK.med_mem_iff x y z).1 (by rw [h₂]; exact hxK)
    tauto
  · rw [Set.mem_singleton_iff.1 h₂] at h₁; exact absurd h₁ hyH

/-- A median algebra with finite intervals has an embedding into the finite subsets of a set as in
the criterion for median graphs. -/
theorem exists_finset_model [Nonempty M] [DecidableEq (Set M)]
    (hfin : ∀ x y : M, (medInterval x y).Finite) :
    ∃ φ : M → Finset (Set M), (∀ x y, (medGraph M).Adj x y → #(φ x ∆ φ y) ≤ 1) ∧
      (∀ x y, x ≠ y → ∃ x', (medGraph M).Adj x x' ∧ #(φ x' ∆ φ y) < #(φ x ∆ φ y)) ∧
      ∀ x y z, φ (med x y z) = φ x ∩ φ y ∪ φ y ∩ φ z ∪ φ x ∩ φ z := by
  let o : M := Classical.arbitrary M
  have hf (x : M) := finite_isMedHalfspace_separating (hfin x o)
  let φ (x : M) : Finset (Set M) := (hf x).toFinset
  have hφ (x : M) (H : Set M) : H ∈ φ x ↔ IsMedHalfspace H ∧ x ∈ H ∧ o ∉ H := by simp [φ]
  have hsymm (x y : M) (H : Set M) : H ∈ φ x ∆ φ y ↔ IsMedHalfspace H ∧ o ∉ H ∧
      (x ∈ H ∧ y ∉ H ∨ y ∈ H ∧ x ∉ H) := by
    rw [mem_symmDiff, hφ, hφ]; tauto
  -- halfspaces that separate two points
  have hsep {x y : M} (hxy : x ≠ y) : ∃ H, H ∈ φ x ∆ φ y := by
    obtain ⟨H, hH, h₁, h₂⟩ := exists_isMedHalfspace_of_disjoint (isMedConvex_singleton x)
      (isMedConvex_singleton y) (Set.disjoint_singleton.2 hxy)
    have hx := h₁ rfl
    have hy := Set.disjoint_singleton_right.1 h₂
    by_cases ho : o ∈ H
    · exact ⟨Hᶜ, (hsymm _ _ _).2 ⟨hH.compl, fun h => h ho, Or.inr ⟨hy, fun h => h hx⟩⟩⟩
    · exact ⟨H, (hsymm _ _ _).2 ⟨hH, ho, Or.inl ⟨hx, hy⟩⟩⟩
  refine ⟨φ, fun x y hxy => ?_, fun x y hne => ?_, fun x y z => ?_⟩
  · rw [card_le_one]
    intro H hH K hK
    obtain ⟨hH, hoH, hH'⟩ := (hsymm _ _ _).1 hH
    obtain ⟨hK, hoK, hK'⟩ := (hsymm _ _ _).1 hK
    rcases hH' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hK' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact Set.Subset.antisymm (subset_of_medGraph_adj hxy hH hK h₁ h₂ h₃ h₄)
        (subset_of_medGraph_adj hxy hK hH h₃ h₄ h₁ h₂)
    · exact absurd (subset_of_medGraph_adj hxy hK.compl hH h₄ (fun h => h h₃) h₁ h₂ hoK) hoH
    · exact absurd (subset_of_medGraph_adj hxy hH.compl hK h₂ (fun h => h h₁) h₃ h₄ hoH) hoK
    · exact Set.Subset.antisymm (subset_of_medGraph_adj hxy.symm hH hK h₁ h₂ h₃ h₄)
        (subset_of_medGraph_adj hxy.symm hK hH h₃ h₄ h₁ h₂)
  · -- a neighbour of `x` in the interval `[x, y]`
    obtain ⟨x', ⟨hx', hxx'⟩, hmin⟩ := ((hfin x y).subset
      (show {z | z ∈ medInterval x y ∧ x ≠ z} ⊆ medInterval x y from
        fun _ h => h.1)).exists_minimalFor
      (fun z => (medInterval x z).ncard) _ ⟨y, right_mem_medInterval x y, hne⟩
    have hx'' {H : Set M} (hH : IsMedHalfspace H) := hH.med_mem_iff x y x'
    rw [mem_medInterval.1 hx'] at hx''
    refine ⟨x', ⟨hxx', fun z hz => ?_⟩, card_lt_card ⟨fun H hH => ?_, fun hs => ?_⟩⟩
    · by_contra hz'
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
      have hss : medInterval x z ⊆ medInterval x x' := fun w hw => medInterval_trans hw hz
      have hlt := Set.ncard_lt_ncard (hss.ssubset_of_mem_notMem (right_mem_medInterval x x')
        fun h => hz'.2 (eq_of_mem_medInterval_of_mem hz h)) (hfin x x')
      exact hlt.not_ge (hmin ⟨medInterval_trans hz hx', Ne.symm hz'.1⟩ hlt.le)
    · rw [hsymm] at hH ⊢
      have := hx'' hH.1
      tauto
    · obtain ⟨H, hH⟩ := hsep hxx'
      have h₁ := @hs H
      rw [hsymm] at hH
      have := hx'' hH.1
      rw [hsymm, hsymm] at h₁
      tauto
  · ext H
    simp only [mem_union, mem_inter, hφ]
    by_cases hH : IsMedHalfspace H
    · simp only [hH, true_and, hH.med_mem_iff]; tauto
    · simp only [hH, false_and, or_self]

/-- **Avann's theorem.** The graph of a median algebra with finite intervals is a median graph. -/
theorem isMedianGraph_medGraph [Nonempty M] (hfin : ∀ x y : M, (medInterval x y).Finite) :
    IsMedianGraph (medGraph M) := by
  classical
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_finset_model hfin
  exact isMedianGraph_of_finset φ h₁ h₂ fun x y z => ⟨_, h₃ x y z⟩

/-- A median graph is the graph of its median algebra. -/
theorem IsMedianGraph.medGraph_eq {V : Type*} {G : SimpleGraph V} (h : IsMedianGraph G) :
    @medGraph V h.medianAlgebra = G := by
  let := h.medianAlgebra
  ext x y
  rw [medGraph_adj, ← h.geodInterval_eq]
  constructor
  · rintro ⟨hne, hI⟩
    obtain ⟨w, hw, hd⟩ := exists_adj_dist_add_one h.connected hne
    have : w ∈ geodInterval G x y := by
      rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hw, hd]
    rcases hI this with rfl | rfl
    · exact hw
    · exact absurd rfl hw.ne
  · intro hadj
    refine ⟨hadj.ne, fun z hz => ?_⟩
    rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hadj] at hz
    rcases Nat.eq_zero_or_pos (G.dist x z) with h0 | h0
    · exact Or.inl (h.connected.dist_eq_zero_iff.1 h0).symm
    · exact Or.inr (h.connected.dist_eq_zero_iff.1 (show G.dist z y = 0 by omega))

/-- The medians in the graph of a discrete median algebra are the medians of the algebra. -/
theorem median_isMedianGraph_medGraph [Nonempty M] (hfin : ∀ x y : M, (medInterval x y).Finite)
    (x y z : M) : (isMedianGraph_medGraph hfin).median x y z = med x y z := by
  classical
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_finset_model hfin
  have h := eq_majority_iff.1 (h₃ x y z)
  simp only [← mem_geodInterval_iff_of_finset φ h₁ h₂] at h
  exact ((isMedianGraph_medGraph hfin).eq_median h.1 h.2.1 h.2.2).symm

end Discrete

end TopComb.CubeComplexes

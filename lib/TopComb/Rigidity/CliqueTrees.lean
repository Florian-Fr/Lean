module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TopComb.Rigidity.MinimalCycles

/-!
# Graphs built by gluing simplices along cliques

A graph is a *`d`-tree* if it arises from a complete graph on `d` vertices by successively adding
vertices whose neighbours are `d` pairwise adjacent vertices. The graphs of stacked polytopes and
stacked spheres are of this kind. This file works with the subgraph of a graph `G` that is induced
on a finite set `S` of vertices, and with the number `adjacentPairs G S` of ordered pairs of
adjacent vertices, which is twice the number of edges.

* `TopComb.Rigidity.IsTreeOver G d H S`: `S` arises from `H` by successively adding vertices whose
  neighbours are `d` pairwise adjacent vertices, and `TopComb.Rigidity.IsDTree G d S`: moreover `H`
  consists of `d` pairwise adjacent vertices.
* `TopComb.Rigidity.IsTight G d S`: `S` has at least `d` elements and `d |S| - C(d + 1, 2)` edges,
  and `TopComb.Rigidity.IsSparse G d S`: each subset of `S` with at least `d` elements has at most
  as many edges as a tight set.
* `TopComb.Rigidity.IsDTree.isTight`, `TopComb.Rigidity.IsDTree.genericallyRigid`: `d`-trees are
  tight and generically `d`-rigid.
* `TopComb.Rigidity.IsDTree.isTreeOver`: in a sparse graph a `d`-tree arises in this way from each
  of its tight subsets.
* `TopComb.Rigidity.IsDTree.union`: in a sparse graph the union of two `d`-trees with at least `d`
  common vertices is a `d`-tree.
* `TopComb.Rigidity.isSparse_of_genericallyRigid`: a tight graph that is generically `d`-rigid is
  sparse.
-/

@[expose] public section

open Finset

open scoped Classical in
/-- The set of neighbours of `w` in the finite set `S`. -/
noncomputable def TopComb.Rigidity.neighborsIn {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (w : V) :
    Finset V :=
  S.filter (G.Adj w)

open scoped Classical in
/-- The number of ordered pairs of adjacent vertices in the finite set `S`. -/
noncomputable def TopComb.Rigidity.adjacentPairs {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    ℕ :=
  ((S ×ˢ S).filter fun e => G.Adj e.1 e.2).card

namespace TopComb.Rigidity

variable {V : Type*} {G H : SimpleGraph V} {S T Q : Finset V} {d : ℕ} {w : V}

theorem mem_neighborsIn {a : V} : a ∈ neighborsIn G S w ↔ a ∈ S ∧ G.Adj w a := by
  classical
  exact Finset.mem_filter

theorem neighborsIn_subset : neighborsIn G S w ⊆ S := fun _ h => (mem_neighborsIn.mp h).1

theorem neighborsIn_mono (h : S ⊆ T) : neighborsIn G S w ⊆ neighborsIn G T w := fun _ ha =>
  mem_neighborsIn.mpr ⟨h (mem_neighborsIn.mp ha).1, (mem_neighborsIn.mp ha).2⟩

theorem notMem_neighborsIn_self : w ∉ neighborsIn G S w := fun h =>
  G.loopless.irrefl w (mem_neighborsIn.mp h).2

theorem adjacentPairs_eq_sum : adjacentPairs G S = ∑ a ∈ S, (neighborsIn G S a).card := by
  classical
  rw [adjacentPairs, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => by rw [neighborsIn, Finset.card_filter]

theorem adjacentPairs_mono (h : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj a b) :
    adjacentPairs G S ≤ adjacentPairs H S := by
  classical
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨he, hG⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he, h _ (Finset.mem_product.mp he).1 _ (Finset.mem_product.mp he).2
    hG⟩

theorem adj_of_adjacentPairs_le (h : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj a b)
    (hle : adjacentPairs H S ≤ adjacentPairs G S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : H.Adj a b) : G.Adj a b := by
  classical
  have hsub : ((S ×ˢ S).filter fun e => G.Adj e.1 e.2) ⊆ (S ×ˢ S).filter fun e =>
      H.Adj e.1 e.2 := by
    intro e he
    obtain ⟨he, hG⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr
      ⟨he, h _ (Finset.mem_product.mp he).1 _ (Finset.mem_product.mp he).2 hG⟩
  have h1 : (a, b) ∈ (S ×ˢ S).filter fun e => H.Adj e.1 e.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
  rw [← Finset.eq_of_subset_of_card_le hsub hle] at h1
  exact (Finset.mem_filter.mp h1).2

/-- Adding a vertex with `k` neighbours adds `k` edges. -/
theorem adjacentPairs_insert [DecidableEq V] (hw : w ∉ S) :
    adjacentPairs G (insert w S) = adjacentPairs G S + 2 * (neighborsIn G S w).card := by
  classical
  have h1 : neighborsIn G (insert w S) w = neighborsIn G S w := by
    ext a
    rw [mem_neighborsIn, mem_neighborsIn, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ha, h⟩
      · exact absurd h (G.loopless.irrefl a)
      · exact ⟨ha, h⟩
    · exact fun ⟨ha, h⟩ => ⟨.inr ha, h⟩
  have h2 : ∀ a ∈ S, (neighborsIn G (insert w S) a).card =
      (neighborsIn G S a).card + if G.Adj w a then 1 else 0 := by
    intro a _
    by_cases h : G.Adj w a
    · rw [ite_eq_left h, show neighborsIn G (insert w S) a = insert w (neighborsIn G S a) from ?_,
        Finset.card_insert_of_notMem fun h' => hw (neighborsIn_subset h')]
      ext b
      rw [Finset.mem_insert, mem_neighborsIn, mem_neighborsIn, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hb, h'⟩
        · exact .inl rfl
        · exact .inr ⟨hb, h'⟩
      · rintro (rfl | ⟨hb, h'⟩)
        · exact ⟨.inl rfl, h.symm⟩
        · exact ⟨.inr hb, h'⟩
    · rw [ite_eq_right h, add_zero]
      congr 1
      ext b
      rw [mem_neighborsIn, mem_neighborsIn, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hb, h'⟩
        · exact absurd h'.symm h
        · exact ⟨hb, h'⟩
      · exact fun ⟨hb, h'⟩ => ⟨.inr hb, h'⟩
  rw [adjacentPairs_eq_sum, Finset.sum_insert hw, h1, Finset.sum_congr rfl h2,
    Finset.sum_add_distrib,
    adjacentPairs_eq_sum, ← Finset.card_filter]
  change _ + (_ + (neighborsIn G S w).card) = _
  ring

/-- The number of edges is supermodular, with a characterization of the equality. -/
theorem adjacentPairs_add_le [DecidableEq V] : adjacentPairs G S + adjacentPairs G T ≤
    adjacentPairs G (S ∪ T) + adjacentPairs G (S ∩ T) ∧
    (adjacentPairs G (S ∪ T) + adjacentPairs G (S ∩ T) ≤ adjacentPairs G S + adjacentPairs G T →
      ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, G.Adj a b → (a ∈ S ∧ b ∈ S) ∨ (a ∈ T ∧ b ∈ T)) := by
  classical
  let P : Finset V → Finset (V × V) := fun S => (S ×ˢ S).filter fun e => G.Adj e.1 e.2
  have hP : ∀ S, (P S).card = adjacentPairs G S := fun _ => rfl
  have hmem : ∀ S (e : V × V), e ∈ P S ↔ (e.1 ∈ S ∧ e.2 ∈ S) ∧ G.Adj e.1 e.2 := fun S e => by
    simp only [P, Finset.mem_filter, Finset.mem_product]
  have hinter : P S ∩ P T = P (S ∩ T) := by
    ext e
    simp only [Finset.mem_inter, hmem]
    tauto
  have hsub : P S ∪ P T ⊆ P (S ∪ T) := by
    intro e
    simp only [Finset.mem_union, hmem]
    tauto
  have h1 := Finset.card_union_add_card_inter (P S) (P T)
  rw [hinter, hP, hP, hP] at h1
  have h2 := Finset.card_le_card hsub
  rw [hP] at h2
  refine ⟨by omega, fun h a ha b hb hab => ?_⟩
  have h3 : P S ∪ P T = P (S ∪ T) := Finset.eq_of_subset_of_card_le hsub (by rw [hP]; omega)
  have h4 : (a, b) ∈ P S ∪ P T := by
    rw [h3, hmem]
    exact ⟨⟨ha, hb⟩, hab⟩
  rw [Finset.mem_union, hmem, hmem] at h4
  exact h4.imp And.left And.left

/-! ### Tight and sparse sets -/

/-- A set of vertices with at least `d` elements is *tight* if it has `d |S| - C(d + 1, 2)` edges.
-/
def IsTight (G : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  d ≤ S.card ∧ adjacentPairs G S + d * (d + 1) = 2 * d * S.card

/-- A finite set of vertices is *sparse* if each subset `T` with at least `d` elements has at most
`d |T| - C(d + 1, 2)` edges. -/
def IsSparse (G : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, d ≤ T.card → adjacentPairs G T + d * (d + 1) ≤ 2 * d * T.card

theorem IsSparse.mono (h : IsSparse G d S) (hT : T ⊆ S) : IsSparse G d T := fun U hU =>
  h U (hU.trans hT)

/-- A set of `d` vertices is tight if and only if its elements are pairwise adjacent. -/
theorem isTight_iff_of_card_eq (hS : S.card = d) :
    IsTight G d S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
  classical
  have h1 : adjacentPairs (⊤ : SimpleGraph V) S = d * d - d := by
    rw [← hS, ← Finset.offDiag_card, adjacentPairs]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, SimpleGraph.top_adj,
      and_assoc]
  have h2 : d * d - d + d * (d + 1) = 2 * d * d := by
    have : d ≤ d * d := Nat.le_mul_self d
    zify [this]
    ring
  constructor
  · rintro ⟨-, h⟩ a ha b hb hab
    refine adj_of_adjacentPairs_le (H := ⊤) (fun a _ b _ h => h.ne) ?_ ha hb hab
    rw [hS] at h
    omega
  · intro h
    have h3 : adjacentPairs G S = adjacentPairs (⊤ : SimpleGraph V) S :=
      le_antisymm (adjacentPairs_mono fun a _ b _ h => h.ne)
        (adjacentPairs_mono fun a ha b hb hab => h a ha b hb hab)
    exact ⟨hS.ge, by rw [h3, h1, hS, h2]⟩

theorem IsTight.union_inter [DecidableEq V] (hS : IsTight G d S) (hT : IsTight G d T)
    (h : IsSparse G d (S ∪ T)) (hd : d ≤ (S ∩ T).card) : IsTight G d (S ∪ T) ∧ IsTight G d (S ∩ T) ∧
      ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, G.Adj a b → (a ∈ S ∧ b ∈ S) ∨ (a ∈ T ∧ b ∈ T) := by
  obtain ⟨h1, h2⟩ := adjacentPairs_add_le (G := G) (S := S) (T := T)
  have hdU : d ≤ (S ∪ T).card := hS.1.trans (Finset.card_le_card Finset.subset_union_left)
  have h3 := h _ subset_rfl hdU
  have h4 := h _ (Finset.inter_subset_left.trans Finset.subset_union_left) hd
  have h5 := hS.2
  have h6 := hT.2
  have h7 : 2 * d * (S ∪ T).card + 2 * d * (S ∩ T).card = 2 * d * S.card + 2 * d * T.card := by
    rw [← mul_add, ← mul_add, Finset.card_union_add_card_inter]
  exact ⟨⟨hdU, by omega⟩, ⟨hd, by omega⟩, h2 (by omega)⟩

/-! ### Trees of simplices -/

/-- `S` arises from `H` by successively adding vertices whose neighbours are `d` pairwise adjacent
vertices. -/
inductive IsTreeOver [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (H : Finset V) : Finset V → Prop
  | refl : IsTreeOver G d H H
  | add {S : Finset V} {w : V} (hS : IsTreeOver G d H S) (hw : w ∉ S)
      (hc : (neighborsIn G S w).card = d)
      (hadj : ∀ a ∈ neighborsIn G S w, ∀ b ∈ neighborsIn G S w, a ≠ b → G.Adj a b) :
      IsTreeOver G d H (insert w S)

/-- The graph induced on `S` is a *`d`-tree*: it arises from `d` pairwise adjacent vertices by
successively adding vertices whose neighbours are `d` pairwise adjacent vertices. -/
def IsDTree [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  ∃ Q : Finset V, Q.card = d ∧ (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b) ∧ IsTreeOver G d Q S

variable [DecidableEq V] {A : Finset V}

theorem IsTreeOver.subset (h : IsTreeOver G d A S) : A ⊆ S := by
  induction h with
  | refl => exact subset_rfl
  | add _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem IsTreeOver.trans (h : IsTreeOver G d A T) (h' : IsTreeOver G d T S) :
    IsTreeOver G d A S := by
  induction h' with
  | refl => exact h
  | add _ hw hc hadj ih => exact ih.add hw hc hadj

theorem IsTreeOver.isTight (h : IsTreeOver G d A S) (hA : IsTight G d A) : IsTight G d S := by
  induction h with
  | refl => exact hA
  | add _ hw hc _ ih =>
    refine ⟨ih.1.trans (Finset.card_le_card (Finset.subset_insert _ _)), ?_⟩
    rw [adjacentPairs_insert hw, Finset.card_insert_of_notMem hw, hc]
    linarith [ih.2]

theorem IsDTree.isTight (h : IsDTree G d S) : IsTight G d S := by
  obtain ⟨Q, hQ, hadj, h⟩ := h
  exact h.isTight ((isTight_iff_of_card_eq hQ).mpr hadj)

/-- The vertices of a `d`-tree span a generically `d`-rigid graph. -/
theorem IsDTree.genericallyRigid [Finite V] {K : Type*} [Field K] [Infinite K] (h : IsDTree G d S) :
    GenericallyRigid K d (G.induce (S : Set V)) := by
  obtain ⟨Q, hQ, hadj, h⟩ := h
  induction h with
  | refl => exact genericallyRigid_induce_of_isClique Q hadj
  | @add S w _ hw hc _ ih =>
    rw [Finset.coe_insert]
    refine ih.insert (hc.ge.trans ?_)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun a ha => ⟨(mem_neighborsIn.mp ha).1,
      (mem_neighborsIn.mp ha).2.symm⟩)
      (Set.toFinite _)

/-- A `d`-tree with more than `d` vertices has a vertex whose neighbours are `d` pairwise adjacent
vertices, and which can be removed. -/
theorem IsDTree.exists_eq_insert (h : IsDTree G d S) (hS : d < S.card) :
    ∃ T w, S = insert w T ∧ w ∉ T ∧ IsDTree G d T ∧ (neighborsIn G T w).card = d ∧
      ∀ a ∈ neighborsIn G T w, ∀ b ∈ neighborsIn G T w, a ≠ b → G.Adj a b := by
  obtain ⟨Q, hQ, hadj, h⟩ := h
  cases h with
  | refl => omega
  | @add T w hT hw hc hcl => exact ⟨T, w, rfl, hw, ⟨Q, hQ, hadj, hT⟩, hc, hcl⟩

/-- Adding a vertex first. -/
theorem IsTreeOver.insert_base (h : IsTreeOver G d A S) (hw : w ∉ S) (hN : neighborsIn G S w ⊆ A) :
    IsTreeOver G d (insert w A) (insert w S) := by
  induction h with
  | refl => exact .refl
  | @add S a hS ha hc hadj ih =>
    have haw : a ≠ w := fun h => hw (h ▸ Finset.mem_insert_self a S)
    have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
    have hnadj : ¬ G.Adj a w := fun h => ha (hS.subset (hN (mem_neighborsIn.mpr
      ⟨Finset.mem_insert_self a S, h.symm⟩)))
    have hNa : neighborsIn G (insert w S) a = neighborsIn G S a := by
      ext b
      rw [mem_neighborsIn, mem_neighborsIn, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hb, h⟩
        · exact absurd h hnadj
        · exact ⟨hb, h⟩
      · exact fun ⟨hb, h⟩ => ⟨.inr hb, h⟩
    rw [Finset.insert_comm]
    refine (ih hwS ((neighborsIn_mono (Finset.subset_insert _ _)).trans hN)).add ?_
      (by rw [hNa, hc]) (by rw [hNa]; exact hadj)
    rw [Finset.mem_insert, not_or]
    exact ⟨haw, ha⟩

/-- In a sparse graph a `d`-tree arises from each of its tight subsets. -/
theorem IsDTree.isTreeOver (h : IsDTree G d S) (hsp : IsSparse G d S) (hA : A ⊆ S)
    (hAt : IsTight G d A) : IsTreeOver G d A S := by
  obtain ⟨Q, hQ, hadj, h⟩ := h
  induction h generalizing A with
  | refl =>
    rw [Finset.eq_of_subset_of_card_le hA (hQ.le.trans hAt.1)]
    exact .refl
  | @add S w hS hw hc hcl ih =>
    have hsp' : IsSparse G d S := hsp.mono (Finset.subset_insert _ _)
    by_cases hwA : w ∈ A
    swap
    · refine (ih hsp' (fun a ha => ?_) hAt).add hw hc hcl
      exact (Finset.mem_insert.mp (hA ha)).resolve_left (ne_of_mem_of_not_mem ha hwA)
    have hwA' := Finset.notMem_erase w A
    have hA'S : A.erase w ⊆ S := fun a ha =>
      (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase ha))).resolve_left
        (Finset.ne_of_mem_erase ha)
    have hcard := Finset.card_erase_add_one hwA
    have hins : insert w (A.erase w) = A := Finset.insert_erase hwA
    have hNA : neighborsIn G (A.erase w) w ⊆ neighborsIn G S w := neighborsIn_mono hA'S
    rcases hAt.1.lt_or_eq with hlt | heq
    · -- `A` has more than `d` elements
      have h1 := adjacentPairs_insert (G := G) hwA'
      rw [hins] at h1
      have h2 := hsp' _ hA'S (by omega)
      have h3 := Finset.card_le_card hNA
      have h4 := hAt.2
      rw [← hcard, Nat.mul_add (2 * d), mul_one] at h4
      have h5 : (neighborsIn G (A.erase w) w).card = d := by omega
      have h6 : neighborsIn G (A.erase w) w = neighborsIn G S w :=
        Finset.eq_of_subset_of_card_le hNA (by rw [h5, hc])
      have h7 := ih hsp' hA'S ⟨by omega, by omega⟩
      have h8 := h7.insert_base hw (h6 ▸ neighborsIn_subset)
      rwa [hins] at h8
    · -- `A` has `d` elements
      have hAcl := (isTight_iff_of_card_eq heq.symm).mp hAt
      have hsub : A.erase w ⊆ neighborsIn G S w := fun a ha => mem_neighborsIn.mpr
        ⟨hA'S ha, hAcl w hwA a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm⟩
      obtain ⟨q, hq, hqA⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : (A.erase w).card < (neighborsIn G S w).card)
      have hqe : insert q (A.erase w) = neighborsIn G S w :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hq hsub)
          (by rw [Finset.card_insert_of_notMem hqA]; omega)
      have hqw : q ≠ w := fun h => hw (h ▸ neighborsIn_subset hq)
      have hqA' : q ∉ A := fun h => hqA (Finset.mem_erase.mpr ⟨hqw, h⟩)
      have h1 := (ih hsp' neighborsIn_subset ((isTight_iff_of_card_eq hc).mpr hcl)).insert_base hw
        subset_rfl
      have hNq : neighborsIn G A q = A := by
        refine Finset.Subset.antisymm neighborsIn_subset fun a ha => mem_neighborsIn.mpr ⟨ha, ?_⟩
        by_cases haw : a = w
        · exact haw ▸ (mem_neighborsIn.mp hq).2.symm
        · exact hcl q hq a (hsub (Finset.mem_erase.mpr ⟨haw, ha⟩))
            (ne_of_mem_of_not_mem ha hqA').symm
      have h2 : IsTreeOver G d A (insert q A) := IsTreeOver.refl.add hqA' (by rw [hNq, heq])
        (by rw [hNq]; exact hAcl)
      rw [← hqe, Finset.insert_comm, hins] at h1
      exact h2.trans h1

/-- In a sparse graph the union of two `d`-trees with at least `d` common vertices is a `d`-tree. -/
theorem IsDTree.union (hS : IsDTree G d S) (hT : IsDTree G d T) (hsp : IsSparse G d (S ∪ T))
    (hd : d ≤ (S ∩ T).card) : IsDTree G d (S ∪ T) := by
  obtain ⟨-, h1, h2⟩ := hS.isTight.union_inter hT.isTight hsp hd
  have h3 := hT.isTreeOver (hsp.mono Finset.subset_union_right) Finset.inter_subset_right h1
  have key : ∀ U, IsTreeOver G d (S ∩ T) U → U ⊆ T → IsTreeOver G d S (S ∪ U) := by
    intro U hU
    induction hU with
    | refl =>
      intro _
      rw [Finset.union_eq_left.mpr Finset.inter_subset_left]
      exact .refl
    | @add U w hU hw hc hadj ih =>
      intro hUT
      have hwT : w ∈ T := hUT (Finset.mem_insert_self w U)
      have hUT' : U ⊆ T := fun a ha => hUT (Finset.mem_insert_of_mem ha)
      have hwS : w ∉ S := fun h => hw (hU.subset (Finset.mem_inter.mpr ⟨h, hwT⟩))
      have hN : neighborsIn G (S ∪ U) w = neighborsIn G U w := by
        refine Finset.Subset.antisymm (fun a ha => ?_) (neighborsIn_mono Finset.subset_union_right)
        obtain ⟨ha, hwa⟩ := mem_neighborsIn.mp ha
        refine mem_neighborsIn.mpr ⟨?_, hwa⟩
        rcases Finset.mem_union.mp ha with haS | haU
        · rcases h2 w (Finset.mem_union_right _ hwT) a (Finset.mem_union_left _ haS) hwa with h | h
          · exact absurd h.1 hwS
          · exact hU.subset (Finset.mem_inter.mpr ⟨haS, h.2⟩)
        · exact haU
      rw [Finset.union_insert]
      refine (ih hUT').add ?_ (by rw [hN, hc]) (by rw [hN]; exact hadj)
      rw [Finset.mem_union, not_or]
      exact ⟨hwS, hw⟩
  obtain ⟨Q, hQ, hadj, hQS⟩ := hS
  exact ⟨Q, hQ, hadj, hQS.trans (key T h3 subset_rfl)⟩

/-! ### Rigid graphs with the smallest number of edges -/

omit [DecidableEq V] in
theorem GenericallyRigid.two_mul_card_le {K : Type*} [Field K]
    (h : GenericallyRigid K d (G.induce (S : Set V))) :
    2 * d * S.card ≤ adjacentPairs G S + d * (d + 1) := by
  classical
  have h1 := h.mul_card_le
  have h2 := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : (S : Set V), (G.induce (S : Set V)).degree v = adjacentPairs G S := by
    rw [adjacentPairs_eq_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (Function.Embedding.subtype (· ∈ (S : Set V)))]
    congr 1
    ext a
    simp [mem_neighborsIn, and_comm]
  rw [h3, SimpleGraph.edgeFinset_card] at h2
  have h4 : (d + 1).choose 2 * 2 = (d + 1) * d := by
    have := Nat.add_one_mul_choose_eq d 1
    rw [Nat.choose_one_right] at this
    exact this.symm
  have h5 : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [h5] at h1
  nlinarith

/-- **A tight generically rigid graph is sparse.** If the graph induced on `S` is generically
`d`-rigid and has only `d |S| - C(d + 1, 2)` edges, then each subset `T` of `S` with at least `d`
elements spans at most `d |T| - C(d + 1, 2)` edges. -/
theorem isSparse_of_genericallyRigid [Finite V] {K : Type*} [Field K] [Infinite K]
    (h : GenericallyRigid K d (G.induce (S : Set V)))
    (hS : adjacentPairs G S + d * (d + 1) ≤ 2 * d * S.card) : IsSparse G d S := by
  classical
  intro T hTS hT
  obtain ⟨Q, hQT, hQ⟩ := Finset.exists_subset_card_eq hT
  -- replace the edges in `T` by those of a `d`-tree
  let M : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ (a ∈ T ∧ b ∈ T ∧ (a ∈ Q ∨ b ∈ Q) ∨ G.Adj a b ∧ ¬ (a ∈ T ∧ b ∈ T))
      symm := ⟨fun a b ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩)
        fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hMT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∈ Q ∨ b ∈ Q) → M.Adj a b := fun a ha b hb hab h =>
    ⟨hab, .inl ⟨ha, hb, h⟩⟩
  have hMT' : ∀ a ∈ T, ∀ b ∈ T, M.Adj a b → (a ∈ Q ∨ b ∈ Q) := fun a ha b hb h =>
    h.2.elim (fun h => h.2.2) fun h => absurd ⟨ha, hb⟩ h.2
  have hQadj : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → M.Adj a b := fun a ha b hb hab =>
    hMT a (hQT ha) b (hQT hb) hab (.inl ha)
  have htree : ∀ R ⊆ T \ Q, IsTreeOver M d Q (Q ∪ R) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty]
      exact .refl
    | insert w R hw ih =>
      intro hR
      obtain ⟨hwT, hwQ⟩ := Finset.mem_sdiff.mp (hR (Finset.mem_insert_self w R))
      have hN : neighborsIn M (Q ∪ R) w = Q := by
        ext a
        rw [mem_neighborsIn, Finset.mem_union]
        constructor
        · rintro ⟨haQ | haR, h⟩
          · exact haQ
          · exact (hMT' w hwT a (Finset.mem_sdiff.mp (hR (Finset.mem_insert_of_mem haR))).1
              h).resolve_left hwQ
        · exact fun ha => ⟨.inl ha, hMT w hwT a (hQT ha) (ne_of_mem_of_not_mem ha hwQ).symm
            (.inr ha)⟩
      rw [Finset.union_insert]
      refine (ih fun a ha => hR (Finset.mem_insert_of_mem ha)).add ?_ (by rw [hN, hQ])
        (by rw [hN]; exact hQadj)
      rw [Finset.mem_union, not_or]
      exact ⟨hwQ, hw⟩
  have hTt : IsDTree M d T := by
    refine ⟨Q, hQ, hQadj, ?_⟩
    have := htree _ subset_rfl
    rwa [Finset.union_sdiff_of_subset hQT] at this
  have hrig : GenericallyRigid K d (M.induce (S : Set V)) := by
    obtain ⟨p, hp1, hp2⟩ :=
      ((hTt.genericallyRigid (K := K)).eventually_isRigidOn.and h.eventually_isRigidOn).exists
    refine IsRigidOn.genericallyRigid (p := p) fun m hm => hp2 m fun a ha b hb hab => ?_
    by_cases h : a ∈ T ∧ b ∈ T
    · obtain ⟨A, hA, c, hc⟩ := hp1 m fun a ha b hb hab => hm a (hTS ha) b (hTS hb) hab
      rw [hc a h.1, hc b h.2, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
      exact dotProduct_mulVec_self hA _
    · exact hm a ha b hb ⟨hab.ne, .inr ⟨hab, h⟩⟩
  have h1 := hrig.two_mul_card_le
  have h2 := hTt.isTight.2
  -- compare the numbers of edges
  let c : SimpleGraph V → ℕ := fun N =>
    ((S ×ˢ S).filter fun e => N.Adj e.1 e.2 ∧ ¬ (e.1 ∈ T ∧ e.2 ∈ T)).card
  have h3 : ∀ N : SimpleGraph V, adjacentPairs N S = adjacentPairs N T + c N := by
    intro N
    rw [adjacentPairs, adjacentPairs, ← Finset.card_filter_add_card_filter_not
      (s := (S ×ˢ S).filter fun e => N.Adj e.1 e.2) (fun e => e.1 ∈ T ∧ e.2 ∈ T),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨⟨hTS h.1.1, hTS h.1.2⟩, h.2, h.1⟩⟩
  have h4 : c M = c G := by
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨⟨h.1.ne, .inr h⟩, h.2⟩⟩
    exact h.1.2.elim (fun h' => absurd ⟨h'.1, h'.2.1⟩ h.2) id
  have h5 := h3 M
  have h6 := h3 G
  omega

end TopComb.Rigidity

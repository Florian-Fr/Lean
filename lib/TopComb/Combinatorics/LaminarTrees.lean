module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Fin
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.Interval.Set.Nat
public import TauCeti.Data.Finset.Laminar
public import TopComb.Combinatorics.LabeledTrees

/-!
# Trees with labelled leaves and laminar families

* `TopComb.isTree_hasse`: the Hasse diagram of a finite poset with a greatest element, in which the
  elements above every element form a chain, is a tree. The ancestors of `x`, for the greatest
  element as the root, are the elements `v ≥ x` (`TopComb.isAncestor_hasse_iff`).
* `TopComb.IsLaminarFamily n F`: `F` is a family of subsets of `{1, …, n}` with at least `2` and at
  most `n - 1` elements that are pairwise nested or disjoint.
* `TopComb.LabeledTree.isLaminarFamily_internalClusters`: the clusters of an `n`-tree with at least
  `2` and at most `n - 1` elements form a laminar family. They correspond to the internal edges, the
  edges between vertices that are not leaves
  (`TopComb.LabeledTree.exists_equiv_internalEdges`).
* `TopComb.isomorphismClassEquiv`: **the isomorphism classes of `n`-trees correspond to the laminar
  families**, for `2 ≤ n`.
* `TopComb.LabeledTree.ncard_internalEdges_le`: an `n`-tree has at most `n - 2` internal edges, and
  every number up to `n - 2` occurs (`TopComb.LabeledTree.exists_ncard_internalEdges_eq`).

## References

* P. Buneman, *The recovery of trees from measures of dissimilarity*, in: Mathematics in the
  Archaeological and Historical Sciences, Edinburgh University Press, 1971, 387–395.
* C. Semple, M. Steel, *Phylogenetics*, Oxford University Press, 2003, Section 3.5.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.2.6, p. 145.
-/

@[expose] public section

open SimpleGraph Set

namespace TopComb

/-! ### Hasse diagrams that are trees -/

section Hasse

variable {P : Type*} [PartialOrder P] [OrderTop P] [Finite P]

/-- In the Hasse diagram of a finite poset with a greatest element there is a walk from the greatest
element to `x` through elements above `x`. -/
theorem exists_walk_hasse (x : P) : ∃ p : (hasse P).Walk ⊤ x, ∀ v ∈ p.support, x ≤ v := by
  induction x using (Finite.wellFounded_of_trans_of_irrefl fun a b : P => b < a).induction with
  | h x ih =>
    rcases eq_or_ne x ⊤ with rfl | hx
    · exact ⟨.nil, fun v hv => by simp_all⟩
    · obtain ⟨y, hxy, -⟩ := exists_covBy_le_of_lt hx.lt_top
      obtain ⟨p, hp⟩ := ih y hxy.lt
      refine ⟨p.concat (hasse_adj.2 (Or.inr hxy)), fun v hv => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      exacts [hxy.le.trans (hp v hv), le_rfl]

variable (hP : ∀ x a b : P, x ≤ a → x ≤ b → a ≤ b ∨ b ≤ a)

include hP

/-- **Ancestors in a Hasse diagram** with chains above every element: the ancestors of `x` are the
elements `v ≥ x`. -/
theorem isAncestor_hasse_iff {v x : P} : IsAncestor (hasse P) ⊤ v x ↔ x ≤ v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_hasse x
    exact hp v (h p)
  · intro h p
    have key : ∀ {a x : P} (p : (hasse P).Walk a x), x ≤ v → (a = v ∨ ¬ a ≤ v) →
        v ∈ p.support := by
      intro a x p
      induction p with
      | nil => exact fun h h' => by simp [h'.resolve_right (not_not_intro h)]
      | @cons a b x hab p ih =>
        intro hx ha
        rw [Walk.support_cons]
        rcases ha with rfl | ha
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (ih hx ?_)
          by_cases hb : b ≤ v
          · refine Or.inl ?_
            rcases hab with hab | hab
            · exact (ha (hab.le.trans hb)).elim
            · rcases hP b a v hab.le hb with h1 | h1
              · exact (ha h1).elim
              · exact hab.eq_or_eq hb h1 |>.elim Eq.symm fun h => (ha h.ge).elim
          · exact Or.inr hb
    refine key p h ?_
    by_cases h' : (⊤ : P) ≤ v
    exacts [Or.inl (top_le_iff.1 h').symm, Or.inr h']

/-- **The Hasse diagram of a finite poset with a greatest element is a tree** if the elements above
every element form a chain. -/
theorem isTree_hasse : (hasse P).IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have : Nonempty P := ⟨⊤⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, -⟩ := exists_walk_hasse x
    obtain ⟨q, -⟩ := exists_walk_hasse y
    exact ⟨p.reverse.append q⟩
  · choose! π hπ using fun (x : P) (hx : x ≠ ⊤) =>
      (exists_covBy_le_of_lt hx.lt_top).imp fun _ h => h.1
    let f : {x : P // x ≠ ⊤} → (hasse P).edgeSet := fun x => ⟨s(x.1, π x), Or.inl (hπ x x.2)⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · have h3 := (hπ x x.2).lt
          have h4 := (hπ y y.2).lt
          rw [h2] at h3
          rw [← h1] at h4
          exact (lt_asymm h3 h4).elim
      · have key : ∀ {a b : P}, a ⋖ b → ∃ x : {x : P // x ≠ ⊤}, (f x).1 = s(a, b) := by
          intro a b hab
          have ha : a ≠ ⊤ := (hab.lt.trans_le le_top).ne
          refine ⟨⟨a, ha⟩, congrArg (fun c => s(a, c)) ?_⟩
          have h1 := hπ a ha
          rcases hP a _ _ h1.le hab.le with h | h
          · exact (hab.eq_or_eq h1.le h).resolve_left h1.ne'
          · exact ((h1.eq_or_eq hab.le h).resolve_left hab.ne').symm
        rintro ⟨e, he⟩
        induction e with | h a b =>
        rcases he with h | h
        · exact (key h).imp fun x hx => Subtype.ext hx
        · exact (key h).imp fun x hx => Subtype.ext (hx.trans Sym2.eq_swap)
    classical
    rw [← Nat.card_congr (Equiv.ofBijective f hf), ← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe (⊤ : P))

end Hasse

/-! ### Laminar families -/

variable {n : ℕ}

/-- **A laminar family** of clusters: a family of subsets of `{1, …, n}` with at least `2` and at
most `n - 1` elements, any two of which are nested or disjoint. The subsets are regarded as subsets
of `{0, …, n}` that do not contain `0`. -/
structure IsLaminarFamily (n : ℕ) (F : Set (Finset (Fin (n + 1)))) : Prop where
  /-- The members do not contain the label `0` of the root. -/
  zero_notMem : ∀ S ∈ F, 0 ∉ S
  /-- The members have at least two elements. -/
  two_le_card : ∀ S ∈ F, 2 ≤ S.card
  /-- The members have less than `n` elements. -/
  card_lt : ∀ S ∈ F, S.card < n
  /-- Two members are nested or disjoint. -/
  nestedOrDisjoint : ∀ S ∈ F, ∀ S' ∈ F, S.NestedOrDisjoint S'

/-- A subfamily of a laminar family is laminar. -/
theorem IsLaminarFamily.mono {F F' : Set (Finset (Fin (n + 1)))} (h : IsLaminarFamily n F)
    (hF : F' ⊆ F) : IsLaminarFamily n F' :=
  ⟨fun S hS => h.1 S (hF hS), fun S hS => h.2 S (hF hS), fun S hS => h.3 S (hF hS),
    fun S hS S' hS' => h.4 S (hF hS) S' (hF hS')⟩

theorem card_erase_zero (n : ℕ) : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- The family `F` together with the sets that are clusters of every tree: the set of all labels,
the set of all labels except `0`, and the sets `{i}` for `i ≠ 0`. -/
def allClusters (F : Set (Finset (Fin (n + 1)))) : Set (Finset (Fin (n + 1))) :=
  {S | S = Finset.univ ∨ S = Finset.univ.erase 0 ∨ (∃ i ≠ 0, S = {i}) ∨ S ∈ F}

namespace LabeledTree

variable (T : LabeledTree n)

/-- The clusters of an `n`-tree with at least `2` and at most `n - 1` elements. -/
def internalClusters : Set (Finset (Fin (n + 1))) :=
  {S | S ∈ range T.cluster ∧ 0 ∉ S ∧ 2 ≤ S.card ∧ S.card < n}

/-- **The clusters of an `n`-tree form a laminar family.** -/
theorem isLaminarFamily_internalClusters : IsLaminarFamily n T.internalClusters where
  zero_notMem _ h := h.2.1
  two_le_card _ h := h.2.2.1
  card_lt _ h := h.2.2.2
  nestedOrDisjoint := by
    rintro _ ⟨⟨v, rfl⟩, -⟩ _ ⟨⟨x, rfl⟩, -⟩
    exact Finset.nestedOrDisjoint_def.2 (cluster_nestedOrDisjoint v x)

variable {T} in
/-- The cluster of a neighbour of the root is the set of all labels except `0`. -/
theorem cluster_eq_erase_of_adj_root {c : T.V} (h : T.graph.Adj T.root c) :
    T.cluster c = Finset.univ.erase 0 := by
  ext i
  rw [Finset.mem_erase, and_iff_left (Finset.mem_univ i)]
  constructor
  · rintro hi rfl
    exact h.ne (zero_mem_cluster_iff.1 hi).symm
  · intro hi
    obtain ⟨d, hd, -, hd'⟩ := IsAncestor.exists_child T.isTree
      (IsAncestor.root (r := T.root) (T.leaf i)) (T.leaf_injective.ne hi.symm)
    obtain ⟨a, ha⟩ := ncard_eq_one.1 (T.ncard_leaf 0)
    have h1 : c = a := by simpa [ha] using (T.graph.mem_neighborSet (T.leaf 0) _).2 h
    have h2 : d = a := by simpa [ha] using (T.graph.mem_neighborSet (T.leaf 0) _).2 hd
    rw [mem_cluster, h1, ← h2]
    exact hd'

/-- **All clusters of an `n`-tree**: the set of all labels, the set of all labels except `0`, the
sets `{i}` for `i ≠ 0`, and the clusters with at least `2` and at most `n - 1` elements. -/
theorem range_cluster : range T.cluster = allClusters T.internalClusters := by
  ext S
  constructor
  · rintro ⟨v, rfl⟩
    by_cases h0 : 0 ∈ T.cluster v
    · exact Or.inl (zero_mem_cluster_iff.1 h0 ▸ cluster_root)
    · have hsub : T.cluster v ⊆ Finset.univ.erase 0 := fun i hi =>
        Finset.mem_erase.2 ⟨fun h => h0 (h ▸ hi), Finset.mem_univ i⟩
      have hle := Finset.card_le_card hsub
      rw [card_erase_zero] at hle
      rcases hle.eq_or_lt with h1 | h1
      · refine Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hsub ?_))
        rw [card_erase_zero, h1]
      · have hpos := (T.cluster_nonempty v).card_pos
        by_cases h2 : 2 ≤ (T.cluster v).card
        · exact Or.inr (Or.inr (Or.inr ⟨⟨v, rfl⟩, h0, h2, h1⟩))
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by omega : (T.cluster v).card = 1)
          refine Or.inr (Or.inr (Or.inl ⟨i, ?_, hi⟩))
          rintro rfl
          exact h0 (hi ▸ Finset.mem_singleton_self _)
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | h)
    · exact ⟨T.root, cluster_root⟩
    · obtain ⟨a, ha⟩ := ncard_eq_one.1 (T.ncard_leaf 0)
      have h1 : a ∈ T.graph.neighborSet (T.leaf 0) := ha ▸ mem_singleton a
      exact ⟨a, cluster_eq_erase_of_adj_root h1⟩
    · exact ⟨T.leaf i, cluster_leaf hi⟩
    · exact h.1

/-- Two `n`-trees are isomorphic if and only if they have the same clusters with at least `2` and at
most `n - 1` elements. -/
theorem isIsomorphic_iff_internalClusters {T T' : LabeledTree n} :
    IsIsomorphic T T' ↔ T.internalClusters = T'.internalClusters := by
  rw [isIsomorphic_iff]
  refine ⟨fun h => by simp only [internalClusters, h], fun h => ?_⟩
  rw [T.range_cluster, T'.range_cluster, h]

end LabeledTree

/-! ### The tree of a laminar family -/

section OfLaminar

variable {F : Set (Finset (Fin (n + 1)))}

instance : OrderTop (allClusters F) where
  top := ⟨Finset.univ, Or.inl rfl⟩
  le_top S := Finset.subset_univ S.1

theorem coe_top_allClusters : ((⊤ : allClusters F) : Finset (Fin (n + 1))) = Finset.univ := rfl

/-- The vertex `{i}` of the tree of a laminar family. -/
def singletonCluster (i : Fin (n + 1)) (hi : i ≠ 0) : allClusters F :=
  ⟨{i}, Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))⟩

/-- The vertex `{1, …, n}` of the tree of a laminar family. -/
def eraseCluster : allClusters F := ⟨Finset.univ.erase 0, Or.inr (Or.inl rfl)⟩

namespace IsLaminarFamily

theorem nonempty (hF : IsLaminarFamily n F) (hn : 1 ≤ n) (S : allClusters F) :
    S.1.Nonempty := by
  obtain ⟨S, rfl | rfl | ⟨i, -, rfl⟩ | h⟩ := S
  · exact ⟨0, Finset.mem_univ _⟩
  · rw [← Finset.card_pos, card_erase_zero]
    exact hn
  · exact Finset.singleton_nonempty i
  · rw [← Finset.card_pos]
    exact two_pos.trans_le (hF.two_le_card S h)

theorem eq_top_or_zero_notMem (hF : IsLaminarFamily n F) (S : allClusters F) :
    S = ⊤ ∨ 0 ∉ S.1 := by
  obtain ⟨S, rfl | rfl | ⟨i, hi, rfl⟩ | h⟩ := S
  · exact Or.inl rfl
  · exact Or.inr (Finset.notMem_erase _ _)
  · exact Or.inr fun h => hi (Finset.mem_singleton.1 h).symm
  · exact Or.inr (hF.zero_notMem S h)

/-- Any two of the sets that belong to the tree of a laminar family are nested or disjoint. -/
theorem nestedOrDisjoint_allClusters (hF : IsLaminarFamily n F) (S S' : allClusters F) :
    S.1.NestedOrDisjoint S'.1 := by
  rcases hF.eq_top_or_zero_notMem S with rfl | h0
  · exact .of_superset (Finset.subset_univ _)
  rcases hF.eq_top_or_zero_notMem S' with rfl | h0'
  · exact .of_subset (Finset.subset_univ _)
  have hsub : ∀ {S : Finset (Fin (n + 1))}, 0 ∉ S → S ⊆ Finset.univ.erase 0 := fun h i hi =>
    Finset.mem_erase.2 ⟨fun h' => h (h' ▸ hi), Finset.mem_univ i⟩
  have hsing : ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))),
      ({i} : Finset (Fin (n + 1))).NestedOrDisjoint S := fun i S => by
    by_cases h : i ∈ S
    · exact .of_subset (Finset.singleton_subset_iff.2 h)
    · exact .of_disjoint (Finset.disjoint_singleton_left.2 h)
  obtain ⟨S, rfl | rfl | ⟨i, hi, rfl⟩ | h⟩ := S
  · exact .of_superset (Finset.subset_univ _)
  · exact .of_superset (hsub h0')
  · exact hsing i _
  obtain ⟨S', rfl | rfl | ⟨i, hi, rfl⟩ | h'⟩ := S'
  · exact .of_subset (Finset.subset_univ _)
  · exact .of_subset (hsub h0)
  · exact (hsing i _).symm
  · exact hF.nestedOrDisjoint S h S' h'

/-- The sets that contain a given one form a chain. -/
theorem chain_allClusters (hF : IsLaminarFamily n F) (hn : 1 ≤ n) (S A B : allClusters F)
    (hA : S ≤ A) (hB : S ≤ B) : A ≤ B ∨ B ≤ A := by
  rcases Finset.nestedOrDisjoint_def.1 (hF.nestedOrDisjoint_allClusters A B) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨i, hi⟩ := hF.nonempty hn S
    exact (Finset.disjoint_left.1 h (hA hi) (hB hi)).elim

variable (F) in
/-- The leaves of the tree of a laminar family: the set of all labels for the label `0`, and the
sets `{i}` for the labels `i ≠ 0`. -/
def leafCluster (i : Fin (n + 1)) : allClusters F :=
  if h : i = 0 then ⊤ else singletonCluster i h

theorem leafCluster_zero : leafCluster F 0 = ⊤ := dite_eq_left rfl

theorem coe_leafCluster {i : Fin (n + 1)} (hi : i ≠ 0) : (leafCluster F i).1 = {i} := by
  rw [leafCluster, dite_eq_right hi]
  rfl

theorem leafCluster_le_iff (hF : IsLaminarFamily n F) {i : Fin (n + 1)} {S : allClusters F} :
    leafCluster F i ≤ S ↔ i ∈ S.1 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [leafCluster_zero, top_le_iff]
    exact ⟨fun h => h ▸ Finset.mem_univ _, fun h =>
      (hF.eq_top_or_zero_notMem S).resolve_right fun h' => h' h⟩
  · rw [← Subtype.coe_le_coe, coe_leafCluster hi]
    exact Finset.singleton_subset_iff

theorem leafCluster_injective (hn : 1 ≤ n) : Function.Injective (leafCluster F) := by
  have key : ∀ i : Fin (n + 1), i ≠ 0 → leafCluster F i ≠ ⊤ := by
    intro i hi h
    have h1 := congrArg (fun S : allClusters F => S.1.card) h
    simp only [coe_leafCluster hi, Finset.card_singleton, coe_top_allClusters, Finset.card_univ,
      Fintype.card_fin] at h1
    omega
  intro i j h
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · exact (key j hj (h.symm.trans leafCluster_zero)).elim
  · exact (key i hi (h.trans leafCluster_zero)).elim
  · have h1 := congrArg Subtype.val h
    rwa [coe_leafCluster hi, coe_leafCluster hj, Finset.singleton_inj] at h1

/-- The vertices of the tree of a laminar family that are not leaves have at least three
neighbours. -/
theorem two_lt_ncard_neighborSet (hF : IsLaminarFamily n F) (hn : 2 ≤ n) {S : allClusters F}
    (hS : S ∉ range (leafCluster F)) : 2 < ((hasse (allClusters F)).neighborSet S).ncard := by
  have htop : S ≠ ⊤ := fun h => hS ⟨0, leafCluster_zero.trans h.symm⟩
  have hlt : ∀ i ∈ S.1, leafCluster F i < S := fun i hi =>
    lt_of_le_of_ne (hF.leafCluster_le_iff.2 hi) fun h => hS ⟨i, h⟩
  obtain ⟨A, hA, -⟩ := exists_covBy_le_of_lt htop.lt_top
  obtain ⟨i, hi⟩ := hF.nonempty (by omega) S
  obtain ⟨B, hiB, hB⟩ := exists_le_covBy_of_lt (hlt i hi)
  obtain ⟨j, hj, hjB⟩ := Finset.not_subset.1 (show ¬ S.1 ⊆ B.1 from hB.lt.not_ge)
  obtain ⟨C, hjC, hC⟩ := exists_le_covBy_of_lt (hlt j hj)
  refine (two_lt_ncard_iff (toFinite _)).2 ⟨A, B, C, Or.inl hA, Or.inr hB, Or.inr hC,
    (hB.lt.trans hA.lt).ne', (hC.lt.trans hA.lt).ne', ?_⟩
  rintro rfl
  exact hjB (hF.leafCluster_le_iff.1 hjC)

/-- The leaves of the tree of a laminar family have one neighbour. -/
theorem ncard_neighborSet_leafCluster (hF : IsLaminarFamily n F) (hn : 2 ≤ n)
    (i : Fin (n + 1)) : ((hasse (allClusters F)).neighborSet (leafCluster F i)).ncard = 1 := by
  rw [ncard_eq_one]
  rcases eq_or_ne i 0 with rfl | hi
  · have hlt : (eraseCluster : allClusters F) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      exact Finset.notMem_erase (0 : Fin (n + 1)) Finset.univ
        ((congrArg Subtype.val h).ge (Finset.mem_univ 0))
    have hle : ∀ S : allClusters F, S ≠ ⊤ → S ≤ eraseCluster := fun S hS i hi =>
      Finset.mem_erase.2 ⟨fun h => (hF.eq_top_or_zero_notMem S).resolve_left hS (h ▸ hi),
        Finset.mem_univ i⟩
    refine ⟨eraseCluster, Set.ext fun S => ?_⟩
    rw [leafCluster_zero, mem_neighborSet, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact (h.lt.not_ge le_top).elim
      · exact ((h.eq_or_eq (hle S h.ne) hlt.le).resolve_right hlt.ne).symm
    · rintro rfl
      exact Or.inr ⟨hlt, fun S h1 h2 => h1.not_ge (hle S h2.ne)⟩
  · have hne : leafCluster F i ≠ ⊤ := fun h =>
      hi (leafCluster_injective (by omega) (h.trans leafCluster_zero.symm))
    obtain ⟨A, hA, -⟩ := exists_covBy_le_of_lt hne.lt_top
    refine ⟨A, Set.ext fun S => ?_⟩
    rw [mem_neighborSet, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · rcases hF.chain_allClusters (by omega) _ _ _ h.le hA.le with h1 | h1
        · exact (hA.eq_or_eq h.le h1).resolve_left h.ne'
        · exact ((h.eq_or_eq hA.le h1).resolve_left hA.ne').symm
      · have h1 : S.1 ⊂ {i} := by
          rw [← coe_leafCluster (F := F) hi]
          exact h.lt
        exact ((hF.nonempty (by omega) S).ne_empty (Finset.ssubset_singleton_iff.1 h1)).elim
    · rintro rfl
      exact Or.inl hA

/-- **The tree of a laminar family** `F`: its vertices are the sets in `F`, the set of all labels,
the set of all labels except `0` and the sets `{i}` for `i ≠ 0`; two of them are adjacent if one
contains the other one and no other of these sets lies between them. -/
noncomputable def toLabeledTree (hF : IsLaminarFamily n F) (hn : 2 ≤ n) : LabeledTree n where
  V := allClusters F
  finite := toFinite _
  graph := hasse (allClusters F)
  isTree := isTree_hasse (hF.chain_allClusters (by omega))
  leaf := leafCluster F
  leaf_injective := leafCluster_injective (by omega)
  ncard_eq_one_iff S := by
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hS
      have := hF.two_lt_ncard_neighborSet hn hS
      omega
    · rintro ⟨i, rfl⟩
      exact hF.ncard_neighborSet_leafCluster hn i
  ncard_ne_two S h := by
    by_cases hS : S ∈ range (leafCluster F)
    · obtain ⟨i, rfl⟩ := hS
      rw [hF.ncard_neighborSet_leafCluster hn i] at h
      omega
    · have := hF.two_lt_ncard_neighborSet hn hS
      omega

/-- The cluster of a vertex of the tree of a laminar family is this vertex. -/
theorem cluster_toLabeledTree (hF : IsLaminarFamily n F) (hn : 2 ≤ n) (S : allClusters F) :
    (hF.toLabeledTree hn).cluster S = S.1 := by
  ext i
  refine LabeledTree.mem_cluster.trans ?_
  change IsAncestor (hasse (allClusters F)) (leafCluster F 0) S (leafCluster F i) ↔ _
  rw [leafCluster_zero]
  exact (isAncestor_hasse_iff (hF.chain_allClusters (by omega))).trans hF.leafCluster_le_iff

/-- **Every laminar family is the family of the clusters of an `n`-tree** with at least `2` and at
most `n - 1` elements. -/
theorem internalClusters_toLabeledTree (hF : IsLaminarFamily n F) (hn : 2 ≤ n) :
    (hF.toLabeledTree hn).internalClusters = F := by
  ext S
  constructor
  · rintro ⟨⟨(A : allClusters F), hA⟩, h0, h2, h3⟩
    obtain rfl : A.1 = S := (cluster_toLabeledTree hF hn A).symm.trans hA
    obtain ⟨A, rfl | rfl | ⟨i, hi, rfl⟩ | h⟩ := A
    · exact (h0 (Finset.mem_univ _)).elim
    · exact (h3.ne (card_erase_zero n)).elim
    · exact absurd h2 (by simp)
    · exact h
  · intro h
    exact ⟨⟨(⟨S, Or.inr (Or.inr (Or.inr h))⟩ : allClusters F), cluster_toLabeledTree hF hn _⟩,
      hF.zero_notMem S h, hF.two_le_card S h, hF.card_lt S h⟩

end IsLaminarFamily

end OfLaminar

/-! ### The classification -/

variable (n) in
/-- Isomorphism of `n`-trees as an equivalence relation. -/
def treeSetoid : Setoid (LabeledTree n) where
  r := LabeledTree.IsIsomorphic
  iseqv := ⟨.refl, .symm, .trans⟩

/-- **The isomorphism classes of `n`-trees correspond to the laminar families** of subsets of
`{1, …, n}` with at least `2` and at most `n - 1` elements. A tree corresponds to the family of its
clusters with these numbers of elements. -/
noncomputable def isomorphismClassEquiv (hn : 2 ≤ n) :
    Quotient (treeSetoid n) ≃ {F : Set (Finset (Fin (n + 1))) // IsLaminarFamily n F} :=
  Equiv.ofBijective
    (Quotient.lift (fun T => ⟨T.internalClusters, T.isLaminarFamily_internalClusters⟩) fun _ _ h =>
      Subtype.ext (LabeledTree.isIsomorphic_iff_internalClusters.1 h))
    ⟨by
      rintro ⟨T⟩ ⟨T'⟩ h
      exact Quotient.sound (LabeledTree.isIsomorphic_iff_internalClusters.2
        (congrArg Subtype.val h)),
    fun F => ⟨⟦F.2.toLabeledTree hn⟧, Subtype.ext (F.2.internalClusters_toLabeledTree hn)⟩⟩

@[simp] theorem isomorphismClassEquiv_mk (hn : 2 ≤ n) (T : LabeledTree n) :
    (isomorphismClassEquiv hn (Quotient.mk (treeSetoid n) T)).1 = T.internalClusters := rfl

namespace LabeledTree

/-! ### Internal edges -/

variable (T : LabeledTree n)

/-- **The internal edges** of an `n`-tree: the edges between vertices that are not leaves. -/
def internalEdges : Set (Sym2 T.V) := {e | e ∈ T.graph.edgeSet ∧ ∀ v ∈ e, v ∉ range T.leaf}

variable {T} in
/-- The cluster of a vertex that is not a leaf has at least two elements. -/
theorem two_le_card_cluster {v : T.V} (hv : v ∉ range T.leaf) : 2 ≤ (T.cluster v).card := by
  obtain ⟨c, -, -, hc, -, hc', -⟩ := T.exists_two_children hv
  have h1 := Finset.card_lt_card (cluster_ssubset_of_adj hc hc')
  have h2 := (T.cluster_nonempty c).card_pos
  omega

variable {T} in
/-- If `v` and its child `c` are not leaves, then the cluster of `c` belongs to the laminar family
of the tree. -/
theorem cluster_mem_internalClusters {v c : T.V} (h : T.graph.Adj v c) (h' : T.Anc v c)
    (hv : v ∉ range T.leaf) (hc : c ∉ range T.leaf) : T.cluster c ∈ T.internalClusters := by
  refine ⟨⟨c, rfl⟩, fun h0 => hc ⟨0, (zero_mem_cluster_iff.1 h0).symm⟩, two_le_card_cluster hc, ?_⟩
  refine (Finset.card_lt_card (cluster_ssubset_of_adj h h')).trans_le
    (le_of_le_of_eq (Finset.card_le_card ?_) (card_erase_zero n))
  exact fun i hi => Finset.mem_erase.2
    ⟨fun h0 => hv ⟨0, (zero_mem_cluster_iff.1 (h0 ▸ hi)).symm⟩, Finset.mem_univ i⟩

/-- Every cluster with at least `2` and at most `n - 1` elements belongs to the lower vertex of an
internal edge. -/
theorem exists_internalEdge {S : Finset (Fin (n + 1))} (hS : S ∈ T.internalClusters) :
    ∃ v c, T.graph.Adj v c ∧ T.Anc v c ∧ v ∉ range T.leaf ∧ c ∉ range T.leaf ∧
      T.cluster c = S := by
  obtain ⟨⟨c, rfl⟩, h0, h2, h3⟩ := hS
  have hcr : c ≠ T.root := fun h => h0 (zero_mem_cluster_iff.2 h)
  obtain ⟨v, hvc, h4, h5⟩ := IsAncestor.exists_parent T.isTree hcr
  have hvc' : T.Anc v c := (h4 v).2 (Or.inr (.refl v))
  refine ⟨v, c, hvc, hvc', ?_, ?_, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi
    · rw [cluster_eq_erase_of_adj_root hvc, card_erase_zero] at h3
      exact lt_irrefl _ h3
    · exact hvc.ne (T.eq_leaf_of_anc hi hvc').symm
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi
    · exact hcr rfl
    · rw [cluster_leaf hi, Finset.card_singleton] at h2
      omega

/-- **The internal edges of an `n`-tree correspond to its clusters** with at least `2` and at most
`n - 1` elements: the edge between `v` and its child `c` corresponds to the cluster of `c`. -/
theorem exists_equiv_internalEdges :
    ∃ e : T.internalEdges ≃ T.internalClusters, ∀ (v c : T.V) (h : s(v, c) ∈ T.internalEdges),
      T.Anc v c → (e ⟨s(v, c), h⟩ : Finset (Fin (n + 1))) = T.cluster c := by
  choose v c hvc hvc' hv hc hS using fun S : T.internalClusters => T.exists_internalEdge S.2
  let f : T.internalClusters → T.internalEdges := fun S => ⟨s(v S, c S), hvc S, fun x hx => by
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [hv S, hc S]⟩
  have hf : ∀ (S : T.internalClusters) (a b : T.V), T.Anc a b → (f S).1 = s(a, b) → b = c S := by
    intro S a b hab h
    rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact h2.symm
    · rw [← h1, ← h2] at hab
      rw [← h1]
      exact IsAncestor.antisymm T.isTree.connected (hvc' S) hab
  have hbij : Function.Bijective f := by
    constructor
    · intro S S' h
      have := hf S (v S') (c S') (hvc' S') (congrArg Subtype.val h)
      exact Subtype.ext ((hS S).symm.trans ((congrArg T.cluster this.symm).trans (hS S')))
    · have key : ∀ (a b : T.V) (h : s(a, b) ∈ T.internalEdges), T.Anc a b →
          ∃ S, f S = ⟨s(a, b), h⟩ := by
        intro a b h hab
        refine ⟨⟨T.cluster b, cluster_mem_internalClusters h.1 hab (h.2 a (Sym2.mem_mk_left a b))
          (h.2 b (Sym2.mem_mk_right a b))⟩, Subtype.ext ?_⟩
        generalize hSb : (⟨T.cluster b, _⟩ : T.internalClusters) = S
        have h1 : c S = b := T.cluster_injective ((hS S).trans (congrArg Subtype.val hSb).symm)
        have h2 : T.graph.Adj (v S) b := h1 ▸ hvc S
        have h3 : T.Anc (v S) b := h1 ▸ hvc' S
        have h4 : v S = a := IsAncestor.eq_of_adj T.isTree h2 h.1 h3 hab
        change s(v S, c S) = s(a, b)
        rw [h1, h4]
      rintro ⟨e, he⟩
      induction e with | h a b =>
      rcases IsAncestor.or_of_adj (r := T.root) T.isTree he.1 with h | h
      · exact key a b he h
      · obtain ⟨S, hS⟩ := key b a (by rwa [Sym2.eq_swap]) h
        exact ⟨S, hS.trans (Subtype.ext Sym2.eq_swap)⟩
  refine ⟨(Equiv.ofBijective f hbij).symm, fun a b h hab => ?_⟩
  obtain ⟨S, hS'⟩ := hbij.2 ⟨s(a, b), h⟩
  rw [(Equiv.symm_apply_eq _).2 hS'.symm, hf S a b hab (congrArg Subtype.val hS'), hS]

theorem ncard_internalEdges : T.internalEdges.ncard = T.internalClusters.ncard :=
  Nat.card_congr T.exists_equiv_internalEdges.choose

/-- An `n`-tree has at most `n - 1` vertices that are not leaves. -/
theorem ncard_compl_range_leaf_add_one_le : (range T.leaf)ᶜ.ncard + 1 ≤ n := by
  classical
  have := Fintype.ofFinite T.V
  have h1 := T.graph.sum_degrees_eq_twice_card_edges
  have h2 := T.isTree.card_edgeFinset
  have hdeg : ∀ v, T.graph.degree v = (T.graph.neighborSet v).ncard := fun v => by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    rfl
  let L : Finset T.V := Finset.univ.image T.leaf
  have hL : L.card = n + 1 := by
    rw [Finset.card_image_of_injective _ T.leaf_injective, Finset.card_univ, Fintype.card_fin]
  have hLc : (range T.leaf)ᶜ.ncard = Lᶜ.card := by
    rw [← ncard_coe_finset]
    congr 1
    ext v
    simp [L]
  have h3 : ∑ v ∈ L, T.graph.degree v = L.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    rw [hdeg, T.ncard_leaf]
  have h4 : Lᶜ.card * 3 ≤ ∑ v ∈ Lᶜ, T.graph.degree v := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    have hv' : v ∉ range T.leaf := fun ⟨i, hi⟩ => Finset.mem_compl.1 hv
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
    have h5 : (T.graph.neighborSet v).ncard ≠ 1 := fun h => hv' ((T.ncard_eq_one_iff v).1 h)
    have h6 := T.ncard_ne_two v
    have h7 : (T.graph.neighborSet v).ncard ≠ 0 := by
      obtain ⟨c, -, -, hc, -⟩ := T.exists_two_children hv'
      exact ncard_ne_zero_of_mem ((T.graph.mem_neighborSet _ _).2 hc)
    rw [hdeg]
    omega
  have h5 := Finset.sum_add_sum_compl L fun v => T.graph.degree v
  have h6 := Finset.card_add_card_compl L
  omega

/-- **An `n`-tree has at most `n - 2` internal edges.** -/
theorem ncard_internalEdges_le (hn : 2 ≤ n) : T.internalEdges.ncard ≤ n - 2 := by
  have h1 := T.ncard_compl_range_leaf_add_one_le
  -- the neighbour of the root is not a leaf, and its cluster does not belong to the family
  obtain ⟨a, ha⟩ := ncard_eq_one.1 (T.ncard_leaf 0)
  have ha' : T.graph.Adj T.root a :=
    (T.graph.mem_neighborSet _ _).1 (ha ▸ mem_singleton a : a ∈ T.graph.neighborSet (T.leaf 0))
  have hac := cluster_eq_erase_of_adj_root ha'
  have hal : a ∉ range T.leaf := by
    rintro ⟨i, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi
    · exact ha'.ne rfl
    · have := congrArg Finset.card hac
      rw [cluster_leaf hi, card_erase_zero, Finset.card_singleton] at this
      omega
  have h2 : T.internalClusters ⊆ T.cluster '' ((range T.leaf)ᶜ \ {a}) := by
    intro S hS
    obtain ⟨v, c, -, -, -, hc, rfl⟩ := T.exists_internalEdge hS
    refine ⟨c, ⟨hc, ?_⟩, rfl⟩
    rintro rfl
    have := hS.2.2.2
    rw [hac, card_erase_zero] at this
    exact lt_irrefl _ this
  have h3 := (ncard_le_ncard h2 (toFinite _)).trans (ncard_image_le (toFinite _))
  rw [ncard_sdiff_singleton_of_mem hal] at h3
  rw [ncard_internalEdges]
  omega

/-- **Every number between `0` and `n - 2`** is the number of the internal edges of an `n`-tree. -/
theorem exists_ncard_internalEdges_eq (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n - 2) :
    ∃ T : LabeledTree n, T.internalEdges.ncard = k := by
  -- the sets `{1, …, j + 2}` for `j < k`
  let A : ℕ → Finset (Fin (n + 1)) := fun j => Finset.univ.filter fun i => i ≠ 0 ∧ (i : ℕ) ≤ j + 2
  have hA : ∀ j < k, (A j).card = j + 2 := by
    intro j hj
    have : A j = (Finset.Icc 1 (j + 2)).attachFin fun i hi => by
        have := Finset.mem_Icc.1 hi
        omega := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_Icc, ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    rw [this, Finset.card_attachFin, Nat.card_Icc]
    omega
  have hmono : ∀ {i j}, i ≤ j → A i ⊆ A j := fun {i j} h x hx => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.trans (by omega)⟩
  have hF : IsLaminarFamily n (A '' Iio k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨j, -, rfl⟩
      simp [A]
    · rintro _ ⟨j, hj, rfl⟩
      rw [hA j hj]
      omega
    · rintro _ ⟨j, hj, rfl⟩
      rw [hA j hj]
      have : j < k := hj
      omega
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      rcases le_total i j with h | h
      exacts [.of_subset (hmono h), .of_superset (hmono h)]
  refine ⟨hF.toLabeledTree hn, ?_⟩
  have hinj : InjOn A (Iio k) := by
    intro i hi j hj h
    have := congrArg Finset.card h
    rw [hA i hi, hA j hj] at this
    omega
  rw [ncard_internalEdges, hF.internalClusters_toLabeledTree hn, hinj.ncard_image, ncard_Iio_nat]

end LabeledTree

end TopComb

module

public import TopComb.Kneser.NeighborhoodWedge

/-!
# Chapter 17, Section 3: the neighbourhood complex of a Kneser graph

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 17.3.4, pp. 304–306: Proposition 17.28,
Definition 17.29 and the matching after it.

The Kneser graph `KG_{n,k}` is `SimpleGraph.kneserGraph (Fin n) k`, its neighbourhood complex is
`neighborhoodPre`, and the set `[n]` is `Fin n`, the numbers `0, …, n - 1`. The poset
`Bip(KG_{n,k})` of the complete bipartite subgraphs is `bipCells (kneserGraph (Fin n) k).Adj`. The
poset `P_{n,k}` is the dual of `KneserPair n k`, the poset of the pairs of disjoint subsets of `[n]`
with at least `k` elements, ordered by inclusion of both sets.
-/

@[expose] public section

open Finset OrderDual SimpleGraph
open TopComb TopComb.KneserPair TopComb.ProductComplex TauCeti
open TauCeti.SetLike TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap symmDiff

namespace CombinatorialAlgebraicTopology

variable {n k : ℕ}

/-! ### Proposition 17.28 -/

/-- **Proposition 17.28** (p. 304). For `k ≥ 1` and `n ≥ 2k` the neighbourhood complex of the Kneser
graph `KG_{n,k}` is homotopy equivalent to a wedge of spheres of dimension `n - 2k`; in particular
it is `(n - 2k - 1)`-connected. The number of the spheres is
`∑ m ∈ [k, n), m.choose (k - 1) * (m - k).choose (n - 2k)`. -/
theorem proposition_17_28 (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Nonempty (Nerve.Poly (neighborhoodPre (kneserGraph (Fin n) k)) ≃ₕ
      TopCat.sphereBouquet
        (∑ m ∈ Ico k n, m.choose (k - 1) * (m - k).choose (n - 2 * k)) (n - 2 * k)) ∧
    ConnGE (Nerve.Poly (neighborhoodPre (kneserGraph (Fin n) k))) ((n : ℤ) - 2 * k - 1) := by
  rw [← sphereCount_eq_sum hk hn]
  exact ⟨nonempty_homotopyEquiv_sphereBouquet_kneser hk hn, NeighborhoodComplex.connGE_kneser hk⟩

/-- **Proposition 17.28** (p. 304), the case `n = 2k`. The simplices of the neighbourhood complex
are its vertices, the `k`-element subsets of `[2k]`, and the complex is homotopy equivalent to a
wedge of `(2k).choose k - 1` spheres of dimension `0`. -/
theorem proposition_17_28_two_mul (hk : 1 ≤ k) :
    (∀ T, T ∈ neighborhoodPre (kneserGraph (Fin (2 * k)) k) ↔ ∃ s, T = {s}) ∧
    Fintype.card {s : Finset (Fin (2 * k)) // #s = k} = (2 * k).choose k ∧
    Nonempty (Nerve.Poly (neighborhoodPre (kneserGraph (Fin (2 * k)) k)) ≃ₕ
      TopCat.sphereBouquet ((2 * k).choose k - 1) 0) :=
  ⟨fun _ => mem_neighborhoodPre_kneserGraph_two_mul hk, by
    rw [Fintype.card_finset_len, Fintype.card_fin],
    nonempty_homotopyEquiv_sphereBouquet_kneser_two_mul hk⟩

/-- The proof of **Proposition 17.28** (p. 304). The closure operator `φ` on the face poset of the
neighbourhood complex: `φ(Σ)` is the set of the `k`-element subsets of `⋃ Σ`. -/
def proposition_17_28_closure (n : ℕ) (hk : 1 ≤ k) :
    ClosureOperator (Face (neighborhoodPre (kneserGraph (Fin n) k))) :=
  (kneserFaceInsertion hk).gc.closureOperator

theorem mem_proposition_17_28_closure (hk : 1 ≤ k)
    {T : Face (neighborhoodPre (kneserGraph (Fin n) k))} {s : {s : Finset (Fin n) // #s = k}} :
    s ∈ (proposition_17_28_closure n hk T).1 ↔ s.1 ⊆ T.1.biUnion Subtype.val := mem_kneserSubsets

/-- The proof of **Proposition 17.28** (p. 304). The image of `φ` is isomorphic to the poset of the
subsets `S` of `[n]` with `k ≤ |S| ≤ n - k`, and the order complex of the face poset collapses to
the order complex of the image. -/
theorem proposition_17_28_collapsesTo (n : ℕ) (hk : 1 ≤ k) :
    ∃ g : RankSelected.Layer n k (n - k) ↪o Face (neighborhoodPre (kneserGraph (Fin n) k)),
      Set.range g = Set.range (proposition_17_28_closure n hk) ∧
      CollapsesTo
        (orderComplex
          (Face (neighborhoodPre (kneserGraph (Fin n) k)))).toPreAbstractSimplicialComplex
        ((orderComplex (RankSelected.Layer n k (n - k))).toPreAbstractSimplicialComplex.map g) := by
  refine ⟨⟨⟨kneserLayerFace hk, (kneserFaceInsertion hk).u_injective⟩,
    (kneserFaceInsertion hk).u_le_u_iff⟩, Set.Subset.antisymm ?_ ?_, collapsesTo_kneserLayer hk⟩
  · rintro _ ⟨S, rfl⟩
    exact ⟨kneserLayerFace hk S, (kneserFaceInsertion hk).gc.u_l_u_eq_u S⟩
  · rintro _ ⟨T, rfl⟩
    exact ⟨kneserFaceUnion T, rfl⟩

/-! ### Definition 17.29 -/

/-- The text before **Definition 17.29** (p. 305). The closure operator `ψ` on `Bip(KG_{n,k})`: it
maps `(Σ₁, Σ₂)` to the pair of the sets of the `k`-element subsets of `⋃ Σ₁` and of `⋃ Σ₂`. -/
def definition_17_29_closure (n : ℕ) (hk : 1 ≤ k) :
    ClosureOperator (bipCells (kneserGraph (Fin n) k).Adj) :=
  (kneserBipInsertion hk).gc.closureOperator

theorem mem_definition_17_29_closure (hk : 1 ≤ k) {T : bipCells (kneserGraph (Fin n) k).Adj}
    {s : {s : Finset (Fin n) // #s = k}} :
    (s ∈ (definition_17_29_closure n hk T).1.1.1 ↔ s.1 ⊆ T.1.1.1.biUnion Subtype.val) ∧
      (s ∈ (definition_17_29_closure n hk T).1.2.1 ↔ s.1 ⊆ T.1.2.1.biUnion Subtype.val) :=
  ⟨mem_kneserSubsets, mem_kneserSubsets⟩

open scoped Classical in
/-- The text before **Definition 17.29** (p. 305). The image of `ψ` is isomorphic to the poset of
the pairs of disjoint subsets of `[n]` with at least `k` elements, and the order complex of
`Bip(KG_{n,k})` collapses to the order complex of the image. -/
theorem definition_17_29_collapsesTo (n : ℕ) (hk : 1 ≤ k) :
    ∃ g : KneserPair n k ↪o bipCells (kneserGraph (Fin n) k).Adj,
      Set.range g = Set.range (definition_17_29_closure n hk) ∧
      CollapsesTo
        (orderComplex (bipCells (kneserGraph (Fin n) k).Adj)).toPreAbstractSimplicialComplex
        ((orderComplex (KneserPair n k)).toPreAbstractSimplicialComplex.map g) := by
  refine ⟨⟨⟨kneserPairBip hk, (kneserBipInsertion hk).u_injective⟩,
    (kneserBipInsertion hk).u_le_u_iff⟩, Set.Subset.antisymm ?_ ?_, collapsesTo_kneserPair hk⟩
  · rintro _ ⟨S, rfl⟩
    exact ⟨kneserPairBip hk S, (kneserBipInsertion hk).gc.u_l_u_eq_u S⟩
  · rintro _ ⟨T, rfl⟩
    exact ⟨kneserBipUnion T, rfl⟩

variable (n k) in
/-- **Definition 17.29** (p. 305). The cubical Kneser complex `KC_{n,k}`, as a subcomplex of the
cube `[0, 1]ⁿ`: the faces of the cube with at least `k` coordinates equal to `1` and at least `k`
coordinates equal to `0`. -/
abbrev definition_17_29 : ProductComplex (Fin n) Bool := cubicalKneserComplex n k

variable (n k) in
/-- **Definition 17.29** (p. 305). The face poset of `KC_{n,k}` is `P_{n,k}`: the pairs `(S₁, S₂)`
of disjoint subsets of `[n]` with at least `k` elements, where `(T₁, T₂) ≥ (S₁, S₂)` if and only if
`T₁ ⊆ S₁` and `T₂ ⊆ S₂`. -/
def definition_17_29_iso : definition_17_29 n k ≃o (KneserPair n k)ᵒᵈ := cubicalKneserIso n k

/-- The text before **Definition 17.29** (p. 305). The order on `P_{n,k}`. -/
theorem definition_17_29_le {S T : KneserPair n k} :
    toDual S ≤ toDual T ↔ T.1.1 ⊆ S.1.1 ∧ T.1.2 ⊆ S.1.2 := Iff.rfl

/-- The text before **Definition 17.29** (p. 305). The intervals of `P_{n,k}` are Boolean lattices:
the interval between `(T₁, T₂)` and `(S₁, S₂)` with `T₁ ⊆ S₁` and `T₂ ⊆ S₂` is isomorphic to the
poset of the subsets of `(S₁ ∪ S₂) ∖ (T₁ ∪ T₂)`. -/
def definition_17_29_interval {T S : KneserPair n k} (h : T ≤ S) :
    Set.Icc T S ≃o Set.Iic ((S.1.1 ∪ S.1.2) \ (T.1.1 ∪ T.1.2)) := iccIso h

/-- The text after **Definition 17.29** (p. 305), for `n ≥ 2k`. The dimension of `KC_{n,k}` is
`n - 2k`: the dimension of the cell of `(S₁, S₂)` is `n - |S₁| - |S₂|`, it is at most `n - 2k`, and
this value occurs. -/
theorem definition_17_29_dim (hn : 2 * k ≤ n) :
    (∀ η : definition_17_29 n k, dim η.1 + #(ofDual (definition_17_29_iso n k η)).1.1 +
      #(ofDual (definition_17_29_iso n k η)).1.2 = n) ∧
    (∀ η ∈ definition_17_29 n k, dim η ≤ n - 2 * k) ∧
    ∃ η : definition_17_29 n k, dim η.1 = n - 2 * k :=
  ⟨fun η => dim_add_card_add_card η.1, fun _ => dim_le_of_mem_cubicalKneserComplex,
    exists_dim_eq hn⟩

/-- The text after **Definition 17.29** (p. 305). The maximal cells of `KC_{n,k}` are the pairs with
`|S₁| = |S₂| = k`; the vertices are the pairs `(S, [n] ∖ S)`. -/
theorem definition_17_29_cells (η : definition_17_29 n k) :
    (IsMax η ↔ #(ofDual (definition_17_29_iso n k η)).1.1 = k ∧
      #(ofDual (definition_17_29_iso n k η)).1.2 = k) ∧
    (IsMin η ↔ (ofDual (definition_17_29_iso n k η)).1.2 =
      ((ofDual (definition_17_29_iso n k η)).1.1)ᶜ) :=
  ⟨isMax_iff, isMin_iff⟩

/-- The text before **Definition 17.29** (p. 305). The neighbourhood complex of `KG_{n,k}` is
homotopy equivalent to the cubical Kneser complex. -/
theorem definition_17_29_homotopyEquiv (n : ℕ) (hk : 1 ≤ k) :
    Nonempty (Nerve.Poly (neighborhoodPre (kneserGraph (Fin n) k)) ≃ₕ
      (definition_17_29 n k).pointSet) :=
  nonempty_homotopyEquiv_cubicalKneserComplex n hk

/-! ### The matching on the cubical Kneser complex -/

/-- **The matching after Definition 17.29** (p. 306), for `k ≥ 1`. There is an acyclic matching on
the poset `P_{n,k}` such that every pair `(S₁, S₂)` that is not critical is matched as follows. Let
`m` be the largest element that is not in `S₂`, and let `t` be the largest element less than `m`
that is not in `S₁`. If `S₁ ∖ {m}` has at least `k` elements, the partner is `(S₁ ⊕ {m}, S₂)`;
otherwise it is `(S₁, S₂ ⊕ {t})`. -/
theorem matching_17_29 (n : ℕ) (hk : 1 ≤ k) :
    ∃ M : PosetMatching (KneserPair n k)ᵒᵈ, M.IsAcyclic ∧
      ∀ S : KneserPair n k, toDual S ∈ M.lower →
        ∃ m, IsGreatest {i | i ∉ S.1.2} m ∧
          (k ≤ #(S.1.1 \ {m}) → (ofDual (M.up (toDual S))).1 = (S.1.1 ∆ {m}, S.1.2)) ∧
          (¬ k ≤ #(S.1.1 \ {m}) → ∃ t, IsGreatest {i | i ∉ S.1.1 ∧ i < m} t ∧
            (ofDual (M.up (toDual S))).1 = (S.1.1, S.1.2 ∆ {t})) := by
  refine ⟨matching n k, isAcyclic_matching hk, fun S hS => ?_⟩
  obtain ⟨m, hm⟩ := exists_mem_lastFree_of_pos hk S
  have hm' := lastFree_eq_singleton hm
  refine ⟨m, ⟨(mem_lastFree.mp hm).1, fun j hj => (mem_lastFree.mp hm).2 j hj⟩,
    fun h => ?_, fun h => ?_⟩
  · rw [up_matching hS, ← hm']
    exact coe_flip_of_le (hm' ▸ h)
  · have h₁ : ¬ k ≤ #(S.1.1 \ lastFree S.1.2) := hm' ▸ h
    have hne := (mem_lower_matching.mp hS).ne
    have h₂ : k ≤ #(S.1.2 \ nextFree S.1.1 S.1.2) := by
      by_contra h₂
      exact hne (flip_of_not_le h₁ h₂)
    have h₃ := coe_flip_of_le' h₁ h₂
    obtain ⟨t, ht⟩ : (nextFree S.1.1 S.1.2).Nonempty := by
      by_contra h₀
      rw [not_nonempty_iff_eq_empty] at h₀
      rw [h₀, ← bot_eq_empty, symmDiff_bot] at h₃
      exact hne (Subtype.ext h₃)
    have ht' := (mem_nextFree_iff hm).mp ht
    refine ⟨t, ⟨ht'.1, fun j hj => ht'.2 j hj.1 hj.2⟩, ?_⟩
    rw [up_matching hS, ← nextFree_eq_singleton ht]
    exact h₃

/-- **The critical cells of the matching after Definition 17.29** (p. 306), for `n ≥ 2k ≥ 2`. The
matching on the cells of `KC_{n,k}` is acyclic. A cell `(S₁, S₂)` is critical if and only if it is
the vertex `({1, …, k}, {k + 1, …, n})`, or `|S₁| = |S₂| = k` and there are `m ∈ S₁` and `t ∈ S₂`
with `t < m` such that all elements greater than `m` belong to `S₂` and all elements between `t` and
`m` belong to `S₁`. The cells of the second kind have dimension `n - 2k`, and their number is `∑ m ∈
[k, n), m.choose (k - 1) * (m - k).choose (n - 2k)`. -/
theorem matching_17_29_critical (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (cubicalKneserMatching n k).IsAcyclic ∧
    (∀ η : definition_17_29 n k, η ∈ (cubicalKneserMatching n k).critical ↔
      (toKneserPair η).1 =
        (univ.filter fun i : Fin n => (i : ℕ) < k, univ.filter fun i : Fin n => k ≤ (i : ℕ)) ∨
      #(toKneserPair η).1.1 = k ∧ #(toKneserPair η).1.2 = k ∧
        ∃ m ∈ (toKneserPair η).1.1, ∃ t ∈ (toKneserPair η).1.2, t < m ∧
          (∀ i, m < i → i ∈ (toKneserPair η).1.2) ∧
          ∀ i, t < i → i < m → i ∈ (toKneserPair η).1.1) ∧
    (∀ η : definition_17_29 n k, IsCriticalPair (toKneserPair η) → dim η.1 = n - 2 * k) ∧
    Fintype.card {S : KneserPair n k // IsCriticalPair S} =
      ∑ m ∈ Ico k n, m.choose (k - 1) * (m - k).choose (n - 2 * k) :=
  ⟨isAcyclic_cubicalKneserMatching hk, fun _ => (mem_critical_cubicalKneserMatching hk hn).trans
    (or_congr Subtype.ext_iff isCriticalPair_iff), fun _ => dim_of_isCriticalPair,
    card_isCriticalPair hk hn⟩

/-- The end of **Section 17.3.4** (p. 306), for `n ≥ 2k ≥ 2`. The cubical Kneser complex is homotopy
equivalent to a wedge of spheres of dimension `n - 2k`, one for each critical cell other than the
critical vertex. -/
theorem matching_17_29_homotopyEquiv (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Nonempty ((definition_17_29 n k).pointSet ≃ₕ
      TopCat.sphereBouquet
        (∑ m ∈ Ico k n, m.choose (k - 1) * (m - k).choose (n - 2 * k)) (n - 2 * k)) := by
  rw [← sphereCount_eq_sum hk hn]
  exact nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex hk hn

end CombinatorialAlgebraicTopology

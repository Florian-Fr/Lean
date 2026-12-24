module

public import TopComb.Morse.CollapseSequence
public import TopComb.Morse.Independence
public import TopComb.Morse.LatticeComplex

/-!
# Chapter 11, Section 2: applications of discrete Morse theory

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.2, pp. 190–199: Remark 11.14,
Propositions 11.16 and 11.17 with the remark after 11.17, Definition 11.20 and Theorem 11.21.

The independence complex of a graph `G` is `TopComb.IndCx.indCx G`, the path `L_n` with `n` vertices
is `SimpleGraph.pathGraph n`, and the cycle `C_n` is `SimpleGraph.cycleGraph n`; for `n = 2` the
cycle is one edge. The sphere `S^{k-1}` is the unit sphere of `ℝ^k`, and `S^{k-1} ∨ S^{k-1}` is
`TopCat.sphereBouquet 2 (k - 1)`. The sequences of collapses are `CollapsesTo` for simplicial
complexes and `TopComb.CellPoset.CollapsesTo` for CW complexes. The simplicial complexes consist of
nonempty simplices. -/

@[expose] public section

open TopComb TopComb.IndCx TauCeti TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex Finset Topology
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u

/-! ### Remark 11.14 -/

section Remark

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}

/-- **Remark 11.14** (p. 190). If a CW complex collapses to a subcomplex `Δ_c`, then there is an
acyclic matching whose critical cells are the cells of `Δ_c`. This is the converse of Theorem
11.13(a). -/
theorem remark_11_14 [CWComplex C] {L : RelCWComplex.Subcomplex C}
    (h : CellPoset.CollapsesTo ⊤ L) : ∃ M : PosetMatching (CellPoset C), M.IsAcyclic ∧
      (∀ a ∈ M.lower, CellPoset.IsRegularPair a (M.up a)) ∧ M.critical = CellPoset.cells L :=
  CellPoset.exists_isAcyclic_of_collapsesTo h

/-- **Remark 11.14** (p. 190), for a finite CW complex: together with Theorem 11.13(a), the
subcomplexes to which the complex collapses are those given by acyclic matchings. -/
theorem remark_11_14_iff [CWComplex C] [RelCWComplex.Finite C] {L : RelCWComplex.Subcomplex C} :
    CellPoset.CollapsesTo ⊤ L ↔ ∃ M : PosetMatching (CellPoset C), M.IsAcyclic ∧
      (∀ a ∈ M.lower, CellPoset.IsRegularPair a (M.up a)) ∧ M.critical = CellPoset.cells L :=
  CellPoset.collapsesTo_iff_exists_isAcyclic

/-- **Remark 11.14** (p. 190), the matching induced by the sequence. Let `K 0 ⊇ K 1 ⊇ … ⊇ K n` be
sets of cells such that `K (i + 1)` is obtained from the lower set `K i` by the removal of a free
pair `a i < b i`. Then the matching that consists of these pairs is acyclic. -/
theorem remark_11_14_sequence {P : Type u} [PartialOrder P] {n : ℕ} {K : ℕ → Set P} {a b : ℕ → P}
    (h₀ : IsLowerSet (K 0)) (hlt : ∀ i < n, a i < b i) (hmem : ∀ i < n, b i ∈ K i)
    (hfree : ∀ i < n, ∀ x ∈ K i, a i ≤ x → x = a i ∨ x = b i)
    (hK : ∀ i < n, K (i + 1) = K i \ {a i, b i}) :
    ∃ M : PosetMatching P, M.IsAcyclic ∧ M.pairs = {p | ∃ i < n, p = (a i, b i)} ∧
      K 0 \ K n = {x | x ∉ M.critical} :=
  PosetMatching.exists_isAcyclic_of_freePairs h₀ hlt hmem hfree hK

/-- **Remark 11.14** (p. 190), the last sentence. A finite regular CW complex is collapsible if and
only if there is an acyclic matching on its nonempty cells with exactly one critical cell, which is
a vertex. -/
theorem remark_11_14_collapsible [CWComplex C] [CW.IsRegularCW C] [RelCWComplex.Finite C] :
    CellPoset.IsCollapsible C ↔ ∃ M : PosetMatching (CellPoset C), M.IsAcyclic ∧
      ∃ v, IsMin v ∧ M.critical = {v} :=
  CellPoset.isCollapsible_iff_exists_isAcyclic

/-- **Remark 11.14** (p. 190), the last sentence with the empty cell. A finite regular CW complex is
collapsible if and only if there is a complete acyclic matching on the poset of its cells together
with the empty cell. -/
theorem remark_11_14_complete [CWComplex C] [CW.IsRegularCW C] [RelCWComplex.Finite C] :
    CellPoset.IsCollapsible C ↔
      ∃ N : PosetMatching (WithBot (CellPoset C)), N.IsAcyclic ∧ N.critical = ∅ :=
  CellPoset.isCollapsible_iff_withBot

/-- **Remark 11.14** (p. 190), the last sentence for a finite simplicial complex. -/
theorem remark_11_14_simplicial {ι : Type u} {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    (Collapsible K ↔
      ∃ M : PosetMatching (Face K), M.IsAcyclic ∧ ∃ v, IsMin v ∧ M.critical = {v}) ∧
    (Collapsible K ↔ ∃ N : PosetMatching (WithBot (Face K)), N.IsAcyclic ∧ N.critical = ∅) :=
  ⟨PosetMatching.collapsible_iff_exists_isAcyclic hK, PosetMatching.collapsible_iff_withBot hK⟩

end Remark

/-! ### Independence complexes of paths and cycles -/

/-- **Proposition 11.16** (p. 193). For `n ≥ 1` the independence complex of the path `L_n` is
homotopy equivalent to `S^{k-1}` for `n = 3k`, contractible for `n = 3k + 1`, and homotopy
equivalent to `S^k` for `n = 3k + 2`. -/
theorem proposition_11_16 {n k : ℕ} (hn : 1 ≤ n) :
    (n = 3 * k → Nonempty ((indCx (SimpleGraph.pathGraph n)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)) ∧
    (n = 3 * k + 1 → ContractibleSpace (indCx (SimpleGraph.pathGraph n)).Realization) ∧
    (n = 3 * k + 2 → Nonempty ((indCx (SimpleGraph.pathGraph n)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => IndCx.nonempty_homotopyEquiv_sphere_pathGraph (.inl h)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact IndCx.nonempty_homotopyEquiv_sphere_pathGraph (.inr (by omega))
  · subst h
    exact IndCx.contractibleSpace_pathGraph k

/-- The text after **Proposition 11.16** (p. 194). For `n = 3k + 1` the independence complex of the
path `L_n` is collapsible. -/
theorem proposition_11_16_collapsible (k : ℕ) :
    Collapsible (indCx (SimpleGraph.pathGraph (3 * k + 1))).toPreAbstractSimplicialComplex :=
  IndCx.collapsible_pathGraph k

/-- The text after **Proposition 11.16** (p. 194). For `n = 3k` with `k ≥ 1`, and for `n = 3 (k - 1)
+ 2`, there is a sequence of collapses of the independence complex of the path `L_n` to a
triangulated sphere of dimension `k - 1`: the `k`-fold join of two points, that is, the boundary of
the cross-polytope of dimension `k`. -/
theorem proposition_11_16_collapsesTo {n k : ℕ} (hk : 1 ≤ k) (hn : n = 3 * k ∨ n + 1 = 3 * k) :
    ∃ g : Fin k × Bool → Fin n, Function.Injective g ∧
      CollapsesTo (indCx (SimpleGraph.pathGraph n)).toPreAbstractSimplicialComplex
        ((Nerve.crossBoundary k).map g) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h₁, h₂⟩ := IndCx.IsInducedPath.collapsesTo_crossBoundary (k := j) (by omega)
    (IndCx.isInducedPath_pathGraph m)
  refine ⟨_, h₁, ?_⟩
  have h : (indCx (SimpleGraph.pathGraph (m + 1))).toPreAbstractSimplicialComplex =
      indPre (SimpleGraph.pathGraph (m + 1)) ((range (m + 1)).image (Fin.ofNat (m + 1))) := by
    rw [IndCx.image_ofNat_range]
    refine SetLike.ext fun σ => ?_
    exact and_congr_right fun _ => ⟨fun h => ⟨subset_univ σ, h⟩, fun h => h.2⟩
  rw [h]
  exact h₂

/-- **Proposition 11.17** (p. 194). For `n ≥ 2` the independence complex of the cycle `C_n` is
homotopy equivalent to `S^{k-1} ∨ S^{k-1}` for `n = 3k`, and to `S^{k-1}` for `n = 3k ± 1`. -/
theorem proposition_11_17 {n k : ℕ} (hn : 2 ≤ n) :
    (n = 3 * k → Nonempty ((indCx (SimpleGraph.cycleGraph n)).Realization ≃ₕ
      TopCat.sphereBouquet 2 (k - 1))) ∧
    (n = 3 * k + 1 ∨ n + 1 = 3 * k → Nonempty ((indCx (SimpleGraph.cycleGraph n)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  · subst h
    exact IndCx.nonempty_homotopyEquiv_sphereBouquet_cycleGraph j
  · exact IndCx.nonempty_homotopyEquiv_sphere_cycleGraph (by omega)

/-- The **remark after Proposition 11.17** (p. 195). For `n = 3k` with `k ≥ 1` the inclusion of the
path `L_{3k}` in the cycle `C_{3k+1}` induces a homotopy equivalence of the independence complexes.
In particular it induces isomorphisms of the homology groups, with coefficients in every commutative
ring. The path has the vertices `0, …, 3k - 1` of the cycle. -/
theorem remark_after_11_17 {k : ℕ} (hk : 1 ≤ k) :
    ∃ i : SimplicialMap
        (indCx (SimpleGraph.pathGraph (3 * k))).toPreAbstractSimplicialComplex
        (indCx (SimpleGraph.cycleGraph (3 * k + 1))).toPreAbstractSimplicialComplex,
      (∀ x, i x = x.castSucc) ∧
      (∃ e : (indCx (SimpleGraph.pathGraph (3 * k))).Realization ≃ₕ
          (indCx (SimpleGraph.cycleGraph (3 * k + 1))).Realization,
        e.toFun = i.realizationMap) ∧
      ∀ (R : Type) [CommRing R] (m : ℕ),
        Function.Bijective (i.realizationMap.singularHomologyMap R m) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨IndCx.pathToCycle (3 * j + 1), fun _ => rfl, IndCx.exists_homotopyEquiv_pathToCycle j,
    fun R _ m => IndCx.bijective_singularHomologyMap_pathToCycle R j m⟩

/-! ### The complex `J(L)` of a lattice -/

section Lattice

variable (L : Type u) [Lattice L] [BoundedOrder L]

/-- **Definition 11.20** (p. 199). For a lattice `L` with `0̂` and `1̂`, the complex `J(L)` has the
elements of `L̄ = L ∖ {0̂, 1̂}` as vertices, and its simplices are the nonempty finite sets of such
elements whose meet is different from `0̂`. -/
abbrev definition_11_20 : AbstractSimplicialComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤} := boundedComplex L

variable {L}

/-- **Definition 11.20** (p. 199), the simplices of `J(L)`. -/
theorem definition_11_20_mem {S : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} :
    S ∈ definition_11_20 L ↔ S.Nonempty ∧ S.inf Subtype.val ≠ ⊥ := mem_boundedComplex

variable (L) in
/-- **Theorem 11.21** (p. 199). For a finite lattice `L` the complex `J(L)` collapses to the order
complex of `L̄`. -/
theorem theorem_11_21 [Finite L] : CollapsesTo (definition_11_20 L).toPreAbstractSimplicialComplex
    (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  boundedComplex_collapsesTo L

variable [DecidableEq {x : L | x ≠ ⊥ ∧ x ≠ ⊤}]

variable (L) in
/-- **Theorem 11.21** (p. 199), the matching of the proof. There is an acyclic matching on the
simplices of `J(L)` whose critical simplices are the chains. If `S` is not a chain, then `S` is
matched with `S ∪ {a}` or `S ∖ {a}`, where `a = a(S)` is the meet of the elements of `S` that are
not comparable to all elements of `S`. -/
theorem theorem_11_21_matching :
    ∃ M : PosetMatching (Face (definition_11_20 L).toPreAbstractSimplicialComplex), M.IsAcyclic ∧
      (∀ S, S ∈ M.critical ↔ IsChain (· ≤ ·) (S.1 : Set {x : L | x ≠ ⊥ ∧ x ≠ ⊤})) ∧
      (∀ S, S ∈ M.lower ↔ ∃ a, IsMeetToggle S.1 a ∧ a ∉ S.1) ∧
      ∀ S ∈ M.lower, ∀ a, IsMeetToggle S.1 a → (M.up S).1 = insert a S.1 := by
  have key {S : Finset {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} (hS : S ∈ boundedComplex L) {a}
      (ha : IsMeetToggle S a) : insert a S ∈ boundedComplex L :=
    mem_boundedComplex.mpr ⟨insert_nonempty _ _, by
      rw [ha.inf_insert]
      exact (mem_boundedComplex.mp hS).2⟩
  have hlow (S : Face (boundedComplex L).toPreAbstractSimplicialComplex) :
      S ∈ (boundedComplexMatching (boundedComplex L).toPreAbstractSimplicialComplex).lower ↔
        ∃ a, IsMeetToggle S.1 a ∧ a ∉ S.1 :=
    mem_lower_boundedComplexMatching.trans
      ⟨fun ⟨a, ha, h, _⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h, key S.2 ha⟩⟩
  refine ⟨boundedComplexMatching _, isAcyclic_boundedComplexMatching,
    fun _ => mem_critical_boundedComplexMatching_self, hlow, fun S hS a ha => ?_⟩
  obtain ⟨b, hb, hbS⟩ := (hlow S).mp hS
  obtain rfl := hb.unique ha
  exact coe_up_boundedComplexMatching hb hbS (key S.2 hb)

/-- **Theorem 11.21** (p. 199), for a subcomplex. If a finite subcomplex `K` of `J(L)` contains with
every simplex `S` that is not a chain the simplex `S ∪ {a(S)}`, then the matching restricts to `K`,
and `K` collapses to the complex of its chains. -/
theorem theorem_11_21_subcomplex
    {K : PreAbstractSimplicialComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}} (hfin : K.faces.Finite)
    (hK : ∀ S ∈ K, S ∈ definition_11_20 L)
    (hins : ∀ S ∈ K, ∀ a, IsMeetToggle S a → insert a S ∈ K) :
    CollapsesTo K (K ⊓ (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex) :=
  collapsesTo_inf_orderComplex hfin hK hins

end Lattice

end CombinatorialAlgebraicTopology

module

public import TopComb.Carriers.VertexCarrier
public import TopComb.ConnectedPartitions.RootedTrees
public import TopComb.ConnectedPartitions.Rounding
public import TopComb.HigherBasisComplexes.MatroidCells

/-!
# The theorem of Győri and Lovász

`TopComb.ConnectedPartitions.exists_connected_partition`: let `G` be a finite graph in which no two
vertices can be separated by removing fewer than `k` other vertices, let `v₁, …, v_k` be different
vertices, and let `n₁, …, n_k` be positive integers with sum `|V|`. Then `V` has a partition into
sets `V₁, …, V_k` such that `V_i` contains `v_i`, has `n_i` elements, and induces a connected
subgraph.

The proof follows the topological proof of Lovász. For a set `I` of indices let `G_I` be the graph with
a new vertex that is joined to the `v_i` with `i ∈ I`. The higher basis complexes of the branching
greedoids of the graphs `G_I` are `(|I| - 2)`-connected subcomplexes of the one for all indices. So
there is a map from the simplex on the indices to this complex that maps the face `I` into the
complex of `G_I`. The numbers of vertices in the branches of spanning trees define an affine map from
the complex to `ℝ^k`. By the theorem of Knaster, Kuratowski and Mazurkiewicz the composition takes
the value `(n₁, …, n_k)`. This gives a fractional partition, which is rounded with Hall's theorem.

## References

* L. Lovász, *A homology theory for spanning trees of a graph*, Acta Math. Acad. Sci. Hungar. 30
  (1977), 241–251.
* E. Győri, *On division of graphs to connected subgraphs*, Combinatorics (Keszthely, 1976), Colloq.
  Math. Soc. János Bolyai 18 (1978), 485–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 6.1.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex TopologicalSpace TauCeti.SetLike
open TopComb.Carriers TopComb.Greedoids TopComb.HigherBasisComplexes

namespace TopComb.ConnectedPartitions

variable {V ι : Type*} [DecidableEq V] {G : SimpleGraph V} {v : ι → V} {I J : Finset ι} {k : ℕ}

/-- A tree in a graph is a tree in every larger graph. -/
theorem isBranching_mono {W : Type*} [DecidableEq W] {H H' : SimpleGraph W} (hH : H ≤ H') {a : W}
    {T : Finset (Sym2 W)} {S : Finset W} (h : IsBranching H a T S) : IsBranching H' a T S := by
  induction h with
  | root => exact .root
  | step _ hv hw hvw ih => exact ih.step hv hw (hH hvw)

section Finite

variable [Finite V]

omit [DecidableEq V] [Finite V] in
theorem connected_apexGraph (hG : ∀ x y, G.IsVertexReachable k x y) (hv : Function.Injective v)
    (hI : I.card ≤ k) (hne : I.Nonempty) : (apexGraph G v I).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨none, fun w =>
    (isVertexReachable_apexGraph hG hv hI w).reachable (by exact_mod_cast hne.card_pos.ne')⟩

/-- The rank of the branching greedoid is the number of vertices of `G`. -/
theorem rank_apexGraph (hG : ∀ x y, G.IsVertexReachable k x y) (hv : Function.Injective v)
    (hI : I.card ≤ k) (hne : I.Nonempty) :
    (branching (apexGraph G v I) none).rank = Nat.card V := by
  have h := rank_branching (a := none) (connected_apexGraph hG hv hI hne)
  rw [Finite.card_option] at h
  omega

/-- **The cells of the graphs `apexGraph G v I`.** -/
def treeCells (G : SimpleGraph V) (v : ι → V) (I : Finset ι) :
    Set (Set (Finset (Sym2 (Option V)))) :=
  basisCells (branching (apexGraph G v I) none) I.card

theorem treeCells_mono (hG : ∀ x y, G.IsVertexReachable k x y) (hv : Function.Injective v)
    (hJ : J.card ≤ k) (hne : I.Nonempty) (hIJ : I ⊆ J) : treeCells G v I ⊆ treeCells G v J :=
  basisCells_mono (fun _ ⟨S, hS⟩ => ⟨S, isBranching_mono (apexGraph_mono hIJ) hS⟩)
    ((rank_apexGraph hG hv ((card_le_card hIJ).trans hJ) hne).trans
      (rank_apexGraph hG hv hJ (hne.mono hIJ)).symm) (card_le_card hIJ)

/-- The higher basis complex of `apexGraph G v I` is `(|I| - 2)`-connected. -/
theorem isConnBelow_treeCells (hG : ∀ x y, G.IsVertexReachable k x y) (hv : Function.Injective v)
    (hI : I.card ≤ k) (hne : I.Nonempty) :
    IsConnBelow (I.card - 1) (orderComplex (treeCells G v I)).Realization :=
  isConnBelow_basisCells isInterval_branching
    (isKConnected_branching (isVertexReachable_apexGraph hG hv hI)) hne.card_pos

end Finite

variable [Fintype V]

/-- The theorem of Győri and Lovász for `d + 1` vertices, with a map instead of a partition. -/
theorem exists_connected_map {d : ℕ} (hG : ∀ x y, G.IsVertexReachable (d + 1 : ℕ) x y)
    {v : Fin (d + 1) → V} (hv : Function.Injective v) (n : Fin (d + 1) → ℕ)
    (hsum : ∑ i, n i = Fintype.card V) : ∃ ψ : V → Fin (d + 1), (∀ i, #{w | ψ w = i} = n i) ∧
      ∀ w, ψ (v (ψ w)) = ψ w ∧ (G.induce {x | ψ x = ψ w}).Connected := by
  classical
  have hle : ∀ I : Finset (Fin (d + 1)), I.card ≤ d + 1 := fun I => by
    simpa using card_le_univ I
  let P : Type _ := treeCells G v univ
  have hfin : Fintype P := Fintype.ofFinite _
  let K : AbstractSimplicialComplex (Fin (d + 1)) := ⊤
  have hKne : ∀ σ : Face K, σ.1.Nonempty := fun σ => K.isRelLowerSet_faces.prop_of_mem σ.2
  -- the map from the simplex to the complex of trees
  let S : Face K →o Set P :=
    { toFun := fun σ => {c | c.1 ∈ treeCells G v σ.1}
      monotone' := fun σ τ h c hc => treeCells_mono hG hv (hle _) (hKne σ) h hc }
  obtain ⟨h, hh⟩ := exists_carries (Φ := vertexCarrier (orderComplex P) S) fun σ => by
    let e : S σ ≃o treeCells G v σ.1 :=
      { toFun := fun c => ⟨c.1.1, c.2⟩
        invFun := fun c => ⟨⟨c.1, treeCells_mono hG hv (hle _) (hKne σ) (subset_univ _) c.2⟩, c.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    refine (IsConnBelow.homeomorph_iff (Nerve.polyHomeomorph _ (Nerve.fullSub_le _ _)) _).1 ?_
    refine ConnectedMaps.isConnBelow_poly_fullSub_iff.2 ?_
    rw [IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso e)]
    exact isConnBelow_treeCells hG hv (hle _) (hKne σ)
  -- a spanning tree in every cell, and its branches
  have hcell : ∀ I : Finset (Fin (d + 1)), IsCellFamily (branching (apexGraph G v I) none) I.card
      (treeCells G v I) := fun I => isCellFamily_basisCells isInterval_branching
  have hbase : ∀ {I : Finset (Fin (d + 1))}, I.Nonempty → ∀ {c}, c ∈ treeCells G v I → ∀ T ∈ c,
      IsBranching (apexGraph G v I) none T univ := fun {I} hI {c} hc T hT => by
    obtain ⟨A, -, hA⟩ := (hcell I).exists_isFree c hc
    exact (isBase_branching_iff_isBranching (connected_apexGraph hG hv (hle I) hI)).1 (hA T hT).1
  choose T hT using fun c : P => (hcell univ).nonempty c.1 c.2
  have hTu := fun c : P => hbase univ_nonempty c.2 (T c) (hT c)
  choose χ hχ using fun c : P => exists_isBranchMap hv (hTu c)
  let f : P → Fin (d + 1) → ℝ := fun c j => ∑ w, if χ c w = j then (1 : ℝ) else 0
  let g : C((orderComplex P).Realization, Fin (d + 1) → ℝ) :=
    ⟨fun y j => ∑ c, y.1 c * f c j, continuous_pi fun j => continuous_finsetSum _ fun c _ =>
      ((continuous_apply c).comp (continuous_realization_coe _)).mul continuous_const⟩
  have hysum : ∀ y : (orderComplex P).Realization, ∑ c, y.1 c = 1 := fun y => by
    rw [← Realization.sum_eq_one _ y, Finsupp.sum_fintype _ _ fun _ => rfl]
  obtain ⟨x, hx⟩ := exists_eq_of_faces (g.comp h) (fun j => (n j : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun x => by
      change ∑ j, ∑ c, (h x).1 c * f c j = _
      have hf : ∀ c, ∑ j, f c j = Fintype.card V := fun c => by
        simp only [f]
        rw [sum_comm]
        simp
      rw [sum_comm]
      simp_rw [← mul_sum, hf]
      rw [← sum_mul, hysum, one_mul, ← hsum, Nat.cast_sum])
    fun x j hj => by
      change ∑ c, (h x).1 c * f c j = 0
      refine sum_eq_zero fun c _ => ?_
      by_cases hc : (h x).1 c = 0
      · rw [hc, zero_mul]
      have h1 : c.1 ∈ treeCells G v (carrier K x).1 :=
        mem_vertexCarrier.1 (hh x) (mem_coe.2 (Finsupp.mem_support_iff.2 hc))
      have h2 : ∀ w, χ c w ≠ j := fun w hw => by
        have h3 := (hχ c).mem (hbase (hKne _) h1 (T c) (hT c)) (mem_univ (some w))
        rw [carrier_val, Finsupp.mem_support_iff, hw] at h3
        exact h3 hj
      simp [f, h2]
  -- the fractional partition and its rounding
  let y := h x
  obtain ⟨ψ, hψ, hψn⟩ := exists_rounding
    (fun w j => ∑ c, y.1 c * if χ c w = j then (1 : ℝ) else 0)
    (fun w j => sum_nonneg fun c _ => mul_nonneg (Realization.nonneg _ y c) (by split_ifs <;> simp))
    (fun w => by
      rw [sum_comm]
      simp_rw [← mul_sum]
      simp [hysum]) n fun j => by
        rw [← congrFun hx j, sum_comm]
        simp_rw [← mul_sum]
        rfl
  refine ⟨ψ, hψn, ?_⟩
  have hex : ∀ w, ∃ c, c ∈ y.1.support ∧ ψ w = χ c w := fun w => by
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (hψ w).ne'
    refine ⟨c, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hc), ?_⟩
    by_contra h'
    exact right_ne_zero_of_mul hc (ite_eq_right fun h'' => h' h''.symm)
  choose c hc hcψ using hex
  -- the cells in the support form a chain
  obtain ⟨hsne, hchain⟩ := mem_orderComplex_iff'.1 (support_mem _ y)
  obtain ⟨m, hm, hmax⟩ := y.1.support.exists_maximal hsne
  have hmle : ∀ w, c w ≤ m := fun w =>
    (hchain (c w) (hc w) m hm).elim id fun h' => hmax (hc w) h'
  obtain ⟨A, -, hA⟩ := (hcell univ).exists_isFree m.1 m.2
  exact connected_of_mixed (fun w => T (c w)) (fun w => χ (c w)) (fun w => hTu (c w))
    (fun w => mem_univ _) (fun w => hχ (c w)) (fun w => (hA _ (hmle w (hT (c w)))).2) hcψ

/-- **The theorem of Győri and Lovász.** Let `G` be a finite graph in which no two vertices can be
separated by removing fewer than `k` other vertices, let `v₁, …, v_k` be different vertices, and let
`n₁, …, n_k` be positive integers with sum `|V|`. Then `V` is the disjoint union of sets
`V₁, …, V_k` such that `V_i` contains `v_i`, has `n_i` elements, and induces a connected subgraph. -/
theorem exists_connected_partition (hG : ∀ x y, G.IsVertexReachable k x y) {v : Fin k → V}
    (hv : Function.Injective v) {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (hsum : ∑ i, n i = Fintype.card V) :
    ∃ U : Fin k → Finset V, (Pairwise fun i j => Disjoint (U i) (U j)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, v i ∈ U i ∧ (U i).card = n i ∧ (G.induce (U i : Set V)).Connected := by
  classical
  rcases k with _ | d
  · have h0 : IsEmpty V := Fintype.card_eq_zero_iff.1 (by simpa using hsum.symm)
    exact ⟨fun _ => ∅, fun i => i.elim0, fun x => h0.elim x, fun i => i.elim0⟩
  obtain ⟨ψ, hψ, hconn⟩ := exists_connected_map hG hv n hsum
  refine ⟨fun i => {w | ψ w = i}, fun i j hij => disjoint_left.2 fun w hi hj => ?_,
    fun x => ⟨ψ x, by simp⟩, fun i => ?_⟩
  · exact hij ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)
  · obtain ⟨w, hw⟩ := card_pos.1 ((hψ i).symm ▸ hn i)
    obtain rfl := (mem_filter.1 hw).2
    obtain ⟨h1, h2⟩ := hconn w
    refine ⟨by simpa using h1, hψ _, ?_⟩
    have h3 : (({x | ψ x = ψ w} : Finset V) : Set V) = {x | ψ x = ψ w} := by
      ext x
      simp
    rw [h3]
    exact h2

end TopComb.ConnectedPartitions

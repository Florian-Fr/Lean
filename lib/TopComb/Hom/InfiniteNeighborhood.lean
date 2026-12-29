module

public import TopComb.Carriers.Fibers
public import TopComb.Hom.BoxComplexHomotopy
public import TopComb.Index.GIndexBounds

/-!
# Complete bipartite subgraphs and Lovász's bound for infinite graphs

The projection `(A, B) ↦ A` from the poset `Bip(s)` of complete bipartite subgraphs of a relation
`s` to the face poset of the neighbourhood complex is a homotopy equivalence for relations between
arbitrary, possibly infinite sets, and Lovász's lower bound for the chromatic number holds for
arbitrary graphs.

* `TopComb.exists_homotopyEquiv_bipFst_of_relation`: the projection `(A, B) ↦ A` is a homotopy
  equivalence of order complexes. The fiber `{(A', B) | A' ⊆ A}` over a face `A` with a common
  neighbour `w` is contractible through `(A', B) ≤ (A', B ∪ {w}) ≥ (A', {w}) ≤ (A, {w})`.
* `TopComb.add_two_le_chromaticNumber_of_isConnBelow`: **Lovász's bound** for an arbitrary graph
  `G`: if `N(G)` is `(m - 1)`-connected, then `χ(G) ≥ m + 2`. A coloring of `G` with `c` colors
  gives an equivariant map from `Bip(G)` to `Bip(K_c)`, which is a free poset with chains of at most
  `c - 1` elements.

For finite graphs these are `TopComb.exists_homotopyEquiv_bipFst` and
`TopComb.NeighborhoodComplex.natCast_le_chromaticNumber`.

## References

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978), 319–324.
* H. Adams, E. Jauhari, S. Mallick, *Homotopy connectivity of Čech complexes of spheres*,
  arXiv:2502.00122, Section 5, which uses the bound for the infinite Borsuk graph.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike TopologicalSpace
open scoped ContinuousMap

namespace TopComb

open Nerve ProductComplex Lovasz

section Projection

variable {V W : Type*}

/-- The fibers `{(A', B) | A' ⊆ A}` of the projection `(A', B) ↦ A'` from the complete bipartite
subgraphs to the neighbourhood complex are contractible, for every relation. -/
theorem contractibleSpace_bipFst_fiber (s : V → W → Prop) (A : Face (relNeighborhoodPre s)) :
    ContractibleSpace (orderComplex {p : bipCells s // bipFst s p ≤ A}).Realization := by
  classical
  obtain ⟨w, hw⟩ := A.2.2
  let f₁ : {p : bipCells s // bipFst s p ≤ A} →o {p : bipCells s // bipFst s p ≤ A} :=
    { toFun := fun p => ⟨⟨(p.1.1.1, ⟨insert w p.1.1.2.1, Finset.insert_nonempty _ _⟩),
        fun a ha b hb => by
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact hw a (p.2 ha)
          · exact p.1.2 a ha b hb⟩, p.2⟩
      monotone' := fun _ _ h => ⟨h.1, Finset.insert_subset_insert w h.2⟩ }
  let f₂ : {p : bipCells s // bipFst s p ≤ A} →o {p : bipCells s // bipFst s p ≤ A} :=
    { toFun := fun p => ⟨⟨(p.1.1.1, ⟨{w}, Finset.singleton_nonempty _⟩),
        fun a ha b hb => by
          rw [Finset.mem_singleton.1 hb]
          exact hw a (p.2 ha)⟩, p.2⟩
      monotone' := fun _ _ h => ⟨h.1, le_rfl⟩ }
  let p₀ : {p : bipCells s // bipFst s p ≤ A} :=
    ⟨⟨(⟨A.1, A.2.1⟩, ⟨{w}, Finset.singleton_nonempty _⟩), fun a ha b hb => by
      rw [Finset.mem_singleton.1 hb]
      exact hw a ha⟩, le_rfl⟩
  exact contractibleSpace_realization_orderComplex_of_zigzag' f₁ f₂ p₀
    (fun p => ⟨le_rfl, Finset.subset_insert _ _⟩)
    (fun p => ⟨le_rfl, Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)⟩)
    (fun p => ⟨p.2, le_rfl⟩)

/-- For a relation between arbitrary sets, the projection `(A, B) ↦ A` is a homotopy equivalence
from the order complex of the poset of complete bipartite subgraphs to the order complex of the face
poset of the neighbourhood complex. -/
theorem exists_homotopyEquiv_bipFst_of_relation [DecidableEq V] (s : V → W → Prop) :
    ∃ e : (orderComplex (bipCells s)).Realization ≃ₕ
        (orderComplex (Face (relNeighborhoodPre s))).Realization,
      e.toFun = (orderComplexMap (bipFst s)).realizationMap :=
  Carriers.exists_homotopyEquiv_orderComplexMap_of_contractible_Iic (bipFst s)
    (contractibleSpace_bipFst_fiber s)

/-- The order complex of the poset of complete bipartite subgraphs of an arbitrary graph is homotopy
equivalent to the neighbourhood complex. -/
theorem nonempty_homotopyEquiv_bipCells_neighborhoodPre (G : SimpleGraph V) :
    Nonempty ((orderComplex (bipCells G.Adj)).Realization ≃ₕ Poly (neighborhoodPre G)) := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_bipFst_of_relation G.Adj
  exact ⟨e.trans (orderComplexFaceHomeomorph (neighborhoodPre G)).toHomotopyEquiv⟩

end Projection

section Chromatic

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.faceMulAction isSimplicialAction_orderComplex_of_covariant
  faceMulActionPre covariantClass_face

/-- The order complex of the poset of complete bipartite subgraphs of `K_m` has `ℤ/2`-index at most
`m - 2`, since `A ∪ B` has at least two and at most `m` elements. -/
theorem gIndex_bipCells_top_le (m : ℕ) (hm : 2 ≤ m) :
    GIndex.gIndex ℤˣ (orderComplex (bipCells (⊤ : SimpleGraph (Fin m)).Adj)).Realization ≤
      ((m - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  let Q := bipCells (⊤ : SimpleGraph (Fin m)).Adj
  have : Finite Q := Subtype.finite
  let rank : Q → ℕ := fun q => q.1.1.1.card + q.1.2.1.card
  have hrank : StrictMono rank := by
    intro p q h
    have h1 : p.1.1.1 ⊆ q.1.1.1 := h.le.1
    have h2 : p.1.2.1 ⊆ q.1.2.1 := h.le.2
    refine lt_of_le_of_ne (add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2))
      fun he => ?_
    have he' : p.1.1.1.card + p.1.2.1.card = q.1.1.1.card + q.1.2.1.card := he
    have c1 := Finset.card_le_card h1
    have c2 := Finset.card_le_card h2
    have e1 := Finset.eq_of_subset_of_card_le h1 (by omega)
    have e2 := Finset.eq_of_subset_of_card_le h2 (by omega)
    exact h.not_ge ⟨e1.ge, e2.ge⟩
  have hlow (q : Q) : 2 ≤ rank q := by
    have h1 := Finset.card_pos.2 q.1.1.2
    have h2 := Finset.card_pos.2 q.1.2.2
    change 2 ≤ q.1.1.1.card + q.1.2.1.card
    omega
  have hup (q : Q) : rank q ≤ m := by
    have hd : Disjoint q.1.1.1 q.1.2.1 := Finset.disjoint_left.2 fun a ha hb => (q.2 a ha a hb) rfl
    change q.1.1.1.card + q.1.2.1.card ≤ m
    rw [← Finset.card_union_of_disjoint hd]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  refine GIndex.gIndex_le_of_dimension_le (G := ℤˣ) (orderComplex Q)
    (IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer (orderComplex Q) ℤˣ
      fun g _ hc h => eq_one_of_map_eq_orderComplex eq_one_of_smul_bip_le g hc h) ?_
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro c hc
  rw [mem_orderComplex_iff] at hc
  have hinj : Set.InjOn rank (c : Set Q) := by
    intro x hx y hy hxy
    by_contra hne
    rcases hc.2.total hx hy with h | h
    · exact (hrank (lt_of_le_of_ne h hne)).ne hxy
    · exact (hrank (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy
  have hcard : c.card ≤ (Finset.Icc 2 m).card :=
    Finset.card_le_card_of_injOn rank (fun q _ => Finset.mem_coe.2
      (Finset.mem_Icc.2 ⟨hlow q, hup q⟩)) hinj
  rw [Nat.card_Icc] at hcard
  exact_mod_cast (by omega : c.card - 1 ≤ m - 2)

/-- **Lovász's bound for arbitrary graphs** (L. Lovász, *Kneser's conjecture, chromatic number, and
homotopy*, J. Combin. Theory Ser. A 25 (1978)): if the neighbourhood complex of a graph `G`, which
may be infinite, is `(m - 1)`-connected, then `χ(G) ≥ m + 2`; that is, `χ(G) ≥ conn N(G) + 3`. -/
theorem add_two_le_chromaticNumber_of_isConnBelow {V : Type} (G : SimpleGraph V) {m : ℕ}
    (h : IsConnBelow m (Poly (neighborhoodPre G))) :
    ((m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  classical
  by_contra hlt
  obtain ⟨c, hc, hcol⟩ : ∃ c : ℕ, c < m + 2 ∧ G.Colorable c := by
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hlt))
    refine ⟨c, ?_, SimpleGraph.chromaticNumber_le_iff_colorable.1 hc.ge⟩
    rw [← hc] at hlt
    exact_mod_cast not_le.1 hlt
  obtain ⟨C⟩ := hcol
  obtain ⟨e⟩ := nonempty_homotopyEquiv_bipCells_neighborhoodPre G
  have hB : IsConnBelow m (orderComplex (bipCells G.Adj)).Realization :=
    connGE_sub_one_iff.1 ((connGE_sub_one_iff.2 h).of_homotopyEquiv e)
  -- the two color classes of an edge
  have hc2 : 2 ≤ c := by
    obtain ⟨x⟩ : Nonempty (orderComplex (bipCells G.Adj)).Realization := hB.1
    obtain ⟨p, -⟩ := ((orderComplex (bipCells G.Adj)).isRelLowerSet_faces (support_mem _ x)).1
    obtain ⟨a, ha⟩ := p.1.1.2
    obtain ⟨b, hb⟩ := p.1.2.2
    have h1 := C.valid (p.2 a ha b hb)
    have h2 := (C a).2
    have h3 := (C b).2
    have h4 : (C a).1 ≠ (C b).1 := fun h => h1 (Fin.ext h)
    omega
  have : (orderComplex (bipCells G.Adj)).IsSimplicialAction ℤˣ := inferInstance
  have := (orderComplex (bipCells G.Adj)).continuousConstSMul_realization ℤˣ
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  have h1 := GIndex.natCast_le_gIndex_of_isConnBelow (G := ℤˣ) hB
  let f : bipCells G.Adj →o bipCells (⊤ : SimpleGraph (Fin c)).Adj :=
    bipMap (s := G.Adj) (s' := (⊤ : SimpleGraph (Fin c)).Adj) C
  have hf (g : ℤˣ) (p) : orderComplexMap f (g • p) = g • orderComplexMap f p := by
    rw [orderComplexMap_apply, orderComplexMap_apply]
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [one_smul]
    · rw [bip_neg_one_smul, bip_neg_one_smul]
      rfl
  let φ : EquivariantMap ℤˣ (orderComplex (bipCells G.Adj)).Realization
      (orderComplex (bipCells (⊤ : SimpleGraph (Fin c)).Adj)).Realization :=
    { toContinuousMap := (orderComplexMap f).realizationMap
      map_smul' := fun g x => SimplicialJoin.realizationMap_smul _ _ (orderComplexMap f) hf g x }
  have h2 := (h1.trans (GIndex.gIndex_mono φ)).trans (gIndex_bipCells_top_le c hc2)
  have h3 : m ≤ c - 2 := by exact_mod_cast h2
  omega

end Chromatic

end TopComb

module

public import TopComb.Greedoids.Branching
public import TopComb.HigherBasisComplexes.FreeIntervals

/-!
# Trees with branches at given vertices

Let `G` be a graph on `V` with vertices `v i`, `i ∈ ι`. For a set `I` of indices let `apexGraph G v I`
be the graph on `Option V` that arises from `G` by adding the new vertex `none` and joining it to
the vertices `v i` with `i ∈ I`. A tree in this graph that contains the new vertex splits into
branches, and the branch of a vertex is the index `i` of the edge through which it is reached.

* `TopComb.ConnectedPartitions.isVertexReachable_apexGraph`: if `G` is `k`-connected and the `v i` are
  different, then the new vertex cannot be separated from another vertex by removing fewer than
  `|I| ≤ k` vertices.
* `TopComb.ConnectedPartitions.IsBranchMap T χ`: the map `χ : V → ι` is constant along the edges of
  `T` in `V`, and has the value `i` at `v i` if the edge from the new vertex to `v i` is in `T`.
* `TopComb.ConnectedPartitions.exists_isBranchMap`,
  `TopComb.ConnectedPartitions.IsBranchMap.eq_of_mem`: existence, and uniqueness on the tree.
* `TopComb.ConnectedPartitions.connected_of_mixed`: let `A` be a tree and let `T w` be spanning trees such
  that all intervals `[A, T w]` are free in the branching greedoid. If every vertex `w` gets its
  branch in `T w`, then the vertices with a given branch `i` induce a connected graph that contains
  `v i`, if there are any.

## References

* L. Lovász, *A homology theory for spanning trees of a graph*, Acta Math. Acad. Sci. Hungar. 30
  (1977), 241–251.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6, p. 1832.
-/

@[expose] public section

open Finset

namespace TopComb.ConnectedPartitions

open Greedoids HigherBasisComplexes

variable {V ι : Type*} {G : SimpleGraph V} {v : ι → V} {I J : Finset ι} {k : ℕ}

/-- **The graph with a new vertex** `none` that is joined to the vertices `v i`, `i ∈ I`. -/
def apexGraph (G : SimpleGraph V) (v : ι → V) (I : Finset ι) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y => ∃ i ∈ I, v i = y
    | some x, none => ∃ i ∈ I, v i = x
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    exacts [h, h, h, G.adj_symm h]⟩
  loopless := ⟨by
    rintro (_ | x) h
    exacts [h, SimpleGraph.irrefl G h]⟩

@[simp]
theorem apexGraph_adj_some {x y : V} : (apexGraph G v I).Adj (some x) (some y) ↔ G.Adj x y :=
  Iff.rfl

@[simp]
theorem apexGraph_adj_none {y : V} : (apexGraph G v I).Adj none (some y) ↔ ∃ i ∈ I, v i = y :=
  Iff.rfl

theorem apexGraph_mono (h : I ⊆ J) : apexGraph G v I ≤ apexGraph G v J := by
  rintro (_ | x) (_ | y) hxy
  · exact hxy
  · exact Exists.imp (fun i hi => ⟨h hi.1, hi.2⟩) hxy
  · exact Exists.imp (fun i hi => ⟨h hi.1, hi.2⟩) hxy
  · exact hxy

/-- **The new vertex cannot be separated** from another vertex by fewer than `|I|` vertices. -/
theorem isVertexReachable_apexGraph (hG : ∀ x y, G.IsVertexReachable k x y)
    (hv : Function.Injective v) (hI : I.card ≤ k) (w : Option V) :
    (apexGraph G v I).IsVertexReachable I.card none w := by
  classical
  rcases w with _ | w
  · exact .rfl
  rw [SimpleGraph.isVertexReachable_iff_exists_walk]
  intro s hs hn hw
  -- one of the neighbors of the new vertex is not in `s`
  obtain ⟨i, hi, his⟩ : ∃ i ∈ I, some (v i) ∉ s := by
    by_contra! h
    have h1 : ((I.map ⟨fun i => some (v i), fun i j h => hv (Option.some.inj h)⟩ :
        Finset (Option V)) : Set (Option V)) ⊆ s := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
      exact h i hi
    have h2 := Set.encard_le_encard h1
    rw [Set.encard_coe_eq_coe_finsetCard, card_map] at h2
    exact absurd hs (not_lt.2 h2)
  have hs' : (some ⁻¹' s : Set V).encard < k := by
    refine lt_of_le_of_lt ?_ (hs.trans_le (by exact_mod_cast hI))
    rw [← (Option.some_injective V).encard_image]
    exact Set.encard_le_encard (Set.image_preimage_subset _ _)
  obtain ⟨p, hp⟩ := SimpleGraph.isVertexReachable_iff_exists_walk.1 (hG (v i) w) hs' his hw
  let f : G →g apexGraph G v I := ⟨some, fun h => h⟩
  refine ⟨.cons (show (apexGraph G v I).Adj none (some (v i)) from ⟨i, hi, rfl⟩) (p.map f), ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_map, List.mem_map] at hx
  rcases hx with rfl | ⟨y, hy, rfl⟩
  · exact hn
  · exact hp y hy

/-! ### Branches -/

variable [DecidableEq V] {T A : Finset (Sym2 (Option V))} {S R : Finset (Option V)}
  {χ χ' : V → ι}

/-- **Branch maps**: `χ` is constant along the edges of `T` in `V`, and `χ (v i) = i` if the edge
from the new vertex to `v i` belongs to `T`. -/
structure IsBranchMap (v : ι → V) (T : Finset (Sym2 (Option V))) (χ : V → ι) : Prop where
  /-- The value at the neighbors of the new vertex. -/
  apply_root : ∀ i, s(none, some (v i)) ∈ T → χ (v i) = i
  /-- The map is constant along the edges in `V`. -/
  eq_of_mem_edge : ∀ x y, s(some x, some y) ∈ T → χ x = χ y

omit [DecidableEq V] in
theorem IsBranchMap.mono (h : IsBranchMap v T χ) (hA : A ⊆ T) : IsBranchMap v A χ :=
  ⟨fun i hi => h.1 i (hA hi), fun x y hxy => h.2 x y (hA hxy)⟩

/-- Every tree that contains the new vertex has a branch map. -/
theorem exists_isBranchMap [Nonempty ι] (hv : Function.Injective v)
    (h : IsBranching (apexGraph G v I) none T S) : ∃ χ, IsBranchMap v T χ := by
  classical
  induction h with
  | root => exact ⟨fun _ => Classical.arbitrary ι, by simp, by simp⟩
  | @step T S x y h hx hy hxy ih =>
    obtain ⟨χ, hχ⟩ := ih
    obtain ⟨y, rfl⟩ : ∃ y', y = some y' :=
      Option.ne_none_iff_exists'.1 fun h' => hy (h' ▸ h.root_mem)
    have hyT : ∀ z, s(z, some y) ∉ T := fun z => h.notMem hy
    have hyT' : ∀ z, s(some y, z) ∉ T := fun z => Sym2.eq_swap ▸ hyT z
    -- the value at the new vertex of the tree
    obtain ⟨j, hj0, hj⟩ : ∃ j : ι, (∀ i, x = none → v i = y → j = i) ∧
        ∀ z, x = some z → j = χ z := by
      rcases x with _ | x
      · obtain ⟨i, -, hi⟩ := hxy
        exact ⟨i, fun i' _ h' => hv (hi.trans h'.symm), by simp⟩
      · exact ⟨χ x, by simp, fun z hz => by rw [Option.some.inj hz]⟩
    have hxy' : x ≠ some y := fun h' => hy (h' ▸ hx)
    refine ⟨Function.update χ y j, fun i hi => ?_, fun a b hab => ?_⟩
    · rcases mem_insert.1 hi with hi | hi
      · rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, -⟩
        · obtain rfl := Option.some.inj h2
          rw [Function.update_self]
          exact hj0 i h1.symm rfl
        · exact absurd h1 (by simp)
      · have : v i ≠ y := fun h' => hyT _ (h' ▸ hi)
        rw [Function.update_of_ne this]
        exact hχ.1 i hi
    · rcases mem_insert.1 hab with hab | hab
      · rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain rfl := Option.some.inj h2
          have : a ≠ b := fun h' => hxy' (by rw [← h1, h'])
          rw [Function.update_self, Function.update_of_ne this]
          exact (hj a h1.symm).symm
        · obtain rfl := Option.some.inj h1
          have : b ≠ a := fun h' => hxy' (by rw [← h2, h'])
          rw [Function.update_self, Function.update_of_ne this]
          exact hj b h2.symm
      · have ha : a ≠ y := fun h' => hyT' _ (h' ▸ hab)
        have hb : b ≠ y := fun h' => hyT _ (h' ▸ hab)
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hχ.2 a b hab

/-- Two branch maps of a tree agree on its vertices. -/
theorem IsBranchMap.eq_of_mem (h : IsBranching (apexGraph G v I) none T S) (hχ : IsBranchMap v T χ)
    (hχ' : IsBranchMap v T χ') {w : V} (hw : some w ∈ S) : χ w = χ' w := by
  induction h generalizing w with
  | root => simp at hw
  | @step T S x y h hx hy hxy ih =>
    have ih := @ih (hχ.mono (subset_insert _ _)) (hχ'.mono (subset_insert _ _))
    rcases mem_insert.1 hw with rfl | hw
    · rcases x with _ | x
      · obtain ⟨i, -, rfl⟩ := hxy
        rw [hχ.1 i (mem_insert_self _ _), hχ'.1 i (mem_insert_self _ _)]
      · rw [← hχ.2 x w (mem_insert_self _ _), ← hχ'.2 x w (mem_insert_self _ _), ih hx]
    · exact ih hw

/-- The branches of the vertices of a tree in `apexGraph G v I` belong to `I`. -/
theorem IsBranchMap.mem (h : IsBranching (apexGraph G v I) none T S) (hχ : IsBranchMap v T χ)
    {w : V} (hw : some w ∈ S) : χ w ∈ I := by
  induction h generalizing w with
  | root => simp at hw
  | @step T S x y h hx hy hxy ih =>
    have ih := @ih (hχ.mono (subset_insert _ _))
    rcases mem_insert.1 hw with rfl | hw
    · rcases x with _ | x
      · obtain ⟨i, hi, rfl⟩ := hxy
        rwa [hχ.1 i (mem_insert_self _ _)]
      · rw [← hχ.2 x w (mem_insert_self _ _)]
        exact ih hx
    · exact ih hw

/-- If a vertex `w` of a tree is in the branch `i`, then `v i` is in the branch `i`, and `w` can be
reached from `v i` in the branch, for every map `ψ` that agrees with the branch map on the tree. -/
theorem IsBranchMap.reachable (h : IsBranching (apexGraph G v I) none T S) (hχ : IsBranchMap v T χ)
    {ψ : V → ι} (hψ : ∀ w, some w ∈ S → ψ w = χ w) {w : V} (hw : some w ∈ S) :
    ∃ h : ψ (v (ψ w)) = ψ w, (G.induce {x | ψ x = ψ w}).Reachable ⟨v (ψ w), h⟩ ⟨w, rfl⟩ := by
  induction h generalizing w with
  | root => simp at hw
  | @step T S x y h hx hy hxy ih =>
    have ih := @ih (hχ.mono (subset_insert _ _)) (fun w hw => hψ w (mem_insert_of_mem hw))
    rcases mem_insert.1 hw with rfl | hw
    · rcases x with _ | x
      · obtain ⟨i, -, rfl⟩ := hxy
        have h1 : ψ (v i) = i := by rw [hψ _ hw, hχ.1 i (mem_insert_self _ _)]
        have h2 : v (ψ (v i)) = v i := by rw [h1]
        refine ⟨by rw [h2], ?_⟩
        have h3 : (⟨v (ψ (v i)), by rw [Set.mem_ofPred_eq, h2]⟩ : {x | ψ x = ψ (v i)}) =
          ⟨v i, rfl⟩ := Subtype.ext h2
        rw [h3]
      · have h1 : ψ x = ψ w := by
          rw [hψ x (mem_insert_of_mem hx), hψ w hw, hχ.2 x w (mem_insert_self _ _)]
        obtain ⟨h2, h3⟩ := ih hx
        have key : ∀ j, ψ x = j → ∀ hj : ψ w = j, ∃ h : ψ (v j) = j,
            (G.induce {x | ψ x = j}).Reachable ⟨v j, h⟩ ⟨w, hj⟩ := by
          rintro _ rfl hj
          exact ⟨h2, h3.trans (SimpleGraph.Adj.reachable (show G.Adj x w from hxy))⟩
        exact key _ h1 rfl
    · exact ih hw

/-- **Mixed spanning trees.** Let `A` be a tree in `apexGraph G v I`, and for every vertex `w` let `T w` be
a spanning tree with branch map `χ w` such that the interval `[A, T w]` is free in the branching
greedoid. If `ψ w = χ w w` for all `w`, then for all `w` the vertices `x` with `ψ x = ψ w` induce a
connected graph that contains `v (ψ w)`. -/
theorem connected_of_mixed (T : V → Finset (Sym2 (Option V))) (χ : V → V → ι)
    (hT : ∀ w, IsBranching (apexGraph G v I) none (T w) S) (hS : ∀ w, some w ∈ S)
    (hχ : ∀ w, IsBranchMap v (T w) (χ w))
    (hfree : ∀ w, IsFree (branching (apexGraph G v I) none) A (T w)) {ψ : V → ι}
    (hψ : ∀ w, ψ w = χ w w) (w : V) :
    ψ (v (ψ w)) = ψ w ∧ (G.induce {x | ψ x = ψ w}).Connected := by
  obtain ⟨R, hA⟩ := (hfree w).feasible_left
  have hagree : ∀ x y, some y ∈ R → ψ y = χ x y := fun x y hy => by
    rw [hψ]
    exact ((hχ y).mono (hfree y).1).eq_of_mem hA ((hχ x).mono (hfree x).1) hy
  -- every vertex can be reached from the vertex `v i` of its branch
  have key : ∀ w, ∃ h : ψ (v (ψ w)) = ψ w,
      (G.induce {x | ψ x = ψ w}).Reachable ⟨v (ψ w), h⟩ ⟨w, rfl⟩ := by
    intro w
    by_cases hw : some w ∈ R
    · exact ((hχ w).mono (hfree w).1).reachable hA (hagree w) hw
    -- the edge of `T w` at `w` joins `w` to the tree `A`
    obtain ⟨e, he, hwe⟩ := ((hT w).mem_iff.1 (hS w)).resolve_left (by simp)
    have heA : e ∉ A := fun h => hw (hA.mem_of_mem h hwe)
    obtain ⟨R', hR'⟩ := (hfree w).insert_feasible he
    obtain ⟨x, y, rfl, hx, hy, -, hxy⟩ := hA.exists_eq_of_insert heA hR'
    obtain rfl : some w = y := (Sym2.mem_iff.1 hwe).resolve_left fun h => hw (h ▸ hx)
    rcases x with _ | x
    · obtain ⟨i, -, rfl⟩ := hxy
      have h1 : ψ (v i) = i := by rw [hψ, (hχ _).1 i he]
      have h2 : v (ψ (v i)) = v i := by rw [h1]
      refine ⟨by rw [h2], ?_⟩
      have h3 : (⟨v (ψ (v i)), by rw [Set.mem_ofPred_eq, h2]⟩ : {x | ψ x = ψ (v i)}) =
        ⟨v i, rfl⟩ := Subtype.ext h2
      rw [h3]
    · have h1 : ψ x = ψ w := by rw [hagree w x hx, hψ w, (hχ w).2 x w he]
      obtain ⟨h2, h3⟩ := ((hχ w).mono (hfree w).1).reachable hA (hagree w) hx
      have key : ∀ j, ψ x = j → ∀ hj : ψ w = j, ∃ h : ψ (v j) = j,
          (G.induce {x | ψ x = j}).Reachable ⟨v j, h⟩ ⟨w, hj⟩ := by
        rintro _ rfl hj
        exact ⟨h2, h3.trans (SimpleGraph.Adj.reachable (show G.Adj x w from hxy))⟩
      exact key _ h1 rfl
  obtain ⟨h1, -⟩ := key w
  refine ⟨h1, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨v (ψ w), h1⟩, ?_⟩⟩
  rintro ⟨x, hx⟩
  have hx' : ψ x = ψ w := hx
  obtain ⟨h2, h3⟩ := key x
  have key' : ∀ j, ψ x = j → ∀ (h : ψ (v j) = j) (hj : ψ x = j),
      (G.induce {x | ψ x = j}).Reachable ⟨v j, h⟩ ⟨x, hj⟩ := by
    rintro _ rfl _ _
    exact h3
  exact key' _ hx' h1 hx'

end TopComb.ConnectedPartitions

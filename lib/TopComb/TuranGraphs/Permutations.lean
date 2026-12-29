module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The theorem of Mantel and Turán with a permutation of the vertices

Let `T(n)` be the disjoint union of two cliques with `⌊n / 2⌋` and `⌈n / 2⌉` vertices, that is, the
complement of the Turán graph `turanGraph n 2`. The theorem of Mantel and Turán states that a graph
with `n` vertices has at least as many edges as `T(n)` if every set of three vertices contains an
edge. G. Kalai and E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), weaken the
assumption for graphs with an involution of the vertices.

* `TopComb.TuranGraphs.card_edges_ge_of_pairs`: if `G` and `H` are graphs on the same `n` vertices
  and every set `S` of three vertices satisfies `|E(G[S])| + |E(H[S])| ≥ 2`, then
  `|E(G)| + |E(H)| ≥ 2 |E(T(n))|`;
* `TopComb.TuranGraphs.card_edges_ge_of_perm`: if `τ` is a permutation of the vertices and
  `|E(G[S])| + |E(G[τ(S)])| ≥ 2` for every set `S` of three vertices, then `|E(G)| ≥ |E(T(n))|`. For
  involutions `τ` this is Theorem 1.2 of the paper;
* `TopComb.TuranGraphs.card_edges_ge_of_triples`: the theorem of Mantel and Turán (Theorem 1.1);
* `TopComb.TuranGraphs.card_edges_le_commonNeighborGraph`: a graph `X` with `m` vertices has at most
  `|E(Y)| + ⌊m / 2⌋` edges, where two different vertices are adjacent in `Y` if they have a common
  neighbor in `X` (Claim 4.2, for triangle-free graphs `X`).

## Main proof

For two different vertices `u` and `v` let `w(u, v) ∈ {0, 1, 2}` be the number of the graphs `G` and
`H` in which they are not adjacent. Every triple of vertices has weight at most `4`. If
`w(u, v) = 2` for some `u` and `v`, every other vertex `x` satisfies `w(u, x) + w(v, x) ≤ 2`, and
induction applies to the graphs without `u` and `v`. Otherwise all weights are at most `1`.
-/

@[expose] public section

open Finset SimpleGraph

namespace TopComb.TuranGraphs

variable {V : Type*}

/-- Let `w` be a symmetric function on pairs with `w x x = 0` and `w x y ≤ 2`, such that the sum
over the pairs in a triple is at most `4`. Then the sum over the ordered pairs in a set with `s`
elements is at most `s² - (s mod 2)`. -/
theorem sum_sum_add_mod_two_le [DecidableEq V] {w : V → V → ℕ} (h0 : ∀ x, w x x = 0)
    (hs : ∀ x y, w x y = w y x) (h2 : ∀ x y, w x y ≤ 2)
    (h4 : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → w x y + w x z + w y z ≤ 4) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, w x y + #S % 2 ≤ #S ^ 2 := by
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h : ∃ u ∈ S, ∃ v ∈ S, w u v = 2
    · obtain ⟨u, hu, v, hv, huv⟩ := h
      have hne : u ≠ v := by
        rintro rfl
        rw [h0] at huv
        omega
      let S' := (S.erase u).erase v
      have hvS : v ∈ S.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
      have hc1 := card_erase_add_one hu
      have hc2 := card_erase_add_one hvS
      have hc : #S' + 2 = n := by
        simp only [S']
        omega
      have h1 : ∀ f : V → ℕ, ∑ x ∈ S, f x = ∑ x ∈ S', f x + f v + f u := fun f => by
        rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hvS]
      have h3 : ∑ x ∈ S', (w x u + w x v) ≤ #S' * 2 := by
        refine sum_le_card_nsmul _ _ _ fun x hx => ?_
        have hxv := (mem_erase.mp hx).1
        have hxu := (mem_erase.mp (mem_erase.mp hx).2).1
        have := h4 x u v hxu hxv hne
        omega
      have h5 := ih _ (by omega) S' rfl
      have h6 : ∑ y ∈ S', w u y = ∑ x ∈ S', w x u := sum_congr rfl fun x _ => hs u x
      have h7 : ∑ y ∈ S', w v y = ∑ x ∈ S', w x v := sum_congr rfl fun x _ => hs v x
      rw [sum_add_distrib] at h3
      rw [h1, h1, h1, sum_congr rfl fun x _ => h1 (w x), sum_add_distrib, sum_add_distrib, h6, h7,
        h0, h0, hs v u, huv, ← hc]
      have h8 : (#S' + 2) % 2 = #S' % 2 := by omega
      rw [h8]
      nlinarith
    · push Not at h
      have h1 : ∀ x ∈ S, ∑ y ∈ S, w x y ≤ n - 1 := fun x hx => by
        rw [← sum_erase_add _ _ hx, h0, add_zero, ← hn, ← card_erase_of_mem hx]
        refine (sum_le_card_nsmul _ _ 1 fun y hy => ?_).trans_eq (by simp)
        have := h x hx y (mem_erase.mp hy).2
        have := h2 x y
        omega
      have h3 := sum_le_card_nsmul _ _ _ h1
      rw [hn, smul_eq_mul] at h3
      rcases n with _ | n
      · omega
      · rw [Nat.add_sub_cancel] at h3
        have : (n + 1) % 2 ≤ 1 := by omega
        nlinarith

/-- The sum over the ordered pairs of adjacent vertices counts every edge twice. -/
theorem sum_sum_adj_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x, ∑ y, (if G.Adj x y then 1 else 0) = 2 * #G.edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, degree, neighborFinset_eq_filter]

/-- A graph and its complement have together `n (n - 1) / 2` edges. -/
theorem two_mul_card_edges_add_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset =
      Fintype.card V * (Fintype.card V - 1) := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges, ← sum_add_distrib,
    ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x _ => ?_
  rw [degree_compl, card_univ]
  have := G.degree_lt_card_verts x
  omega

/-- The number of the edges of the complement `T(n)` of the Turán graph. -/
theorem four_mul_card_edges_compl_turanGraph (n : ℕ) :
    4 * #((turanGraph n 2)ᶜ).edgeFinset + n ^ 2 = 2 * (n * (n - 1)) + n % 2 := by
  have h1 : #(turanGraph n 2).edgeFinset = n ^ 2 / 4 := turanNumber_two
  have h2 := two_mul_card_edges_add_compl (turanGraph n 2)
  rw [Fintype.card_fin] at h2
  have h3 : n ^ 2 % 4 = n % 2 := by
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := n.even_or_odd
    · rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_mod_right]
      omega
    · rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k ^ 2 + k) by ring, Nat.add_mul_mod_self_left]
      omega
  omega

/-- The number of the edges that `G` induces on a set of three vertices. -/
theorem ncard_edgeSet_induce_triple_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y z : V} {S : Set V} (hS : S = {x, y, z}) :
    (G.induce S).edgeSet.ncard ≤
      (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) + if G.Adj y z then 1 else 0 := by
  subst hS
  have h1 : ((G.induce {x, y, z}).edgeSet.image (Sym2.map Subtype.val)).ncard =
      (G.induce {x, y, z}).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  let F : Finset (Sym2 V) := (if G.Adj x y then {s(x, y)} else ∅) ∪
    (if G.Adj x z then {s(x, z)} else ∅) ∪ if G.Adj y z then {s(y, z)} else ∅
  have h2 : (G.induce {x, y, z}).edgeSet.image (Sym2.map Subtype.val) ⊆ F := by
    rintro - ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      rw [mem_edgeSet, comap_adj] at he
      simp only [Function.Embedding.subtype_apply] at he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rw [Sym2.map_mk, mem_coe]
      simp only [F, mem_union]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact (G.loopless.irrefl _ he).elim
        | simp [he, he.symm, Sym2.eq_swap]
  rw [← h1]
  refine (Set.ncard_le_ncard h2 F.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_) <;> split_ifs <;> simp

/-- **Two graphs.** If `G` and `H` are graphs on the same `n` vertices and every set `S` of three
vertices satisfies `|E(G[S])| + |E(H[S])| ≥ 2`, then `|E(G)| + |E(H)| ≥ 2 |E(T(n))|`. -/
theorem card_edges_ge_of_pairs [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ S : Finset V, #S = 3 → 2 ≤ (G.induce (S : Set V)).edgeSet.ncard +
      (H.induce (S : Set V)).edgeSet.ncard) :
    2 * #((turanGraph (Fintype.card V) 2)ᶜ).edgeFinset ≤ #G.edgeFinset + #H.edgeFinset := by
  let w : V → V → ℕ := fun x y => (if Gᶜ.Adj x y then 1 else 0) + if Hᶜ.Adj x y then 1 else 0
  have h1 := sum_sum_add_mod_two_le (w := w) (fun x => by simp [w])
    (fun x y => by simp only [w, adj_comm]) (fun x y => by simp only [w]; split_ifs <;> omega)
    (fun x y z hxy hxz hyz => by
      have h2 := h {x, y, z} (by rw [card_eq_three]; exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
      have h3 := ncard_edgeSet_induce_triple_le G (x := x) (y := y) (z := z)
        (S := (({x, y, z} : Finset V) : Set V)) (by simp)
      have h4 := ncard_edgeSet_induce_triple_le H (x := x) (y := y) (z := z)
        (S := (({x, y, z} : Finset V) : Set V)) (by simp)
      simp only [w, compl_adj, hxy, hxz, hyz, ne_eq, not_false_eq_true, true_and]
      split_ifs at h3 h4 ⊢ <;> omega) univ
  simp only [w, sum_add_distrib] at h1
  rw [sum_sum_adj_eq, sum_sum_adj_eq, card_univ] at h1
  have h3 := two_mul_card_edges_add_compl G
  have h4 := two_mul_card_edges_add_compl H
  have h5 := four_mul_card_edges_compl_turanGraph (Fintype.card V)
  omega

/-- **G. Kalai, E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), Theorem 1.2.** Let `G`
be a graph with `n` vertices and `τ` a permutation of the vertices, such that every set `S` of three
vertices satisfies `|E(G[S])| + |E(G[τ(S)])| ≥ 2`. Then `G` has at least as many edges as the
complement `T(n)` of the Turán graph. In the paper `τ` is an involution. -/
theorem card_edges_ge_of_perm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Equiv.Perm V)
    (h : ∀ S : Finset V, #S = 3 → 2 ≤ (G.induce (S : Set V)).edgeSet.ncard +
      (G.induce (τ '' S)).edgeSet.ncard) :
    #((turanGraph (Fintype.card V) 2)ᶜ).edgeFinset ≤ #G.edgeFinset := by
  let e : G.comap τ ≃g G := ⟨τ, Iff.rfl⟩
  have h1 := card_edges_ge_of_pairs G (G.comap τ) fun S hS => (h S hS).trans_eq (by
    congr 1
    let f : (G.comap τ).induce (S : Set V) ≃g G.induce (τ '' S) := ⟨τ.image S, Iff.rfl⟩
    exact (Nat.card_congr f.mapEdgeSet).symm)
  have h2 := e.card_edgeFinset_eq
  omega

/-- **The theorem of W. Mantel and P. Turán** (arXiv:1802.03648, Theorem 1.1): if every set of three
vertices of a graph with `n` vertices contains an edge, the graph has at least as many edges as the
complement `T(n)` of the Turán graph. -/
theorem card_edges_ge_of_triples [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ S : Finset V, #S = 3 → ∃ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    #((turanGraph (Fintype.card V) 2)ᶜ).edgeFinset ≤ #G.edgeFinset := by
  refine card_edges_ge_of_perm G 1 fun S hS => ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := h S hS
  have h1 : 0 < (G.induce (S : Set V)).edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  have h2 : (1 : Equiv.Perm V) '' (S : Set V) = S := by simp
  rw [h2]
  omega

/-! ### Common neighbors -/

/-- The graph `Y(X)`: two different vertices are adjacent if they have a common neighbor in `X`. It
is the union of the complete graphs on the neighborhoods of the vertices. -/
def commonNeighborGraph (X : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ v, X.Adj v x ∧ X.Adj v y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of ordered pairs of adjacent vertices in a set of vertices, compared for `X` and for
the common neighbors in this set. -/
theorem sum_adj_add_mod_two_le [DecidableEq V] (X : SimpleGraph V) (S : Finset V) :
    open Classical in
    ∑ x ∈ S, ∑ y ∈ S, (if X.Adj x y then 1 else 0) + #S % 2 ≤
      ∑ x ∈ S, ∑ y ∈ S, (if x ≠ y ∧ ∃ v ∈ S, X.Adj v x ∧ X.Adj v y then 1 else 0) + #S := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h : ∃ u ∈ S, ∃ v ∈ S, X.Adj u v
    · obtain ⟨u, hu, v, hv, huv⟩ := h
      have hne := huv.ne
      let S' := (S.erase u).erase v
      have hvS : v ∈ S.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
      have hc1 := card_erase_add_one hu
      have hc2 := card_erase_add_one hvS
      have hc : #S' + 2 = n := by
        simp only [S']
        omega
      have h1 : ∀ f : V → ℕ, ∑ x ∈ S, f x = ∑ x ∈ S', f x + f v + f u := fun f => by
        rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hvS]
      have hS' : ∀ x ∈ S', x ∈ S ∧ x ≠ v ∧ x ≠ u := fun x hx =>
        ⟨(mem_erase.mp (mem_erase.mp hx).2).2, (mem_erase.mp hx).1,
          (mem_erase.mp (mem_erase.mp hx).2).1⟩
      let f : V → V → ℕ := fun x y => if X.Adj x y then 1 else 0
      let g : V → V → ℕ := fun x y => if x ≠ y ∧ ∃ v ∈ S, X.Adj v x ∧ X.Adj v y then 1 else 0
      let g' : V → V → ℕ := fun x y => if x ≠ y ∧ ∃ v ∈ S', X.Adj v x ∧ X.Adj v y then 1 else 0
      have hg : ∀ x ∈ S', ∀ y ∈ S', g' x y ≤ g x y := by
        intro x _ y _
        simp only [g, g']
        split_ifs with h2 h3 h3
        · exact le_rfl
        · obtain ⟨h4, w, hw, h5⟩ := h2
          exact (h3 ⟨h4, w, (hS' w hw).1, h5⟩).elim
        · exact zero_le_one
        · exact le_rfl
      have hfg : ∀ x ∈ S', f x u ≤ g x v ∧ f x v ≤ g x u ∧ f u x ≤ g v x ∧ f v x ≤ g u x := by
        intro x hx
        obtain ⟨h2, h3, h4⟩ := hS' x hx
        have key : ∀ a b, a ∈ S → X.Adj a b → x ≠ b → (f x a ≤ g x b ∧ f a x ≤ g b x) := by
          intro a b ha hab hxb
          by_cases h5 : X.Adj a x
          · have h6 : g x b = 1 := ite_eq_left ⟨hxb, a, ha, h5, hab⟩
            have h7 : g b x = 1 := ite_eq_left ⟨hxb.symm, a, ha, hab, h5⟩
            simp only [f, h6, h7]
            constructor <;> split_ifs <;> omega
          · have h6 : f x a = 0 := ite_eq_right fun h => h5 h.symm
            have h7 : f a x = 0 := ite_eq_right h5
            omega
        have h5 := key u v hu huv h3
        have h6 := key v u hv huv.symm h4
        exact ⟨h5.1, h6.1, h5.2, h6.2⟩
      have h5 : ∑ x ∈ S', ∑ y ∈ S', f x y + #S' % 2 ≤ ∑ x ∈ S', ∑ y ∈ S', g' x y + #S' :=
        ih _ (by omega) S' rfl
      have h6 : ∑ x ∈ S', ∑ y ∈ S', g' x y ≤ ∑ x ∈ S', ∑ y ∈ S', g x y :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => hg x hx y hy
      have h7 := sum_le_sum fun x hx => (hfg x hx).1
      have h8 := sum_le_sum fun x hx => (hfg x hx).2.1
      have h9 := sum_le_sum fun x hx => (hfg x hx).2.2.1
      have h10 := sum_le_sum fun x hx => (hfg x hx).2.2.2
      have h11 : f u u = 0 ∧ f v v = 0 ∧ f u v = 1 ∧ f v u = 1 := by
        simp [f, huv, huv.symm]
      change ∑ x ∈ S, ∑ y ∈ S, f x y + n % 2 ≤ ∑ x ∈ S, ∑ y ∈ S, g x y + n
      have h12 : ∀ h : V → V → ℕ, ∑ x ∈ S, ∑ y ∈ S, h x y =
          ∑ x ∈ S', ∑ y ∈ S', h x y + ∑ x ∈ S', h x v + ∑ x ∈ S', h x u +
            (∑ y ∈ S', h v y + h v v + h v u) + (∑ y ∈ S', h u y + h u v + h u u) := fun h => by
        rw [h1, h1, h1, sum_congr rfl fun x _ => h1 (h x), sum_add_distrib, sum_add_distrib]
      rw [h12, h12]
      obtain ⟨h13, h14, h15, h16⟩ := h11
      omega
    · push Not at h
      have h1 : ∑ x ∈ S, ∑ y ∈ S, (if X.Adj x y then 1 else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right (h x hx y hy)
      rw [h1]
      omega

/-- **G. Kalai, E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), Claim 4.2.** A
graph `X` with `m` vertices has at most `|E(Y)| + ⌊m / 2⌋` edges, where two different vertices are
adjacent in `Y` if they have a common neighbor in `X`. In the paper `X` is triangle-free; the proof
does not use this. -/
theorem card_edges_le_commonNeighborGraph [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (commonNeighborGraph X).Adj] :
    #X.edgeFinset ≤ #(commonNeighborGraph X).edgeFinset + Fintype.card V / 2 := by
  classical
  have h1 := sum_adj_add_mod_two_le X univ
  have h2 : ∑ x, ∑ y, (if x ≠ y ∧ ∃ v ∈ (univ : Finset V), X.Adj v x ∧ X.Adj v y then 1 else 0) =
      2 * #(commonNeighborGraph X).edgeFinset := by
    rw [← sum_sum_adj_eq]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    refine if_congr ?_ rfl rfl
    simp [commonNeighborGraph]
  have h3 := sum_sum_adj_eq X
  rw [card_univ] at h1
  have h4 : 2 * #X.edgeFinset + Fintype.card V % 2 ≤
      2 * #(commonNeighborGraph X).edgeFinset + Fintype.card V := by
    rw [← h2, ← h3]
    convert h1
  omega

end TopComb.TuranGraphs

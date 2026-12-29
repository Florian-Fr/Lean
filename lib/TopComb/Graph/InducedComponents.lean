module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-!
# The components of the induced subgraphs of a graph

For a finite graph `G` the number `b_k(G)` is the sum of `cc(G[W]) - 1` over the sets `W` of `k`
vertices, where `cc(G[W])` is the number of connected components of the induced subgraph. For the
graph of a simplicial complex this is the Betti number `β_{k-1,k}` of the face ring if `k ≥ 1`, see
`TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti`.

* `TopComb.InducedComponents.numComponents G W`: the number of components of `G[W]`.
* `TopComb.InducedComponents.specialBetti G k`: the number `b_k(G)`, an integer, since
  `b_0(G) = -1`; `TopComb.InducedComponents.componentSum G k`: the sum `c_k(G)` of the numbers of
  components.
* `TopComb.InducedComponents.numComponents_union_add`: **the components of a union along a clique**:
  if `A ∩ B` is a clique and there are no edges between `A \ B` and `B \ A`, then
  `cc(G[A ∪ B]) + 1 = cc(G[A]) + cc(G[B])` if `A ∩ B` is not empty, and
  `cc(G[A ∪ B]) = cc(G[A]) + cc(G[B])` otherwise.
* `TopComb.InducedComponents.sum_powersetCard_inter`: a sum over the sets `W` with `k` elements of a
  function of `W ∩ S`.

## References

* S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked polytope*,
  arXiv:0902.2444.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph

namespace TopComb.InducedComponents

variable {V V' : Type*} (G : SimpleGraph V) {H : SimpleGraph V'} {A B W : Finset V} {k : ℕ}

/-- The number of connected components of the subgraph of `G` that is induced on `W`. -/
def numComponents (W : Finset V) : ℕ := Nat.card (G.induce (W : Set V)).ConnectedComponent

/-- **The special graded Betti number** `b_k(G)`: the sum of `cc(G[W]) - 1` over the sets `W` of `k`
vertices. -/
def specialBetti [Fintype V] (k : ℕ) : ℤ :=
  ∑ W ∈ powersetCard k (univ : Finset V), ((numComponents G W : ℤ) - 1)

/-- The sum `c_k(G)` of the numbers of components of the subgraphs induced on `k` vertices. -/
def componentSum [Fintype V] (k : ℕ) : ℤ :=
  ∑ W ∈ powersetCard k (univ : Finset V), (numComponents G W : ℤ)

@[simp] theorem numComponents_empty : numComponents G ∅ = 0 := by
  have : IsEmpty ↥((∅ : Finset V) : Set V) := by simp
  have : IsEmpty (G.induce ((∅ : Finset V) : Set V)).ConnectedComponent :=
    ⟨fun c => c.ind fun v => isEmptyElim v⟩
  exact Nat.card_of_isEmpty

variable {G}

/-- An induced subgraph that is connected has one component. -/
theorem numComponents_of_connected (h : (G.induce (W : Set V)).Connected) :
    numComponents G W = 1 := by
  have := h.preconnected.subsingleton_connectedComponent
  have : Nonempty (G.induce (W : Set V)).ConnectedComponent :=
    h.nonempty.map (G.induce (W : Set V)).connectedComponentMk
  exact Nat.card_unique

/-- An embedding of `G` as an induced subgraph preserves the numbers of components. -/
theorem numComponents_map (e : G ↪g H) (W : Finset V) :
    numComponents H (W.map e.toEmbedding) = numComponents G W := by
  let f : (W : Set V) ≃ ((W.map e.toEmbedding : Finset V') : Set V') :=
    Equiv.ofBijective (fun v => ⟨e v, by simp⟩)
      ⟨fun v w h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun ⟨w, hw⟩ => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hw)
        exact ⟨⟨v, hv⟩, rfl⟩⟩
  let g : G.induce (W : Set V) ≃g H.induce ((W.map e.toEmbedding : Finset V') : Set V') :=
    ⟨f, fun {v w} => e.map_adj_iff⟩
  exact (Nat.card_congr g.connectedComponentEquiv).symm

/-- The number `b_k` of an induced subgraph as a sum over sets of vertices of the graph. -/
theorem specialBetti_eq_sum_map [Fintype V] (e : G ↪g H) (k : ℕ) :
    specialBetti G k = ∑ W ∈ powersetCard k (univ.map e.toEmbedding),
      ((numComponents H W : ℤ) - 1) := by
  rw [powersetCard_map, sum_map]
  exact sum_congr rfl fun W _ => by
    rw [← numComponents_map e W]
    rfl

theorem componentSum_eq_sum_map [Fintype V] (e : G ↪g H) (k : ℕ) :
    componentSum G k = ∑ W ∈ powersetCard k (univ.map e.toEmbedding),
      (numComponents H W : ℤ) := by
  rw [powersetCard_map, sum_map]
  exact sum_congr rfl fun W _ => by
    rw [← numComponents_map e W]
    rfl

/-- The numbers `b_k` of isomorphic graphs agree. -/
theorem specialBetti_congr [Fintype V] [Fintype V'] (e : G ≃g H) (k : ℕ) :
    specialBetti G k = specialBetti H k := by
  rw [specialBetti_eq_sum_map e.toEmbedding, specialBetti]
  congr 2
  exact Finset.map_univ_equiv e.toEquiv

variable (G) in
/-- `c_k(G) = b_k(G) + C(|V|, k)`. -/
theorem componentSum_eq [Fintype V] (k : ℕ) :
    componentSum G k = specialBetti G k + (Fintype.card V).choose k := by
  rw [specialBetti, sum_sub_distrib, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one,
    sub_add_cancel, componentSum]

variable (G) in
/-- `b_0(G) = -1`: the empty graph has no component. -/
@[simp] theorem specialBetti_zero [Fintype V] : specialBetti G 0 = -1 := by
  simp [specialBetti]

variable (G) in
/-- There are no sets with more than `|V|` elements. -/
theorem specialBetti_of_card_lt [Fintype V] (h : Fintype.card V < k) : specialBetti G k = 0 := by
  rw [specialBetti, powersetCard_eq_empty.2 (by simpa using h), sum_empty]

/-- The number `b_n` of a graph with `n` vertices. -/
theorem specialBetti_card [Fintype V] :
    specialBetti G (Fintype.card V) = numComponents G univ - 1 := by
  rw [specialBetti, ← card_univ, powersetCard_self, sum_singleton]

variable (G) in
/-- The nonempty induced subgraphs of a complete graph are connected. -/
theorem numComponents_of_isClique (hW : G.IsClique W) (hne : W.Nonempty) :
    numComponents G W = 1 := by
  obtain ⟨v, hv⟩ := hne
  have : Nonempty (W : Set V) := ⟨⟨v, hv⟩⟩
  refine numComponents_of_connected ⟨fun a b => ?_⟩
  by_cases h : a = b
  · rw [h]
  · exact Adj.reachable (hW a.2 b.2 fun h' => h (Subtype.ext h'))

/-- The numbers `b_k` of a complete graph vanish for `k ≥ 1`. -/
theorem specialBetti_top [Fintype V] (hk : k ≠ 0) (hG : G = ⊤) : specialBetti G k = 0 := by
  refine sum_eq_zero fun W hW => ?_
  rw [numComponents_of_isClique G (hG ▸ fun a _ b _ h => h), Nat.cast_one, sub_self]
  rw [← card_pos, (mem_powersetCard.1 hW).2]
  exact Nat.pos_of_ne_zero hk

/-! ### The union along a clique -/

section Union

variable [DecidableEq V]

variable (G A B) in
/-- The components of `G[B]` that do not meet `A`. -/
private abbrev FarComponent : Type _ :=
  {c : (G.induce (B : Set V)).ConnectedComponent //
    ∀ x (hx : x ∈ B), x ∈ A → (G.induce (B : Set V)).connectedComponentMk ⟨x, hx⟩ ≠ c}

/-- The inclusion of an induced subgraph into a larger one on the components. -/
private def inclComp (h : A ⊆ B) (c : (G.induce (A : Set V)).ConnectedComponent) :
    (G.induce (B : Set V)).ConnectedComponent :=
  c.map (induceHomOfLE G (Finset.coe_subset.2 h)).toHom

omit [DecidableEq V] in
private theorem inclComp_mk (h : A ⊆ B) (x : (A : Set V)) :
    inclComp h ((G.induce (A : Set V)).connectedComponentMk x) =
      (G.induce (B : Set V)).connectedComponentMk ⟨x.1, h x.2⟩ := rfl

variable (G A B) in
open Classical in
/-- The component of `G[A]`, or the component of `G[B]` that does not meet `A`, that belongs to a
vertex of `A ∪ B`. -/
private def sideOf (w : ((A ∪ B : Finset V) : Set V)) :
    (G.induce (A : Set V)).ConnectedComponent ⊕ FarComponent G A B :=
  if h : w.1 ∈ A then Sum.inl ((G.induce (A : Set V)).connectedComponentMk ⟨w.1, h⟩) else
    have hB : w.1 ∈ B := (mem_union.1 (mem_coe.1 w.2)).resolve_left h
    if h' : ∃ x : {x : V // x ∈ A ∧ x ∈ B}, (G.induce (B : Set V)).connectedComponentMk
        ⟨x.1, x.2.2⟩ = (G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩ then
      Sum.inl ((G.induce (A : Set V)).connectedComponentMk ⟨h'.choose.1, h'.choose.2.1⟩)
    else Sum.inr ⟨(G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩,
      fun x hx hxA h => h' ⟨⟨x, hxA, hx⟩, h⟩⟩

private theorem sideOf_of_mem {w : ((A ∪ B : Finset V) : Set V)} (h : w.1 ∈ A) :
    sideOf G A B w = Sum.inl ((G.induce (A : Set V)).connectedComponentMk ⟨w.1, h⟩) :=
  dite_eq_left h

private theorem mk_eq_of_clique {S T : Finset V} (hST : G.IsClique (S : Set V)) (h : S ⊆ T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    (G.induce (T : Set V)).connectedComponentMk ⟨x, h hx⟩ =
      (G.induce (T : Set V)).connectedComponentMk ⟨y, h hy⟩ := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact ConnectedComponent.sound (Adj.reachable (hST hx hy hxy))

private theorem sideOf_eq_of_mk_eq (hc : G.IsClique ((A ∩ B : Finset V) : Set V))
    {w : ((A ∪ B : Finset V) : Set V)} (hB : w.1 ∈ B) {x : V} (hxA : x ∈ A) (hxB : x ∈ B)
    (h : (G.induce (B : Set V)).connectedComponentMk ⟨x, hxB⟩ =
      (G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩) :
    sideOf G A B w = Sum.inl ((G.induce (A : Set V)).connectedComponentMk ⟨x, hxA⟩) := by
  by_cases hA : w.1 ∈ A
  · rw [sideOf_of_mem hA]
    exact congrArg Sum.inl (mk_eq_of_clique hc inter_subset_left (mem_inter.2 ⟨hA, hB⟩)
      (mem_inter.2 ⟨hxA, hxB⟩))
  · have h' : ∃ x : {x : V // x ∈ A ∧ x ∈ B}, (G.induce (B : Set V)).connectedComponentMk
        ⟨x.1, x.2.2⟩ = (G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩ :=
      ⟨⟨x, hxA, hxB⟩, h⟩
    rw [sideOf, dite_eq_right hA, dite_eq_left h']
    exact congrArg Sum.inl (mk_eq_of_clique hc inter_subset_left
      (mem_inter.2 h'.choose.2) (mem_inter.2 ⟨hxA, hxB⟩))

private theorem sideOf_eq_inr {w : ((A ∪ B : Finset V) : Set V)} (hB : w.1 ∈ B)
    (h : ∀ x (hx : x ∈ B), x ∈ A → (G.induce (B : Set V)).connectedComponentMk ⟨x, hx⟩ ≠
      (G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩) :
    sideOf G A B w = Sum.inr ⟨(G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩, h⟩ := by
  have hA : w.1 ∉ A := fun hA => h w.1 hB hA rfl
  rw [sideOf, dite_eq_right hA, dite_eq_right]
  rintro ⟨x, hx⟩
  exact h x.1 x.2.2 x.2.1 hx

private theorem sideOf_adj (hc : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hAB : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ G.Adj a b) {v w : ((A ∪ B : Finset V) : Set V)}
    (h : G.Adj v.1 w.1) : sideOf G A B v = sideOf G A B w := by
  by_cases hB : v.1 ∈ B ∧ w.1 ∈ B
  · obtain ⟨hv, hw⟩ := hB
    have h1 : (G.induce (B : Set V)).connectedComponentMk ⟨v.1, hv⟩ =
        (G.induce (B : Set V)).connectedComponentMk ⟨w.1, hw⟩ :=
      ConnectedComponent.sound (Adj.reachable h)
    by_cases h2 : ∃ x, ∃ (hx : x ∈ B), x ∈ A ∧ (G.induce (B : Set V)).connectedComponentMk ⟨x, hx⟩ =
        (G.induce (B : Set V)).connectedComponentMk ⟨v.1, hv⟩
    · obtain ⟨x, hxB, hxA, hx⟩ := h2
      rw [sideOf_eq_of_mk_eq hc hv hxA hxB hx, sideOf_eq_of_mk_eq hc hw hxA hxB (hx.trans h1)]
    · push Not at h2
      rw [sideOf_eq_inr hv h2, sideOf_eq_inr hw (h1 ▸ h2)]
      exact congrArg Sum.inr (Subtype.ext h1)
  · have hv := mem_union.1 (mem_coe.1 v.2)
    have hw := mem_union.1 (mem_coe.1 w.2)
    have hA : v.1 ∈ A ∧ w.1 ∈ A := by
      by_contra hA
      by_cases hvA : v.1 ∈ A
      · have hwA : w.1 ∉ A := fun h' => hA ⟨hvA, h'⟩
        have hwB := hw.resolve_left hwA
        exact hAB _ hvA (fun h' => hB ⟨h', hwB⟩) _ hwB hwA h
      · have hvB := hv.resolve_left hvA
        have hwB : w.1 ∉ B := fun h' => hB ⟨hvB, h'⟩
        exact hAB _ (hw.resolve_right hwB) hwB _ hvB hvA h.symm
    rw [sideOf_of_mem hA.1, sideOf_of_mem hA.2]
    exact congrArg Sum.inl (ConnectedComponent.sound (Adj.reachable h))

/-- The components of a union along a clique. -/
private def unionEquiv (hc : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hAB : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ G.Adj a b) :
    (G.induce ((A ∪ B : Finset V) : Set V)).ConnectedComponent ≃
      (G.induce (A : Set V)).ConnectedComponent ⊕ FarComponent G A B where
  toFun := ConnectedComponent.lift (sideOf G A B) fun _ _ p hp => by
    clear hp
    induction p with
    | nil => rfl
    | cons h _ ih => exact (sideOf_adj hc hAB h).trans ih
  invFun := Sum.elim (inclComp subset_union_left) fun c => inclComp subset_union_right c.1
  left_inv := by
    refine ConnectedComponent.ind fun w => ?_
    change Sum.elim _ _ (sideOf G A B w) = _
    by_cases hA : w.1 ∈ A
    · rw [sideOf_of_mem hA]
      rfl
    have hB : w.1 ∈ B := (mem_union.1 (mem_coe.1 w.2)).resolve_left hA
    by_cases h2 : ∃ x, ∃ (hx : x ∈ B), x ∈ A ∧ (G.induce (B : Set V)).connectedComponentMk ⟨x, hx⟩ =
        (G.induce (B : Set V)).connectedComponentMk ⟨w.1, hB⟩
    · obtain ⟨x, hxB, hxA, hx⟩ := h2
      rw [sideOf_eq_of_mk_eq hc hB hxA hxB hx]
      exact congrArg (inclComp (subset_union_right (s₁ := A))) hx
    · push Not at h2
      rw [sideOf_eq_inr hB h2]
      rfl
  right_inv := by
    rintro (c | ⟨c, hc'⟩)
    · induction c using ConnectedComponent.ind with
      | _ v => exact sideOf_of_mem (w := ⟨v.1, subset_union_left (mem_coe.1 v.2)⟩) v.2
    · induction c using ConnectedComponent.ind with
      | _ v => exact sideOf_eq_inr (w := ⟨v.1, subset_union_right (mem_coe.1 v.2)⟩) v.2 hc'

/-- **The components of a union along a clique.** If `A ∩ B` is a clique and there are no edges
between `A \ B` and `B \ A`, then the component of `G[A ∪ B]` that contains `A ∩ B` is counted for
`A` and for `B`, and every other component is counted once. -/
theorem numComponents_union_add (hc : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hAB : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ G.Adj a b) :
    numComponents G (A ∪ B) + (if (A ∩ B).Nonempty then 1 else 0) =
      numComponents G A + numComponents G B := by
  have hfin : Finite (G.induce (B : Set V)).ConnectedComponent := Quot.finite _
  have hfin' : Finite (G.induce (A : Set V)).ConnectedComponent := Quot.finite _
  rw [numComponents, Nat.card_congr (unionEquiv hc hAB), Nat.card_sum, add_assoc]
  refine congrArg (Nat.card _ + ·) ?_
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    have hx' := mem_inter.1 hx
    set c₀ := (G.induce (B : Set V)).connectedComponentMk ⟨x, hx'.2⟩ with hc₀
    have e : FarComponent G A B ≃ ({c₀}ᶜ : Set (G.induce (B : Set V)).ConnectedComponent) :=
      Equiv.subtypeEquivRight fun c => by
        refine ⟨fun h h' => h x hx'.2 hx'.1 h'.symm, fun h y hyB hyA h' => h ?_⟩
        rw [Set.mem_singleton_iff, ← h', hc₀]
        exact mk_eq_of_clique hc inter_subset_right (mem_inter.2 ⟨hyA, hyB⟩) hx
    rw [Nat.card_congr e, Nat.card_coe_set_eq, numComponents, ← Set.ncard_add_ncard_compl {c₀},
      Set.ncard_singleton, add_comm]
  · rw [add_zero]
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun c x hxB hxA => ?_)
    exact absurd ⟨x, mem_inter.2 ⟨hxA, hxB⟩⟩ h

end Union

/-! ### Sums over the sets with `k` elements -/

/-- **The sum of a function of `W ∩ S` over the sets `W` with `k` elements.** -/
theorem sum_powersetCard_inter [Fintype V] [DecidableEq V] (S : Finset V) (f : Finset V → ℤ)
    (k : ℕ) : ∑ W ∈ powersetCard k (univ : Finset V), f (W ∩ S) =
      ∑ i ∈ range (k + 1), (∑ A ∈ powersetCard i S, f A) *
        (Fintype.card V - S.card).choose (k - i) := by
  have h1 : ∀ i ∈ range (k + 1), (∑ A ∈ powersetCard i S, f A) *
      ((Fintype.card V - S.card).choose (k - i) : ℤ) =
        ∑ p ∈ powersetCard i S ×ˢ powersetCard (k - i) Sᶜ, f p.1 := fun i _ => by
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun A _ => ?_
    exact (by rw [sum_const, card_powersetCard, card_compl, nsmul_eq_mul, mul_comm] :
      f A * _ = ∑ _B ∈ powersetCard (k - i) Sᶜ, f A)
  rw [sum_congr rfl h1, sum_sigma']
  refine sum_nbij' (fun W => ⟨(W ∩ S).card, W ∩ S, W \ S⟩) (fun p => p.2.1 ∪ p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    have hc := (mem_powersetCard.1 hW).2
    have h2 := card_inter_add_card_sdiff W S
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard]
    refine ⟨by omega, ⟨inter_subset_right, trivial⟩, fun x hx => ?_, by omega⟩
    exact mem_compl.2 (mem_sdiff.1 hx).2
  · rintro ⟨i, A, B⟩ hp
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard] at hp
    obtain ⟨hi, ⟨hA, hAc⟩, hB, hBc⟩ := hp
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [card_union_of_disjoint, hAc, hBc]
    · omega
    · exact disjoint_left.2 fun x hx hx' => mem_compl.1 (hB hx') (hA hx)
  · intro W _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨i, A, B⟩ hp
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard] at hp
    obtain ⟨hi, ⟨hA, hAc⟩, hB, hBc⟩ := hp
    have h2 : (A ∪ B) ∩ S = A := by
      ext x
      have := @hA x
      have := @hB x
      simp only [mem_union, mem_inter, mem_compl] at *
      tauto
    have h3 : (A ∪ B) \ S = B := by
      ext x
      have := @hA x
      have := @hB x
      simp only [mem_union, mem_sdiff, mem_compl] at *
      tauto
    simp only [h2, h3, hAc]
  · exact fun W _ => rfl

end TopComb.InducedComponents

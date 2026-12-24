module

public import TopComb.Planar.EulerForests
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Five colours for graphs whose minors have few edges

Let `G` be a graph such that every finite minor of `G` with `v ≥ 3` vertices has at most `3 v - 6`
edges. Then every finite minor of `G` has a vertex-colouring with five colours
(`TopComb.colorable_five_of_isMinorOf`). By the bound for minors of plane graphs
(`TopComb.GraphDrawing.ncard_edgeSet_add_six_le`) this applies to plane graphs; the five-colour
theorem is in `TopComb.Planar.FiveColorPlane`.

**Proof** by induction on the number of vertices of the minor `H`. The bound gives a vertex `x` with
at most five neighbours. If there are at most four, colour `H - x` and then `x`. If there are five,
two of them, `a` and `b`, are not adjacent, since otherwise `H` has a complete subgraph with `6`
vertices and `15 > 12` edges. Contract the edges `x a` and `x b`, colour the resulting minor of `G`,
and give `a` and `b` the colour of the new vertex. Then the neighbours of `x` have at most four
colours.
-/

open Set

namespace TopComb

universe u v

variable {V : Type v} {G : SimpleGraph V}

/-- Two sets that induce connected subgraphs and are joined by an edge have a union that induces a
connected subgraph. -/
theorem induce_union_connected_of_adj {s t : Set V} (hs : (G.induce s).Connected)
    (ht : (G.induce t).Connected) {v w : V} (hv : v ∈ s) (hw : w ∈ t) (h : G.Adj v w) :
    (G.induce (s ∪ t)).Connected := by
  have h₁ := SimpleGraph.induce_union_connected
    (SimpleGraph.induce_pair_connected_of_adj h).preconnected ht.preconnected
    ⟨w, Or.inr rfl, hw⟩
  have h₂ := SimpleGraph.induce_union_connected hs.preconnected h₁.preconnected
    ⟨v, hv, Or.inl (Or.inl rfl)⟩
  have h₃ : s ∪ ({v, w} ∪ t) = s ∪ t := by
    refine Subset.antisymm (union_subset subset_union_left (union_subset ?_ subset_union_right))
      (union_subset_union_right _ subset_union_right)
    exact insert_subset (Or.inl hv) (singleton_subset_iff.2 (Or.inr hw))
  rwa [h₃] at h₂

/-- A graph with an injective map to a minor of `G` that preserves edges is a minor of `G`. -/
theorem IsMinorOf.of_injective {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (hH : IsMinorOf H G) (i : W' → W) (hi : Function.Injective i)
    (h : ∀ a b, H'.Adj a b → H.Adj (i a) (i b)) : IsMinorOf H' G := by
  obtain ⟨B, hBc, hBd, hBe⟩ := hH
  exact ⟨B ∘ i, fun w => hBc (i w), fun w w' hw => hBd (hi.ne hw),
    fun w w' hw => hBe _ _ (h _ _ hw)⟩

/-- **Contraction of the edges `x a` and `x b`** of a minor `H` of `G`, `a ≠ b`: the vertex `a` of
the contracted graph represents `a`, `b` and `x`. -/
theorem IsMinorOf.contract_two {W : Type*} {H : SimpleGraph W} (hH : IsMinorOf H G) {x a b : W}
    (ha : H.Adj x a) (hb : H.Adj x b) {H' : SimpleGraph {w : W // w ≠ x ∧ w ≠ b}}
    (h : ∀ u v, H'.Adj u v → H.Adj u v ∨ (u.1 = a ∧ H.Adj b v) ∨ (v.1 = a ∧ H.Adj u b)) :
    IsMinorOf H' G := by
  classical
  obtain ⟨B, hBc, hBd, hBe⟩ := hH
  let B' : {w : W // w ≠ x ∧ w ≠ b} → Set V := fun w =>
    if w.1 = a then (B a ∪ B x) ∪ B b else B w.1
  have hBa {w : {w : W // w ≠ x ∧ w ≠ b}} (hw : w.1 = a) : B' w = (B a ∪ B x) ∪ B b :=
    ite_eq_left hw
  have hBn {w : {w : W // w ≠ x ∧ w ≠ b}} (hw : w.1 ≠ a) : B' w = B w.1 := ite_eq_right hw
  have hsub (w : {w : W // w ≠ x ∧ w ≠ b}) : B w.1 ⊆ B' w := by
    by_cases hw : w.1 = a
    · rw [hBa hw, hw]
      exact subset_union_left.trans subset_union_left
    · rw [hBn hw]
  have hbsub {w : {w : W // w ≠ x ∧ w ≠ b}} (hw : w.1 = a) : B b ⊆ B' w := by
    rw [hBa hw]
    exact subset_union_right
  have hdis {u v : {w : W // w ≠ x ∧ w ≠ b}} (hu : u.1 = a) (hv : v.1 ≠ a) :
      Disjoint (B' u) (B' v) := by
    rw [hBa hu, hBn hv, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hBd (Ne.symm hv), hBd (Ne.symm v.2.1)⟩, hBd (Ne.symm v.2.2)⟩
  refine ⟨B', fun w => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · by_cases hw : w.1 = a
    · rw [hBa hw]
      obtain ⟨p, hp, q, hq, hpq⟩ := hBe x a ha
      obtain ⟨r, hr, s, hs, hrs⟩ := hBe x b hb
      exact induce_union_connected_of_adj (induce_union_connected_of_adj (hBc a) (hBc x) hq hp
        hpq.symm) (hBc b) (Or.inr hr) hs hrs
    · rw [hBn hw]
      exact hBc w
  · by_cases hu : u.1 = a
    · exact hdis hu fun hv => huv (Subtype.ext (hu.trans hv.symm))
    · by_cases hv : v.1 = a
      · exact (hdis hv hu).symm
      · change Disjoint (B' u) (B' v)
        rw [hBn hu, hBn hv]
        exact hBd fun h => huv (Subtype.ext h)
  · rcases h u v huv with h | ⟨hu, h⟩ | ⟨hv, h⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := hBe _ _ h
      exact ⟨p, hsub u hp, q, hsub v hq, hpq⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := hBe _ _ h
      exact ⟨p, hbsub hu hp, q, hsub v hq, hpq⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := hBe _ _ h
      exact ⟨p, hsub u hp, q, hbsub hv hq, hpq⟩

/-- **Extension of a colouring to one more vertex**: if `c` is a colouring outside of the vertex `x`
with `k + 1` colours, and the neighbours of `x` have at most `k` colours, then there is a colouring
with `k + 1` colours. -/
theorem colorable_of_coloring_off {W : Type*} {H : SimpleGraph W} [DecidableEq W] {k : ℕ} {x : W}
    [Fintype (H.neighborSet x)] (c : W → Fin (k + 1))
    (hc : ∀ u v, u ≠ x → v ≠ x → H.Adj u v → c u ≠ c v)
    (hk : ((H.neighborFinset x).image c).card ≤ k) : H.Colorable (k + 1) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (H.neighborFinset x).image c) (t := Finset.univ) (by
      rw [Finset.card_univ, Fintype.card_fin]
      lia)
  have hm' (v : W) (hv : H.Adj x v) : c v ≠ m := fun h =>
    hm (Finset.mem_image.2 ⟨v, (H.mem_neighborFinset x v).2 hv, h⟩)
  refine ⟨SimpleGraph.Coloring.mk (Function.update c x m) fun {u v} huv => ?_⟩
  by_cases hu : u = x
  · subst hu
    rw [Function.update_self, Function.update_of_ne huv.ne']
    exact (hm' v huv).symm
  · rw [Function.update_of_ne hu]
    by_cases hv : v = x
    · subst hv
      rw [Function.update_self]
      exact hm' u huv.symm
    · rw [Function.update_of_ne hv]
      exact hc u v hu hv huv

/-- A finite graph with `v ≥ 3` vertices and at most `3 v - 6` edges has a vertex with at most five
neighbours. -/
theorem exists_ncard_neighborSet_le_five {W : Type*} [Finite W] {H : SimpleGraph W}
    (h : H.edgeSet.ncard + 6 ≤ 3 * Nat.card W) : ∃ x, (H.neighborSet x).ncard ≤ 5 := by
  classical
  have := Fintype.ofFinite W
  by_contra! hx
  have h₁ := H.sum_degrees_eq_twice_card_edges
  have h₂ : ∑ _x : W, 6 ≤ ∑ x, H.degree x := Finset.sum_le_sum fun x _ => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hx x
  rw [h₁, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    ← ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h₂
  lia

/-- **Five colours suffice for the finite minors of `G`** if every finite minor of `G` with `v ≥ 3`
vertices has at most `3 v - 6` edges. -/
theorem colorable_five_of_isMinorOf (hG : ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      IsMinorOf H G → 3 ≤ Nat.card W → H.edgeSet.ncard + 6 ≤ 3 * Nat.card W)
    {W : Type u} [Finite W] (H : SimpleGraph W) (hH : IsMinorOf H G) : H.Colorable 5 := by
  classical
  induction hn : Nat.card W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  subst hn
  have := Fintype.ofFinite W
  by_cases h5 : Nat.card W ≤ 5
  · exact (H.colorable_of_fintype).mono (Nat.card_eq_fintype_card (α := W) ▸ h5)
  push Not at h5
  have : Nonempty W := (Nat.card_pos_iff.1 (by lia)).1
  obtain ⟨x, hx⟩ := exists_ncard_neighborSet_le_five (hG H hH (by lia))
  have hdeg : (H.neighborFinset x).card ≤ 5 := by
    rwa [← ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  by_cases h4 : (H.neighborFinset x).card ≤ 4
  · -- at most four neighbours
    obtain ⟨c⟩ := ih _ (Finite.card_subtype_lt (p := (· ≠ x)) (x := x) (by simp))
      (H.comap (Subtype.val : {w // w ≠ x} → W))
      (hH.of_injective Subtype.val Subtype.val_injective fun _ _ h => h) rfl
    refine colorable_of_coloring_off (x := x) (fun w => if hw : w ≠ x then c ⟨w, hw⟩ else 0)
      (fun u v hu hv huv => ?_) (Finset.card_image_le.trans h4)
    simp only [dite_eq_left hu, dite_eq_left hv]
    exact c.valid huv
  -- five neighbours: two of them are not adjacent
  obtain ⟨a, b, ha, hb, hab, hnab⟩ : ∃ a b, H.Adj x a ∧ H.Adj x b ∧ a ≠ b ∧ ¬ H.Adj a b := by
    by_contra! hcl
    let K : Finset W := insert x (H.neighborFinset x)
    have hK : K.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp)]
      lia
    have htop : IsMinorOf (⊤ : SimpleGraph K) G := by
      refine hH.of_injective Subtype.val Subtype.val_injective fun u v huv => ?_
      have huv : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have hu := Finset.mem_insert.1 u.2
      have hv := Finset.mem_insert.1 v.2
      rw [SimpleGraph.mem_neighborFinset] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact (huv (hu.trans hv.symm)).elim
      · rwa [hu]
      · rw [hv]
        exact hu.symm
      · exact hcl _ _ hu hv huv
    have h₁ := hG _ htop (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; lia)
    rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card,
      Fintype.card_coe, hK] at h₁
    norm_num [Nat.choose] at h₁
  -- contract the edges `x a` and `x b`
  let H' : SimpleGraph {w : W // w ≠ x ∧ w ≠ b} :=
    SimpleGraph.fromRel fun u v => H.Adj u v ∨ (u.1 = a ∧ H.Adj b v)
  have hH' : IsMinorOf H' G := hH.contract_two ha hb fun u v huv => by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 huv).2 with (h | h) | (h | h)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h.symm, Or.inr (Or.inr ⟨h.1, h.2.symm⟩)]
  obtain ⟨c⟩ := ih _ (Finite.card_subtype_lt (p := fun w => w ≠ x ∧ w ≠ b) (x := x) (by simp))
    H' hH' rfl
  let a' : {w : W // w ≠ x ∧ w ≠ b} := ⟨a, ha.ne', hab⟩
  let c' : W → Fin 5 := fun w => if hw : w ≠ x ∧ w ≠ b then c ⟨w, hw⟩ else c a'
  have hc'b : c' b = c a' := dite_eq_right fun h => h.2 rfl
  have hc' {w : W} (hwx : w ≠ x) (hwb : w ≠ b) : c' w = c ⟨w, hwx, hwb⟩ :=
    dite_eq_left ⟨hwx, hwb⟩
  have hbv {v : W} (hv : v ≠ x) (h : H.Adj b v) : c' b ≠ c' v := by
    rw [hc'b, hc' hv h.ne']
    refine c.valid ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hav => ?_, Or.inl (Or.inr ⟨rfl, h⟩)⟩)
    have : a = v := congrArg Subtype.val hav
    exact hnab (this ▸ h.symm)
  refine colorable_of_coloring_off (x := x) c' (fun u v hu hv huv => ?_) ?_
  · by_cases hub : u = b
    · subst hub
      exact hbv hv huv
    · by_cases hvb : v = b
      · subst hvb
        exact (hbv hu huv.symm).symm
      · rw [hc' hu hub, hc' hv hvb]
        exact c.valid ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨fun h => huv.ne (congrArg Subtype.val h), Or.inl (Or.inl huv)⟩)
  · have hbN : b ∈ H.neighborFinset x := (H.mem_neighborFinset x b).2 hb
    have himg : (H.neighborFinset x).image c' ⊆ ((H.neighborFinset x).erase b).image c' := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hk
      by_cases hwb : w = b
      · refine Finset.mem_image.2 ⟨a, Finset.mem_erase.2
          ⟨hab, (H.mem_neighborFinset x a).2 ha⟩, ?_⟩
        rw [hwb, hc'b, hc' ha.ne' hab]
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hwb, hw⟩)
    refine (Finset.card_le_card himg).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem hbN]
    lia

end TopComb

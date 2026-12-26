module

public import TopComb.TriangulatedSurfaces.GraphBound
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Heawood's bound for the chromatic number

* `TopComb.TriangulatedSurfaces.colorable_of_forall_exists_degree`: a finite graph is colourable
  with `c` colours if every nonempty set `W` of vertices has an element with fewer than `c`
  neighbours in `W`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.colorable`: **Heawood's bound.** Let `K` be a
  connected triangulated closed surface with `χ(K) ≤ 0`. Every graph in the 1-skeleton of `K` is
  colourable with `⌊(7 + √(49 - 24 χ(K))) / 2⌋` colours.

The statement concerns graphs that are subcomplexes of the triangulation, not all graphs that embed
in the surface. For every closed surface with `χ ≤ 0` except the Klein bottle the bound is attained,
by the theorem of G. Ringel and J. W. T. Youngs, which is not used here.

## References

* P. J. Heawood, *Map-colour theorem*, Quart. J. Pure Appl. Math. 24 (1890), 332–338.
* G. Ringel, *Map Color Theorem*, Springer, 1974.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold Finset

namespace TopComb.TriangulatedSurfaces

variable {ι : Type*}

/-! ### Greedy colourings -/

section Greedy

variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

theorem exists_coloring_on {c : ℕ} {V : Finset ι} (h : ∀ W ⊆ V, W.Nonempty →
    ∃ v ∈ W, (W.filter (G.Adj v)).card < c) (W : Finset ι) (hWV : W ⊆ V) :
    ∃ f : ι → Fin (c + 1), ∀ x ∈ W, (f x : ℕ) < c ∧ ∀ y ∈ W, G.Adj x y → f x ≠ f y := by
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hW
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hv, hcard⟩ := h W hWV hW
    obtain ⟨f, hf⟩ := ih (W.erase v) (Finset.erase_ssubset hv)
      ((Finset.erase_subset _ _).trans hWV)
    obtain ⟨a, ha⟩ : ∃ a : Fin c, a.castSucc ∉ (W.filter (G.Adj v)).image f := by
      by_contra! h1
      have h2 := Finset.card_le_card (show Finset.univ.image (Fin.castSucc (n := c)) ⊆
        (W.filter (G.Adj v)).image f from fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
          exact h1 a)
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective c), Finset.card_univ,
        Fintype.card_fin] at h2
      exact absurd (h2.trans Finset.card_image_le) hcard.not_ge
    have ha' : ∀ y ∈ W, G.Adj v y → a.castSucc ≠ f y := fun y hy hvy h1 =>
      ha (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hvy⟩, h1.symm⟩)
    refine ⟨Function.update f v a.castSucc, fun x hx => ?_⟩
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self]
      refine ⟨a.2, fun y hy hxy => ?_⟩
      rw [Function.update_of_ne hxy.ne']
      exact ha' y hy hxy
    · rw [Function.update_of_ne hxv]
      obtain ⟨h1, h2⟩ := hf x (Finset.mem_erase.2 ⟨hxv, hx⟩)
      refine ⟨h1, fun y hy hxy => ?_⟩
      by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self]
        exact (ha' x hx hxy.symm).symm
      · rw [Function.update_of_ne hyv]
        exact h2 y (Finset.mem_erase.2 ⟨hyv, hy⟩) hxy

end Greedy

/-- **Greedy colourings.** Let `V` be a finite set of vertices that contains the end points of all
edges of `G`. If every nonempty set `W` of vertices in `V` has an element with fewer than `c`
neighbours in `W`, and `c ≥ 1`, then `G` is colourable with `c` colours. -/
theorem colorable_of_forall_exists_degree (G : SimpleGraph ι) {c : ℕ} (hc : 0 < c) {V : Finset ι}
    (hV : ∀ x y, G.Adj x y → x ∈ V)
    (h : ∀ W ⊆ V, W.Nonempty → ∃ v ∈ W, ({w | w ∈ W ∧ G.Adj v w} : Set ι).ncard < c) :
    G.Colorable c := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ι → Fin (c + 1), ∀ x ∈ V, (f x : ℕ) < c ∧
      ∀ y ∈ V, G.Adj x y → f x ≠ f y := by
    refine exists_coloring_on G (V := V) (fun W hWV hW => ?_) V subset_rfl
    obtain ⟨v, hv, h1⟩ := h W hWV hW
    refine ⟨v, hv, ?_⟩
    rwa [← Set.ncard_coe_finset, Finset.coe_filter]
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hx : x ∈ V then ⟨f x, (hf x hx).1⟩ else ⟨0, hc⟩) fun {x y} hxy => ?_⟩
  have hx := hV x y hxy
  have hy := hV y x hxy.symm
  rw [dite_eq_left hx, dite_eq_left hy]
  exact fun h1 => (hf x hx).2 y hy hxy (Fin.ext (Fin.mk.inj h1))

/-! ### Heawood's bound -/

/-- The number of edges of a graph with end points in a finite set of vertices. -/
theorem sum_card_filter_adj [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (W : Finset ι) : ∑ v ∈ W, (W.filter (G.Adj v)).card =
      2 * {ρ : Finset ι | ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ ρ = {x, y}}.ncard := by
  let D : Finset (ι × ι) := (W ×ˢ W).filter fun p => G.Adj p.1 p.2
  let p : ι × ι → Finset ι := fun q => {q.1, q.2}
  have h1 : ∑ v ∈ W, (W.filter (G.Adj v)).card = D.card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
  have h2 : {ρ : Finset ι | ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ ρ = {x, y}} = (D.image p : Set _) := by
    ext ρ
    rw [Finset.coe_image]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mk_mem_product hx hy, hxy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, hq, rfl⟩
      obtain ⟨hq, hxy⟩ := Finset.mem_filter.1 hq
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  rw [h1, h2, Set.ncard_coe_finset, mul_comm, ← smul_eq_mul, ← Finset.sum_const,
    Finset.card_eq_sum_card_image p D]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨⟨x, y⟩, hq, rfl⟩ := Finset.mem_image.1 hρ
  obtain ⟨hq, hxy⟩ := Finset.mem_filter.1 hq
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq
  change G.Adj x y at hxy
  refine Finset.card_eq_two.2 ⟨(x, y), (y, x), fun h => hxy.ne (congrArg Prod.fst h), ?_⟩
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, D, p,
    Finset.mem_product]
  constructor
  · rintro ⟨⟨-, hab⟩, h3⟩
    have ha : a ∈ ({x, y} : Finset ι) := h3 ▸ Finset.mem_insert_self _ _
    have hb : b ∈ ({x, y} : Finset ι) :=
      h3 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab.ne rfl).elim
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact (hab.ne rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    · exact ⟨⟨⟨hy, hx⟩, hxy.symm⟩, Finset.pair_comm _ _⟩

namespace IsTriangulatedSurface

variable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} (h : IsTriangulatedSurface K)

include h

/-- Every nonempty set `W` of vertices of a graph in the 1-skeleton of a connected triangulated
closed surface with `χ ≤ 0` contains a vertex with fewer than `(7 + √(49 - 24 χ)) / 2` neighbours
in `W`. -/
theorem exists_ncard_lt (hc : IsConnectedComplex K) (hchi : K.eulerChar ≤ 0) (G : SimpleGraph ι)
    (hG : ∀ x y, G.Adj x y → ({x, y} : Finset ι) ∈ K) {W : Finset ι} (hW : W.Nonempty) :
    ∃ v ∈ W, ({w | w ∈ W ∧ G.Adj v w} : Set ι).ncard <
      ⌊(7 + √(49 - 24 * (K.eulerChar : ℝ))) / 2⌋₊ := by
  classical
  let o : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  set c := ⌊(7 + √(49 - 24 * (K.eulerChar : ℝ))) / 2⌋₊ with hcdef
  have hchi' : (K.eulerChar : ℝ) ≤ 0 := by exact_mod_cast hchi
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 49 - 24 * (K.eulerChar : ℝ) by linarith)
  have hs0 := Real.sqrt_nonneg (49 - 24 * (K.eulerChar : ℝ))
  set s := √(49 - 24 * (K.eulerChar : ℝ))
  have hs7 : 7 ≤ s := by nlinarith
  have hc7 : 7 ≤ c := Nat.le_floor (by push_cast; linarith)
  have hc1 : (7 + s) / 2 < c + 1 := Nat.lt_floor_add_one _
  by_contra! hcon
  have hcon' : ∀ v ∈ W, c ≤ (W.filter (G.Adj v)).card := fun v hv => by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    exact hcon v hv
  obtain ⟨v, hv⟩ := hW
  have hn : c + 1 ≤ W.card := by
    refine (Nat.add_le_add_right (hcon' v hv) 1).trans ?_
    rw [← Finset.card_insert_of_notMem (a := v) (by simp)]
    exact Finset.card_le_card (Finset.insert_subset hv (Finset.filter_subset _ _))
  have h1 := sum_card_filter_adj G W
  have h2 : W.card * c ≤ ∑ v ∈ W, (W.filter (G.Adj v)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hcon'
  rw [h1] at h2
  have h3 := h.ncard_le hc (W := W)
    (E := {ρ : Finset ι | ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ ρ = {x, y}})
    (by
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨hG x y hxy, Finset.card_pair hxy.ne,
        Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)⟩) (by nlinarith)
  set e := {ρ : Finset ι | ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ ρ = {x, y}}.ncard
  have h2' : (W.card : ℝ) * c ≤ 2 * e := by exact_mod_cast h2
  have h3' : (e : ℝ) ≤ 3 * W.card - 3 * K.eulerChar := by exact_mod_cast h3
  have hn' : (c : ℝ) + 1 ≤ W.card := by exact_mod_cast hn
  have hc7' : (7 : ℝ) ≤ c := by exact_mod_cast hc7
  have h4 : ((c : ℝ) + 1) * (c - 6) ≤ W.card * (c - 6) :=
    mul_le_mul_of_nonneg_right hn' (by linarith)
  nlinarith

/-- **Heawood's bound for the chromatic number.** Let `K` be a connected triangulated closed surface
with Euler characteristic `χ ≤ 0`. Every graph in the 1-skeleton of `K` is colourable with
`⌊(7 + √(49 - 24 χ)) / 2⌋` colours. -/
theorem colorable (hc : IsConnectedComplex K) (hchi : K.eulerChar ≤ 0) (G : SimpleGraph ι)
    (hG : ∀ x y, G.Adj x y → ({x, y} : Finset ι) ∈ K) :
    G.Colorable ⌊(7 + √(49 - 24 * (K.eulerChar : ℝ))) / 2⌋₊ := by
  have hV : {v : ι | ({v} : Finset ι) ∈ K}.Finite :=
    h.finite.preimage Finset.singleton_injective.injOn
  refine colorable_of_forall_exists_degree G ?_ (V := hV.toFinset) (fun x y hxy => ?_)
    fun W _ hW => h.exists_ncard_lt hc hchi G hG hW
  · refine Nat.floor_pos.2 ?_
    have := Real.sqrt_nonneg (49 - 24 * (K.eulerChar : ℝ))
    linarith
  · rw [hV.mem_toFinset]
    exact (K.isRelLowerSet_faces (hG x y hxy)).2 (by simp) (Finset.singleton_nonempty _)

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces

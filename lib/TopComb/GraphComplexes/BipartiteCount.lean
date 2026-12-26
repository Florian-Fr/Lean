module

public import TopComb.GraphComplexes.EdgeOperations
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The alternating sum over the bipartite graphs

Let `s n = ∑ (-1) ^ e(G)`, where `G` runs through the bipartite graphs on `n` vertices and `e(G)` is
the number of edges (`TopComb.GraphComplexes.bipartiteSignSum`).

* `TopComb.GraphComplexes.isBipartite_graphOfEdges_iff`: a graph is bipartite if and only if there
  is a map `f` from the vertices to `ℤ/2` with `f x + f y = 1` for all edges.
* `TopComb.GraphComplexes.sum_choose_mul_bipartiteSignSum`: for `n ≥ 1`,
  `∑ i, (n choose i) * s i * s (n - i) = 2`. This recursion determines the numbers `s n`.
* `TopComb.GraphComplexes.bipartiteSignSum_exp_generatingFunction`: the exponential generating
  function `T = ∑ s n * X ^ n / n!` satisfies `T ^ 2 = 2 * exp X - 1`.

For the proof one counts pairs of a set `X` of vertices and a bipartite graph `G` without edges
between `X` and its complement. For each `G`, the sum of any two proper colorings with two colors is
constant along the edges of `G`, so there are as many sets `X` as proper colorings, and the
alternating sum over the graphs with a given proper coloring is `0` if there is a pair of vertices
of different colors.
-/

@[expose] public section

open Finset

namespace TopComb.GraphComplexes

variable {V W : Type*}

/-! ### Colorings with values in `ℤ/2` -/

/-- The sum of the values of `f` at the two ends of an edge. -/
def endSum (f : V → ZMod 2) (e : PotentialEdge V) : ZMod 2 :=
  Sym2.lift ⟨fun x y => f x + f y, fun _ _ => add_comm _ _⟩ e.1

theorem endSum_potentialEdge (f : V → ZMod 2) {x y : V} (h : x ≠ y) :
    endSum f (potentialEdge h) = f x + f y := rfl

theorem endSum_add (f g : V → ZMod 2) (e : PotentialEdge V) :
    endSum (f + g) e = endSum f e + endSum g e := by
  obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
  simp only [endSum_potentialEdge, Pi.add_apply]
  ring

/-- **Bipartite graphs and colorings with values in `ℤ/2`.** -/
theorem isBipartite_graphOfEdges_iff {S : Set (PotentialEdge V)} :
    (graphOfEdges S).IsBipartite ↔ ∃ f : V → ZMod 2, ∀ e ∈ S, endSum f e = 1 := by
  have key : ∀ a b : ZMod 2, a + b = 1 ↔ a ≠ b := by decide
  constructor
  · rintro ⟨c⟩
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
    exact (key _ _).2 (c.valid (graphOfEdges_adj.2 ⟨h, he⟩))
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk f fun {x y} hxy => ?_⟩
    obtain ⟨h, he⟩ := graphOfEdges_adj.1 hxy
    exact (key _ _).1 (hf _ he)

/-- There is a map to `ℤ/2` with different values at the ends of each edge in `S`. -/
def IsTwoColorable (S : Finset (PotentialEdge V)) : Prop :=
  ∃ f : V → ZMod 2, ∀ e ∈ S, endSum f e = 1

theorem isTwoColorable_iff {S : Finset (PotentialEdge V)} :
    IsTwoColorable S ↔ (graphOfEdges (S : Set (PotentialEdge V))).IsBipartite :=
  isBipartite_graphOfEdges_iff.symm

/-! ### Edges inside a set of vertices -/

/-- The potential edge between the images of the ends under an injective map. -/
def mapEdge (j : W ↪ V) : PotentialEdge W ↪ PotentialEdge V where
  toFun e := ⟨Sym2.map j e.1, fun h => e.2 ((Sym2.isDiag_map j.injective).1 h)⟩
  inj' _ _ h := Subtype.ext (Sym2.map.injective j.injective (congrArg Subtype.val h))

theorem endSum_mapEdge (j : W ↪ V) (f : V → ZMod 2) (e : PotentialEdge W) :
    endSum f (mapEdge j e) = endSum (f ∘ j) e := by
  obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
  rfl

/-- A graph on `W` is bipartite if and only if its image is. -/
theorem isTwoColorable_map_iff (j : W ↪ V) (S : Finset (PotentialEdge W)) :
    IsTwoColorable (S.map (mapEdge j)) ↔ IsTwoColorable S := by
  simp only [IsTwoColorable, Finset.forall_mem_map, endSum_mapEdge]
  constructor
  · exact fun ⟨f, hf⟩ => ⟨f ∘ j, hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨Function.extend j f 0, fun e he => ?_⟩
    rw [Function.extend_comp j.injective]
    exact hf e he

section Sums

open Classical

/-- The alternating sum `∑ (-1) ^ e(G)` over the bipartite graphs `G` on `n` vertices. -/
noncomputable def bipartiteSignSum (n : ℕ) : ℤ :=
  ∑ S ∈ univ.filter fun S : Finset (PotentialEdge (Fin n)) =>
    (graphOfEdges (S : Set (PotentialEdge (Fin n)))).IsBipartite, (-1) ^ #S

variable [Fintype V] [Fintype (PotentialEdge V)]

/-- The potential edges with both ends in `X`. -/
noncomputable def edgesWithin (X : Finset V) : Finset (PotentialEdge V) :=
  {e | ∀ x ∈ e.1, x ∈ X}

theorem potentialEdge_mem_edgesWithin {X : Finset V} {x y : V} (h : x ≠ y) :
    potentialEdge h ∈ edgesWithin X ↔ x ∈ X ∧ y ∈ X := by
  simp [edgesWithin, potentialEdge]

/-- The alternating sum over the bipartite graphs with all edges inside of a set. -/
theorem sum_powerset_edgesWithin {n : ℕ} {X : Finset V} (hX : #X = n) :
    ∑ S ∈ (edgesWithin X).powerset with IsTwoColorable S, (-1 : ℤ) ^ #S =
      bipartiteSignSum n := by
  let j : Fin n ↪ V := (X.equivFinOfCardEq hX).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hj : ∀ x, x ∈ X ↔ ∃ i, j i = x := fun x =>
    ⟨fun hx => ⟨X.equivFinOfCardEq hX ⟨x, hx⟩, by simp [j]⟩,
      by rintro ⟨i, rfl⟩; exact Subtype.prop _⟩
  rw [bipartiteSignSum, sum_congr (filter_congr fun S _ => isTwoColorable_iff.symm) fun _ _ => rfl]
  symm
  refine sum_nbij (fun S => S.map (mapEdge j)) (fun S hS => ?_)
    (fun S _ T _ h => map_injective _ h) (fun S hS => ?_) fun S _ => by rw [card_map]
  · rw [mem_filter, mem_powerset, isTwoColorable_map_iff]
    refine ⟨fun e he => ?_, (mem_filter.1 hS).2⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 he
    obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
    exact (potentialEdge_mem_edgesWithin (j.injective.ne h)).2
      ⟨(hj _).2 ⟨x, rfl⟩, (hj _).2 ⟨y, rfl⟩⟩
  · obtain ⟨hS, hS'⟩ := mem_filter.1 hS
    have himg : (S.preimage (mapEdge j) (mapEdge j).injective.injOn).map (mapEdge j) = S := by
      rw [map_eq_image, image_preimage, filter_eq_self]
      intro e he
      have he' := mem_powerset.1 hS he
      obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
      obtain ⟨hx, hy⟩ := (potentialEdge_mem_edgesWithin h).1 he'
      obtain ⟨a, rfl⟩ := (hj _).1 hx
      obtain ⟨b, rfl⟩ := (hj _).1 hy
      exact ⟨potentialEdge (ne_of_apply_ne _ h), rfl⟩
    refine ⟨_, ?_, himg⟩
    rw [mem_coe, mem_filter, ← isTwoColorable_map_iff j, himg]
    exact ⟨mem_univ _, hS'⟩

/-- Sums over the subsets of a disjoint union. -/
theorem sum_powerset_union_of_disjoint {α A : Type*} [DecidableEq α] [AddCommMonoid A]
    {s t : Finset α} (h : Disjoint s t) (F : Finset α → A) :
    ∑ u ∈ (s ∪ t).powerset, F u = ∑ p ∈ s.powerset ×ˢ t.powerset, F (p.1 ∪ p.2) := by
  symm
  refine sum_nbij' (fun p => p.1 ∪ p.2) (fun u => (u ∩ s, u ∩ t)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.1 hp
    exact mem_powerset.2 (union_subset_union (mem_powerset.1 h₁) (mem_powerset.1 h₂))
  · exact fun u _ => mem_product.2 ⟨mem_powerset.2 inter_subset_right,
      mem_powerset.2 inter_subset_right⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨h₁, h₂⟩ := mem_product.1 hp
    have h₁ := mem_powerset.1 h₁
    have h₂ := mem_powerset.1 h₂
    refine Prod.ext ?_ ?_
    · change (a ∪ b) ∩ s = a
      rw [union_inter_distrib_right, inter_eq_left.2 h₁,
        disjoint_iff_inter_eq_empty.1 (h.symm.mono_left h₂), union_empty]
    · change (a ∪ b) ∩ t = b
      rw [union_inter_distrib_right, inter_eq_left.2 h₂,
        disjoint_iff_inter_eq_empty.1 (h.mono_left h₁), empty_union]
  · intro u hu
    change u ∩ s ∪ u ∩ t = u
    rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hu)]

theorem disjoint_edgesWithin_compl (X : Finset V) :
    Disjoint (edgesWithin X) (edgesWithin Xᶜ) := by
  refine disjoint_left.2 fun e he he' => ?_
  obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
  exact mem_compl.1 ((potentialEdge_mem_edgesWithin h).1 he').1
    ((potentialEdge_mem_edgesWithin h).1 he).1

/-- A graph without edges between `X` and the complement is bipartite if and only if both parts
are. -/
theorem isTwoColorable_union_iff {X : Finset V} {S T : Finset (PotentialEdge V)}
    (hS : S ⊆ edgesWithin X) (hT : T ⊆ edgesWithin Xᶜ) :
    IsTwoColorable (S ∪ T) ↔ IsTwoColorable S ∧ IsTwoColorable T := by
  constructor
  · exact fun ⟨f, hf⟩ => ⟨⟨f, fun e he => hf e (mem_union_left _ he)⟩,
      ⟨f, fun e he => hf e (mem_union_right _ he)⟩⟩
  · rintro ⟨⟨f, hf⟩, g, hg⟩
    refine ⟨fun x => if x ∈ X then f x else g x, fun e he => ?_⟩
    obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
    rw [endSum_potentialEdge]
    rcases mem_union.1 he with he | he
    · obtain ⟨hx, hy⟩ := (potentialEdge_mem_edgesWithin h).1 (hS he)
      rw [ite_eq_left hx, ite_eq_left hy]
      exact hf _ he
    · obtain ⟨hx, hy⟩ := (potentialEdge_mem_edgesWithin h).1 (hT he)
      rw [ite_eq_right (mem_compl.1 hx), ite_eq_right (mem_compl.1 hy)]
      exact hg _ he

theorem mem_edgesWithin_union_iff (f : V → ZMod 2) (e : PotentialEdge V) :
    e ∈ edgesWithin {x | f x = 1} ∪ edgesWithin ({x | f x = 1} : Finset V)ᶜ ↔ endSum f e = 0 := by
  have key : ∀ a b : ZMod 2, (a = 1 ∧ b = 1 ∨ ¬ a = 1 ∧ ¬ b = 1) ↔ a + b = 0 := by decide
  obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
  rw [mem_union, potentialEdge_mem_edgesWithin, potentialEdge_mem_edgesWithin, endSum_potentialEdge,
    ← key]
  simp only [mem_compl, mem_filter, mem_univ, true_and]

/-- The pairs of a map `f` to `ℤ/2` and a bipartite graph whose edges join vertices with the same
value. -/
theorem sum_sum_endSum_eq_zero [Nonempty V] :
    ∑ f : V → ZMod 2, ∑ S : Finset (PotentialEdge V) with
      IsTwoColorable S ∧ ∀ e ∈ S, endSum f e = 0, (-1 : ℤ) ^ #S = 2 := by
  have h₀ : ∀ g : V → ZMod 2, g + g = 0 := fun g => funext fun x => CharTwo.add_self_eq_zero (g x)
  -- the translation by a proper coloring
  have h₁ : ∀ S : Finset (PotentialEdge V), IsTwoColorable S →
      #{f : V → ZMod 2 | ∀ e ∈ S, endSum f e = 0} =
        #{f : V → ZMod 2 | ∀ e ∈ S, endSum f e = 1} := by
    intro S hS
    obtain ⟨g, hg⟩ := hS
    refine card_nbij' (· + g) (· + g) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      intro e he
      rw [endSum_add, hf e he, hg e he, zero_add]
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      intro e he
      rw [endSum_add, hf e he, hg e he]
      decide
    · exact fun f _ => by simp [add_assoc, h₀]
    · exact fun f _ => by simp [add_assoc, h₀]
  calc _ = ∑ S : Finset (PotentialEdge V) with IsTwoColorable S,
        #{f : V → ZMod 2 | ∀ e ∈ S, endSum f e = 0} • (-1 : ℤ) ^ #S := by
          simp only [← sum_const, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S _ => ?_
          split_ifs with h <;> simp [h]
    _ = ∑ S : Finset (PotentialEdge V) with IsTwoColorable S,
        #{f : V → ZMod 2 | ∀ e ∈ S, endSum f e = 1} • (-1 : ℤ) ^ #S :=
          sum_congr rfl fun S hS => by rw [h₁ S (mem_filter.1 hS).2]
    _ = ∑ f : V → ZMod 2, ∑ S ∈ ({e | endSum f e = 1} : Finset (PotentialEdge V)).powerset,
        (-1 : ℤ) ^ #S := by
          simp only [← sum_const, sum_filter]
          rw [sum_congr rfl fun S _ => (?_ : _ = ∑ f : V → ZMod 2,
            if ∀ e ∈ S, endSum f e = 1 then (-1 : ℤ) ^ #S else 0), sum_comm]
          · refine sum_congr rfl fun f _ => ?_
            rw [← sum_filter]
            refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
            simp [subset_iff]
          · split_ifs with h
            · rfl
            · exact (sum_eq_zero fun f _ => ite_eq_right fun hf => h ⟨f, hf⟩).symm
    _ = ∑ f : V → ZMod 2, if (∃ c, f = fun _ => c) then 1 else 0 := by
          refine sum_congr rfl fun f _ => ?_
          rw [sum_powerset_neg_one_pow_card]
          refine if_congr ?_ rfl rfl
          have key : ∀ a b : ZMod 2, a + b = 1 ↔ a ≠ b := by decide
          rw [filter_eq_empty_iff]
          constructor
          · intro h
            obtain ⟨x₀⟩ := ‹Nonempty V›
            refine ⟨f x₀, funext fun x => ?_⟩
            by_contra hx
            exact h (mem_univ (potentialEdge (ne_of_apply_ne f hx))) ((key _ _).2 hx)
          · rintro ⟨c, rfl⟩ e - he
            obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
            exact (key _ _).1 he rfl
    _ = 2 := by
          rw [sum_boole, show ({f | ∃ c, f = fun _ => c} : Finset (V → ZMod 2)) =
            univ.image (Function.const V) from Finset.ext fun f => by simp [eq_comm, funext_iff],
            card_image_of_injective _ Function.const_injective]
          rfl

/-- The sum over the pairs of a set of vertices and a bipartite graph without edges between the set
and its complement. -/
theorem sum_bipartiteSignSum_mul [Nonempty V] :
    ∑ X : Finset V, bipartiteSignSum #X * bipartiteSignSum #Xᶜ = 2 := by
  rw [← sum_sum_endSum_eq_zero (V := V)]
  refine sum_nbij' (fun X x => if x ∈ X then 1 else 0) (fun f => univ.filter (f · = 1))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun X _ => ?_) (fun f _ => ?_) fun X _ => ?_
  · ext x
    simp
  · have key : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
    funext x
    simp [key]
  set f : V → ZMod 2 := fun x => if x ∈ X then 1 else 0 with hf
  have hX : ({x | f x = 1} : Finset V) = X := by
    ext x
    simp [hf]
  rw [← sum_powerset_edgesWithin rfl, ← sum_powerset_edgesWithin rfl, sum_mul_sum, ← sum_product',
    ← filter_product, sum_filter]
  have h := sum_powerset_union_of_disjoint (disjoint_edgesWithin_compl X)
    fun S => if IsTwoColorable S then (-1 : ℤ) ^ #S else 0
  refine Eq.trans (sum_congr rfl fun p hp => ?_) (h.symm.trans ?_)
  · obtain ⟨h₁, h₂⟩ := mem_product.1 hp
    have h₁ := mem_powerset.1 h₁
    have h₂ := mem_powerset.1 h₂
    rw [isTwoColorable_union_iff h₁ h₂, card_union_of_disjoint
      ((disjoint_edgesWithin_compl X).mono h₁ h₂), pow_add]
    split_ifs <;> rfl
  · rw [← sum_filter]
    refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
    rw [mem_filter, mem_filter, mem_powerset, and_iff_right (mem_univ _), and_comm]
    refine and_congr_right fun _ => forall₂_congr fun e _ => ?_
    rw [← mem_edgesWithin_union_iff, hX]

end Sums

/-- **The recursion for the alternating sums over the bipartite graphs.** -/
theorem sum_choose_mul_bipartiteSignSum {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ antidiagonal n, (n.choose p.1 : ℤ) * (bipartiteSignSum p.1 * bipartiteSignSum p.2) =
      2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← sum_bipartiteSignSum_mul (V := Fin n), Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← powerset_univ]
  have h := sum_powerset_apply_card
    (fun m => bipartiteSignSum m * bipartiteSignSum (n - m)) (x := (univ : Finset (Fin n)))
  rw [card_univ, Fintype.card_fin] at h
  simp only [card_compl, Fintype.card_fin]
  rw [h]
  exact sum_congr rfl fun m _ => by rw [nsmul_eq_mul]

/-- The graph without vertices is bipartite. -/
theorem bipartiteSignSum_zero : bipartiteSignSum 0 = 1 := by
  classical
  have h : (univ.filter fun S : Finset (PotentialEdge (Fin 0)) =>
      (graphOfEdges (S : Set (PotentialEdge (Fin 0)))).IsBipartite) = {∅} := by
    ext S
    have hS : S = ∅ := eq_empty_of_forall_notMem fun e _ => by
      obtain ⟨x, -⟩ := exists_eq_potentialEdge e
      exact x.elim0
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ _), iff_true_right hS,
      isBipartite_graphOfEdges_iff]
    exact ⟨0, fun e he => by simp [hS] at he⟩
  rw [bipartiteSignSum, sum_congr (s₂ := {∅}) (by convert h) fun _ _ => rfl]
  simp

open PowerSeries in
/-- **The exponential generating function** `T` of the alternating sums over the bipartite graphs
satisfies `T ^ 2 = 2 * exp X - 1`. -/
theorem bipartiteSignSum_exp_generatingFunction :
    (PowerSeries.mk fun n => (bipartiteSignSum n : ℚ) / n.factorial) ^ 2 =
      2 * PowerSeries.exp ℚ - 1 := by
  ext n
  rw [pow_two, coeff_mul, map_sub, show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm,
    coeff_C_mul, coeff_exp, coeff_one]
  simp only [coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [bipartiteSignSum_zero]
    norm_num
  · have h := congrArg (fun z : ℤ => (z : ℚ) / n.factorial) (sum_choose_mul_bipartiteSignSum hn)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, sum_div] at h
    rw [ite_eq_right hn, sub_zero]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [mul_one_div, ← h]
    refine sum_congr rfl fun p hp => ?_
    have h₀ : ((p.1 + p.2).choose p.1 : ℚ) * p.1.factorial * p.2.factorial =
        (p.1 + p.2).factorial := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial _ _
    have h₁ : ((p.1 + p.2).factorial : ℚ) ≠ 0 := by positivity
    have h₂ : (p.1.factorial : ℚ) ≠ 0 := by positivity
    have h₃ : (p.2.factorial : ℚ) ≠ 0 := by positivity
    rw [← mem_antidiagonal.1 hp, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h₂ h₃) h₁, ← h₀]
    ring

end TopComb.GraphComplexes

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TopComb.Combinatorics.TuranSystem

/-!
# Cliques in graphs with more edges than the Turán graph

Let `T(n, r, 2)` be the least number of edges of a graph on `n` vertices without independent
`r`-sets, so that a graph on `n` vertices without `r`-cliques has at most `C(n, 2) - T(n, r, 2)`
edges. A graph with `x` edges more than that has at least `c x n ^ (r - 2)` cliques of size `r`,
where `c > 0` depends only on `r`. The estimate is linear in `x`, and it holds for all `n` and
`x ≥ 1`; the bound of B. Bollobás, *On complete subgraphs of different orders* (1976), has the same
order of magnitude.

* `cliquesIn G X r`: the `r`-cliques of `G` contained in the finite set `X`.
* `exists_card_cliquesIn_ge`: the lower bound for the number of cliques.
* `exists_card_free_two_ge`: the complementary statement. A family of `T(n, r, 2) - x` pairs leaves
  at least `c x n ^ (r - 2)` of the `r`-subsets of an `n`-set without a pair of the family.

The proof is by induction on `r`. The number of `(r + 1)`-cliques is the average of the numbers of
`r`-cliques in the neighborhoods, and the sum over all vertices of the number of surplus edges in
the neighborhoods is at least `n x`, because `T(n, r + 1, 2) ≤ T(d, r, 2) + C(n - d, 2)`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

universe u

variable {α : Type u} [DecidableEq α]

open Classical in
/-- The `r`-cliques of `G` contained in `X`. -/
def cliquesIn (G : SimpleGraph α) (X : Finset α) (r : ℕ) : Finset (Finset α) :=
  (powersetCard r X).filter fun H => G.IsClique (H : Set α)

open Classical in
/-- The neighbors of `v` in `X`. -/
def nbrsIn (G : SimpleGraph α) (X : Finset α) (v : α) : Finset α := X.filter (G.Adj v)

variable {G : SimpleGraph α} {X : Finset α} {r : ℕ}

theorem mem_cliquesIn {H : Finset α} :
    H ∈ cliquesIn G X r ↔ (H ⊆ X ∧ H.card = r) ∧ G.IsClique (H : Set α) := by
  classical
  rw [cliquesIn, mem_filter, mem_powersetCard]

omit [DecidableEq α] in
theorem mem_nbrsIn {v w : α} : w ∈ nbrsIn G X v ↔ w ∈ X ∧ G.Adj v w := by
  classical
  rw [nbrsIn, mem_filter]

omit [DecidableEq α] in
theorem nbrsIn_subset (v : α) : nbrsIn G X v ⊆ X := fun _ h => (mem_nbrsIn.mp h).1

theorem card_cliquesIn_one : (cliquesIn G X 1).card = X.card := by
  classical
  have h : cliquesIn G X 1 = powersetCard 1 X := by
    refine filter_true_of_mem fun H hH => ?_
    obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hH).2
    simp
  rw [h, card_powersetCard, Nat.choose_one_right]

theorem card_cliquesIn_le : (cliquesIn G X r).card ≤ X.card.choose r := by
  classical
  exact (card_filter_le _ _).trans (card_powersetCard _ _).le

/-- The `(r + 1)`-cliques through `v ∈ X` correspond to the `r`-cliques in the neighborhood. -/
theorem card_filter_mem_cliquesIn {v : α} (hv : v ∈ X) :
    ((cliquesIn G X (r + 1)).filter (v ∈ ·)).card = (cliquesIn G (nbrsIn G X v) r).card := by
  refine card_nbij' (·.erase v) (insert v ·) ?_ ?_ ?_ ?_
  · intro H hH
    rw [mem_coe, mem_filter, mem_cliquesIn] at hH
    obtain ⟨⟨⟨hHX, hHc⟩, hcl⟩, hvH⟩ := hH
    refine mem_coe.mpr (mem_cliquesIn.mpr ⟨⟨fun w hw => ?_, ?_⟩, ?_⟩)
    · obtain ⟨hwv, hwH⟩ := mem_erase.mp hw
      exact mem_nbrsIn.mpr ⟨hHX hwH, hcl hvH hwH hwv.symm⟩
    · rw [card_erase_of_mem hvH, hHc, Nat.add_sub_cancel]
    · exact hcl.subset (by exact_mod_cast erase_subset v H)
  · intro H hH
    rw [mem_coe, mem_cliquesIn] at hH
    obtain ⟨⟨hHX, hHc⟩, hcl⟩ := hH
    have hvH : v ∉ H := fun h => G.irrefl (mem_nbrsIn.mp (hHX h)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_cliquesIn.mpr ⟨⟨?_, ?_⟩, ?_⟩, mem_insert_self _ _⟩)
    · exact insert_subset hv (hHX.trans (nbrsIn_subset v))
    · rw [card_insert_of_notMem hvH, hHc]
    · rw [coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hcl, fun w hw _ => (mem_nbrsIn.mp (hHX hw)).2⟩
  · intro H hH
    exact insert_erase (mem_filter.mp hH).2
  · intro H hH
    rw [mem_coe, mem_cliquesIn] at hH
    exact erase_insert fun h => G.irrefl (mem_nbrsIn.mp (hH.1.1 h)).2

/-- The numbers of `r`-cliques in the neighborhoods add up to `r + 1` times the number of
`(r + 1)`-cliques. -/
theorem sum_card_cliquesIn_nbrsIn :
    ∑ v ∈ X, (cliquesIn G (nbrsIn G X v) r).card = (r + 1) * (cliquesIn G X (r + 1)).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
    (t := cliquesIn G X (r + 1)) (fun v H => v ∈ H)
  rw [sum_congr rfl fun v hv => (card_filter_mem_cliquesIn hv).symm]
  refine h.trans ?_
  rw [sum_congr rfl (g := fun _ => r + 1), sum_const, smul_eq_mul, Nat.mul_comm]
  intro H hH
  rw [mem_cliquesIn] at hH
  rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.mpr hH.1.1, hH.1.2]

/-- An edge in `X` lies in the neighborhood of `v` or contains a vertex that is not a neighbor of
`v`. -/
theorem card_cliquesIn_two_le (v : α) : (cliquesIn G X 2).card ≤
    (cliquesIn G (nbrsIn G X v) 2).card + ∑ w ∈ X \ nbrsIn G X v, (nbrsIn G X w).card := by
  have hsub : cliquesIn G X 2 ⊆ cliquesIn G (nbrsIn G X v) 2 ∪
      (X \ nbrsIn G X v).biUnion fun w => (cliquesIn G X 2).filter (w ∈ ·) := by
    intro H hH
    have hH' := mem_cliquesIn.mp hH
    by_cases hN : H ⊆ nbrsIn G X v
    · exact mem_union_left _ (mem_cliquesIn.mpr ⟨⟨hN, hH'.1.2⟩, hH'.2⟩)
    · obtain ⟨w, hw, hwN⟩ := not_subset.mp hN
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨w, mem_sdiff.mpr ⟨hH'.1.1 hw, hwN⟩, mem_filter.mpr ⟨hH, hw⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans (sum_le_sum fun w hw => ?_)
  rw [card_filter_mem_cliquesIn (mem_sdiff.mp hw).1, card_cliquesIn_one]

/-- The degree sums over the vertices not adjacent to `v`, summed over `v`. -/
theorem sum_sum_sdiff_nbrsIn : ∑ v ∈ X, ∑ w ∈ X \ nbrsIn G X v, (nbrsIn G X w).card =
    ∑ w ∈ X, (nbrsIn G X w).card * (X.card - (nbrsIn G X w).card) := by
  rw [sum_comm' (t' := X) (s' := fun w => X \ nbrsIn G X w)]
  · refine sum_congr rfl fun w _ => ?_
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset (nbrsIn_subset w), Nat.mul_comm]
  · intro v w
    simp only [mem_sdiff, mem_nbrsIn, G.adj_comm v w]
    tauto

/-- **Supersaturation for cliques.** For `r ≥ 2` there is `c > 0` such that every graph on `n`
vertices with `C(n, 2) - T(n, r, 2) + x` edges has at least `c x n ^ (r - 2)` cliques of size
`r`. Here `C(n, 2) - T(n, r, 2)` is the largest number of edges of a graph on `n` vertices without
`r`-cliques. -/
theorem exists_card_cliquesIn_ge {r : ℕ} (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : Type u) [DecidableEq α] (G : SimpleGraph α) (X : Finset α),
      c * ((cliquesIn G X 2).card + turanSystemNumber X.card r 2 - X.card.choose 2) *
        (X.card : ℝ) ^ (r - 2) ≤ (cliquesIn G X r).card := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨1, one_pos, fun α _ G X => ?_⟩
    rw [turanSystemNumber_self]
    simp
  | succ r hr ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨c / ((r + 1) * 4 ^ (r - 2)), by positivity, fun α _ G X => ?_⟩
    set n := X.card with hn
    set e : ℝ := ((cliquesIn G X 2).card : ℝ) with he
    set x : ℝ := e + turanSystemNumber n (r + 1) 2 - n.choose 2 with hx
    let d : α → ℕ := fun v => (nbrsIn G X v).card
    let e' : α → ℝ := fun v => ((cliquesIn G (nbrsIn G X v) 2).card : ℝ)
    let y : α → ℝ := fun v =>
      if n ≤ 4 * d v then e' v + turanSystemNumber (d v) r 2 - (d v).choose 2 else 0
    have hdn : ∀ v, d v ≤ n := fun v => card_le_card (nbrsIn_subset v)
    -- the sum of the edge numbers of the neighborhoods
    have hsum : (n : ℝ) * e ≤ ∑ v ∈ X, (e' v + d v * (n - d v)) := by
      have h1 : ∑ _v ∈ X, (cliquesIn G X 2).card ≤ ∑ v ∈ X, ((cliquesIn G (nbrsIn G X v) 2).card +
          ∑ w ∈ X \ nbrsIn G X v, (nbrsIn G X w).card) :=
        sum_le_sum fun v _ => card_cliquesIn_two_le v
      rw [sum_add_distrib, sum_sum_sdiff_nbrsIn, ← sum_add_distrib, sum_const, smul_eq_mul] at h1
      have h2 : ((n * (cliquesIn G X 2).card : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h1
      rw [Nat.cast_mul, Nat.cast_sum] at h2
      refine h2.trans (le_of_eq (sum_congr rfl fun v _ => ?_))
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hdn v)]
    -- the surplus of a neighborhood
    have hy : ∀ v ∈ X, e' v + x - e + d v * (n - d v) ≤ y v := by
      intro v _
      have hcast : (d v : ℝ) ≤ n := by exact_mod_cast hdn v
      by_cases hv : n ≤ 4 * d v
      · have h1 : (turanSystemNumber n (r + 1) 2 : ℝ) ≤
            turanSystemNumber (d v) r 2 + (n - d v).choose 2 := by
          exact_mod_cast turanSystemNumber_le_add_choose hr (hdn v)
        rw [Nat.cast_choose_two, Nat.cast_sub (hdn v)] at h1
        simp only [y, ite_eq_left hv, hx, Nat.cast_choose_two]
        linarith
      · have h1 : (e' v : ℝ) ≤ (d v).choose 2 :=
          Nat.cast_le.mpr (card_cliquesIn_le (X := nbrsIn G X v))
        have h2 : (turanSystemNumber n (r + 1) 2 : ℝ) ≤
            (n / 2).choose 2 + (n - n / 2).choose 2 := by
          have h3 := turanSystemNumber_antitone n (r := 3) (r' := r + 1) (s := 2) (by omega)
            (by omega)
          have h4 := turanSystemNumber_le_add_choose (n := n) (d := n / 2) le_rfl
            (Nat.div_le_self n 2)
          rw [turanSystemNumber_self] at h4
          exact_mod_cast h3.trans h4
        rw [Nat.cast_choose_two] at h1
        rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (Nat.div_le_self n 2)] at h2
        have h5 : ((n / 2 : ℕ) : ℝ) = n / 2 ∨ ((n / 2 : ℕ) : ℝ) = (n - 1) / 2 := by
          rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
          · left
            rw [hm, Nat.mul_div_cancel_left m (by norm_num)]
            push_cast
            ring
          · right
            rw [hm, show (2 * m + 1) / 2 = m by omega]
            push_cast
            ring
        have h6 : (4 * d v + 1 : ℝ) ≤ n := by exact_mod_cast (show 4 * d v + 1 ≤ n by omega)
        have h7 : (0 : ℝ) ≤ d v := by positivity
        simp only [y, ite_eq_right hv, hx, Nat.cast_choose_two]
        rcases h5 with h5 | h5 <;> rw [h5] at h2 <;> nlinarith
    have hysum : (n : ℝ) * x ≤ ∑ v ∈ X, y v := by
      have h1 := sum_le_sum hy
      have h2 : ∑ v ∈ X, (e' v + x - e + d v * (n - d v)) =
          ∑ v ∈ X, (e' v + d v * (n - d v)) + n * (x - e) := by
        rw [hn, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring
      rw [h2] at h1
      linarith
    -- the induction hypothesis for the neighborhoods
    have hk : ∀ v ∈ X, c * ((n : ℝ) / 4) ^ (r - 2) * y v ≤ (cliquesIn G (nbrsIn G X v) r).card := by
      intro v _
      by_cases hy0 : y v ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy0).trans (by positivity)
      · push Not at hy0
        have hv : n ≤ 4 * d v := by
          by_contra hv
          simp only [y, ite_eq_right hv, lt_irrefl] at hy0
        have h1 := ih α G (nbrsIn G X v)
        have h2 : (n : ℝ) / 4 ≤ d v := by
          have : (n : ℝ) ≤ 4 * d v := by exact_mod_cast hv
          linarith
        have h3 : y v = e' v + turanSystemNumber (d v) r 2 - (d v).choose 2 := by
          simp only [y, ite_eq_left hv]
        rw [h3] at hy0 ⊢
        calc _ = c * (e' v + turanSystemNumber (d v) r 2 - (d v).choose 2) *
              ((n : ℝ) / 4) ^ (r - 2) := by ring
          _ ≤ c * (e' v + turanSystemNumber (d v) r 2 - (d v).choose 2) * (d v : ℝ) ^ (r - 2) := by
              gcongr
          _ ≤ _ := h1
    have hfin : c * ((n : ℝ) / 4) ^ (r - 2) * (n * x) ≤ (r + 1) * (cliquesIn G X (r + 1)).card := by
      calc _ ≤ c * ((n : ℝ) / 4) ^ (r - 2) * ∑ v ∈ X, y v := by gcongr
        _ = ∑ v ∈ X, c * ((n : ℝ) / 4) ^ (r - 2) * y v := mul_sum _ _ _
        _ ≤ ∑ v ∈ X, ((cliquesIn G (nbrsIn G X v) r).card : ℝ) := sum_le_sum hk
        _ = _ := by exact_mod_cast sum_card_cliquesIn_nbrsIn
    have hpow : (n : ℝ) ^ (r + 1 - 2) = n ^ (r - 2) * n := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow]
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ hr1
    refine le_trans (le_of_eq ?_) hfin
    rw [div_pow]
    field_simp

/-- **Supersaturation for pairs.** For `r ≥ 2` there is `c > 0` such that for every family `A` of
`T(n, r, 2) - x` pairs in an `n`-set at least `c x n ^ (r - 2)` of the `r`-subsets contain no
member of `A`. -/
theorem exists_card_free_two_ge {r : ℕ} (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : Finset (Finset (Fin n))), (∀ a ∈ A, a.card = 2) →
      c * ((turanSystemNumber n r 2 : ℝ) - A.card) * (n : ℝ) ^ (r - 2) ≤
        (freeSets univ r A).card := by
  obtain ⟨c, hc, h⟩ := exists_card_cliquesIn_ge.{0} hr
  refine ⟨c, hc, fun n A hA => ?_⟩
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => a ≠ b ∧ ({a, b} : Finset (Fin n)) ∉ A
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hfree : ∀ m, cliquesIn G univ m = freeSets univ m A := by
    intro m
    ext H
    rw [mem_cliquesIn, mem_freeSets]
    refine and_congr_right fun _ => ⟨fun hcl a ha haH => ?_, fun hf a ha b hb hab => ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hA a ha)
      exact (hcl (haH (mem_insert_self u {v}))
        (haH (mem_insert_of_mem (mem_singleton_self v))) huv).2 ha
    · exact ⟨hab, fun hA' => hf _ hA' (insert_subset ha (singleton_subset_iff.mpr hb))⟩
  have hedge : ((cliquesIn G univ 2).card : ℝ) = n.choose 2 - A.card := by
    have h1 : cliquesIn G univ 2 = powersetCard 2 univ \ A := by
      rw [hfree]
      ext H
      rw [mem_freeSets, mem_sdiff, mem_powersetCard]
      refine and_congr_right fun hH => ⟨fun h hHA => h H hHA subset_rfl, fun h a ha haH => h ?_⟩
      rwa [← eq_of_subset_of_card_le haH (by rw [hA a ha, hH.2])]
    have h2 : A ⊆ powersetCard 2 univ := fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _, hA a ha⟩
    rw [h1, card_sdiff_of_subset h2, Nat.cast_sub (card_le_card h2), card_powersetCard, card_univ,
      Fintype.card_fin]
  have h1 := h (Fin n) G univ
  rw [hedge, hfree, card_univ, Fintype.card_fin] at h1
  refine le_trans (le_of_eq ?_) h1
  ring

end TopComb

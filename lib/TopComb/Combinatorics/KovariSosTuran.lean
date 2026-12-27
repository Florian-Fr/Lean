module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

/-!
# The theorem of Kővári, Sós and Turán

Let `R` be a relation between a set `A` of `m` elements and a set `B` of `n` elements, and suppose
that there are no `r` elements of `A` and `s` elements of `B` such that each of the first is
related to each of the second. In terms of bipartite graphs, `R` contains no complete bipartite
graph `K_{r,s}` with the `r` vertices in `A`.

* `TopComb.RectangleFree`: the condition on `R`.
* `TopComb.RectangleFree.card_le`: **the theorem of T. Kővári, V. T. Sós and P. Turán**: at most
  `(s - 1)^(1/r) m n^(1 - 1/r) + (r - 1) n` pairs are related. `TopComb.RectangleFree.card_le'` is
  the bound with the roles of `A` and `B` exchanged, and
  `TopComb.RectangleFree.sum_sub_pow_le` the inequality for natural numbers behind it.
* `TopComb.RectangleFree.card_le_min`: the two bounds with one constant `r + s`.
* `TopComb.zarankiewicz_le`: the bound for the Zarankiewicz function.
* `TopComb.two_mul_extremalNumber_le`, `TopComb.extremalNumber_le_mul_rpow`: a graph with `n`
  vertices that contains no `K_{r,s}` has at most `(r + s) n^(2 - 1/r)` edges.
* `TopComb.sq_le_extremalNumber_of_not_isBipartite`: for a graph `H` that is not bipartite, the
  complete bipartite graph with `n + n` vertices has `n²` edges and does not contain `H`.

The proof counts the pairs of an element `b` of `B` and a set of `r` elements of `A` that are
related to `b`.

## References

* T. Kővári, V. T. Sós, P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. 3 (1954), 50–57.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 4.5.2.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α β : Type*}

/-- The relation `R` between `A` and `B` contains no complete `r × s` rectangle: there are no `r`
elements of `A` and `s` elements of `B` such that each of the first is related to each of the
second. -/
def RectangleFree (R : α → β → Prop) (A : Finset α) (B : Finset β) (r s : ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ B, #S = r → #T = s → ¬ ∀ a ∈ S, ∀ b ∈ T, R a b

namespace RectangleFree

variable {R : α → β → Prop} {A : Finset α} {B : Finset β} {r s : ℕ}

theorem swap (h : RectangleFree R A B r s) : RectangleFree (fun b a => R a b) B A s r :=
  fun S hS T hT h1 h2 h3 => h T hT S hS h2 h1 fun a ha b hb => h3 b hb a ha

theorem mono {A' : Finset α} {B' : Finset β} (h : RectangleFree R A B r s) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : RectangleFree R A' B' r s :=
  fun S hS T hT => h S (hS.trans hA) T (hT.trans hB)

/-- A relation in which any two elements of `A` have at most one common related element. -/
theorem of_forall_eq_or_eq (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
    R a b → R a b' → R a' b → R a' b' → a = a' ∨ b = b') : RectangleFree R A B 2 2 := by
  intro S hS T hT h1 h2 h3
  obtain ⟨a, ha, a', ha', hne⟩ := one_lt_card.1 (h1 ▸ one_lt_two)
  obtain ⟨b, hb, b', hb', hne'⟩ := one_lt_card.1 (h2 ▸ one_lt_two)
  exact (h a (hS ha) a' (hS ha') b (hT hb) b' (hT hb') (h3 a ha b hb) (h3 a ha b' hb')
    (h3 a' ha' b hb) (h3 a' ha' b' hb')).elim hne hne'

variable [∀ a b, Decidable (R a b)]

/-- The number of related pairs as a sum over `B`. -/
theorem card_filter_product_eq_sum (R : α → β → Prop) [∀ a b, Decidable (R a b)] (A : Finset α)
    (B : Finset β) : #{q ∈ A ×ˢ B | R q.1 q.2} = ∑ b ∈ B, #{a ∈ A | R a b} := by
  simp_rw [card_filter]
  rw [sum_product_right]

/-- Exchanging the two sets does not change the number of related pairs. -/
theorem card_filter_product_swap (R : α → β → Prop) [∀ a b, Decidable (R a b)] (A : Finset α)
    (B : Finset β) : #{q ∈ B ×ˢ A | R q.2 q.1} = #{q ∈ A ×ˢ B | R q.1 q.2} := by
  simp_rw [card_filter]
  rw [sum_product_right, sum_product]

/-- **Double counting**: the pairs of an element `b` of `B` and a set of `r` elements of `A` that
are related to `b`. -/
theorem sum_choose_le (h : RectangleFree R A B r s) :
    ∑ b ∈ B, (#{a ∈ A | R a b}).choose r ≤ (s - 1) * (#A).choose r := by
  classical
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.powersetCard r) (t := B)
    fun S b => ∀ a ∈ S, R a b
  have h2 (b : β) : #((A.powersetCard r).bipartiteBelow (fun S b => ∀ a ∈ S, R a b) b) =
      (#{a ∈ A | R a b}).choose r := by
    rw [← card_powersetCard]
    congr 1
    ext S
    simp only [mem_bipartiteBelow, mem_powersetCard, subset_iff, mem_filter]
    grind
  simp only [h2] at h1
  rw [← h1, mul_comm, ← card_powersetCard, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun S hS => Nat.le_sub_one_of_lt ?_
  obtain ⟨hSA, hSr⟩ := mem_powersetCard.1 hS
  by_contra hcon
  obtain ⟨T, hT, hTs⟩ := exists_subset_card_eq (not_lt.1 hcon)
  exact h S hSA T (hT.trans (filter_subset _ _)) hSr hTs
    fun a ha b hb => (mem_filter.1 (hT hb)).2 a ha

/-- **The theorem of Kővári, Sós and Turán**, for natural numbers. If every `d(b)` is the number of
elements of `A` related to `b`, then `(∑ (d(b) - (r - 1)))^r ≤ (s - 1) m^r n^(r - 1)`. -/
theorem sum_sub_pow_le (h : RectangleFree R A B r s) (hr : 1 ≤ r) :
    (∑ b ∈ B, (#{a ∈ A | R a b} - (r - 1))) ^ r ≤ (s - 1) * #A ^ r * #B ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h1 : ∑ b ∈ B, (#{a ∈ A | R a b} - k) ^ (k + 1) ≤ (s - 1) * #A ^ (k + 1) := by
    calc
      _ ≤ ∑ b ∈ B, (k + 1).factorial * (#{a ∈ A | R a b}).choose (k + 1) := by
        refine sum_le_sum fun b _ => ?_
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        simpa using Nat.pow_sub_le_descFactorial #{a ∈ A | R a b} (k + 1)
      _ ≤ (k + 1).factorial * ((s - 1) * (#A).choose (k + 1)) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ h.sum_choose_le
      _ = (s - 1) * (#A).descFactorial (k + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  rw [Nat.add_sub_cancel, mul_comm]
  exact (pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) k).trans
    (Nat.mul_le_mul_left _ h1)

/-- **The theorem of Kővári, Sós and Turán** (*On a problem of K. Zarankiewicz*, 1954), with an
explicit constant; J. Matoušek, *Lectures on Discrete Geometry*, Theorem 4.5.2. If a relation
between `m` elements and `n` elements has no complete `r × s` rectangle, then at most
`(s - 1)^(1/r) m n^(1 - 1/r) + (r - 1) n` pairs are related. -/
theorem card_le (h : RectangleFree R A B r s) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (#{q ∈ A ×ˢ B | R q.1 q.2} : ℝ) ≤
      ((s : ℝ) - 1) ^ (1 / r : ℝ) * #A * (#B : ℝ) ^ (1 - 1 / r : ℝ) + (r - 1) * #B := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hs0 : (0 : ℝ) ≤ s - 1 := by simpa using hs
  set e := ∑ b ∈ B, (#{a ∈ A | R a b} - (r - 1)) with he
  have h1 : #{q ∈ A ×ˢ B | R q.1 q.2} ≤ e + (r - 1) * #B := by
    rw [card_filter_product_eq_sum, he, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun b _ => by omega
  have h2 : (e : ℝ) ≤ ((s : ℝ) - 1) ^ (1 / r : ℝ) * #A * (#B : ℝ) ^ (1 - 1 / r : ℝ) := by
    have h3 : (e : ℝ) ^ r ≤ (s - 1) * #A ^ r * #B ^ (r - 1) := by
      have := h.sum_sub_pow_le hr
      rw [← he] at this
      rw [← Nat.cast_one, ← Nat.cast_sub hs]
      exact_mod_cast this
    refine le_of_pow_le_pow_left₀ (Nat.one_le_iff_ne_zero.1 hr) (by positivity)
      (h3.trans_eq ?_)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ (1 / r : ℝ)), ← Real.rpow_mul hs0,
      one_div_mul_cancel hr0, Real.rpow_one, ← Real.rpow_natCast (_ ^ (1 - 1 / r : ℝ)),
      ← Real.rpow_mul (Nat.cast_nonneg _), sub_mul (1 : ℝ), one_div_mul_cancel hr0, one_mul,
      ← Real.rpow_natCast _ (r - 1), Nat.cast_sub hr, Nat.cast_one]
  have h4 : (#{q ∈ A ×ˢ B | R q.1 q.2} : ℝ) ≤ e + (r - 1) * #B := by
    rw [← Nat.cast_one, ← Nat.cast_sub hr]
    exact_mod_cast h1
  linarith

/-- **The theorem of Kővári, Sós and Turán**, the bound with the roles of `A` and `B` exchanged. -/
theorem card_le' (h : RectangleFree R A B r s) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (#{q ∈ A ×ˢ B | R q.1 q.2} : ℝ) ≤
      ((r : ℝ) - 1) ^ (1 / s : ℝ) * #B * (#A : ℝ) ^ (1 - 1 / s : ℝ) + (s - 1) * #A := by
  rw [← card_filter_product_swap]
  exact h.swap.card_le hs hr

end RectangleFree

private theorem sub_one_rpow_le {r s : ℕ} (hs : 1 ≤ s) :
    ((s : ℝ) - 1) ^ (1 / r : ℝ) ≤ s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rcases r.eq_zero_or_pos with rfl | hr
  · simpa using hs'
  · calc
      _ ≤ (s : ℝ) ^ (1 / r : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ ≤ (s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs'
        ((div_le_one (by positivity)).2 (by exact_mod_cast hr))
      _ = s := Real.rpow_one _

/-- **The theorem of Kővári, Sós and Turán**, both bounds with one constant that depends only on
`r` and `s`. -/
theorem RectangleFree.card_le_min {R : α → β → Prop} [∀ a b, Decidable (R a b)] {A : Finset α}
    {B : Finset β} {r s : ℕ} (h : RectangleFree R A B r s) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (#{q ∈ A ×ˢ B | R q.1 q.2} : ℝ) ≤ (r + s) *
      min (#A * (#B : ℝ) ^ (1 - 1 / r : ℝ) + #B) ((#A : ℝ) ^ (1 - 1 / s : ℝ) * #B + #A) := by
  have h1 := sub_one_rpow_le (r := r) hs
  have h2 := sub_one_rpow_le (r := s) hr
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((h.card_le hr hs).trans ?_) ((h.card_le' hr hs).trans ?_)
  · have h3 : (0 : ℝ) ≤ #A * (#B : ℝ) ^ (1 - 1 / r : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_nonneg hr' h3, mul_nonneg hs' h4]
  · have h3 : (0 : ℝ) ≤ (#A : ℝ) ^ (1 - 1 / s : ℝ) * #B := by positivity
    have h4 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h2 h3, mul_nonneg hs' h3, mul_nonneg hr' h4]

/-! ### Graphs -/

open SimpleGraph

/-- The edges of a bipartite graph with the classes `V` and `W` as related pairs. -/
theorem card_edgeFinset_eq_card_filter {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [Fintype G.edgeSet] [∀ v w, Decidable (G.Adj (.inl v) (.inr w))]
    (hG : G ≤ completeBipartiteGraph V W) :
    #G.edgeFinset =
      #{q ∈ (univ : Finset V) ×ˢ (univ : Finset W) | G.Adj (.inl q.1) (.inr q.2)} := by
  symm
  refine card_bij (fun q _ => s(.inl q.1, .inr q.2)) (fun q hq => by simpa using hq)
    (fun q _ q' _ h => by simpa [Prod.ext_iff] using h) fun e he => ?_
  induction e with | _ x y
  rw [mem_edgeFinset, mem_edgeSet] at he
  have := hG he
  rcases x with v | w <;> rcases y with v' | w' <;> simp at this
  · exact ⟨(v, w'), by simpa using he, rfl⟩
  · exact ⟨(v', w), by simpa using he.symm, Sym2.eq_swap⟩

/-- The edges of a bipartite graph with the colour classes `A` and `B` as related pairs. -/
theorem card_edgeFinset_eq_card_filter_of_isBipartiteWith {U : Type*} [Fintype U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {A B : Finset U} (hG : G.IsBipartiteWith A B) :
    #G.edgeFinset = #{q ∈ A ×ˢ B | G.Adj q.1 q.2} := by
  rw [RectangleFree.card_filter_product_eq_sum G.Adj,
    ← isBipartiteWith_sum_degrees_eq_card_edges' hG]
  refine sum_congr rfl fun b hb => ?_
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext a
  rw [mem_neighborFinset, mem_filter, G.adj_comm b a]
  exact ⟨fun h => ⟨hG.symm.mem_of_mem_adj hb h.symm, h⟩, And.right⟩

/-- If a bipartite graph with the classes `V` and `W` contains no `K_{r,s}`, then its edges
contain no complete `r × s` rectangle. -/
theorem rectangleFree_of_free {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)}
    {r s : ℕ} (h : (completeBipartiteGraph (Fin r) (Fin s)).Free G) :
    RectangleFree (fun v w => G.Adj (.inl v) (.inr w)) univ univ r s := fun S _ T _ hS hT hST =>
  h (completeBipartiteGraph_isContained_iff.2 ⟨S.map .inl, T.map .inr, by simpa, by simpa,
    fun x hx y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_map.1 (mem_coe.1 hx)
      obtain ⟨w, hw, rfl⟩ := mem_map.1 (mem_coe.1 hy)
      exact hST v hv w hw⟩)

/-- **The theorem of Kővári, Sós and Turán** for the Zarankiewicz function. -/
theorem zarankiewicz_le (m n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (zarankiewicz m n r s : ℝ) ≤
      ((s : ℝ) - 1) ^ (1 / r : ℝ) * m * (n : ℝ) ^ (1 - 1 / r : ℝ) + (r - 1) * n := by
  classical
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 := Real.rpow_nonneg (sub_nonneg.2 hs') (1 / r : ℝ)
  have hr0 : (0 : ℝ) ≤ r - 1 := by linarith
  rw [zarankiewicz_le_iff_of_nonneg (Fintype.card_fin m) (Fintype.card_fin n) (Fintype.card_fin r)
    (Fintype.card_fin s) (by positivity)]
  intro G _ hG hfree
  rw [card_edgeFinset_eq_card_filter hG]
  simpa using (rectangleFree_of_free hfree).card_le hr hs

/-- **The theorem of Kővári, Sós and Turán** for graphs, with an explicit constant: a graph with
`n` vertices that contains no `K_{r,s}` has at most
`((s - 1)^(1/r) n^(2 - 1/r) + (r - 1) n) / 2` edges. -/
theorem two_mul_extremalNumber_le (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    2 * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin s)) : ℝ) ≤
      ((s : ℝ) - 1) ^ (1 / r : ℝ) * (n : ℝ) ^ (2 - 1 / r : ℝ) + (r - 1) * n := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have h1 : (2 * extremalNumber n (completeBipartiteGraph (Fin r) (Fin s)) : ℝ) ≤
      zarankiewicz n n r s := by
    exact_mod_cast two_mul_extremalNumber_le_zarankiewicz_symm (n := n) (Fintype.card_fin r)
      (Fintype.card_fin s)
  refine (h1.trans (zarankiewicz_le n n hr hs)).trans_eq ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · have : (2 - 1 / r : ℝ) ≠ 0 := by
      have : (1 / r : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hr)
      linarith
    rw [Nat.cast_zero, Real.zero_rpow this]
    simp
  · rw [show (2 - 1 / r : ℝ) = 1 + (1 - 1 / r) by ring, Real.rpow_add (by positivity),
      Real.rpow_one, mul_assoc]

/-- **The theorem of Kővári, Sós and Turán** for graphs; J. Matoušek, *Lectures on Discrete
Geometry*, Theorem 4.5.2: a graph with `n` vertices that contains no `K_{r,s}` has at most
`(r + s) n^(2 - 1/r)` edges. -/
theorem extremalNumber_le_mul_rpow (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (extremalNumber n (completeBipartiteGraph (Fin r) (Fin s)) : ℝ) ≤
      (r + s) * (n : ℝ) ^ (2 - 1 / r : ℝ) := by
  have h := two_mul_extremalNumber_le n hr hs
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / r : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using Real.rpow_nonneg le_rfl _
    · have : (1 / r : ℝ) ≤ 1 := (div_le_one (by positivity)).2 hr'
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - 1 / r : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (sub_one_rpow_le (r := r) hs) h0,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr')]

/-- **Forbidden subgraphs that are not bipartite**: the complete bipartite graph with two classes
of `n` vertices contains no graph `H` that is not bipartite. -/
theorem completeBipartiteGraph_free_of_not_isBipartite {U : Type*} {H : SimpleGraph U}
    (hH : ¬ H.IsBipartite) (V W : Type*) : H.Free (completeBipartiteGraph V W) := fun ⟨f⟩ =>
  hH ((IsBipartite.completeBipartiteGraph V W).of_hom f.toHom)

/-- If `H` is not bipartite, then graphs with `2 n` vertices that do not contain `H` can have `n²`
edges. -/
theorem sq_le_extremalNumber_of_not_isBipartite {U : Type*} {H : SimpleGraph U}
    (hH : ¬ H.IsBipartite) (n : ℕ) : n ^ 2 ≤ extremalNumber (2 * n) H := by
  classical
  have h := card_edgeFinset_le_extremalNumber
    (completeBipartiteGraph_free_of_not_isBipartite hH (Fin n) (Fin n))
  rw [card_edgeFinset_eq_card_filter le_rfl] at h
  simpa [← two_mul, ← sq] using h

end TopComb

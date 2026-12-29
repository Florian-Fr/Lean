module

public import TopComb.Combinatorics.PartitePerfectMatching
public import TopComb.Piercing.Duality

/-!
# Perfect fractional matchings in `r`-partite `r`-graphs

Let `H` be an `r`-partite `r`-graph with sides `V i`, `i ∈ ι`, of `n` vertices each, given as a
finite set of tuples. A perfect fractional matching gives nonnegative weights to the edges so that
the edges at every vertex have total weight `1`.

* `exists_isPerfectFractionalMatching`: let `I` be a set of sides. If the degrees of the
  restrictions of `z` to `I` and to its complement, divided by the degrees in the complete
  `r`-partite `r`-graph, add up to at least `1` for every tuple `z` that is not an edge, then `H`
  has a perfect fractional matching.
* `card_mul_le_sum_of_forall_le`: under this condition, vertex weights such that every edge has
  weight at least `c` have total weight at least `n c`.

The first statement follows from the second by linear programming duality, here in the form of the
minimax theorem for matrix games. For the second statement, the vertices of smallest weight in all
sides form a tuple `z`. If its weight is smaller than `c`, then the average weight of a tuple is
estimated by means of the edges that agree with `z` on `I` or on its complement.

## References

* R. Aharoni, A. Georgakopoulos, P. Sprüssel, *Perfect matchings in r-partite r-graphs*,
  arXiv:0911.4008, European J. Combin. 30 (2009), 39–42.
-/

@[expose] public section

open Finset Matrix

namespace TopComb.PartiteHypergraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]

open scoped Classical in
/-- A *perfect fractional matching* of the `r`-partite `r`-graph `H`: nonnegative weights on the
edges such that the edges that contain a given vertex have total weight `1`. -/
def IsPerfectFractionalMatching (H : Finset (∀ i, V i)) (h : (∀ i, V i) → ℝ) : Prop :=
  (∀ e, 0 ≤ h e) ∧ (∀ e, e ∉ H → h e = 0) ∧ ∀ (i : ι) (v : V i), ∑ e ∈ H with e i = v, h e = 1

variable {n : ℕ}

/-- The number of tuples that agree with `z` on the set `J`. -/
theorem card_filter_forall_eq (hV : ∀ i, Fintype.card (V i) = n) (J : Finset ι) (z : ∀ i, V i)
    [DecidablePred fun e : ∀ i, V i => ∀ i ∈ J, e i = z i] :
    #{e : ∀ i, V i | ∀ i ∈ J, e i = z i} = n ^ #Jᶜ := by
  have h : ({e : ∀ i, V i | ∀ i ∈ J, e i = z i} : Finset _) =
      Fintype.piFinset fun i => if i ∈ J then {z i} else univ := by
    ext e
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ J <;> simp [hi]
  rw [h, Fintype.card_piFinset, prod_congr rfl (g := fun i => if i ∈ J then 1 else n) fun i _ => by
    split_ifs <;> simp [hV]]
  simp [prod_ite, filter_not, compl_eq_univ_sdiff]

/-- The number of tuples whose restriction to `J` forms an edge with the restriction of `z` to the
complement of `J`. -/
theorem card_filter_piecewise_mem (hV : ∀ i, Fintype.card (V i) = n) (H : Finset (∀ i, V i))
    (J : Finset ι) (z : ∀ i, V i) [DecidablePred fun e : ∀ i, V i => J.piecewise e z ∈ H] :
    #{e : ∀ i, V i | J.piecewise e z ∈ H} = degree H Jᶜ z * n ^ #Jᶜ := by
  classical
  have h : degree H Jᶜ z = #{e ∈ H | ∀ i ∈ Jᶜ, e i = z i} := by
    rw [degree]
    congr
  rw [h, card_eq_sum_card_fiberwise (f := fun e : ∀ i, V i => J.piecewise e z)
    (t := {e ∈ H | ∀ i ∈ Jᶜ, e i = z i}) fun e he => ?_]
  · refine sum_const_nat fun d hd => ?_
    simp only [mem_filter] at hd
    rw [← card_filter_forall_eq hV J d, filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl⟩ i hi
      simp [hi]
    · intro h
      have : J.piecewise e z = d := by
        ext i
        by_cases hi : i ∈ J
        · simp [hi, h i hi]
        · simp [hi, hd.2 i (mem_compl.2 hi)]
      exact ⟨this ▸ hd.1, this⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
    exact ⟨he, fun i hi => by simp [mem_compl.1 hi]⟩

/-- The sum of the weights of all tuples. -/
theorem sum_sum_apply (hV : ∀ i, Fintype.card (V i) = n) (g : ∀ i, V i → ℝ) [Nonempty (∀ i, V i)] :
    ∑ e : ∀ i, V i, ∑ i, g i (e i) = n ^ (Fintype.card ι - 1) * ∑ i, ∑ x, g i x := by
  classical
  obtain ⟨z⟩ := ‹Nonempty (∀ i, V i)›
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise univ (fun e : ∀ i, V i => e i), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => g i x) fun e he => by rw [(mem_filter.1 he).2], sum_const,
    nsmul_eq_mul]
  have h := card_filter_forall_eq hV {i} (Function.update z i x)
  simp only [mem_singleton, forall_eq, Function.update_self, card_compl, card_singleton] at h
  rw [h, Nat.cast_pow]

/-- **Fractional covers.** Under the degree condition of the theorem below, weights of the vertices
such that every edge has weight at least `c` have total weight at least `n c`. -/
theorem card_mul_le_sum_of_forall_le [Nonempty ι] (hn : 0 < n)
    (hV : ∀ i, Fintype.card (V i) = n) {H : Finset (∀ i, V i)} {I : Finset ι}
    (hH : ∀ z, z ∉ H → (1 : ℝ) ≤ degree H I z / (n : ℝ) ^ (Fintype.card ι - #I) +
      degree H Iᶜ z / (n : ℝ) ^ #I)
    {g : ∀ i, V i → ℝ} {c : ℝ} (hg : ∀ e ∈ H, c ≤ ∑ i, g i (e i)) :
    n * c ≤ ∑ i, ∑ x, g i x := by
  classical
  have hne (i : ι) : Nonempty (V i) := Fintype.card_pos_iff.1 (by rw [hV]; exact hn)
  choose z hz using fun i => Finite.exists_min (g i)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_cases hs : c ≤ ∑ i, g i (z i)
  · refine (mul_le_mul_of_nonneg_left hs hn'.le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := card_nsmul_le_sum univ (g i) _ fun x _ => hz i x
    rwa [card_univ, hV, nsmul_eq_mul] at this
  have hzH : z ∉ H := fun h => hs (hg z h)
  -- the weight of the restriction of a tuple `e` to `J`
  have part (J : Finset ι) (e : ∀ i, V i) : ∑ i ∈ J, g i (z i) +
      (if J.piecewise e z ∈ H then c - ∑ i, g i (z i) else 0) ≤ ∑ i ∈ J, g i (e i) := by
    split_ifs with he
    · have h := hg _ he
      rw [← sum_add_sum_compl J, sum_congr rfl (g := fun i => g i (e i)) fun i hi => by simp [hi],
        add_comm, sum_congr rfl (g := fun i => g i (z i)) fun i hi => by simp [mem_compl.1 hi]] at h
      linarith [sum_add_sum_compl J fun i => g i (z i)]
    · simpa using sum_le_sum fun i _ => hz i (e i)
  have total : ∑ e : ∀ i, V i, (∑ i, g i (z i) +
      ((if I.piecewise e z ∈ H then c - ∑ i, g i (z i) else 0) +
        if Iᶜ.piecewise e z ∈ H then c - ∑ i, g i (z i) else 0)) ≤
      ∑ e : ∀ i, V i, ∑ i, g i (e i) := by
    refine sum_le_sum fun e _ => ?_
    linarith [part I e, part Iᶜ e, sum_add_sum_compl I fun i => g i (z i),
      sum_add_sum_compl I fun i => g i (e i)]
  have : Nonempty (∀ i, V i) := ⟨z⟩
  rw [sum_sum_apply hV, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at total
  simp only [sum_const, nsmul_eq_mul, card_filter_piecewise_mem hV, card_univ, compl_compl,
    Fintype.card_pi, hV, prod_const] at total
  have h := hH z hzH
  rw [← card_compl] at h
  have hp : (0 : ℝ) < (n : ℝ) ^ #I := pow_pos hn' _
  have hq : (0 : ℝ) < (n : ℝ) ^ #Iᶜ := pow_pos hn' _
  have hK : (0 : ℝ) < (n : ℝ) ^ (Fintype.card ι - 1) := pow_pos hn' _
  have hpq : (n : ℝ) ^ #I * (n : ℝ) ^ #Iᶜ = (n : ℝ) ^ (Fintype.card ι - 1) * n := by
    rw [← pow_add, card_add_card_compl, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  rw [div_add_div _ _ hq.ne' hp.ne', one_le_div (mul_pos hq hp)] at h
  push_cast at total
  rw [show (n : ℝ) ^ Fintype.card ι = (n : ℝ) ^ (Fintype.card ι - 1) * n by
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]] at total
  refine le_of_mul_le_mul_left ?_ hK
  nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 (not_le.1 hs).le)]

/-- Theorem 3 of arXiv:0911.4008: let `H` be an `r`-partite `r`-graph all
of whose sides have `n` vertices, and let `I` be a set of sides. If
`d(z ∩ I) / n ^ (r - |I|) + d(z ∩ Iᶜ) / n ^ |I| ≥ 1` for every legal `r`-tuple `z` that is not an
edge, then `H` has a perfect fractional matching. -/
theorem exists_isPerfectFractionalMatching (hV : ∀ i, Fintype.card (V i) = n)
    (H : Finset (∀ i, V i)) (I : Finset ι)
    (hH : ∀ z, z ∉ H → (1 : ℝ) ≤ degree H I z / (n : ℝ) ^ (Fintype.card ι - #I) +
      degree H Iᶜ z / (n : ℝ) ^ #I) :
    ∃ h, IsPerfectFractionalMatching H h := by
  classical
  rcases isEmpty_or_nonempty (Σ i, V i) with hX | ⟨⟨i₀, v₀⟩⟩
  · exact ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun i v => (hX.false ⟨i, v⟩).elim⟩
  have : Nonempty ι := ⟨i₀⟩
  have hn : 0 < n := hV i₀ ▸ Fintype.card_pos_iff.2 ⟨v₀⟩
  have hne (i : ι) : Nonempty (V i) := Fintype.card_pos_iff.1 (by rw [hV]; exact hn)
  have hH0 : H.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    subst h0
    have h1 := hH (fun i => (hne i).some) (by simp)
    norm_num [degree] at h1
  have : Nonempty H := hH0.to_subtype
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, v₀⟩⟩
  -- the game of edges and vertices
  obtain ⟨c, a, ha, b, hb, hac, hbc⟩ := Piercing.exists_mem_probVectors_vecMul_le_le_mulVec
    (Matrix.of fun (e : H) (x : Σ i, V i) => if e.1 x.1 = x.2 then (1 : ℝ) else 0)
  have hc : n * c ≤ 1 := by
    rw [← hb.2, Fintype.sum_sigma]
    refine card_mul_le_sum_of_forall_le hn hV hH fun e he => (hbc ⟨e, he⟩).trans_eq ?_
    simp [mulVec, dotProduct, Fintype.sum_sigma]
  have hload (i : ι) (v : V i) : ∑ e : H with e.1 i = v, a e ≤ c := by
    refine (hac ⟨i, v⟩).trans_eq' ?_
    simp [vecMul, dotProduct, sum_filter]
  have heq (i : ι) (v : V i) : n * ∑ e : H with e.1 i = v, a e = 1 := by
    have h1 : ∑ x : V i, ∑ e : H with e.1 i = x, a e = 1 := by
      rw [sum_fiberwise univ (fun e : H => e.1 i), ha.2]
    have h2 : ∑ x : V i, (c - ∑ e : H with e.1 i = x, a e) ≤ 0 := by
      rw [sum_sub_distrib, h1, sum_const, card_univ, hV, nsmul_eq_mul]
      linarith
    have h3 := (single_le_sum (fun x _ => sub_nonneg.2 (hload i x)) (mem_univ v)).trans h2
    have h4 : (1 : ℝ) ≤ n * c := by
      rw [← h1, ← nsmul_eq_mul, ← hV i, ← card_univ]
      exact sum_le_card_nsmul _ _ _ fun x _ => hload i x
    rw [le_antisymm (hload i v) (by linarith)]
    exact le_antisymm hc h4
  refine ⟨fun e => if he : e ∈ H then n * a ⟨e, he⟩ else 0, fun e => ?_, fun e he => by simp [he],
    fun i v => ?_⟩
  · dsimp only
    split_ifs
    exacts [mul_nonneg (Nat.cast_nonneg _) (ha.1 _), le_rfl]
  · rw [← heq i v, mul_sum, sum_filter, sum_filter, ← sum_coe_sort H]
    exact sum_congr rfl fun e _ => by simp [e.2]

end TopComb.PartiteHypergraph

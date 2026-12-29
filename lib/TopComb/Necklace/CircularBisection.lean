module

public import TopComb.Necklace.Alternating
public import TopComb.Necklace.Quotas

/-!
# Bisections of circular necklaces

C. H. Goldberg and D. B. West, *Bisection of circle colorings*, SIAM J. Algebraic Discrete Methods 6
(1985), 93–106: a circle of beads of `q` colors with an even number of beads of each color can be
divided fairly between two thieves such that each thief gets at most `⌈q / 2⌉` arcs.

The beads are the elements of `Fin N` in cyclic order. The number of arcs of a set `S` of beads that
is neither empty nor everything is the number of the beads `m ∈ S` with `m + 1 ∉ S` (`arcEnds`); the
complement of `S` has the same number of arcs (`card_arcEnds_compl`).

* `exists_circular_bisection`: a fair bisection with at most `⌈q / 2⌉` arcs for each thief. For the
  colors with an odd number of beads one can choose the thief who gets the additional bead;
* `exists_circular_necklace_forall_le`: the bound `⌈q / 2⌉` is attained if each color is an arc;
* `exists_circular_bisection_of_continuous`: the continuous statement: for `q` continuous functions
  on `[0, 1]` there are at most `⌈q / 2⌉` nonoverlapping intervals on which each function has half
  its total increment. The rest of the circle, `[0, 1]` with its ends identified, consists of the
  same number of arcs.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Necklace

variable {N q : ℕ}

/-! ### Arcs -/

/-- The last beads of the arcs of a set `S` of beads in cyclic order. -/
def arcEnds [NeZero N] (S : Finset (Fin N)) : Finset (Fin N) := S.filter fun m => m + 1 ∉ S

/-- The complement of a set of beads on a circle has the same number of arcs as the set. -/
theorem card_arcEnds_compl [NeZero N] (S : Finset (Fin N)) :
    (arcEnds Sᶜ).card = (arcEnds S).card := by
  let U : Finset (Fin N) := univ.filter fun m => m + 1 ∈ S
  have hU : U.card = S.card :=
    card_bij (fun m _ => m + 1) (fun m hm => (mem_filter.1 hm).2)
      (fun a _ b _ h => add_right_cancel h)
      fun b hb => ⟨b - 1, mem_filter.2 ⟨mem_univ _, by simpa using hb⟩, by simp⟩
  have h1 : arcEnds Sᶜ = U \ S := by
    ext m; simp [arcEnds, U, and_comm]
  have h2 : arcEnds S = S \ U := by
    ext m; simp [arcEnds, U]
  rw [h1, h2, card_sdiff_comm hU]

/-- The beads after which the circle passes from `S` to its complement or back. -/
theorem card_changes [NeZero N] (S : Finset (Fin N)) :
    (univ.filter fun m : Fin N => ¬ (m ∈ S ↔ m + 1 ∈ S)).card = 2 * (arcEnds S).card := by
  have h : (univ.filter fun m : Fin N => ¬ (m ∈ S ↔ m + 1 ∈ S)) = arcEnds S ∪ arcEnds Sᶜ := by
    ext m
    simp only [arcEnds, mem_filter, mem_univ, true_and, mem_union, mem_compl, not_not]
    tauto
  have hd : Disjoint (arcEnds S) (arcEnds Sᶜ) := disjoint_left.2 fun m h1 h2 =>
    mem_compl.1 (mem_filter.1 h2).1 (mem_filter.1 h1).1
  rw [h, card_union_of_disjoint hd, card_arcEnds_compl, two_mul]

/-! ### Existence -/

/-- **Bisection of circle colorings** (C. H. Goldberg and D. B. West (1985), Theorem 3; there one of
the cuts can also be prescribed). On a circle of beads of `q` colors let `w i 0 + w i 1` be the
number of the beads of color `i` and let `w i 0` and `w i 1` differ by at most one. Then there is a
set `S` of beads with exactly `w i 0` beads of each color `i` such that `S` and its complement have
at most `⌈q / 2⌉` arcs. -/
theorem exists_circular_bisection [NeZero N] (b : Fin N → Fin q) (w : Fin q → Fin 2 → ℕ)
    (hw : ∀ i, w i 0 + w i 1 = beadCount b i)
    (hw' : ∀ i j, w i j = beadCount b i / 2 ∨ w i j = beadCount b i / 2 + 1) :
    ∃ S : Finset (Fin N), (∀ i, (S.filter fun m => b m = i).card = w i 0) ∧
      (∀ i, (Sᶜ.filter fun m => b m = i).card = w i 1) ∧
      (arcEnds S).card ≤ (q + 1) / 2 ∧ (arcEnds Sᶜ).card ≤ (q + 1) / 2 := by
  classical
  obtain ⟨c, T, hc, hcw⟩ := exists_necklace_bisection_advantage b w hw hw'
  choose p hp using fun m : Fin N => hc.exists_inPiece m.isLt
  -- a bead lies in only one piece
  have huniq {m : ℕ} {p p' : Fin (q + 1)} (h : InPiece c p m) (h' : InPiece c p' m) : p = p' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : c p.succ ≤ c p'.castSucc := hc.1 (by
        rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      exact absurd h.2 (not_lt.2 (this.trans h'.1))
    · have : c p'.succ ≤ c p.castSucc := hc.1 (by
        rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      exact absurd h'.2 (not_lt.2 (this.trans h.1))
  let S : Finset (Fin N) := univ.filter fun m => T (p m) = 0
  have hshare (i j) : (univ.filter fun m => b m = i ∧ T (p m) = j).card = w i j := by
    rw [← hcw i j]
    unfold beadShare
    congr 1
    ext m
    simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
    intro _
    constructor
    · exact fun h => ⟨p m, h, hp m⟩
    · rintro ⟨p', h, h'⟩
      rw [huniq (hp m) h', h]
  have h01 : ∀ j : Fin 2, ¬ j = 0 ↔ j = 1 := by decide
  -- after a bead at which the thief changes there is a cut
  have hcut (m : Fin N) (hm : ¬ (m ∈ S ↔ m + 1 ∈ S)) : c (p m).succ = m.val + 1 := by
    have h1 := (hp m).2
    by_contra hne
    have h2 : m.val + 1 < c (p m).succ := by omega
    have h3 : m.val + 1 < N := h2.trans_le (by rw [← hc.2.2]; exact hc.1 (Fin.le_last _))
    have h4 : (m + 1).val = m.val + 1 := Fin.val_add_one_of_lt' h3
    have h5 : InPiece c (p m) (m + 1).val := by
      rw [h4]
      exact ⟨(hp m).1.trans (Nat.le_succ _), h2⟩
    have h6 := huniq (hp (m + 1)) h5
    exact hm (by simp [S, h6])
  have harcs : (arcEnds S).card ≤ (q + 1) / 2 := by
    have h1 := card_le_card_of_injOn (s := univ.filter fun m : Fin N => ¬ (m ∈ S ↔ m + 1 ∈ S))
      (t := (univ : Finset (Fin (q + 1)))) p (fun _ _ => mem_coe.2 (mem_univ _))
      fun m hm m' hm' h => by
        have h2 := hcut m (mem_filter.1 (mem_coe.1 hm)).2
        have h3 := hcut m' (mem_filter.1 (mem_coe.1 hm')).2
        rw [h] at h2
        exact Fin.ext (by omega)
    rw [card_changes, card_univ, Fintype.card_fin] at h1
    omega
  refine ⟨S, fun i => ?_, fun i => ?_, harcs, by rwa [card_arcEnds_compl]⟩
  · rw [← hshare i 0]
    congr 1
    ext m
    simp [S, and_comm]
  · rw [← hshare i 1]
    congr 1
    ext m
    simp [S, and_comm, h01]

/-- The case of even numbers of beads of all colors: each thief gets half of the beads of each color
and at most `⌈q / 2⌉` arcs. -/
theorem exists_circular_bisection_of_even [NeZero N] (b : Fin N → Fin q)
    (hb : ∀ i, 2 ∣ beadCount b i) :
    ∃ S : Finset (Fin N), (∀ i, 2 * (S.filter fun m => b m = i).card = beadCount b i) ∧
      (arcEnds S).card ≤ (q + 1) / 2 ∧ (arcEnds Sᶜ).card ≤ (q + 1) / 2 := by
  obtain ⟨S, h1, -, h2, h3⟩ := exists_circular_bisection b (fun i _ => beadCount b i / 2)
    (fun i => by have := hb i; omega) fun i _ => Or.inl rfl
  exact ⟨S, fun i => by rw [h1]; exact Nat.mul_div_cancel' (hb i), h2, h3⟩

/-! ### The bound is attained -/

/-- **The bound of Goldberg and West is attained.** For `a ≥ 1` there is a circle with `2 a` beads
of each of `q ≥ 1` colors such that every set with half of the beads of each color has at least
`⌈q / 2⌉` arcs: the colors are consecutive arcs. -/
theorem exists_circular_necklace_forall_le (q : ℕ) [NeZero q] (a : ℕ) [NeZero a] :
    ∃ b : Fin (q * (2 * a)) → Fin q, (∀ i, beadCount b i = 2 * a) ∧
      ∀ S : Finset (Fin (q * (2 * a))), (∀ i, 2 * (S.filter fun m => b m = i).card = 2 * a) →
        (q + 1) / 2 ≤ (arcEnds S).card := by
  classical
  let b : Fin (q * (2 * a)) → Fin q := fun m => (finProdFinEquiv.symm m).1
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hmap (i) : (univ.filter fun m => b m = i) = (univ : Finset (Fin (2 * a))).map
      ((Function.Embedding.sectR i _).trans finProdFinEquiv.toEmbedding) := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.trans_apply,
      Function.Embedding.sectR_apply, Equiv.coe_toEmbedding, b]
    constructor
    · rintro rfl
      exact ⟨(finProdFinEquiv.symm m).2, finProdFinEquiv.apply_symm_apply m⟩
    · rintro ⟨x, rfl⟩
      simp
  have hcount (i) : beadCount b i = 2 * a := by
    unfold beadCount
    rw [hmap, card_map, card_univ, Fintype.card_fin]
  refine ⟨b, hcount, fun S hS => ?_⟩
  -- the beads of color `i`
  let e (i : Fin q) (x : Fin (2 * a)) : Fin (q * (2 * a)) := finProdFinEquiv (i, x)
  have he (i x) : b (e i x) = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, x))
  have hsucc (i) (x : ℕ) (hx : x + 1 < 2 * a) :
      e i ⟨x, by omega⟩ + 1 = e i ⟨x + 1, hx⟩ := by
    apply Fin.ext
    have h1 : (e i ⟨x + 1, hx⟩).val = (e i ⟨x, by omega⟩).val + 1 := by
      simp only [e, finProdFinEquiv_apply_val]
      omega
    rw [h1]
    exact Fin.val_add_one_of_lt' (h1 ▸ (e i ⟨x + 1, hx⟩).isLt)
  -- each color has a change
  have hchange (i) : ∃ m, b m = i ∧ ¬ (m ∈ S ↔ m + 1 ∈ S) := by
    by_contra! hno
    have hconst (x : ℕ) (hx : x < 2 * a) : e i ⟨x, hx⟩ ∈ S ↔ e i ⟨0, by omega⟩ ∈ S := by
      induction x with
      | zero => exact Iff.rfl
      | succ x ih =>
        rw [← hsucc i x hx, ← hno _ (he i _)]
        exact ih _
    have h1 := hS i
    have h2 : (S.filter fun m => b m = i) = (univ.filter fun m => b m = i).filter (· ∈ S) := by
      ext m; simp [and_comm]
    have h3 := hcount i
    unfold beadCount at h3
    by_cases h0 : e i ⟨0, by omega⟩ ∈ S
    · rw [h2, filter_true_of_mem, h3] at h1
      · omega
      · intro m hm
        rw [hmap] at hm
        obtain ⟨x, -, rfl⟩ := mem_map.1 hm
        exact (hconst x.val x.isLt).2 h0
    · rw [h2, filter_false_of_mem, card_empty] at h1
      · omega
      · intro m hm
        rw [hmap] at hm
        obtain ⟨x, -, rfl⟩ := mem_map.1 hm
        exact fun h => h0 ((hconst x.val x.isLt).1 h)
  choose g hg hgS using hchange
  have h1 := card_le_card_of_injOn (s := (univ : Finset (Fin q)))
    (t := univ.filter fun m => ¬ (m ∈ S ↔ m + 1 ∈ S)) g
    (fun i _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, hgS i⟩))
    fun i _ j _ h => by rw [← hg i, ← hg j, h]
  rw [card_changes, card_univ, Fintype.card_fin] at h1
  omega

/-! ### The continuous statement -/

/-- **Bisection of continuous circle colorings** (C. H. Goldberg and D. B. West (1985), Theorem 2).
For `q` continuous functions `f i` on `[0, 1]`, for instance the cumulative functions of densities
on the circle, there are `0 ≤ y 0 ≤ y 1 ≤ … ≤ 1` such that the `⌈q / 2⌉` intervals
`[y (2 l), y (2 l + 1)]` together have half of the total increment `f i 1 - f i 0` of every
function. The complement on the circle consists of the `⌈q / 2⌉` arcs from `y (2 l + 1)` to
`y (2 l + 2)`, the last one ending in `y 0`. -/
theorem exists_circular_bisection_of_continuous (f : Fin q → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Set.Icc 0 1)) :
    ∃ y : ℕ → ℝ, Monotone y ∧ (∀ l, y l ∈ Set.Icc 0 1) ∧
      ∀ i, 2 * ∑ l ∈ range ((q + 1) / 2), (f i (y (2 * l + 1)) - f i (y (2 * l))) =
        f i 1 - f i 0 := by
  obtain ⟨u, hu, hu'⟩ := exists_alternating_increment_partition q f hf
  -- the cuts without the first one, continued constantly
  let v : ℕ → ℝ := fun l => u ⟨min l (q + 1), by omega⟩
  have hv : Monotone v := fun l l' h => hu.1 (by rw [Fin.le_def]; dsimp only; omega)
  have hv01 (l) : v l ∈ Set.Icc 0 1 :=
    ⟨by rw [← hu.2.1]; exact hu.1 (Fin.zero_le _), by rw [← hu.2.2]; exact hu.1 (Fin.le_last _)⟩
  refine ⟨fun l => v (l + 1), fun l l' h => hv (by omega), fun l => hv01 _, fun i => ?_⟩
  have h1 : ∑ j ∈ range (q + 1), (-1 : ℝ) ^ j * (f i (v (j + 1)) - f i (v j)) = 0 := by
    rw [← hu' i, ← Fin.sum_univ_eq_sum_range fun j => (-1 : ℝ) ^ j * (f i (v (j + 1)) - f i (v j))]
    refine sum_congr rfl fun j _ => ?_
    have e1 : v (j.val + 1) = u j.succ := congrArg u (Fin.ext (by simp; omega))
    have e2 : v j.val = u j.castSucc := congrArg u (Fin.ext (by simp))
    rw [e1, e2]
  have h2 : ∑ j ∈ range (q + 1), (f i (v (j + 1)) - f i (v j)) = f i 1 - f i 0 := by
    rw [sum_range_sub (fun j => f i (v j))]
    congr 2
    · rw [← hu.2.2]; exact congrArg u (Fin.ext (by simp))
    · rw [← hu.2.1]; exact congrArg u (Fin.ext (by simp))
  -- twice the odd terms are the difference of the two sums
  have h3 (n : ℕ) (g : ℕ → ℝ) : 2 * ∑ l ∈ range ((n + 1) / 2), g (2 * l + 1) =
      ∑ j ∈ range (n + 1), g j - ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * g j := by
    rw [← sum_sub_distrib]
    have h4 : ∀ n, ∑ j ∈ range (n + 1), (g j - (-1 : ℝ) ^ j * g j) =
        2 * ∑ l ∈ range ((n + 1) / 2), g (2 * l + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
            sum_range_succ, pow_succ, pow_mul]
          norm_num
          ring
        · rw [show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega,
            show (2 * k + 1 + 1) / 2 = k + 1 by omega,
            show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
          simp
    exact (h4 n).symm
  rw [← h2, ← sub_zero (∑ j ∈ range (q + 1), (f i (v (j + 1)) - f i (v j))), ← h1]
  exact h3 q fun j => f i (v (j + 1)) - f i (v j)

end TopComb.Necklace

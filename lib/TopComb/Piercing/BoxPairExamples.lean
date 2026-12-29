module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import TopComb.Piercing.IntersectingBoxPairs

/-!
# Families of boxes with many intersecting pairs and small depth

* `TopComb.Piercing.exists_isOpenBox_intersectionGraph_eq_turanGraph`: for `d ≥ 1` there are `n`
  open boxes in `ℝ^d` whose intersection graph is the Turán graph `T(n, d)`. No point lies in more
  than `d` of them. `TopComb.Piercing.exists_isClosedBox_intersectionGraph_eq_turanGraph` is the
  statement for closed boxes. The members of the `i`-th class are bounded parts of disjoint slabs
  orthogonal to the `i`-th coordinate axis.
* `TopComb.Piercing.one_sub_one_div_mul_choose_two_le_turanNumber`: the Turán graph `T(n, d)` has at
  least `(1 - 1 / d) C(n, 2)` edges.
* `TopComb.Piercing.exists_isOpenBox_card_edgeSet_eq`: for `1 ≤ k ≤ n` the intervals `(i, i + k)`,
  `i = 0, …, n - 1`, have `(k - 1) n - C(k, 2)` intersecting pairs, and no point lies in more than
  `k` of them. `TopComb.Piercing.exists_isClosedBox_card_edgeSet_eq` has the closed intervals
  `[i, i + k - 1 / 2]`.

## References

* I. Bárány, F. Fodor, A. Martínez-Pérez, L. Montejano, D. Oliveros, A. Pór, *A fractional Helly
  theorem for boxes*, Comput. Geom. 48 (2015), 221–224, arXiv:1410.0467.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

/-! ### The Turán graph -/

/-- The left end point of the `i`-th side of the box with number `v`. -/
private def slabLeft {n d : ℕ} (v : Fin n) (i : Fin d) : ℝ := if (i : ℕ) = v % d then v else 0

/-- The right end point of the `i`-th side of the box with number `v`. The box has length `ℓ` in the
direction `v % d`, and it is long in the other directions. -/
private def slabRight {n d : ℕ} (ℓ : ℝ) (v : Fin n) (i : Fin d) : ℝ :=
  if (i : ℕ) = v % d then v + ℓ else n + 1

private theorem turan_of_subset {n d : ℕ} (hd : 1 ≤ d) {F : Fin n → Set (Fin d → ℝ)}
    (h1 : ∀ v, Set.univ.pi (fun i => Set.Ioo (slabLeft v i) (slabRight (1 / 2) v i)) ⊆ F v)
    (h2 : ∀ v, ∀ x ∈ F v, ∀ i : Fin d, (i : ℕ) = v % d → x i ∈ Set.Ico (v : ℝ) (v + 1)) :
    Function.Injective F ∧ intersectionGraph F = SimpleGraph.turanGraph n d ∧
      ∀ x, {v | x ∈ F v}.ncard ≤ d := by
  have hlt : ∀ v : Fin n, (v : ℝ) + 1 ≤ n := fun v => by exact_mod_cast v.2
  have h0 : ∀ v : Fin n, (0 : ℝ) ≤ v := fun v => Nat.cast_nonneg _
  let r : Fin n → Fin d := fun v => ⟨v % d, Nat.mod_lt _ hd⟩
  -- boxes of one class are disjoint
  have hsame : ∀ v w : Fin n, (v : ℕ) % d = w % d → (F v ∩ F w).Nonempty → v = w := by
    rintro v w hvw ⟨x, hv, hw⟩
    have h3 := h2 v x hv (r v) rfl
    have h4 := h2 w x hw (r v) hvw
    have h5 : (v : ℕ) < w + 1 := by exact_mod_cast h3.1.trans_lt h4.2
    have h6 : (w : ℕ) < v + 1 := by exact_mod_cast h4.1.trans_lt h3.2
    exact Fin.ext (by omega)
  -- a point of `F v` that lies far outside in the other directions
  have hfar : ∀ v : Fin n,
      (fun i : Fin d => if (i : ℕ) = v % d then (v : ℝ) + 1 / 4 else n + 1 / 2) ∈ F v := by
    refine fun v => h1 v fun i _ => ?_
    simp only [slabLeft, slabRight]
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [h0 v, hlt v], by linarith⟩
  have hinj : Function.Injective F := by
    intro v w hvw
    by_cases hc : (v : ℕ) % d = w % d
    · exact hsame v w hc ⟨_, hfar v, hvw ▸ hfar v⟩
    · have h3 := h2 w _ (hvw ▸ hfar v) (r w) rfl
      have h4 : ¬(w : ℕ) % d = v % d := fun h => hc h.symm
      simp only [r, h4, ite_false, Set.mem_Ico] at h3
      linarith [hlt w, h3.2]
  have hG : intersectionGraph F = SimpleGraph.turanGraph n d := by
    ext v w
    rw [intersectionGraph_adj, SimpleGraph.turanGraph_adj]
    constructor
    · exact fun h hc => h.1 (hsame v w hc h.2)
    · refine fun hc => ⟨fun h => hc (by rw [h]), ?_⟩
      refine ⟨fun i => if (i : ℕ) = v % d then (v : ℝ) + 1 / 4 else
        if (i : ℕ) = w % d then (w : ℝ) + 1 / 4 else 1 / 4, h1 v fun i _ => ?_, h1 w fun i _ => ?_⟩
      all_goals
        have := h0 v
        have := h0 w
        have := hlt v
        have := hlt w
        simp only [slabLeft, slabRight, Set.mem_Ioo]
        split_ifs <;> first | (constructor <;> linarith) | omega
  refine ⟨hinj, hG, ncard_setOf_mem_le_of_cliqueFree ?_⟩
  rw [hG]
  exact SimpleGraph.turanGraph_cliqueFree hd

/-- **Open boxes with the Turán graph as intersection graph.** For `d ≥ 1` there are `n` different
open boxes in `ℝ^d` whose intersection graph is the Turán graph `T(n, d)`, and no point lies in more
than `d` of them. This is Example 1 of arXiv:1410.0467. -/
theorem exists_isOpenBox_intersectionGraph_eq_turanGraph (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Fin n → Set (Fin d → ℝ), (∀ v, IsOpenBox (F v)) ∧ Function.Injective F ∧
      intersectionGraph F = SimpleGraph.turanGraph n d ∧ ∀ x, {v | x ∈ F v}.ncard ≤ d := by
  have h0 : ∀ v : Fin n, (0 : ℝ) ≤ v := fun v => Nat.cast_nonneg _
  refine ⟨fun v => Set.univ.pi fun i => Set.Ioo (slabLeft v i) (slabRight (1 / 2) v i),
    fun v => ⟨_, _, fun i => ?_, rfl⟩, turan_of_subset hd
      (fun v => subset_rfl) fun v x hx i hi => ?_⟩
  · simp only [slabLeft, slabRight]
    split_ifs
    · linarith
    · positivity
  · have := hx i trivial
    simp only [slabLeft, slabRight, hi, ite_true, Set.mem_Ioo] at this
    exact ⟨this.1.le, by linarith [this.2]⟩

/-- **Closed boxes with the Turán graph as intersection graph.** For `d ≥ 1` there are `n` different
closed boxes in `ℝ^d` whose intersection graph is the Turán graph `T(n, d)`, and no point lies in
more than `d` of them. This is Example 1 of arXiv:1410.0467 for closed boxes. -/
theorem exists_isClosedBox_intersectionGraph_eq_turanGraph (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Fin n → Set (Fin d → ℝ), (∀ v, IsClosedBox (F v)) ∧ Function.Injective F ∧
      intersectionGraph F = SimpleGraph.turanGraph n d ∧ ∀ x, {v | x ∈ F v}.ncard ≤ d := by
  have h0 : ∀ v : Fin n, (0 : ℝ) ≤ v := fun v => Nat.cast_nonneg _
  refine ⟨fun v => Set.univ.pi fun i => Set.Icc (slabLeft v i) (slabRight (1 / 2) v i),
    fun v => ⟨_, _, fun i => ?_, rfl⟩, turan_of_subset hd
      (fun v => Set.pi_mono fun i _ => Set.Ioo_subset_Icc_self) fun v x hx i hi => ?_⟩
  · simp only [slabLeft, slabRight]
    split_ifs
    · linarith
    · positivity
  · have := hx i trivial
    simp only [slabLeft, slabRight, hi, ite_true, Set.mem_Icc] at this
    exact ⟨this.1, by linarith [this.2]⟩

/-- The Turán graph `T(n, d)` has at least `(1 - 1 / d) C(n, 2)` edges. -/
theorem one_sub_one_div_mul_choose_two_le_turanNumber (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (1 - 1 / d : ℝ) * n.choose 2 ≤ SimpleGraph.turanNumber n d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ 1 / (d : ℝ) := by positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n d with hn | hn
    · have h1 : SimpleGraph.turanNumber n d = n.choose 2 := by
        rw [SimpleGraph.turanNumber_eq, Nat.mod_eq_of_lt hn, tsub_self, zero_mul, Nat.zero_div,
          zero_add]
      rw [h1]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h1 := ih m (by omega)
      rw [SimpleGraph.turanNumber_add]
      push_cast [Nat.cast_choose_two, Nat.cast_sub hd] at h1 ⊢
      have h2 : (1 - 1 / d : ℝ) * ((m + d) * (m + d - 1) / 2) =
          (1 - 1 / d) * (m * (m - 1) / 2) + m * (d - 1) + (d - 1) * (d - 1) / 2 := by
        field_simp
        ring
      rw [h2]
      nlinarith

/-! ### Intervals -/

private theorem sum_range_sub_add_choose_two {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∑ j ∈ range n, (j - (j + 1 - k)) + k.choose 2 = (k - 1) * n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : ∑ j ∈ range k, (j - (j + 1 - k)) = ∑ j ∈ range k, j :=
      sum_congr rfl fun j hj => by have := mem_range.1 hj; omega
    have h2 := sum_range_id_mul_two k
    rw [h1, Nat.choose_two_right, ← sum_range_id, mul_comm]
    omega
  | succ n hn ih =>
    have h1 : n - (n + 1 - k) = k - 1 := by omega
    rw [sum_range_succ, h1, mul_add, mul_one, ← ih]
    ring

/-- A graph on `n ≥ k` vertices in which `i` and `j` are adjacent for `i < j < i + k` has at least
`(k - 1) n - C(k, 2)` edges. -/
theorem mul_le_ncard_edgeSet_add_choose_two {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    {G : SimpleGraph (Fin n)} (hG : ∀ i j : Fin n, i < j → (j : ℕ) < i + k → G.Adj i j) :
    (k - 1) * n ≤ G.edgeSet.ncard + k.choose 2 := by
  classical
  rw [← sum_range_sub_add_choose_two hk hn, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  refine Nat.add_le_add_right ?_ _
  let Q : Finset (Fin n × Fin n) := {p | p.1 < p.2 ∧ (p.2 : ℕ) < p.1 + k}
  have h1 : ((range n).sigma fun j => Ico (j + 1 - k) j) ⊆
      Q.image fun p => (⟨(p.2 : ℕ), (p.1 : ℕ)⟩ : Σ _ : ℕ, ℕ) := by
    rintro ⟨j, i⟩ h
    simp only [mem_sigma, mem_range, mem_Ico] at h
    refine mem_image.2 ⟨(⟨i, by omega⟩, ⟨j, h.1⟩), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · exact Fin.mk_lt_mk.2 h.2.2
    · change j < i + k
      omega
  have h2 : #Q ≤ #G.edgeFinset := by
    refine card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have hp' := (mem_filter.1 hp).2
      simpa using hG _ _ hp'.1 hp'.2
    · have hp' := (mem_filter.1 hp).2.1
      have hq' := (mem_filter.1 hq).2.1
      rcases Sym2.eq_iff.1 hpq with h | h
      · exact Prod.ext h.1 h.2
      · rw [h.1, h.2] at hp'
        exact absurd hp' hq'.asymm
  calc ∑ j ∈ range n, (j - (j + 1 - k)) = #((range n).sigma fun j => Ico (j + 1 - k) j) := by
        rw [card_sigma]
        exact sum_congr rfl fun j _ => (Nat.card_Ico _ _).symm
    _ ≤ _ := (card_le_card h1).trans (card_image_le.trans h2)

private theorem intervals_of_subset {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    {F : Fin n → Set (Fin 1 → ℝ)} (hF : ∀ v, IsIntervalProduct (F v))
    (h1 : ∀ v : Fin n, ∀ x : Fin 1 → ℝ, (∀ i, x i ∈ Set.Ioo (v : ℝ) (v + k - 1 / 2)) → x ∈ F v)
    (h2 : ∀ v : Fin n, ∀ x ∈ F v, x 0 ∈ Set.Ico (v : ℝ) (v + k)) :
    Function.Injective F ∧ (∀ x, {v | x ∈ F v}.ncard ≤ k) ∧
      (intersectionGraph F).edgeSet.ncard + k.choose 2 = (k - 1) * n := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdepth : ∀ x, {v | x ∈ F v}.ncard ≤ k := by
    intro x
    have h3 : {v | x ∈ F v}.ncard ≤ (Set.Ioc (⌊x 0⌋ - k) ⌊x 0⌋).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun v : Fin n => ((v : ℕ) : ℤ)) (fun v hv => ?_)
        (fun v _ w _ h => Fin.ext (Int.ofNat_inj.1 h)) (Set.finite_Ioc _ _)
      have h4 := h2 v x hv
      have h5 : ((v : ℕ) : ℤ) ≤ ⌊x 0⌋ := Int.le_floor.2 (by exact_mod_cast h4.1)
      have h6 : ⌊x 0⌋ < (v : ℕ) + (k : ℤ) := Int.floor_lt.2 (by exact_mod_cast h4.2)
      exact ⟨by omega, h5⟩
    refine h3.trans ?_
    rw [← coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc]
    omega
  refine ⟨fun v w hvw => ?_, hdepth, le_antisymm ?_ ?_⟩
  · have hq : ∀ v, (fun _ => v + 1 / 4 : Fin 1 → ℝ) ∈ F v := fun v =>
      h1 v _ fun _ => ⟨by linarith, by linarith⟩
    have h3 := (h2 w _ (hvw ▸ hq v)).1
    have h4 := (h2 v _ (hvw.symm ▸ hq w)).1
    have h5 : (w : ℕ) < v + 1 := by exact_mod_cast (by linarith : (w : ℝ) < v + 1)
    have h6 : (v : ℕ) < w + 1 := by exact_mod_cast (by linarith : (v : ℝ) < w + 1)
    exact Fin.ext (by omega)
  · have := ncard_edgeSet_add_choose_two_le (Fintype.card_fin 1) hF hk (by simpa using hn) hdepth
    simpa using this
  · refine mul_le_ncard_edgeSet_add_choose_two hk hn fun i j hij hjk => ⟨hij.ne, ?_⟩
    have h3 : (i : ℝ) < j := by exact_mod_cast hij
    have h4 : (j : ℝ) + 1 ≤ i + k := by exact_mod_cast hjk
    exact ⟨fun _ => j + 1 / 4, h1 i _ fun _ => ⟨by linarith, by linarith⟩,
      h1 j _ fun _ => ⟨by linarith, by linarith⟩⟩

/-- **Open intervals with many intersecting pairs.** For `1 ≤ k ≤ n` there are `n` different open
intervals, namely `(i, i + k)` for `i = 0, …, n - 1`, with `(k - 1) n - C(k, 2)` intersecting pairs
and without a point in more than `k` of them. This is the example for Proposition 1 of
arXiv:1410.0467. -/
theorem exists_isOpenBox_card_edgeSet_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ F : Fin n → Set (Fin 1 → ℝ), (∀ v, F v = Set.univ.pi fun _ => Set.Ioo (v : ℝ) (v + k)) ∧
      (∀ v, IsOpenBox (F v)) ∧ Function.Injective F ∧ (∀ x, {v | x ∈ F v}.ncard ≤ k) ∧
      (intersectionGraph F).edgeSet.ncard + k.choose 2 = (k - 1) * n := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hF : ∀ v : Fin n,
      IsOpenBox (Set.univ.pi fun _ => Set.Ioo (v : ℝ) (v + k) : Set (Fin 1 → ℝ)) :=
    fun v => ⟨fun _ => v, fun _ => v + k, fun _ => by linarith, rfl⟩
  exact ⟨_, fun _ => rfl, hF, intervals_of_subset hk hn (fun v => (hF v).isIntervalProduct)
    (fun v x hx i _ => ⟨(hx i).1, by linarith [(hx i).2]⟩)
    fun v x hx => ⟨(hx 0 trivial).1.le, (hx 0 trivial).2⟩⟩

/-- **Closed intervals with many intersecting pairs.** For `1 ≤ k ≤ n` there are `n` different
closed intervals, namely `[i, i + k - 1 / 2]` for `i = 0, …, n - 1`, with `(k - 1) n - C(k, 2)`
intersecting pairs and without a point in more than `k` of them. -/
theorem exists_isClosedBox_card_edgeSet_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ F : Fin n → Set (Fin 1 → ℝ),
      (∀ v, F v = Set.univ.pi fun _ => Set.Icc (v : ℝ) (v + k - 1 / 2)) ∧
      (∀ v, IsClosedBox (F v)) ∧ Function.Injective F ∧ (∀ x, {v | x ∈ F v}.ncard ≤ k) ∧
      (intersectionGraph F).edgeSet.ncard + k.choose 2 = (k - 1) * n := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hF : ∀ v : Fin n,
      IsClosedBox (Set.univ.pi fun _ => Set.Icc (v : ℝ) (v + k - 1 / 2) : Set (Fin 1 → ℝ)) :=
    fun v => ⟨fun _ => v, fun _ => v + k - 1 / 2, fun _ => by linarith, rfl⟩
  exact ⟨_, fun _ => rfl, hF, intervals_of_subset hk hn (fun v => (hF v).isIntervalProduct)
    (fun v x hx i _ => ⟨(hx i).1.le, (hx i).2.le⟩)
    fun v x hx => ⟨(hx 0 trivial).1, by linarith [(hx 0 trivial).2]⟩⟩

end TopComb.Piercing

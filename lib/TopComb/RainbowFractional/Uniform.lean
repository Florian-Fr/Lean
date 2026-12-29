module

public import TopComb.RainbowFractional.Matching

/-! # Uniform and partite hypergraphs

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

variable {C E V : Type*} [DecidableEq V] {edge : E → Finset V} {n : ℝ}
  {A : Finset E} {U : C → Finset E}

/-- Every edge from any color has size `r`. -/
def Uniform (edge : E → Finset V) (U : C → Finset E) (r : ℕ) :=
  ∀ i, ∀ e ∈ U i, #(edge e) = r

/-- Every edge from any color has exactly one vertex in each of the `r` parts. -/
def Partite (edge : E → Finset V) (U : C → Finset E) (r : ℕ) :=
  ∃ p : V → Fin r, ∀ i, ∀ e ∈ U i, ∀ j, #{v ∈ edge e | p v = j} = 1

variable [Fintype C] {G : Finset V} {σ : C → E} {w : C → ℝ} {r : ℕ}

theorem count_load (hn : 0 < n) (hw : w ∈ weights C n) {q : ℕ} (hq : 0 < q)
    (S : Finset G) (hS : ∀ v ∈ S, 1 < load (inc edge G) σ w v)
    (hs : ∀ i, #{v ∈ S | v.val ∈ edge (σ i)} ≤ q) : (#S : ℝ) < q * n := by
  by_cases h : S.Nonempty
  · calc
      (#S : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ < ∑ v ∈ S, load (inc edge G) σ w v :=
        sum_lt_sum_of_nonempty h hS
      _ ≤ ∑ i, w i * q := by
        unfold load
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hw.1 i)
        simpa [inc,← sum_filter] using (Nat.cast_le (α := ℝ)).mpr (hs i)
      _ = _ := by rw [← sum_mul,hw.2,mul_comm]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

theorem select_matching [Nonempty C] (hn : 0 < n) (h : ∀ i, Supports edge (U i) n)
    (hc : ∀ (G : Finset V) (σ : C → E), σ ∈ choices U → ∀ w ∈ weights C n, ∀ t : ℝ, 1 < t →
      #{v | t ≤ load (inc edge G) σ w v} < Fintype.card C) : RainbowMatching edge U n := by
  classical
  let G := univ.biUnion fun i => (U i).biUnion edge
  obtain ⟨σ,hσ,w,hw,hl⟩ := select hn (affordable G hn h) (hc G)
  exact combine hσ hw (fun i _ hv => mem_biUnion.mpr
    ⟨i,mem_univ _,mem_biUnion.mpr ⟨σ i,mem_choices.mp hσ i,hv⟩⟩) hl

/-- Theorem 1.6. The threshold may be any positive real number. -/
theorem uniform (hr : 2 ≤ r) (hu : Uniform edge U r) (hn : 0 < n)
    (hc : ⌈r * n⌉₊ ≤ Fintype.card C) (h : ∀ i, Supports edge (U i) n) :
    RainbowMatching edge U n := by
  have hr' : 0 < r := by omega
  have hpos : 0 < ⌈r * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have : Nonempty C := Fintype.card_pos_iff.mp (hpos.trans_le hc)
  apply select_matching hn h
  intro G σ hσ w hw t ht
  apply lt_of_lt_of_le _ hc
  rw [Nat.lt_ceil]
  apply count_load hn hw hr' _ (fun _ hv => ht.trans_le (mem_filter.mp hv).2)
  intro i
  rw [← hu i (σ i) (mem_choices.mp hσ i)]
  exact card_le_card_of_injOn Subtype.val (fun _ hv => (mem_filter.mp hv).2)
    Subtype.val_injective.injOn

/-- Theorem 1.7. At most `n−1` vertices can exceed capacity in a single part. -/
theorem partite (_hr : 2 ≤ r) (hu : Partite edge U r) {n : ℕ} (hn : 1 ≤ n)
    (hc : r*n-r+1 ≤ Fintype.card C) (h : ∀ i, Supports edge (U i) n) :
    RainbowMatching edge U n := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p,hp⟩ := hu
  apply select_matching (Nat.cast_pos.mpr hn) h
  intro G σ hσ w hw t ht
  let K := univ.filter fun v => t ≤ load (inc edge G) σ w v
  let part (v : G) := p v.val
  have hl (j : Fin r) : #(K.filter fun v => part v = j) ≤ n-1 := by
    let S := K.filter fun v => part v = j
    have hs (v) (hv : v ∈ S) : 1 < load (inc edge G) σ w v :=
      ht.trans_le (mem_filter.mp (mem_filter.mp hv).1).2
    have he (i) : #{v ∈ S | v.val ∈ edge (σ i)} ≤ 1 := by
      rw [← hp i (σ i) (mem_choices.mp hσ i) j]
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      exact fun _ hv => mem_filter.mpr
        ⟨(mem_filter.mp hv).2,(mem_filter.mp (mem_filter.mp hv).1).2⟩
    have hlt := count_load (Nat.cast_pos.mpr hn) hw one_pos S hs he
    simp only [Nat.cast_one,one_mul,Nat.cast_lt] at hlt
    exact Nat.le_sub_one_of_lt hlt
  have heq : #K = ∑ j, #(K.filter fun v => part v = j) :=
    card_eq_sum_card_fiberwise (f := part) (fun _ _ => mem_univ _)
  have hle : #K ≤ r*n-r := calc
    _ ≤ ∑ _ : Fin r, (n-1) := heq.trans_le (sum_le_sum fun j _ => hl j)
    _ = _ := by simp [Nat.mul_sub]
  exact lt_of_le_of_lt hle (by omega)

/-- Theorem 1.5, in particular for the positive integer and half-integer sizes. -/
theorem graph (hu : Uniform edge U 2) (hn : 0 < n)
    (hc : 2 * n ≤ Fintype.card C) (h : ∀ i, Supports edge (U i) n) :
    RainbowMatching edge U n :=
  uniform le_rfl hu hn (Nat.ceil_le.mpr (by simpa using hc)) h

/-- Theorem 1.4, bipartite graphs. -/
theorem bipartite (hu : Partite edge U 2) {n : ℕ} (hn : 1 ≤ n)
    (hc : 2*n-1 ≤ Fintype.card C) (h : ∀ i, Supports edge (U i) n) :
    RainbowMatching edge U n :=
  partite le_rfl hu hn (by omega) h

end TopComb.RainbowFractional

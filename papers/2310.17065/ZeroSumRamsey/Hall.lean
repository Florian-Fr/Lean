module

public import ZeroSumRamsey.Lemma53
public import TopComb.Combinatorics.HallZeroSum

/-!
# Theorem 5.4 and Theorem 1.4 (arXiv:2310.17065)

* `theorem_5_4`: for `p` prime and `a_1, …, a_{p−1} ∈ ℤ/p` there are pairwise distinct
  `b_1, …, b_{p−1}` with `{a_j + b_j} = {0, …, p − 2}`. As in the paper: the simplicial map
  `(j, i) ↦ a_j + i` from `Δ_{p−1,p}` to `Δ_{p−1}` is `ℤ/p`-equivariant and misses a vertex on each
  face, so by Lemma 5.3 it hits the barycenter of the face `{0, …, p − 2}`; the face of the
  chessboard through such a point gives the `b_j`.
* `theorem_1_4_prime`: M. Hall's characterization of zero-sum sequences for `n = p` prime, with
  the paper's proof: Theorem 5.4 applied to `a_1, …, a_{p−1}`, the last values determined by the
  sums.
* `theorem_1_4`: M. Hall's characterization for every `n ≥ 1`, by M. Hall's exchange argument
  (`TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub`, for every finite abelian group).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

section Vertex

variable {R A : Type*} [Fintype R] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The linear extension of the vertex map `(j, i) ↦ a_j + i` from the chessboard on `R × A` to
the simplex on `A`. -/
abbrev chessVertexMap (a : R → A) : (R × A → ℝ) → A → ℝ :=
  vertexLinearExt fun v => a v.1 + v.2

omit [DecidableEq A] in
theorem continuous_vertexMap (a : R → A) : Continuous (chessVertexMap a) :=
  continuous_vertexLinearExt _

theorem chessVertexMap_eq_sum (a : R → A) (x : R × A → ℝ) :
    chessVertexMap a x = ∑ v, x v • Pi.single (a v.1 + v.2) (1 : ℝ) :=
  vertexLinearExt_eq_sum _ x

theorem chessVertexMap_apply (a : R → A) (x : R × A → ℝ) (c : A) :
    chessVertexMap a x c = ∑ v, if a v.1 + v.2 = c then x v else 0 := by
  simp only [chessVertexMap_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  exact sum_congr rfl fun v _ => by simp only [eq_comm]

theorem chessVertexMap_colShift (a : R → A) (g : A) (x : R × A → ℝ) :
    chessVertexMap a (colShift g x) = shiftFun g (chessVertexMap a x) := by
  funext c
  simp only [chessVertexMap_apply, shiftFun, colShift]
  refine Fintype.sum_equiv ((Equiv.refl R).prodCongr (Equiv.subRight g)) _ _ fun v => ?_
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.subRight_apply, Prod.map, id_eq]
  congr 1
  rw [← add_sub_assoc, sub_left_inj]

end Vertex

/-- The point of `∂Δ_{p−1}` used in Theorem 5.4: the barycenter of the face `{0, …, p − 2}`. -/
def faceBarycenter (p : ℕ) : ZMod p → ℝ :=
  fun c => if c.val < p - 1 then ((p - 1 : ℕ) : ℝ)⁻¹ else 0

/-- The values `c ∈ ℤ/p` with `c.val < p − 1` are those different from `p − 1`. -/
theorem val_lt_iff_ne {p : ℕ} [hp : Fact p.Prime] (c : ZMod p) :
    c.val < p - 1 ↔ c ≠ ((p - 1 : ℕ) : ZMod p) := by
  have hv : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos one_pos)]
  have hlt := ZMod.val_lt c
  constructor
  · rintro h rfl
    omega
  · intro h
    by_contra h'
    exact h (ZMod.val_injective p (by rw [hv]; omega))

theorem filter_val_lt {p : ℕ} [Fact p.Prime] :
    univ.filter (fun c : ZMod p => c.val < p - 1) = univ.erase ((p - 1 : ℕ) : ZMod p) := by
  ext c
  simp [val_lt_iff_ne]

theorem card_filter_val_lt {p : ℕ} [Fact p.Prime] :
    #(univ.filter (fun c : ZMod p => c.val < p - 1)) = p - 1 := by
  rw [filter_val_lt, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

theorem faceBarycenter_mem {p : ℕ} [hp : Fact p.Prime] :
    faceBarycenter p ∈ simplexBoundary (ZMod p) := by
  have h1 : (1 : ℝ) ≤ (p - 1 : ℕ) := by
    have := hp.out.two_le
    exact_mod_cast (show 1 ≤ p - 1 by omega)
  refine ⟨⟨fun c => ?_, ?_⟩, ((p - 1 : ℕ) : ZMod p), ?_⟩
  · unfold faceBarycenter
    split_ifs
    · positivity
    · exact le_rfl
  · simp only [faceBarycenter]
    rw [← sum_filter, sum_const, card_filter_val_lt, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  · simp only [faceBarycenter]
    rw [ite_eq_right]
    rw [val_lt_iff_ne]
    exact fun h => h rfl

/-- **Theorem 5.4** of arXiv:2310.17065: for `p` prime and a sequence `a_1, …, a_{p−1}` in `ℤ/p`
there are pairwise distinct `b_1, …, b_{p−1} ∈ ℤ/p` with
`{a_1 + b_1, …, a_{p−1} + b_{p−1}} = {0, 1, …, p − 2}`. -/
theorem theorem_5_4 {p : ℕ} [hp : Fact p.Prime] (a : Fin (p - 1) → ZMod p) :
    ∃ b : Fin (p - 1) ↪ ZMod p, Set.range (fun j => a j + b j) = {k : ZMod p | k.val < p - 1} := by
  classical
  have hcp : Fintype.card (ZMod p) = p := ZMod.card p
  have hcard : Fintype.card (Fin (p - 1)) ≤ Fintype.card (ZMod p) := by
    rw [Fintype.card_fin, hcp]
    omega
  have hmaps : Set.MapsTo (chessVertexMap a) (chessboardSpace (Fin (p - 1)) (ZMod p))
      (simplexBoundary (ZMod p)) := by
    intro x hx
    obtain ⟨π, hπ⟩ := exists_embedding_of_mem_chessboardSpace hx hcard
    refine ⟨⟨fun c => ?_, ?_⟩, ?_⟩
    · rw [chessVertexMap_apply]
      exact sum_nonneg fun v _ => by split_ifs <;> simp [hx.1 v]
    · simp only [chessVertexMap_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm]
      simp only [← mul_sum, Pi.single_apply, sum_ite_eq', mem_univ, ite_true, mul_one]
      exact hx.2.1
    · -- the image of a face has at most `p − 1` vertices
      obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card
        (s := univ.image fun i => a i + π i) (t := univ)
        (by
          refine (card_image_le).trans_lt ?_
          rw [card_univ, card_univ, Fintype.card_fin, hcp]
          have := hp.out.two_le
          omega)
      refine ⟨c, ?_⟩
      have h := hπ (M := ZMod p → ℝ) (fun v => Pi.single (a v.1 + v.2) (1 : ℝ))
      rw [← chessVertexMap_eq_sum] at h
      rw [h]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      refine sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun h' => hc (mem_image.2 ⟨i, mem_univ _, h'.symm⟩), mul_zero]
  obtain ⟨x, hx, hfx⟩ := lemma_5_3 (chessVertexMap a) (continuous_vertexMap a).continuousOn hmaps
    (fun g x _ => chessVertexMap_colShift a g x) faceBarycenter_mem
  obtain ⟨π, hπ⟩ := exists_embedding_of_mem_chessboardSpace hx hcard
  refine ⟨π, ?_⟩
  -- every value `c` with `c.val < p − 1` is hit
  have hsub : univ.filter (fun c : ZMod p => c.val < p - 1) ⊆ univ.image fun i => a i + π i := by
    intro c hc
    rw [mem_filter] at hc
    by_contra hni
    have h := congrFun hfx c
    simp only [faceBarycenter] at h
    rw [ite_eq_left hc.2] at h
    have h0 : chessVertexMap a x c = 0 := by
      have h' := hπ (M := ZMod p → ℝ) (fun v => Pi.single (a v.1 + v.2) (1 : ℝ))
      rw [← chessVertexMap_eq_sum] at h'
      rw [h']
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      refine sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun h' => hni (mem_image.2 ⟨i, mem_univ _, h'.symm⟩), mul_zero]
    rw [h0] at h
    have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ)⁻¹ := by
      have := hp.out.two_le
      exact inv_pos.2 (by exact_mod_cast (show 0 < p - 1 by omega))
    exact this.ne h
  have heq : univ.filter (fun c : ZMod p => c.val < p - 1) = univ.image fun i => a i + π i := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_filter_val_lt]
    exact card_image_le.trans (by simp)
  ext c
  have := congrArg (c ∈ ·) heq
  simp only [mem_filter, mem_univ, true_and, mem_image] at this
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  rw [this]

/-- The forward direction of Theorem 1.4 for primes: a zero-sum sequence of length `p` is the
difference of two permutations of `ℤ/p`. Theorem 5.4 applied to `a_1, …, a_{p−1}` gives distinct
`c_1, …, c_{p−1}` with `{a_j + c_j} = ℤ/p ∖ {p − 1}`; `c_p` is the remaining value, and the sum
`∑ a = 0` forces `a_p + c_p = p − 1`. -/
theorem exists_sub_equiv_of_sum_eq_zero {p : ℕ} [hp : Fact p.Prime] (a : Fin p → ZMod p)
    (ha : ∑ i, a i = 0) : ∃ b c : Fin p ≃ ZMod p, ∀ i, a i = b i - c i := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  have hn : n + 1 - 1 = n := by omega
  obtain ⟨β, hβ⟩ := theorem_5_4 (p := n + 1) (fun j => a (Fin.castSucc (Fin.cast hn j)))
  let β' : Fin n → ZMod (n + 1) := fun j => β (Fin.cast hn.symm j)
  have hβ' : Function.Injective β' := fun i j h => by
    have := β.injective h
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  let t : ZMod (n + 1) := ((n + 1 - 1 : ℕ) : ZMod (n + 1))
  -- the values `a_j + c_j`, `j < p`
  let φ : Fin n → ZMod (n + 1) := fun j => a (Fin.castSucc j) + β' j
  have himg : univ.image φ = univ.erase t := by
    ext x
    rw [mem_erase, ← val_lt_iff_ne]
    have := congrArg (x ∈ ·) hβ
    simp only [Set.mem_range, Set.mem_ofPred_eq] at this
    simp only [mem_image, mem_univ, true_and, and_true, ← this]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hn.symm j, by simp [φ, β']⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hn j, by simp [φ, β']⟩
  have hφ : Function.Injective φ := by
    have hc : #(univ.image φ) = #(univ : Finset (Fin n)) := by
      rw [himg, card_erase_of_mem (mem_univ _), card_univ, card_univ, ZMod.card,
        Fintype.card_fin]
      omega
    intro i j h
    exact card_image_iff.1 hc (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) h
  -- the remaining value of `c`
  obtain ⟨m, -, hm⟩ := exists_mem_notMem_of_card_lt_card (s := univ.image β')
    (t := (univ : Finset (ZMod (n + 1))))
    (by rw [card_image_of_injective _ hβ', card_univ, card_univ, ZMod.card, Fintype.card_fin]
        omega)
  have hm' : ∀ j, β' j ≠ m := fun j h => hm (mem_image.2 ⟨j, mem_univ _, h⟩)
  let c : Fin (n + 1) → ZMod (n + 1) := Fin.lastCases m β'
  have hcinj : Function.Injective c := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
                  exact absurd hij.symm (hm' j)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
                exact absurd hij (hm' i)
      | cast j => simp only [c, Fin.lastCases_castSucc] at hij
                  exact congrArg _ (hβ' hij)
  have hcard : Fintype.card (Fin (n + 1)) = Fintype.card (ZMod (n + 1)) := by
    rw [Fintype.card_fin, ZMod.card]
  let ce : Fin (n + 1) ≃ ZMod (n + 1) :=
    Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).2 ⟨hcinj, hcard⟩)
  let b : Fin (n + 1) → ZMod (n + 1) := fun i => a i + c i
  have hbφ : ∀ j, b (Fin.castSucc j) = φ j := fun j => by
    simp only [b, c, φ, Fin.lastCases_castSucc]
  -- the last value of `b` is `p − 1`, by comparing sums
  have hlast : b (Fin.last n) = t := by
    have h1 : ∑ i, b i = ∑ x : ZMod (n + 1), x := by
      simp only [b, sum_add_distrib, ha, zero_add]
      exact Equiv.sum_comp ce id
    rw [Fin.sum_univ_castSucc] at h1
    have h2 : ∑ j : Fin n, b (Fin.castSucc j) = ∑ x ∈ univ.erase t, x := by
      rw [← himg, sum_image fun i _ j _ h => hφ h]
      exact sum_congr rfl fun j _ => hbφ j
    rw [h2, ← sum_erase_add _ _ (mem_univ t)] at h1
    exact add_left_cancel h1
  have hbinj : Function.Injective b := by
    have hlt : ∀ j : Fin n, b (Fin.castSucc j) ≠ t := by
      intro j h
      have : φ j ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      rw [himg] at this
      exact (mem_erase.1 this).1 ((hbφ j).symm.trans h)
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => exact absurd (hij.symm.trans hlast) (hlt j)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd (hij.trans hlast) (hlt i)
      | cast j => exact congrArg _ (hφ ((hbφ i).symm.trans (hij.trans (hbφ j))))
  refine ⟨Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).2 ⟨hbinj, hcard⟩),
    ce, fun i => ?_⟩
  simp only [Equiv.ofBijective_apply, b, ce, add_sub_cancel_right]

/-- **Theorem 1.4** of arXiv:2310.17065 (M. Hall) for `n = p` prime, with the paper's proof
through Theorem 5.4: a sequence `a_1, …, a_p` in `ℤ/p` has sum zero if and only if there are
permutations `b_1, …, b_p` and `c_1, …, c_p` of `ℤ/p` with `a_i = b_i − c_i` for all `i`. A
permutation of `ℤ/p` is a bijection `[p] → ℤ/p`. -/
theorem theorem_1_4_prime {p : ℕ} [Fact p.Prime] (a : Fin p → ZMod p) :
    ∑ i, a i = 0 ↔ ∃ b c : Fin p ≃ ZMod p, ∀ i, a i = b i - c i := by
  refine ⟨exists_sub_equiv_of_sum_eq_zero a, ?_⟩
  rintro ⟨b, c, h⟩
  simp only [h, sum_sub_distrib]
  rw [show ∑ i, b i = ∑ x : ZMod p, x from Equiv.sum_comp b id,
    show ∑ i, c i = ∑ x : ZMod p, x from Equiv.sum_comp c id, sub_self]

/-- **Theorem 1.4** of arXiv:2310.17065 (M. Hall, 1952): for `n ≥ 1`, a sequence `a_1, …, a_n` in
`ℤ/n` has sum zero if and only if there are permutations `b_1, …, b_n` and `c_1, …, c_n` of `ℤ/n`
with `a_i = b_i − c_i` for all `i`. A permutation of `ℤ/n` is a bijection `[n] → ℤ/n`. The paper
cites this theorem and proves the prime case (`theorem_1_4_prime`); the formal proof for all `n`
is M. Hall's exchange argument, `TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub`. -/
theorem theorem_1_4 {n : ℕ} [NeZero n] (a : Fin n → ZMod n) :
    ∑ i, a i = 0 ↔ ∃ b c : Fin n ≃ ZMod n, ∀ i, a i = b i - c i :=
  HallZeroSum.sum_eq_zero_iff_exists_equiv_sub (by rw [Fintype.card_fin, ZMod.card]) a

end ZeroSumRamsey

end

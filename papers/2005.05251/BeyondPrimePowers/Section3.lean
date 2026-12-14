module

public import BeyondPrimePowers.Basic
public import TopComb.Spaces.CycleJoin
public import TopComb.Tverberg.Number
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Section 3: Theorem 1.1 when `q` or `q + 1` is a prime power or `2q + 1` is a prime

* `theorem_3_1`: Theorem 3.1 (Vučić–Živaljević), a Tverberg theorem for `p` an odd prime in which
  `v_{2j−1} ∈ σᵢ` forces `v_{2j} ∈ σᵢ ∪ σ_{i+1}`. The configuration space is the join of
  `2p`-cycles `C_{2p}^{*k} * [p] ⊆ [p]^{*((p−1)(d+1)+1)}` (`TopComb.cycPre`, `TopComb.CycSpace`),
  `((p−1)(d+1) − 1)`-connected by `TopComb.isConnBelow_poly_cycPre_of_le`;
* `theorem_1_1_of_isPrimePow`, `theorem_1_1_of_isPrimePow_succ`, `theorem_1_1_of_prime`:
  Theorem 1.1 for `q` a prime power, for `q + 1` a prime power (a dummy vertex) and for `2q + 1`
  a prime (doubling the vertices and Theorem 3.1), as in §3;
* `theorem_1_1_of_le_33`: Theorem 1.1 for `2 ≤ q ≤ 33`, each such `q` being covered by one of
  the three cases (`isKnownCase_of_le_33`).
-/

noncomputable section

open Finset TopComb TopologicalSpace

namespace BeyondPrimePowers

/-! ### Theorem 3.1 -/

/-- The faces `σ i` enlarged by every odd vertex `v` that lies in no face and whose partner
`v - 1` lies in `σ i`: they are pairwise disjoint when the `σ i` are, and their images meet when
those of the `σ i` do. -/
def addPartners {p N : ℕ} (σ : Fin p → Finset (Fin (N + 1))) (i : Fin p) : Finset (Fin (N + 1)) :=
  σ i ∪ univ.filter fun w : Fin (N + 1) =>
    (w : ℕ) % 2 = 1 ∧ (∀ k, w ∉ σ k) ∧ (⟨w - 1, by omega⟩ : Fin (N + 1)) ∈ σ i

/-- **Theorem 3.1** of arXiv:2005.05251 (Vučić–Živaljević, cited): let `p` be an odd prime and
`d ≥ 1`. For every map `f : Δ_{(p−1)(d+1)} → ℝ^d` there are `p` pairwise disjoint faces
`σ₁, …, σ_p` with `f(σ₁) ∩ ⋯ ∩ f(σ_p) ≠ ∅` such that `v_{2j−1} ∈ σᵢ` implies
`v_{2j} ∈ σᵢ ∪ σ_{i+1}` for `1 ≤ j ≤ (p−1)(d+1)/2` (with `σ_{p+1} = σ₁`). The vertices
`v_{2j−1}, v_{2j}` are `2j − 2, 2j − 1` (here `2j, 2j + 1` for `j ≥ 0`), and `σ_{i+1}` is
`σ (finRotate p i)`. -/
theorem theorem_3_1 {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) {d : ℕ} (_hd : 1 ≤ d)
    {f : (Fin ((p - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex ((p - 1) * (d + 1)))) :
    ∃ σ : Fin p → Finset (Fin ((p - 1) * (d + 1) + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ ∧
      ∀ (j : ℕ) (hj : 2 * j + 1 < (p - 1) * (d + 1)) (i : Fin p),
        (⟨2 * j, by omega⟩ : Fin _) ∈ σ i →
          (⟨2 * j + 1, by omega⟩ : Fin _) ∈ σ i ∪ σ (finRotate p i) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  set n := (p - 1) * (d + 1) with hn
  -- The configuration space `C_{2p}^{*k} * [p]` with its action of `ℤ/p`.
  let _ := cycSpaceMulAction (r := p) n
  have := continuousConstSMul_cycSpace (r := p) n
  have hX : IsConnBelow ((p - 1) * (d + 1)) (CycSpace p n) :=
    isConnBelow_poly_cycPre_of_le hp.one_lt.le n
  have he : ∀ (h : Subgroup.zpowers (finRotate p)) (x : CycSpace p n),
      joinToJ (h • x).1 = tupAct (h : Equiv.Perm (Fin p)) (joinToJ x.1) := fun h x =>
    joinToJ_eq_tupAct h x.1 (h • x).1
      (AbstractSimplicialComplex.realizationMulAction_smul_val _ h x.1)
  obtain ⟨x, hne, hmeet⟩ := exists_imagesMeet_of_cyclic hp hX
    (continuous_joinToJ.comp continuous_subtype_val)
    (fun x => J_subset_simplexJoin (joinToJ_mem_J x.1)) he hf
  set z := joinToJ x.1 with hz
  have hzC : z ∈ CycleJoin p n := joinToJ_mem_CycleJoin x.2
  -- Relabel `i ↦ -i`, so that the pair condition `label(2j) ∈ {label(2j+1), label(2j+1) + 1}`
  -- becomes the printed orientation, and add the unused partners `2j + 1`.
  let τ : Fin p → Finset (Fin (n + 1)) := fun i => supp (z (-i))
  have hτdisj : ∀ i j, i ≠ j → Disjoint (τ i) (τ j) := fun i j hij =>
    hzC.1.2.2 _ _ (fun h => hij (neg_injective h))
  have hτpair : ∀ (j : ℕ) (hj : 2 * j + 1 < n) (i k : Fin p),
      (⟨2 * j, by omega⟩ : Fin (n + 1)) ∈ τ i → (⟨2 * j + 1, by omega⟩ : Fin (n + 1)) ∈ τ k →
        k = i ∨ k = finRotate p i := by
    intro j hj i k hi hk
    rcases hzC.2 (-i) (-k) _ _ (mem_supp.1 hi) (mem_supp.1 hk) rfl (by simp) with h | h
    · exact Or.inl (neg_injective h).symm
    · right
      rw [finRotate_apply] at h ⊢
      calc k = -(-k + 1) + 1 := by abel
        _ = -(-i) + 1 := by rw [h]
        _ = i + 1 := by rw [neg_neg]
  refine ⟨addPartners τ, fun i => (hne (-i)).mono subset_union_left, fun i j hij => ?_,
    ?_, fun j hj i hi => ?_⟩
  · rw [addPartners, addPartners, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨hτdisj i j hij, disjoint_left.2 fun w hw hw' => ?_⟩,
      disjoint_left.2 fun w hw hw' => ?_, disjoint_left.2 fun w hw hw' => ?_⟩
    · exact (mem_filter.1 hw').2.2.1 i hw
    · exact (mem_filter.1 hw).2.2.1 j hw'
    · exact disjoint_left.1 (hτdisj i j hij) (mem_filter.1 hw).2.2.2 (mem_filter.1 hw').2.2.2
  · obtain ⟨y, hy⟩ := hmeet
    refine ⟨y, fun i => Set.image_mono (fun w (hw : w ∈ face (τ i)) => ?_) (hy (-i))⟩
    exact ⟨hw.1, hw.2.trans subset_union_left⟩
  · have hi' : (⟨2 * j, by omega⟩ : Fin (n + 1)) ∈ τ i := by
      rcases mem_union.1 hi with h | h
      · exact h
      · exact absurd (mem_filter.1 h).2.1 (by simp [Nat.mul_mod_right])
    by_cases hk : ∃ k, (⟨2 * j + 1, by omega⟩ : Fin (n + 1)) ∈ τ k
    · obtain ⟨k, hk⟩ := hk
      rcases hτpair j hj i k hi' hk with rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hk)
      · exact mem_union_right _ (mem_union_left _ hk)
    · push Not at hk
      refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_, hk, ?_⟩))
      · show (2 * j + 1) % 2 = 1
        omega
      · simpa using hi'

/-! ### Theorem 1.1 when `q` or `q + 1` is a prime power -/

/-- **Theorem 1.1** of arXiv:2005.05251 for `q` a prime power, from the topological Tverberg
theorem (§3). -/
theorem theorem_1_1_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) (d : ℕ) : Theorem11 q d :=
  tverbergAt_of_isPrimePow hq (by rw [Nat.sub_one_mul]; omega)

/-- **Theorem 1.1** of arXiv:2005.05251 for `q + 1` a prime power: the topological Tverberg
theorem for `q + 1` with a dummy vertex (§3). -/
theorem theorem_1_1_of_isPrimePow_succ {q : ℕ} (hq : 1 ≤ q) (h : IsPrimePow (q + 1)) (d : ℕ) :
    Theorem11 q d := by
  have := tverbergAt_of_le_isPrimePow (d := d) hq h (Nat.le_succ q)
  unfold Theorem11
  convert this using 1
  rw [Nat.add_sub_cancel, mul_add_one]

/-- Theorem 1.1 in dimension `0`: `q` singletons. -/
theorem theorem11_zero {q : ℕ} (hq : 1 ≤ q) : Theorem11 q 0 := by
  obtain ⟨P, hPq, hP⟩ := Nat.exists_infinite_primes q
  have := tverbergAt_of_le_isPrimePow (d := 0) hq hP.isPrimePow hPq
  unfold Theorem11
  convert this using 1

/-! ### Theorem 1.1 when `2q + 1` is a prime -/

/-- The doubling `Δ_{2K−1} → Δ_{K−1}` of §3 (with `M = 2K` and the extra vertex `M` dropped):
the vertices `2u` and `2u + 1` both go to `u`. -/
def pairSum {K M : ℕ} (hM : M = 2 * K) (x : Fin (M + 1) → ℝ) : Fin K → ℝ :=
  fun u => x ⟨2 * u, by omega⟩ + x ⟨2 * u + 1, by omega⟩

theorem sum_range_two_mul (h : ℕ → ℝ) (K : ℕ) :
    ∑ w ∈ range (2 * K), h w = ∑ u ∈ range K, (h (2 * u) + h (2 * u + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

theorem sum_pairSum {K M : ℕ} (hM : M = 2 * K) (x : Fin (M + 1) → ℝ) :
    ∑ u, pairSum hM x u + x (Fin.last M) = ∑ w, x w := by
  subst hM
  let h : ℕ → ℝ := fun w => if hw : w < 2 * K + 1 then x ⟨w, hw⟩ else 0
  have e1 : ∑ w, x w = ∑ w ∈ range (2 * K + 1), h w := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun w _ => by simp only [h, w.isLt, ↓reduceDIte]
  have e2 : ∑ u, pairSum rfl x u = ∑ u ∈ range K, (h (2 * u) + h (2 * u + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => h (2 * u) + h (2 * u + 1))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [pairSum, h, show 2 * (u : ℕ) < 2 * K + 1 by omega,
      show 2 * (u : ℕ) + 1 < 2 * K + 1 by omega, ↓reduceDIte]
  rw [e1, e2, sum_range_succ, sum_range_two_mul]
  simp [h, Fin.last]

/-- **Theorem 1.1** of arXiv:2005.05251 for `2q + 1` a prime (§3): double the vertices of
`Δ_{q(d+1)−1}`, add a dummy vertex, apply Theorem 3.1 for `p = 2q + 1`, discard the face of the
dummy vertex and keep every other face. -/
theorem theorem_1_1_of_prime {q : ℕ} (hq : 1 ≤ q) (h : (2 * q + 1).Prime) (d : ℕ) :
    Theorem11 q d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact theorem11_zero hq
  intro f hf
  have hK : q * (d + 1) - 1 + 1 = q * (d + 1) :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  set M := (2 * q + 1 - 1) * (d + 1) with hMdef
  have hM : M = 2 * (q * (d + 1) - 1 + 1) := by rw [hMdef, Nat.add_sub_cancel, hK]; ring
  obtain ⟨g, hg, hgf⟩ := exists_continuous_extension (isClosed_Simplex _) hf
  have hπ : Continuous (pairSum hM) := by unfold pairSum; fun_prop
  obtain ⟨σ, -, hdisj, ⟨y, hy⟩, hpair⟩ :=
    theorem_3_1 h (by omega) hd (f := g ∘ pairSum hM) (hg.comp hπ).continuousOn
  choose x hx hxy using hy
  have hmem : ∀ c w, x c w ≠ 0 → w ∈ σ c := fun c w hw => (hx c).2 (mem_supp.2 hw)
  -- The label `i₀` of the face that may contain the dummy vertex `M`.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 * q + 1), ∀ k, k ≠ i₀ → Fin.last M ∉ σ k := by
    by_cases h' : ∃ i, Fin.last M ∈ σ i
    · obtain ⟨i, hi⟩ := h'
      exact ⟨i, fun k hk hl => disjoint_left.1 (hdisj k i hk) hl hi⟩
    · push Not at h'
      exact ⟨0, fun k _ => h' k⟩
  -- Keep the faces with labels `i₀ + 1 + 2t`, `t < q`.
  let lab : Fin q → Fin (2 * q + 1) := fun t => ⟨2 * t, by omega⟩ + (i₀ + 1)
  have hsucc : ∀ t : Fin q,
      (⟨2 * t, by omega⟩ + 1 : Fin (2 * q + 1)) = ⟨2 * t + 1, by omega⟩ := fun t =>
    Fin.ext (Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp only [Fin.val_last]; omega)))
  have hlab_ne : ∀ t, lab t ≠ i₀ := fun t ht => by
    have h0 : (⟨2 * t, by omega⟩ + 1 : Fin (2 * q + 1)) = 0 := by
      rw [← add_left_inj i₀, zero_add]
      conv_rhs => rw [← ht]
      simp only [lab]
      abel
    rw [hsucc, Fin.ext_iff] at h0
    simp at h0
  have hlab_inj : ∀ t t', lab t = lab t' → t = t' := fun t t' ht => by
    have h1 := add_right_cancel ht
    rw [Fin.ext_iff] at h1
    exact Fin.ext (by simp at h1; omega)
  have hlab_adj : ∀ t t', lab t + 1 ≠ lab t' := fun t t' ht => by
    have h1 : (⟨2 * t, by omega⟩ + 1 : Fin (2 * q + 1)) = ⟨2 * t', by omega⟩ := by
      apply add_right_cancel (b := i₀ + 1)
      change _ = lab t'
      rw [← ht]
      simp only [lab]
      abel
    rw [hsucc, Fin.ext_iff] at h1
    simp at h1
    omega
  have hlast : ∀ t, x (lab t) (Fin.last M) = 0 := fun t => by
    by_contra h0
    exact hi₀ _ (hlab_ne t) (hmem _ _ h0)
  have hS : ∀ t, pairSum hM (x (lab t)) ∈ Simplex (q * (d + 1) - 1) := fun t => by
    refine ⟨fun u => add_nonneg ((hx _).1.1 _) ((hx _).1.1 _), ?_⟩
    have := sum_pairSum hM (x (lab t))
    rw [hlast, add_zero, (hx _).1.2] at this
    exact this
  -- A vertex `u` in the images of two kept faces would give `2u` and `2u + 1` in two faces whose
  -- labels differ by `1`.
  have hcases : ∀ t (u : Fin (q * (d + 1) - 1 + 1)), u ∈ supp (pairSum hM (x (lab t))) →
      (⟨2 * u, by omega⟩ : Fin (M + 1)) ∈ σ (lab t) ∨
        (⟨2 * u + 1, by omega⟩ : Fin (M + 1)) ∈ σ (lab t) := fun t u hu => by
    have h0 : pairSum hM (x (lab t)) u ≠ 0 := mem_supp.1 hu
    simp only [pairSum] at h0
    by_cases h1 : x (lab t) ⟨2 * u, by omega⟩ = 0
    · rw [h1, zero_add] at h0
      exact Or.inr (hmem _ _ h0)
    · exact Or.inl (hmem _ _ h1)
  have hcross : ∀ t t' (u : Fin (q * (d + 1) - 1 + 1)), t ≠ t' →
      (⟨2 * u, by omega⟩ : Fin (M + 1)) ∈ σ (lab t) →
      (⟨2 * u + 1, by omega⟩ : Fin (M + 1)) ∈ σ (lab t') → False := fun t t' u htt' h1 h2 => by
    have hne : lab t ≠ lab t' := fun h => htt' (hlab_inj t t' h)
    rcases mem_union.1 (hpair u (by omega) (lab t) h1) with h3 | h3
    · exact disjoint_left.1 (hdisj _ _ hne) h3 h2
    · rw [finRotate_apply] at h3
      by_cases h4 : lab t + 1 = lab t'
      · exact hlab_adj t t' h4
      · exact disjoint_left.1 (hdisj _ _ h4) h3 h2
  refine ⟨fun t => supp (pairSum hM (x (lab t))), fun t => supp_nonempty_of_mem_Simplex (hS t),
    fun t t' htt' => disjoint_left.2 fun u hu hu' => ?_, y,
    fun t => ⟨_, mem_face_supp (hS t), ?_⟩⟩
  · have hne : lab t ≠ lab t' := fun h => htt' (hlab_inj t t' h)
    rcases hcases t u hu with h1 | h1 <;> rcases hcases t' u hu' with h2 | h2
    · exact disjoint_left.1 (hdisj _ _ hne) h1 h2
    · exact hcross t t' u htt' h1 h2
    · exact hcross t' t u (Ne.symm htt') h2 h1
    · exact disjoint_left.1 (hdisj _ _ hne) h1 h2
  · rw [← hgf (hS t)]
    exact hxy (lab t)

/-! ### Theorem 1.1 for `q ≤ 33` -/

/-- The cases of Theorem 1.1 proved in §3 of arXiv:2005.05251: `q` or `q + 1` is a prime power,
or `2q + 1` is a prime. -/
def IsKnownCase (q : ℕ) : Prop := IsPrimePow q ∨ IsPrimePow (q + 1) ∨ (2 * q + 1).Prime

/-- **Theorem 1.1** of arXiv:2005.05251 when `q` or `q + 1` is a prime power or `2q + 1` is a
prime (§3). -/
theorem theorem_1_1_of_isKnownCase {q : ℕ} (hq : 1 ≤ q) (h : IsKnownCase q) (d : ℕ) :
    Theorem11 q d := by
  rcases h with h | h | h
  · exact theorem_1_1_of_isPrimePow h d
  · exact theorem_1_1_of_isPrimePow_succ hq h d
  · exact theorem_1_1_of_prime hq h d

theorem isPrimePow_of_pow {p k n : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : p ^ k = n) :
    IsPrimePow n :=
  (isPrimePow_nat_iff n).2 ⟨p, k, hp, hk, hn⟩

/-- Every `2 ≤ q ≤ 33` is one of the cases of §3 (the first exception is `q = 34`). -/
theorem isKnownCase_of_le_33 {q : ℕ} (hq : 2 ≤ q) (h : q ≤ 33) : IsKnownCase q := by
  unfold IsKnownCase
  interval_cases q
  · exact Or.inl (by norm_num : Nat.Prime 2).isPrimePow
  · exact Or.inl (by norm_num : Nat.Prime 3).isPrimePow
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (k := 2) (by norm_num) (by norm_num))
  · exact Or.inl (by norm_num : Nat.Prime 5).isPrimePow
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 7).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 7).isPrimePow
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (k := 3) (by norm_num) (by norm_num))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_three (k := 2) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 11).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 11).isPrimePow
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 13).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 13).isPrimePow
  · exact Or.inr (Or.inr (by norm_num))
  · exact Or.inr (Or.inl (isPrimePow_of_pow Nat.prime_two (k := 4) (by norm_num) (by norm_num)))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (k := 4) (by norm_num) (by norm_num))
  · exact Or.inl (by norm_num : Nat.Prime 17).isPrimePow
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 19).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 19).isPrimePow
  · exact Or.inr (Or.inr (by norm_num))
  · exact Or.inr (Or.inr (by norm_num))
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 23).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 23).isPrimePow
  · exact Or.inr (Or.inl (isPrimePow_of_pow (by norm_num : Nat.Prime 5) (k := 2) (by norm_num)
      (by norm_num)))
  · exact Or.inl (isPrimePow_of_pow (by norm_num : Nat.Prime 5) (k := 2) (by norm_num)
      (by norm_num))
  · exact Or.inr (Or.inl (isPrimePow_of_pow Nat.prime_three (k := 3) (by norm_num) (by norm_num)))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_three (k := 3) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 29).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 29).isPrimePow
  · exact Or.inr (Or.inl (by norm_num : Nat.Prime 31).isPrimePow)
  · exact Or.inl (by norm_num : Nat.Prime 31).isPrimePow
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (k := 5) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr (by norm_num))

/-- **Theorem 1.1** of arXiv:2005.05251 for `2 ≤ q ≤ 33` (§3). -/
theorem theorem_1_1_of_le_33 {q : ℕ} (hq : 2 ≤ q) (h : q ≤ 33) (d : ℕ) : Theorem11 q d :=
  theorem_1_1_of_isKnownCase (by omega) (isKnownCase_of_le_33 hq h) d

end BeyondPrimePowers

end

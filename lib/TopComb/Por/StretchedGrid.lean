module

public import Mathlib.Data.Fintype.CardEmbedding
public import TopComb.Convex.TverbergPartitions
public import TopComb.Por.Occurs
public import TopComb.Por.SeparatedPoints

@[expose] public section

/-!
# Sierksma's number for points of the stretched grid

Let `T = (r - 1)(d + 1) + 1`. Sierksma's conjecture states that `T` points of `ℝ^d` have at least
`((r - 1)!)^d` Tverberg partitions into `r` parts. B. Bukh, P.-S. Loh and G. Nivasch, *Classifying
unavoidable Tverberg partitions* (2017), arXiv:1611.01078, consider the box
`[1, K_1^{m-1}] × ⋯ × [1, K_d^{m-1}]` with `K_1 = 2` and `K_{i+1} ≥ 2 d² K_i^m`.

* `ncard_layered`: for points with separated coordinates the number of layered maps to `Fin r` is
  `r! ((r - 1)!)^d`.
* `Separated.hullsMeet_iff_layered`: for `T` such points the hulls of the classes of `c` have a
  common point if and only if `c` is layered.
* `ncard_tverbergPartitions_stretchedBox`: Theorem 4.15, any `T` points of the box whose coordinates
  in each direction `i` differ pairwise at least by the factor `K_i^{2d+3}` have exactly `((r -
  1)!)^d` Tverberg partitions.
-/

noncomputable section

open Finset

namespace TopComb

/-! ### Counting layered maps -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- Maps `ι → β` with a condition on the values outside `A` and, for these fixed, `m` choices on
`A`. -/
theorem card_filter_extend {β : Type*} [Fintype β] [DecidableEq β] (A : Finset ι)
    (P : (ι → β) → Prop) (Q : (ι → β) → Prop) [DecidablePred P] [DecidablePred Q] (b : β)
    (hP : ∀ c c', (∀ j ∉ A, c j = c' j) → (P c ↔ P c')) {m : ℕ}
    (hm : ∀ c, P c → #{u : A → β | Q fun j => if h : j ∈ A then u ⟨j, h⟩ else c j} = m) :
    #{c : ι → β | P c ∧ Q c} =
      #{w : {j // j ∉ A} → β | P fun j => if h : j ∈ A then b else w ⟨j, h⟩} * m := by
  let e : (ι → β) ≃ (A → β) × ({j // j ∉ A} → β) := Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => β
  rw [← smul_eq_mul, ← sum_const]
  have h1 : #{c : ι → β | P c ∧ Q c} =
      ∑ w ∈ {w : {j // j ∉ A} → β | P fun j => if h : j ∈ A then b else w ⟨j, h⟩},
        #{c : ι → β | (P c ∧ Q c) ∧ (e c).2 = w} := by
    rw [card_eq_sum_card_fiberwise (f := fun c => (e c).2)
      (t := {w : {j // j ∉ A} → β | P fun j => if h : j ∈ A then b else w ⟨j, h⟩})]
    · simp only [filter_filter]
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      refine ⟨mem_univ _, (hP _ _ fun j hj => ?_).1 hc.2.1⟩
      simp [e, hj]
  rw [h1]
  refine sum_congr rfl fun w hw => ?_
  set c₀ : ι → β := fun j => if h : j ∈ A then b else w ⟨j, h⟩ with hc₀
  have hw' : P c₀ := (mem_filter.1 hw).2
  rw [← hm c₀ hw']
  refine card_bij' (fun c _ => (e c).1) (fun u _ j => if h : j ∈ A then u ⟨j, h⟩ else c₀ j)
    ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨-, ⟨-, h3⟩, h4⟩ := mem_filter.1 hc
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    convert h3 using 1
    funext j
    by_cases hj : j ∈ A
    · simp [e, hj]
    · simp [hj, hc₀, ← h4, e]
  · intro u hu
    refine mem_filter.2 ⟨mem_univ _, ⟨(hP _ _ fun j hj => ?_).1 hw', (mem_filter.1 hu).2⟩, ?_⟩
    · simp [hj]
    · funext j
      simp [e, hc₀, j.2]
  · intro c hc
    obtain ⟨-, -, h4⟩ := mem_filter.1 hc
    funext j
    by_cases hj : j ∈ A
    · simp [e, hj]
    · simp [hj, hc₀, ← h4, e]
  · intro u _
    funext j
    simp [e]

omit [Fintype ι] in
/-- The number of extensions to `A` that are injective on `A ∪ {q}`. -/
theorem card_injOn_extend {A : Finset ι} (hA : #A = r - 1) {q : ι} (hq : q ∉ A) (c : ι → Fin r) :
    #{u : A → Fin r | Set.InjOn (fun j => if h : j ∈ A then u ⟨j, h⟩ else c j)
      (insert q A : Finset ι)} = (r - 1).factorial := by
  have h1 : Fintype.card (A ↪ {i : Fin r // i ≠ c q}) = (r - 1).factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, hA, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq, Nat.descFactorial_self]
  rw [← h1, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun u => ⟨fun j => ⟨u.1 j, fun h => ?_⟩, fun j j' h => ?_⟩
      invFun := fun f => ⟨fun j => (f j).1, ?_⟩
      left_inv := fun u => rfl
      right_inv := fun f => rfl }
  · have h2 := u.2 (mem_insert_of_mem j.2) (mem_insert_self q A) (by simpa [hq] using h)
    exact hq (h2 ▸ j.2)
  · refine Subtype.ext (u.2 (mem_insert_of_mem j.2) (mem_insert_of_mem j'.2) ?_)
    simpa using congrArg Subtype.val h
  · have h2 : ∀ a (ha : a ∈ A), (f ⟨a, ha⟩).1 ≠ c q := fun a ha => (f ⟨a, ha⟩).2
    intro j hj j' hj' h
    rcases mem_insert.1 hj with rfl | hjA <;> rcases mem_insert.1 hj' with rfl | hjA'
    · rfl
    · simp only [hq, hjA', dite_true, dite_false] at h
      exact absurd h.symm (h2 _ _)
    · simp only [hq, hjA, dite_true, dite_false] at h
      exact absurd h (h2 _ _)
    · simp only [hjA, hjA', dite_true] at h
      exact congrArg Subtype.val (f.injective (Subtype.ext h))

/-- **One step of the count.** Let a condition `P` on maps `ι → Fin r` not depend on the values on a
set `A` of `r - 1` elements, and let `q ∉ A`. -/
theorem card_and_injOn_mul {A : Finset ι} (hA : #A = r - 1) {q : ι} (hq : q ∉ A)
    (P : (ι → Fin r) → Prop) [DecidablePred P]
    (hP : ∀ c c', (∀ j ∉ A, c j = c' j) → (P c ↔ P c')) :
    #{c : ι → Fin r | P c ∧ Set.InjOn c (insert q A : Finset ι)} * r ^ (r - 1) =
      #{c : ι → Fin r | P c} * (r - 1).factorial := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : IsEmpty (Fin 0) := inferInstance
    have : IsEmpty (ι → Fin 0) := ⟨fun f => (f q).elim0⟩
    simp
  have h1 := card_filter_extend A P (fun c => Set.InjOn c (insert q A : Finset ι)) ⟨0, hr⟩ hP
    (m := (r - 1).factorial) fun c _ => by convert card_injOn_extend hA hq c
  have h2 := card_filter_extend A P (fun _ => True) ⟨0, hr⟩ hP (m := r ^ (r - 1)) fun c _ => by
    simp [hA]
  simp only [and_true] at h2
  rw [h1, h2]
  ring

omit [Fintype ι] in
theorem Layered.congr : ∀ {d : ℕ} {p : ι → Fin d → ℝ} {S : Finset ι} {c c' : ι → Fin r},
    (∀ j ∈ S, c j = c' j) → Layered d p S c → Layered d p S c' := by
  intro d
  induction d with
  | zero => exact fun h hc => Set.InjOn.congr hc h
  | succ d ih =>
    rintro p S c c' h ⟨A, hAS, q, hq, hA, h1, h2, h3, h4⟩
    refine ⟨A, hAS, q, hq, hA, h1, h2, Set.InjOn.congr h3 fun j hj => h j ?_,
      ih (fun j hj => h j (mem_sdiff.1 hj).1) h4⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact (mem_sdiff.1 hq).1
    · exact hAS hj

omit [Fintype ι] in
/-- The highest `n` elements of a finite set for an injective height function. -/
theorem exists_top_subset {S : Finset ι} {z : ι → ℝ} (hz : Set.InjOn z S) :
    ∀ n ≤ #S, ∃ A ⊆ S, #A = n ∧ ∀ a ∈ A, ∀ j ∈ S \ A, z j < z a := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨A, hAS, hA, h1⟩ := ih (by omega)
    have h2 : (S \ A).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hAS]; omega
    obtain ⟨q, hq, hmax⟩ := exists_max_image _ z h2
    obtain ⟨hqS, hqA⟩ := mem_sdiff.1 hq
    refine ⟨insert q A, insert_subset hqS hAS, by rw [card_insert_of_notMem hqA, hA], ?_⟩
    intro a ha j hj
    obtain ⟨hjS, hj'⟩ := mem_sdiff.1 hj
    have hjA : j ∈ S \ A := mem_sdiff.2 ⟨hjS, fun h => hj' (mem_insert_of_mem h)⟩
    rcases mem_insert.1 ha with rfl | ha
    · exact lt_of_le_of_ne (hmax j hjA) fun h => hj' (hz hjS hqS h ▸ mem_insert_self _ _)
    · exact h1 a ha j hjA

omit [Fintype ι] in
theorem top_subset_unique {S A A' : Finset ι} {z : ι → ℝ} (hA : A ⊆ S) (hA' : A' ⊆ S)
    (hc : #A = #A') (h : ∀ a ∈ A, ∀ j ∈ S \ A, z j < z a)
    (h' : ∀ a ∈ A', ∀ j ∈ S \ A', z j < z a) : A = A' := by
  refine eq_of_subset_of_card_le (fun a ha => ?_) hc.ge
  by_contra ha'
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ A', b ∉ A := by
    by_contra! h1
    exact ha' (eq_of_subset_of_card_le h1 hc.le ▸ ha)
  exact lt_asymm (h a ha b (mem_sdiff.2 ⟨hA' hb, hb'⟩)) (h' b hb a (mem_sdiff.2 ⟨hA ha, ha'⟩))

/-- **The number of layered maps.** For a set `S` of `r + d (r - 1)` points whose coordinates in
each direction are distinct, a layered map on `S` has `r! ((r - 1)!)^d` possible restrictions to
`S`. -/
theorem card_layered_mul (hr : 0 < r) : ∀ {d : ℕ} {p : ι → Fin d → ℝ} {S : Finset ι}
    (_ : ∀ l, Set.InjOn (fun j => p j l) S) (_ : #S = r + d * (r - 1)),
    {c : ι → Fin r | Layered d p S c}.ncard * r ^ #S =
      r.factorial * (r - 1).factorial ^ d * r ^ Fintype.card ι := by
  classical
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hfac : r * (r - 1).factorial = r.factorial := Nat.mul_factorial_pred hr.ne'
  intro d
  induction d with
  | zero =>
    intro p S _ hS
    rw [zero_mul, add_zero] at hS
    obtain ⟨q, hq⟩ : S.Nonempty := card_pos.1 (by omega)
    have h1 := card_and_injOn_mul (A := S.erase q) (by rw [card_erase_of_mem hq, hS])
      (notMem_erase q S) (fun _ : ι → Fin r => True) fun _ _ _ => Iff.rfl
    simp only [true_and, insert_erase hq, filter_true, card_univ, Fintype.card_fun,
      Fintype.card_fin] at h1
    have h2 : {c : ι → Fin r | Layered 0 p S c}.ncard = #{c : ι → Fin r | Set.InjOn c S} := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext c
      rw [Set.mem_toFinset, mem_filter]
      exact (and_iff_right (mem_univ c)).symm
    rw [h2, hS, pow_zero, mul_one, ← hfac]
    calc _ = #{c : ι → Fin r | Set.InjOn c S} * r ^ (r - 1) * r := by
          rw [mul_assoc, ← pow_succ, hr1]
      _ = _ := by rw [h1]; ring
  | succ d ih =>
    intro p S hp hS
    have harith : r + (d + 1) * (r - 1) = r + d * (r - 1) + (r - 1) := by ring
    obtain ⟨A, hAS, hA, h1⟩ := exists_top_subset (hp (Fin.last d)) (r - 1) (by omega)
    have hSA : #(S \ A) + #A = #S := card_sdiff_add_card_eq_card hAS
    have hS' : #(S \ A) = r + d * (r - 1) := by omega
    obtain ⟨q, hq, hmax⟩ := exists_max_image (S \ A) (fun j => p j (Fin.last d))
      (card_pos.1 (by omega))
    have hiff : ∀ c : ι → Fin r, Layered (d + 1) p S c ↔
        Layered d (fun j => Fin.init (p j)) (S \ A) c ∧ Set.InjOn c (insert q A : Finset ι) := by
      intro c
      constructor
      · rintro ⟨A', hAS', q', hq', hA', h1', h2', h3', h4'⟩
        obtain rfl : A = A' := top_subset_unique hAS hAS' (hA.trans hA'.symm) h1 h1'
        obtain rfl : q = q' := hp (Fin.last d) (mem_sdiff.1 hq).1 (mem_sdiff.1 hq').1
          (le_antisymm (h2' q hq) (hmax q' hq'))
        exact ⟨h4', h3'⟩
      · exact fun h => ⟨A, hAS, q, hq, hA, h1, hmax, h.2, h.1⟩
    have h2 := card_and_injOn_mul hA (mem_sdiff.1 hq).2
      (fun c : ι → Fin r => Layered d (fun j => Fin.init (p j)) (S \ A) c) fun c c' h =>
        ⟨Layered.congr fun j hj => h j (mem_sdiff.1 hj).2,
          Layered.congr fun j hj => (h j (mem_sdiff.1 hj).2).symm⟩
    have h3 := ih (p := fun j => Fin.init (p j)) (S := S \ A)
      (fun l => (hp l.castSucc).mono sdiff_subset) hS'
    have h4 : {c : ι → Fin r | Layered (d + 1) p S c}.ncard =
        #{c : ι → Fin r | Layered d (fun j => Fin.init (p j)) (S \ A) c ∧
          Set.InjOn c (insert q A : Finset ι)} := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext c
      simp [hiff]
    have h5 : {c : ι → Fin r | Layered d (fun j => Fin.init (p j)) (S \ A) c}.ncard =
        #{c : ι → Fin r | Layered d (fun j => Fin.init (p j)) (S \ A) c} := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext c
      simp
    rw [h5] at h3
    rw [h4, ← hSA, hA, pow_add]
    calc _ = _ * r ^ (r - 1) * r ^ #(S \ A) := by ring
      _ = _ := by rw [h2]; linear_combination (r - 1).factorial * h3

theorem ncard_layered (hr : 0 < r) {d : ℕ} {p : ι → Fin d → ℝ}
    (hp : ∀ l, Function.Injective fun j => p j l) (hι : Fintype.card ι = r + d * (r - 1)) :
    {c : ι → Fin r | Layered d p univ c}.ncard = r.factorial * (r - 1).factorial ^ d := by
  have h := card_layered_mul (S := univ) hr (fun l => (hp l).injOn) (by rw [card_univ, hι])
  rw [card_univ] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hr _) h

/-- **Classes with a common point are the layered ones**: let `p` be `T = (r - 1)(d + 1) + 1` points
with separated coordinates. The convex hulls of the classes of `c` have a common point if and only
if `c` is layered. -/
theorem Separated.hullsMeet_iff_layered (hr : 0 < r) {d : ℕ} {p : ι → Fin d → ℝ} {R B : Fin d → ℝ}
    (h : Separated univ p R B 0) (hι : Fintype.card ι = r + d * (r - 1)) (c : ι → Fin r) :
    HullsMeet c p ↔ Layered d p univ c := by
  have hsum : ∀ (w : ι → ℝ) (i : Fin r), (∀ k, k ∉ {k | c k = i} → w k = 0) → ∀ f : ι → ℝ,
      ∑ k, w k * f k = ∑ k with c k = i, w k * f k := fun w i hw f => by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [hw k hk, zero_mul]
  constructor
  · rintro ⟨y, hy⟩
    choose w hw0 hwz hw1 hwy using fun i => (mem_convexHull_image_iff p {k | c k = i} y).1 (hy i)
    refine (h.card_ge_and_layered hr le_rfl subset_rfl (c := c) (w := fun k => w (c k) k)
      (fun k => hw0 _ k) (x := y) (fun i => ?_) (fun i l => ?_) fun i => by simp).2
      (by rw [card_univ, hι])
    · have h1 := hsum (w i) i (hwz i) fun _ => 1
      simp only [mul_one] at h1
      rw [← hw1 i, h1]
      exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
    · rw [← hwy i, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hsum (w i) i (hwz i) fun k => p k l]
      exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  · intro hc
    obtain ⟨w, x, hw, h1, hx⟩ := hc.exists_common_point hr h (by rw [card_univ, hι])
    refine ⟨x, fun i => (mem_convexHull_image_iff p _ x).2
      ⟨fun k => if c k = i then w k else 0, fun k => ?_, fun k hk => ite_eq_right hk, ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · exact hw k
      · exact le_rfl
    · rw [← h1 i, sum_filter]
    · funext l
      rw [← hx i l, sum_filter, Finset.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : c k = i <;> simp [hk]

end Count

/-! ### The box of the stretched grid -/

/-- Points of the box of the stretched grid that are pairwise `(2d + 3)`-far apart have separated
coordinates. -/
theorem separated_of_stretchedBox {ι : Type*} (U : Finset ι) {d m : ℕ} (hm : 1 ≤ m)
    {K : Fin d → ℝ} (hK0 : ∀ i : Fin d, (i : ℕ) = 0 → K i = 2)
    (hK : ∀ i j : Fin d, (j : ℕ) = i + 1 → 2 * d ^ 2 * K i ^ m ≤ K j) {p : ι → Fin d → ℝ}
    (hp1 : ∀ j l, 1 ≤ p j l) (hpK : ∀ j l, p j l ≤ K l ^ (m - 1))
    (hfar : ∀ j k, j ≠ k → ∀ l,
      K l ^ (2 * d + 3) * p j l ≤ p k l ∨ K l ^ (2 * d + 3) * p k l ≤ p j l) :
    Separated U p (fun l => K l ^ (2 * d + 3)) (fun l => K l ^ (m - 1)) 0 := by
  have hd1 : ∀ _ : Fin d, (1 : ℝ) ≤ d := fun i => by exact_mod_cast (by have := i.2; omega : 1 ≤ d)
  have hK2 : ∀ n, ∀ i : Fin d, (i : ℕ) = n → 2 ≤ K i := by
    intro n
    induction n with
    | zero => exact fun i hi => (hK0 i hi).ge
    | succ n ih =>
      intro i hi
      have h1 := ih ⟨n, by omega⟩ rfl
      refine le_trans ?_ (hK ⟨n, by omega⟩ i hi)
      have h2 : 1 ≤ K ⟨n, by omega⟩ ^ m := one_le_pow₀ (by linarith)
      have h3 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ (hd1 i)
      nlinarith
  have hK2' : ∀ i, 2 ≤ K i := fun i => hK2 i i rfl
  have hKm : ∀ i, K i ≤ K i ^ m := fun i => le_self_pow₀ (by linarith [hK2' i]) (by omega)
  have hmono : ∀ n, ∀ i j : Fin d, (j : ℕ) = i + 1 + n → 2 * d ^ 2 * K i ^ m ≤ K j := by
    intro n
    induction n with
    | zero => exact fun i j hij => hK i j hij
    | succ n ih =>
      intro i j hij
      have h1 := ih i ⟨i + 1 + n, by omega⟩ rfl
      have h2 := hK ⟨i + 1 + n, by omega⟩ j (by rw [hij, ← add_assoc])
      have h3 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ (hd1 i)
      have h4 := hKm ⟨i + 1 + n, by omega⟩
      have h5 := hK2' ⟨i + 1 + n, by omega⟩
      nlinarith
  have hRpos : ∀ l, 0 < K l ^ (2 * d + 3) := fun l => pow_pos (by linarith [hK2' l]) _
  refine ⟨fun j _ l => by linarith [hp1 j l], fun j _ l => hpK j l,
    fun l => one_lt_pow₀ (by linarith [hK2' l]) (by omega), fun j _ k _ hjk l => hfar j k hjk l,
    fun l j _ => ?_, ?_⟩
  · refine le_trans ?_ (hp1 j l)
    have hBpos : 0 < K l ^ (m - 1) := pow_pos (by linarith [hK2' l]) _
    have hdpos : (0 : ℝ) < d := by linarith [hd1 l]
    have h1 : ∀ l' : Fin d, (if l < l' then 2 / K l' ^ (2 * d + 3) else 0) ≤
        1 / (d * K l ^ (m - 1)) := fun l' => by
      split_ifs with hl
      · have h2 := hmono (l' - (l + 1)) l l' (by have := Fin.lt_def.1 hl; omega)
        have h3 : K l' ≤ K l' ^ (2 * d + 3) := le_self_pow₀ (by linarith [hK2' l']) (by omega)
        have h4 : K l ^ (m - 1) ≤ K l ^ m := pow_le_pow_right₀ (by linarith [hK2' l]) (by omega)
        have h5 : (d : ℝ) ≤ d ^ 2 := le_self_pow₀ (hd1 l) (by omega)
        rw [div_le_div_iff₀ (hRpos l') (by positivity)]
        have h6 : d * K l ^ (m - 1) ≤ d ^ 2 * K l ^ m :=
          mul_le_mul h5 h4 hBpos.le (by positivity)
        linarith
      · positivity
    calc (0 + ∑ l' : Fin d, if l < l' then 2 / K l' ^ (2 * d + 3) else 0) * K l ^ (m - 1)
        ≤ (∑ _ : Fin d, 1 / (d * K l ^ (m - 1))) * K l ^ (m - 1) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_right (sum_le_sum fun l' _ => h1 l') hBpos.le
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · have h1 : ∑ l : Fin d, 2 / K l ^ (2 * d + 3) ≤ ∑ _ : Fin d, 2 / 2 ^ (2 * d + 3) :=
      sum_le_sum fun l _ => div_le_div_of_nonneg_left zero_le_two (by positivity)
        (pow_le_pow_left₀ zero_le_two (hK2' l) _)
    rw [zero_add]
    refine h1.trans_lt ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      div_lt_one (by positivity)]
    have h2 : (d : ℝ) < 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ d * 2 ≤ 2 ^ (2 * d + 3) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ one_le_two (by omega)
    linarith

/-- **Theorem 4.15** of B. Bukh, P.-S. Loh and G. Nivasch, *Classifying unavoidable Tverberg
partitions* (2017), arXiv:1611.01078. Let `K_1 = 2` and `K_{i+1} ≥ 2 d² K_i^m`, and let `p` be `T =
(r - 1)(d + 1) + 1` points of the box `[1, K_1^{m-1}] × ⋯ × [1, K_d^{m-1}]`, any two of which differ
in every direction `i` at least by the factor `K_i^{2d+3}`. Then `p` has exactly `((r - 1)!)^d`
Tverberg partitions into `r` parts. -/
theorem ncard_tverbergPartitions_stretchedBox {r d m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {K : Fin d → ℝ}
    (hK0 : ∀ i : Fin d, (i : ℕ) = 0 → K i = 2)
    (hK : ∀ i j : Fin d, (j : ℕ) = i + 1 → 2 * d ^ 2 * K i ^ m ≤ K j)
    {p : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ}
    (hp1 : ∀ j l, 1 ≤ p j l) (hpK : ∀ j l, p j l ≤ K l ^ (m - 1))
    (hfar : ∀ j k, j ≠ k → ∀ l,
      K l ^ (2 * d + 3) * p j l ≤ p k l ∨ K l ^ (2 * d + 3) * p k l ≤ p j l) :
    (tverbergPartitions p r).ncard = (r - 1).factorial ^ d := by
  have hsep := separated_of_stretchedBox univ hm hK0 hK hp1 hpK hfar
  have hcard : Fintype.card (Fin ((r - 1) * (d + 1) + 1)) = r + d * (r - 1) := by
    rw [Fintype.card_fin]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h := factorial_mul_ncard_tverbergPartitions p r
  simp only [hsep.hullsMeet_iff_layered hr hcard] at h
  rw [ncard_layered hr (fun l => by
    have := hsep.injOn l
    rwa [coe_univ, Set.injOn_univ] at this) hcard] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) h

end TopComb

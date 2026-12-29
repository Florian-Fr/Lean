module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.TolerantTverberg.Sharp.Grid
public import TopComb.TolerantTverberg.Sharp.Profiles
public import TopComb.TolerantTverberg.Sharp.Replication

/-!
# The expected number of clean profiles

Let `g x`, `x ∈ G`, be words, `T x` sets of marked vertices off which `g x` is clean, `μ` a
probability distribution on `G` and `b` a reference word. The profile of a vertex with respect to
`l` independent words is the tuple of its labels.

* `TopComb.TolerantTverberg.pow_sum_deviating_le`: let every vertex in `A` be marked by a random
  word, or have a label different from `a`, with total probability at most `ξ`, and let `π` be the
  probability that `d` independent words all differ from `a` at a common vertex in `A` that none of
  them marks. Then `π ^ (N ^ d) ≤ d N ^ (d + 1) ξ` for `N = 2 q - 1`.
* `TopComb.TolerantTverberg.exists_sum_card_profiles_le`: **the bound (5.1)**. The expected number
  of profiles of the vertices that no sampled word marks, and that are marked or have a label
  different from that of `b` with total probability at most `ξ`, is at most
  `C (l ^ (d - 1) + l ^ d ξ ^ λ)`, with `λ = (2 q - 1) ^ (-d)`.

For the first statement, `N` independent words are drawn for each of `d` positions. With probability
at least `π ^ (N ^ d)` each of the `N ^ d` transversals has a common vertex as above. The vertex is
chosen by the words of the transversal only, so another word marks it or differs from `a` there with
probability at most `ξ`. If this does not happen, then the chosen vertices form the grid that
`exists_not_isClean_grid` excludes.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1 (counting profiles).
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {V G : Type} [Fintype G] {r d n : ℕ} {μ : G → ℝ} {ξ : ℝ}

/-- The words `h i` all differ from `a` at the vertex `v`, and none of them marks `v`. -/
private def Deviates (g : G → V → Fin r) (T : G → Finset V) (a : Fin r) (h : Fin n → G) (v : V) :
    Prop :=
  ∀ i, v ∉ T (h i) ∧ g (h i) v ≠ a

/-! ### An outside word -/

/-- For a vertex `φ h` that is chosen by the words of one transversal `u`, the probability that the
word `s ≠ u i` at the position `i` has a property `P` at this vertex is at most `ξ`, if this holds
for every fixed vertex. -/
private theorem sum_outside_le (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {N : ℕ}
    (D : (Fin d → G) → Prop) [DecidablePred D] (φ : (Fin d → G) → V) (P : G → V → Prop)
    [∀ x v, Decidable (P x v)]
    (hP : ∀ h, D h → ∑ x with P x (φ h), μ x ≤ ξ) (hξ : 0 ≤ ξ)
    (u : Fin d → Fin N) (i : Fin d) (s : Fin N) (hs : s ≠ u i) :
    ∑ H : Fin d → Fin N → G, (∏ i, ∏ s, μ (H i s)) *
      (if D (fun k => H k (u k)) ∧ P (H i s) (φ fun k => H k (u k)) then 1 else 0) ≤ ξ := by
  -- the outside word is the first of `d + 1` different samples
  let j : Fin (d + 1) ↪ Fin d × Fin N :=
    ⟨Fin.cons (i, s) fun k => (k, u k), Fin.cons_injective_iff.2
      ⟨by
        rintro ⟨k, hk⟩
        obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hk
        exact hs h.symm, fun k k' h => (Prod.ext_iff.1 h).1⟩⟩
  have h1 := sum_prod_weight_comp hμ1 j fun h : Fin (d + 1) → G =>
    if D (Fin.tail h) ∧ P (h 0) (φ (Fin.tail h)) then 1 else 0
  have h2 : ∑ H : Fin d → Fin N → G, (∏ i, ∏ s, μ (H i s)) *
      (if D (fun k => H k (u k)) ∧ P (H i s) (φ fun k => H k (u k)) then (1 : ℝ) else 0) =
      ∑ ω : Fin d × Fin N → G, (∏ b, μ (ω b)) *
        (if D (Fin.tail fun a => ω (j a)) ∧ P (ω (j 0)) (φ (Fin.tail fun a => ω (j a)))
          then 1 else 0) := by
    rw [← (Equiv.curry (Fin d) (Fin N) G).sum_comp]
    refine sum_congr rfl fun ω _ => ?_
    rw [Fintype.prod_prod_type]
    rfl
  rw [h2, h1, ← (Fin.consEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right]
  calc _ = ∑ h : Fin d → G, (∏ k, μ (h k)) *
        ∑ x, μ x * (if D h ∧ P x (φ h) then 1 else 0) := by
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.tail_cons]
        ring
    _ ≤ ∑ h : Fin d → G, (∏ k, μ (h k)) * ξ := by
        refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => hμ _)
        by_cases hD : D h
        · simpa [hD, ← sum_filter] using hP h hD
        · simpa [hD] using hξ
    _ = ξ := by rw [← sum_mul, sum_prod_weight_eq_one hμ1, one_mul]

/-! ### Words that differ from the reference label together -/

variable [Fintype V] [DecidableEq V]

open Classical in
/-- **Few tuples of words differ from the reference label at a common vertex** (Section 5.1 of
arXiv:2612.30206). Let every vertex in `A` be marked by a random word, or have a label different
from `a`, with total probability at most `ξ`. Let `π` be the probability that `d` independent words
have labels different from `a` at a common vertex in `A` that none of them marks. Then
`π ^ (N ^ d) ≤ d N ^ (d + 1) ξ` for `N = 2 q - 1`. -/
theorem pow_sum_deviating_le {q : ℕ} (hq : IsPrimePow q) (hrq : r ≤ q) (hd : 1 ≤ d)
    {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) (g : G → V → Fin r)
    (T : G → Finset V) (hT : ∀ x, ∀ W, Disjoint W (T x) → IsClean f (Kq d q) (g x) W)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hξ : 0 ≤ ξ) (a : Fin r) (A : Finset V)
    (hA : ∀ v ∈ A, ∑ x with v ∈ T x, μ x + ∑ x with g x v ≠ a, μ x ≤ ξ) :
    (∑ h : Fin d → G, (∏ i, μ (h i)) *
      (if ∃ v ∈ A, ∀ i, v ∉ T (h i) ∧ g (h i) v ≠ a then 1 else 0)) ^ (2 * q - 1) ^ d ≤
        d * (2 * q - 1 : ℕ) ^ (d + 1) * ξ := by
  set N := 2 * q - 1 with hN
  let D : (Fin d → G) → Prop := fun h => ∃ v ∈ A, Deviates g T a h v
  -- a vertex for each tuple of words, chosen by these words only
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : ∀ h : Fin d → G, ¬ ∃ v ∈ A, ∀ i, v ∉ T (h i) ∧ g (h i) v ≠ a :=
      fun h ⟨v, _⟩ => hV.elim v
    have hN0 : N ^ d ≠ 0 := (pow_pos (by have := hq.one_lt; omega) d).ne'
    simp only [h0, ite_false, mul_zero, sum_const_zero, zero_pow hN0]
    positivity
  have hφ : ∀ h, ∃ v, D h → v ∈ A ∧ Deviates g T a h v := fun h => by
    by_cases hD : D h
    · obtain ⟨v, hv⟩ := hD
      exact ⟨v, fun _ => hv⟩
    · exact ⟨Classical.arbitrary V, fun h' => absurd h' hD⟩
  choose φ hφ using hφ
  let P : G → V → Prop := fun x v => v ∈ T x ∨ g x v ≠ a
  have hP : ∀ h, D h → ∑ x with P x (φ h), μ x ≤ ξ := fun h hD => by
    refine le_trans ?_ (hA _ (hφ h hD).1)
    rw [filter_or, ← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => hμ x)
  refine (le_of_eq ?_).trans ((pow_le_sum_replicated hμ hμ1 N d (fun h => if D h then 1 else 0)
    fun h => by positivity).trans ?_)
  · refine congrArg (· ^ N ^ d) (sum_congr rfl fun h _ => congrArg _ ?_)
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  -- if all transversals have a vertex, then an outside word marks one or differs from `a` there
  have hgrid : ∀ H : Fin d → Fin N → G, (∀ u : Fin d → Fin N, D fun k => H k (u k)) →
      ∃ u : Fin d → Fin N, ∃ i s, s ≠ u i ∧ P (H i s) (φ fun k => H k (u k)) := by
    intro H hH
    by_contra! hno
    have hin : ∀ (u : Fin d → Fin N) i, φ (fun k => H k (u k)) ∉ T (H i (u i)) ∧
        g (H i (u i)) (φ fun k => H k (u k)) ≠ a := fun u i => (hφ _ (hH u)).2 i
    have hout : ∀ (u : Fin d → Fin N) i s, s ≠ u i → φ (fun k => H k (u k)) ∉ T (H i s) ∧
        g (H i s) (φ fun k => H k (u k)) = a := fun u i s hs => by
      simpa only [P, not_or, not_not] using hno u i s hs
    let x : (Fin d → Fin N) ↪ V := ⟨fun u => φ fun k => H k (u k), fun u u' h => by
      by_contra hu
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      dsimp only at h
      exact (hin u i).2 (h ▸ (hout u' i (u i) hi).2)⟩
    obtain ⟨i, s, his⟩ := exists_not_isClean_grid hq hrq hd hf x a (fun i s => g (H i s))
      fun i s u => ⟨fun h hs => (hin u i).2 (hs ▸ h), fun h => (hout u i s h.symm).2⟩
    refine his (hT _ _ (disjoint_left.2 fun v hv => ?_))
    obtain ⟨u, -, rfl⟩ := mem_map.1 hv
    by_cases hs : s = u i
    · exact hs ▸ (hin u i).1
    · exact (hout u i s hs).1
  calc ∑ H : Fin d → Fin N → G, (∏ i, ∏ s, μ (H i s)) *
        ∏ u : Fin d → Fin N, (if D fun i => H i (u i) then (1 : ℝ) else 0)
      ≤ ∑ H : Fin d → Fin N → G, (∏ i, ∏ s, μ (H i s)) * ∑ u : Fin d → Fin N, ∑ i, ∑ s,
          if s ≠ u i then (if D (fun k => H k (u k)) ∧ P (H i s) (φ fun k => H k (u k))
            then (1 : ℝ) else 0) else 0 := by
        refine sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun i _ => prod_nonneg fun s _ => hμ _)
        have hnn : ∀ (u : Fin d → Fin N) i s, (0 : ℝ) ≤ if s ≠ u i then
            (if D (fun k => H k (u k)) ∧ P (H i s) (φ fun k => H k (u k))
              then (1 : ℝ) else 0) else 0 := fun u i s => by positivity
        by_cases hH : ∀ u : Fin d → Fin N, D fun k => H k (u k)
        · obtain ⟨u, i, s, hs, hPs⟩ := hgrid H hH
          rw [prod_congr rfl fun u _ => ite_eq_left (hH u), prod_const_one]
          calc (1 : ℝ) = if s ≠ u i then (if D (fun k => H k (u k)) ∧
                P (H i s) (φ fun k => H k (u k)) then (1 : ℝ) else 0) else 0 := by
                rw [ite_eq_left hs, ite_eq_left ⟨hH u, hPs⟩]
            _ ≤ ∑ s, _ := single_le_sum (fun s _ => hnn u i s) (mem_univ s)
            _ ≤ ∑ i, ∑ s, _ :=
                single_le_sum (fun i _ => sum_nonneg fun s _ => hnn u i s) (mem_univ i)
            _ ≤ _ := single_le_sum (f := fun u => ∑ i, ∑ s, if s ≠ u i then
                (if D (fun k => H k (u k)) ∧ P (H i s) (φ fun k => H k (u k))
                  then (1 : ℝ) else 0) else 0)
                (fun u _ => sum_nonneg fun i _ => sum_nonneg fun s _ => hnn u i s) (mem_univ u)
        · push Not at hH
          obtain ⟨u, hu⟩ := hH
          rw [prod_eq_zero (mem_univ u) (ite_eq_right hu)]
          exact sum_nonneg fun u _ => sum_nonneg fun i _ => sum_nonneg fun s _ => hnn u i s
    _ = ∑ u : Fin d → Fin N, ∑ i, ∑ s, if s ≠ u i then
          ∑ H : Fin d → Fin N → G, (∏ i, ∏ s, μ (H i s)) *
            (if D (fun k => H k (u k)) ∧ P (H i s) (φ fun k => H k (u k)) then 1 else 0)
          else 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        by_cases hs : s ≠ u i
        · simp only [ite_eq_left hs]
        · simp only [ite_eq_right hs, mul_zero, sum_const_zero]
    _ ≤ ∑ _u : Fin d → Fin N, ∑ _i : Fin d, ∑ _s : Fin N, ξ := by
        refine sum_le_sum fun u _ => sum_le_sum fun i _ => sum_le_sum fun s _ => ?_
        split_ifs with hs
        · exact sum_outside_le hμ hμ1 D φ P hP hξ u i s hs
        · exact hξ
    _ = d * (N : ℕ) ^ (d + 1) * ξ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The bound (5.1) -/

open Classical in
/-- For a fixed reference label `a`: the expected number of profiles of the vertices in `A` that no
sampled word marks, in terms of the probability that `d` words differ from `a` together. -/
private theorem sum_card_profiles_le {s : ℕ} (hd : 1 ≤ d) (hs : r ≤ 2 ^ s)
    {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) (g : G → V → Fin r)
    (T : G → Finset V) (hT : ∀ x, ∀ W, Disjoint W (T x) → IsClean f (Kq d (2 ^ s)) (g x) W)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (a : Fin r) (A : Finset V) (l : ℕ) :
    ∑ ω : Fin l → G, (∏ j, μ (ω j)) *
      (#(({v ∈ A | ∀ j, v ∉ T (ω j)}).image fun v j => g (ω j) v) : ℝ) ≤
        2 * (r ^ (d + 1) * Jq d (2 ^ s) : ℕ) * ((l * r + 1) ^ (d - 1) + r ^ d * (l ^ d *
          ∑ h : Fin d → G, (∏ i, μ (h i)) *
            (if ∃ v ∈ A, ∀ i, v ∉ T (h i) ∧ g (h i) v ≠ a then 1 else 0))) := by
  set B := r ^ (d + 1) * Jq d (2 ^ s) with hB
  set F : (Fin d → G) → ℝ := fun h => if ∃ v ∈ A, ∀ i, v ∉ T (h i) ∧ g (h i) v ≠ a then 1 else 0
    with hF
  have hw : ∀ ω : Fin l → G, 0 ≤ ∏ j, μ (ω j) := fun ω => prod_nonneg fun j _ => hμ _
  -- the count for fixed words
  have h1 : ∀ ω : Fin l → G,
      (#(({v ∈ A | ∀ j, v ∉ T (ω j)}).image fun v j => g (ω j) v) : ℝ) ≤
        2 * B * ((l * r + 1) ^ (d - 1) +
          r ^ d * ∑ j : Fin d ↪ Fin l, F fun i => ω (j i)) := fun ω => by
    have h2 := card_profiles_le_add hd hs hf {v ∈ A | ∀ j, v ∉ T (ω j)} (fun j => g (ω j))
      (fun j => hT _ _ (disjoint_left.2 fun v hv => (mem_filter.1 hv).2 j)) a
    have h3 : (#{j : Fin d → Fin l | Function.Injective j ∧
        ∃ v ∈ ({v ∈ A | ∀ j, v ∉ T (ω j)} : Finset V), ∀ i, g (ω (j i)) v ≠ a} : ℝ) ≤
          ∑ j : Fin d ↪ Fin l, F fun i => ω (j i) := by
      have h4 : ({j : Fin d → Fin l | Function.Injective j ∧
          ∃ v ∈ ({v ∈ A | ∀ j, v ∉ T (ω j)} : Finset V), ∀ i, g (ω (j i)) v ≠ a} :
            Finset (Fin d → Fin l)) ⊆
          ({j : Fin d ↪ Fin l | ∃ v ∈ A, ∀ i, v ∉ T (ω (j i)) ∧ g (ω (j i)) v ≠ a} :
            Finset (Fin d ↪ Fin l)).image
              fun j : Fin d ↪ Fin l => (j : Fin d → Fin l) := fun j hj => by
        obtain ⟨-, hinj, v, hv, hva⟩ := mem_filter.1 hj
        exact mem_image.2 ⟨⟨j, hinj⟩, mem_filter.2 ⟨mem_univ _, v, (mem_filter.1 hv).1,
          fun i => ⟨(mem_filter.1 hv).2 _, hva i⟩⟩, rfl⟩
      rw [hF, sum_boole]
      exact_mod_cast (card_le_card h4).trans card_image_le
    refine (Nat.cast_le.2 h2).trans ?_
    rw [← hB]
    push_cast
    gcongr
  calc ∑ ω : Fin l → G, (∏ j, μ (ω j)) *
        (#(({v ∈ A | ∀ j, v ∉ T (ω j)}).image fun v j => g (ω j) v) : ℝ)
      ≤ ∑ ω : Fin l → G, (∏ j, μ (ω j)) * (2 * B * ((l * r + 1) ^ (d - 1) +
          r ^ d * ∑ j : Fin d ↪ Fin l, F fun i => ω (j i))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h1 ω) (hw ω)
    _ = 2 * B * ((l * r + 1) ^ (d - 1) * ∑ ω : Fin l → G, ∏ j, μ (ω j) +
          r ^ d * ∑ j : Fin d ↪ Fin l,
            ∑ ω : Fin l → G, (∏ j, μ (ω j)) * F fun i => ω (j i)) := by
        rw [sum_comm]
        simp only [mul_sum, mul_add, sum_add_distrib]
        congr 1
        · exact sum_congr rfl fun ω _ => by ring
        · exact sum_congr rfl fun ω _ => sum_congr rfl fun j _ => by ring
    _ = 2 * B * ((l * r + 1) ^ (d - 1) + r ^ d * (Fintype.card (Fin d ↪ Fin l) *
          ∑ h : Fin d → G, (∏ i, μ (h i)) * F h)) := by
        rw [sum_prod_weight_eq_one hμ1, mul_one,
          sum_congr rfl fun j _ => sum_prod_weight_comp hμ1 j F, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        have h5 : (0 : ℝ) ≤ ∑ h : Fin d → G, (∏ i, μ (h i)) * F h :=
          sum_nonneg fun h _ => mul_nonneg (prod_nonneg fun i _ => hμ _) (by
            rw [hF]
            positivity)
        have h6 : (Fintype.card (Fin d ↪ Fin l) : ℝ) ≤ (l : ℝ) ^ d := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
          exact_mod_cast Nat.descFactorial_le_pow l d
        gcongr

open Classical in
/-- **The expected number of clean profiles**, the bound (5.1) of arXiv:2612.30206. Let the words
`g i` be clean off the sets `T i`, let `μ` be a probability distribution on the words, `b` a
reference word and `ξ ≥ 0`. For `l` independent words count the profiles of the vertices that no
sampled word marks, and at which a random word has a mark or a label different from that of `b` with
total probability at most `ξ`. The expected number is at most `C (l ^ (d - 1) + l ^ d ξ ^ lam)`,
where `C` and `lam` depend only on `r`, `d` and `s`. -/
theorem exists_sum_card_profiles_le {s : ℕ} (hs : r ≤ 2 ^ s) (hr : 2 ≤ r) (hd : 1 ≤ d) :
    ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ lam < 1 ∧ (2 ≤ d → lam ≤ 1 / (d - 1)) ∧
    ∀ (V G : Type) [Fintype V] [DecidableEq V] [Fintype G] (f : (V → ℝ) → Fin d → ℝ),
    ContinuousOn f (simplex V) → ∀ (g : G → V → Fin r) (T : G → Finset V),
    (∀ i, ∀ W, Disjoint W (T i) → IsClean f (Kq d (2 ^ s)) (g i) W) →
    ∀ (μ : G → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 → ∀ (b : V → Fin r) (ξ : ℝ), 0 ≤ ξ →
    ∀ l : ℕ, 1 ≤ l → ∑ ω : Fin l → G, (∏ j, μ (ω j)) *
      #(({v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ ∧ ∀ j, v ∉ T (ω j)} :
        Finset V).image fun v j => g (ω j) v) ≤ C * (l ^ (d - 1) + l ^ d * ξ ^ lam) := by
  have hs1 : s ≠ 0 := by
    rintro rfl
    omega
  have hq : IsPrimePow (2 ^ s) := Nat.prime_two.isPrimePow.pow hs1
  have hq2 : 2 ≤ 2 ^ s := hr.trans hs
  set N := 2 * 2 ^ s - 1 with hN
  have hN3 : 3 ≤ N := by omega
  have hNd : 1 < N ^ d := Nat.one_lt_pow (by omega) (by omega)
  have hNdR : (1 : ℝ) < ((N ^ d : ℕ) : ℝ) := by exact_mod_cast hNd
  set B := r ^ (d + 1) * Jq d (2 ^ s) with hB
  have hB1 : 1 ≤ B := Nat.mul_pos (by positivity) (Nat.succ_pos _)
  set E : ℝ := d * (N : ℕ) ^ (d + 1) with hE
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact_mod_cast Nat.mul_pos hd (pow_pos (by omega) _)
  set lam : ℝ := ((N ^ d : ℕ) : ℝ)⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := inv_lt_one_of_one_lt₀ hNdR
  refine ⟨r * (2 * B * ((r + 1) ^ (d - 1) + r ^ d * E)), lam, by positivity, hlam0, hlam1,
    fun hd2 => ?_, fun V G _ _ _ f hf g T hT μ hμ hμ1 b ξ hξ l hl => ?_⟩
  · have h1 : (0 : ℝ) < d - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    rw [hlam, ← one_div]
    refine one_div_le_one_div_of_le h1 ?_
    have h2 : d ≤ N ^ d := (Nat.lt_pow_self (by omega)).le
    have h3 : (d : ℝ) ≤ ((N ^ d : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- the vertices with reference label `a`
  let A : Fin r → Finset V := fun a =>
    {v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ a, μ i ≤ ξ ∧ b v = a}
  let p : Fin r → ℝ := fun a => ∑ h : Fin d → G, (∏ i, μ (h i)) *
    (if ∃ v ∈ A a, ∀ i, v ∉ T (h i) ∧ g (h i) v ≠ a then 1 else 0)
  have hp0 : ∀ a, 0 ≤ p a := fun a => sum_nonneg fun h _ =>
    mul_nonneg (prod_nonneg fun i _ => hμ _) (by positivity)
  have hp : ∀ a, p a ≤ E * ξ ^ lam := fun a => by
    have h1 : p a ^ N ^ d ≤ E * ξ := pow_sum_deviating_le hq hs hd hf g T hT hμ hμ1 hξ a (A a)
      fun v hv => (mem_filter.1 hv).2.1
    calc p a = (p a ^ N ^ d) ^ lam := (Real.pow_rpow_inv_natCast (hp0 a) (by omega)).symm
      _ ≤ (E * ξ) ^ lam := Real.rpow_le_rpow (pow_nonneg (hp0 a) _) h1 hlam0.le
      _ = E ^ lam * ξ ^ lam := Real.mul_rpow (by linarith) hξ
      _ ≤ E * ξ ^ lam := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hξ _)
          exact (Real.rpow_le_rpow_of_exponent_le hE1 hlam1.le).trans_eq (Real.rpow_one E)
  have hl1 : ((l : ℝ) * r + 1) ^ (d - 1) ≤ (r + 1) ^ (d - 1) * l ^ (d - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  calc ∑ ω : Fin l → G, (∏ j, μ (ω j)) * (#(({v | ∑ i with v ∈ T i, μ i +
          ∑ i with g i v ≠ b v, μ i ≤ ξ ∧ ∀ j, v ∉ T (ω j)} : Finset V).image
            fun v j => g (ω j) v) : ℝ)
      ≤ ∑ ω : Fin l → G, (∏ j, μ (ω j)) * ∑ a,
          (#(({v ∈ A a | ∀ j, v ∉ T (ω j)}).image fun v j => g (ω j) v) : ℝ) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hμ _)
        have h1 : ({v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ ∧
            ∀ j, v ∉ T (ω j)} : Finset V).image (fun v j => g (ω j) v) ⊆ univ.biUnion fun a =>
              ({v ∈ A a | ∀ j, v ∉ T (ω j)}).image fun v j => g (ω j) v := fun t ht => by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 ht
          obtain ⟨-, hv1, hv2⟩ := mem_filter.1 hv
          exact mem_biUnion.2 ⟨b v, mem_univ _, mem_image.2 ⟨v,
            mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv1, rfl⟩, hv2⟩, rfl⟩⟩
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
    _ = ∑ a, ∑ ω : Fin l → G, (∏ j, μ (ω j)) *
          (#(({v ∈ A a | ∀ j, v ∉ T (ω j)}).image fun v j => g (ω j) v) : ℝ) := by
        simp only [mul_sum]
        exact sum_comm
    _ ≤ ∑ _a : Fin r, 2 * B * ((r + 1) ^ (d - 1) * (l : ℝ) ^ (d - 1) +
          r ^ d * (l ^ d * (E * ξ ^ lam))) := by
        refine sum_le_sum fun a _ =>
          (sum_card_profiles_le hd hs hf g T hT hμ hμ1 a (A a) l).trans ?_
        have h1 := hp a
        gcongr
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (r : ℝ),
          mul_assoc (2 * B : ℝ)]
        have h1 : 0 ≤ ξ ^ lam := Real.rpow_nonneg hξ _
        gcongr
        have h2 : (0 : ℝ) ≤ (r + 1) ^ (d - 1) * (l ^ d * ξ ^ lam) := by positivity
        have h3 : (0 : ℝ) ≤ r ^ d * E * l ^ (d - 1) := by positivity
        linarith

end TopComb.TolerantTverberg

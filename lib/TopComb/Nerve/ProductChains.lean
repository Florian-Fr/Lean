module

public import TopComb.AKS.Extension

@[expose] public section

/-!
# The order complex of a product of posets: marginals

For a finite poset `P` and a finite nonempty index type `κ`, a point of the order complex
`|Δ(P^κ)|` is a probability vector on `P^κ` supported on a chain. Its marginals
(`ProductChains.marg z s`, the image measure under `c ↦ c s`) are points of `|Δ(P)|`, and the
map `z ↦ (marg z s)_s` is a bijection `|Δ(P^κ)| → |Δ(P)|^κ` (the product theorem for order
complexes; Walker, *Homotopy type and Euler characteristic of posets*, 1981, Prop. 3.2, and the
staircase triangulation of products).

* `ProductChains.marg_mem`: marginals of points of `|Δ(P^κ)|` lie in `|Δ(P)|`;
* `ProductChains.eq_of_marg_eq`: a point of `|Δ(P^κ)|` is determined by its marginals. The proof
  goes through the cumulative sums `∑_{c' ≤ c} z c'`, which are the minima over `s` of the
  cumulative sums of the marginals, and Möbius inversion (well-founded induction);
* `ProductChains.exists_marg_eq`: every family of points of `|Δ(P)|` is the family of marginals of
  a point of `|Δ(P^κ)|` (merge the chains: subtract the largest multiple of the point mass at the
  tuple of least elements and recurse).
-/

noncomputable section

open Finset TopComb.AKS Classical

namespace TopComb.ProductChains

/-- The faces of the order complex `Δ(P)`: the nonempty chains of `P`. -/
def chains (P : Type*) [PartialOrder P] : Set (Finset P) :=
  {c | c.Nonempty ∧ IsChain (· ≤ ·) (c : Set P)}

variable {P : Type*} [Fintype P] [DecidableEq P]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The marginal of `z : P^κ → ℝ` on the factor `s`: `p ↦ ∑_{c s = p} z c`. -/
def marg (z : (κ → P) → ℝ) (s : κ) (p : P) : ℝ :=
  ∑ c ∈ univ.filter (fun c : κ → P => c s = p), z c

theorem marg_nonneg {z : (κ → P) → ℝ} (hz : ∀ c, 0 ≤ z c) (s : κ) (p : P) : 0 ≤ marg z s p :=
  sum_nonneg fun c _ => hz c

theorem sum_marg (z : (κ → P) → ℝ) (s : κ) : ∑ p, marg z s p = ∑ c, z c := by
  unfold marg
  exact sum_fiberwise univ (fun c : κ → P => c s) z

theorem marg_add (z z' : (κ → P) → ℝ) (s : κ) :
    marg (z + z') s = marg z s + marg z' s := by
  funext p
  simp [marg, sum_add_distrib]

theorem marg_single (b : κ → P) (t : ℝ) (s : κ) (p : P) :
    marg (fun c => if c = b then t else 0) s p = if b s = p then t else 0 := by
  unfold marg
  rw [sum_ite_eq' (univ.filter fun c : κ → P => c s = p) b (fun _ => t)]
  simp

theorem continuous_marg (s : κ) (p : P) : Continuous fun z : (κ → P) → ℝ => marg z s p :=
  continuous_finsetSum _ fun c _ => continuous_apply c

theorem mem_supp_marg {z : (κ → P) → ℝ} (hz : ∀ c, 0 ≤ z c) (s : κ) (p : P) :
    p ∈ supp (marg z s) ↔ ∃ c ∈ supp z, c s = p := by
  rw [mem_supp, marg, Ne, sum_eq_zero_iff_of_nonneg fun c _ => hz c]
  simp only [mem_filter, mem_univ, true_and, not_forall, exists_prop, mem_supp]
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, h, hc⟩
  · rintro ⟨c, h, hc⟩; exact ⟨c, hc, h⟩

variable [PartialOrder P]

theorem isChain_supp_marg {z : (κ → P) → ℝ} (hz : ∀ c, 0 ≤ z c)
    (hch : IsChain (· ≤ ·) (supp z : Set (κ → P))) (s : κ) :
    IsChain (· ≤ ·) (supp (marg z s) : Set P) := by
  intro p hp q hq hpq
  obtain ⟨c, hc, rfl⟩ := (mem_supp_marg hz s p).1 hp
  obtain ⟨c', hc', rfl⟩ := (mem_supp_marg hz s q).1 hq
  have hne : c ≠ c' := fun h => hpq (h ▸ rfl)
  rcases hch hc hc' hne with h | h
  · exact Or.inl (h s)
  · exact Or.inr (h s)

/-- The marginals of a point of `|Δ(P^κ)|` are points of `|Δ(P)|`. -/
theorem marg_mem {z : (κ → P) → ℝ} (hz : z ∈ Realization (chains (κ → P))) (s : κ) :
    marg z s ∈ Realization (chains P) := by
  obtain ⟨h0, h1, -, hch⟩ := hz
  refine ⟨marg_nonneg h0 s, (sum_marg z s).trans h1, ?_, isChain_supp_marg h0 hch s⟩
  exact supp_nonempty_of_sum ((sum_marg z s).trans h1)

/-! ## Injectivity -/

/-- The cumulative sum of `z` below `c`. -/
def cum (z : (κ → P) → ℝ) (c : κ → P) : ℝ :=
  ∑ c' ∈ univ.filter (· ≤ c), z c'

/-- The cumulative sum of the marginal on `s` below `c s`. -/
theorem sum_marg_le (z : (κ → P) → ℝ) (s : κ) (c : κ → P) :
    ∑ p ∈ univ.filter (· ≤ c s), marg z s p = ∑ c' ∈ univ.filter (fun c' : κ → P => c' s ≤ c s),
      z c' := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun c' : κ → P => c' s ≤ c s)
    (t := univ.filter (· ≤ c s)) (g := fun c' => c' s) (fun c' hc' => by simpa using hc')]
  refine sum_congr rfl fun p hp => ?_
  unfold marg
  congr 1
  ext c'
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  constructor
  · rintro rfl; exact ⟨hp, rfl⟩
  · rintro ⟨-, h⟩; exact h

theorem cum_le {z : (κ → P) → ℝ} (hz : ∀ c, 0 ≤ z c) (c : κ → P) (s : κ) :
    cum z c ≤ ∑ p ∈ univ.filter (· ≤ c s), marg z s p := by
  rw [sum_marg_le, cum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun c' hc' => mem_filter.2 ⟨mem_univ _, ((mem_filter.1 hc').2 : c' ≤ c) s⟩)
    fun c' _ _ => hz c'

/-- Along a chain, the cumulative sum below `c` is the cumulative sum of one marginal. -/
theorem exists_cum_eq [Nonempty κ] {z : (κ → P) → ℝ}
    (hch : IsChain (· ≤ ·) (supp z : Set (κ → P))) (c : κ → P) :
    ∃ s, cum z c = ∑ p ∈ univ.filter (· ≤ c s), marg z s p := by
  by_contra hne
  push Not at hne
  have hbad : ∀ s, ∃ c' ∈ supp z, c' s ≤ c s ∧ ¬ c' ≤ c := by
    intro s
    by_contra h
    push Not at h
    refine hne s ?_
    rw [sum_marg_le, cum]
    refine sum_subset (fun c' hc' => mem_filter.2 ⟨mem_univ _, ((mem_filter.1 hc').2 : c' ≤ c) s⟩)
      fun c' hc' hc'' => ?_
    by_contra hz'
    exact hc'' (mem_filter.2 ⟨mem_univ _, h c' (mem_supp.2 hz') (mem_filter.1 hc').2⟩)
  choose f hf using hbad
  obtain ⟨m, hm, hmin⟩ := (univ.image f).exists_minimal (image_nonempty.2 univ_nonempty)
  obtain ⟨s₀, -, rfl⟩ := mem_image.1 hm
  have hle : ∀ s, f s₀ ≤ f s := by
    intro s
    rcases eq_or_ne (f s₀) (f s) with h | h
    · exact h.le
    rcases hch (hf s₀).1 (hf s).1 h with h' | h'
    · exact h'
    · exact hmin (mem_image_of_mem f (mem_univ s)) h'
  exact (hf s₀).2.2 fun s => (hle s s).trans (hf s).2.1

theorem cum_eq_of_marg_eq [Nonempty κ] {z z' : (κ → P) → ℝ} (hz : ∀ c, 0 ≤ z c)
    (hz' : ∀ c, 0 ≤ z' c) (hch : IsChain (· ≤ ·) (supp z : Set (κ → P)))
    (hch' : IsChain (· ≤ ·) (supp z' : Set (κ → P))) (h : ∀ s, marg z s = marg z' s)
    (c : κ → P) : cum z c = cum z' c := by
  obtain ⟨s, hs⟩ := exists_cum_eq hch c
  obtain ⟨s', hs'⟩ := exists_cum_eq hch' c
  refine le_antisymm ?_ ?_
  · rw [hs', ← h s']; exact cum_le hz c s'
  · rw [hs, h s]; exact cum_le hz' c s

theorem cum_eq_add (z : (κ → P) → ℝ) (c : κ → P) :
    cum z c = z c + ∑ c' ∈ univ.filter (· < c), z c' := by
  rw [cum, ← add_sum_erase (univ.filter (· ≤ c)) z (mem_filter.2 ⟨mem_univ c, le_rfl⟩)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext c'
  simp only [mem_erase, mem_filter, mem_univ, true_and, lt_iff_le_and_ne]
  tauto

/-- **A point of `|Δ(P^κ)|` is determined by its marginals.** -/
theorem eq_of_marg_eq [Nonempty κ] {z z' : (κ → P) → ℝ} (hz : ∀ c, 0 ≤ z c)
    (hz' : ∀ c, 0 ≤ z' c) (hch : IsChain (· ≤ ·) (supp z : Set (κ → P)))
    (hch' : IsChain (· ≤ ·) (supp z' : Set (κ → P))) (h : ∀ s, marg z s = marg z' s) :
    z = z' := by
  funext c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    have hc := cum_eq_of_marg_eq hz hz' hch hch' h c
    rw [cum_eq_add, cum_eq_add, sum_congr rfl fun c' hc' => ih c' (mem_filter.1 hc').2] at hc
    linarith

/-! ## Surjectivity -/

theorem exists_marg_eq_aux [Nonempty κ] (n : ℕ) :
    ∀ (x : κ → P → ℝ) (m : ℝ), (∀ s p, 0 ≤ x s p) → (∀ s, ∑ p, x s p = m) →
      (∀ s, IsChain (· ≤ ·) (supp (x s) : Set P)) → ∑ s, (supp (x s)).card ≤ n →
      ∃ z : (κ → P) → ℝ, (∀ c, 0 ≤ z c) ∧ IsChain (· ≤ ·) (supp z : Set (κ → P)) ∧
        (∀ s, marg z s = x s) ∧ ∀ c ∈ supp z, ∀ s, c s ∈ supp (x s) := by
  induction n with
  | zero =>
    intro x m hx hm hch hn
    have hx0 : ∀ s, x s = 0 := by
      intro s
      have : supp (x s) = ∅ := card_eq_zero.1 (Nat.le_zero.1
        ((single_le_sum (f := fun s => (supp (x s)).card) (fun _ _ => Nat.zero_le _)
          (mem_univ s)).trans hn))
      funext p
      by_contra hp
      exact notMem_empty p (this ▸ mem_supp.2 hp)
    refine ⟨0, fun _ => le_rfl, by simp [supp], fun s => ?_, by simp [supp]⟩
    funext p
    simp [marg, hx0]
  | succ n ih =>
    intro x m hx hm hch hn
    by_cases hm0 : m = 0
    · have hx0 : ∀ s, x s = 0 := fun s => funext fun p =>
        (sum_eq_zero_iff_of_nonneg fun p _ => hx s p).1 ((hm s).trans hm0) p (mem_univ p)
      refine ⟨0, fun _ => le_rfl, by simp [supp], fun s => ?_, by simp [supp]⟩
      funext p
      simp [marg, hx0]
    have hne : ∀ s, (supp (x s)).Nonempty := by
      intro s
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      refine hm0 ((hm s).symm.trans (sum_eq_zero fun p _ => ?_))
      by_contra hp
      exact notMem_empty p (h ▸ mem_supp.2 hp)
    -- the least element of each support
    have hleast : ∀ s, ∃ b ∈ supp (x s), ∀ p ∈ supp (x s), b ≤ p := by
      intro s
      obtain ⟨b, hb, hmin⟩ := (supp (x s)).exists_minimal (hne s)
      refine ⟨b, hb, fun p hp => ?_⟩
      rcases eq_or_ne b p with h | h
      · exact h.le
      rcases hch s hb hp h with h' | h'
      · exact h'
      · exact hmin hp h'
    choose b hb hbmin using hleast
    set t := univ.inf' univ_nonempty fun s => x s (b s) with ht
    obtain ⟨s₀, -, hs₀⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty fun s => x s (b s)
    have hpos : ∀ s, 0 < x s (b s) := fun s =>
      lt_of_le_of_ne (hx s _) (Ne.symm (mem_supp.1 (hb s)))
    have htpos : 0 < t := by rw [ht, hs₀]; exact hpos s₀
    have htle : ∀ s, t ≤ x s (b s) := fun s => inf'_le _ (mem_univ s)
    let x' : κ → P → ℝ := fun s p => x s p - if b s = p then t else 0
    have hx' : ∀ s p, 0 ≤ x' s p := by
      intro s p
      simp only [x']
      split_ifs with h
      · subst h; linarith [htle s]
      · linarith [hx s p]
    have hm' : ∀ s, ∑ p, x' s p = m - t := by
      intro s
      simp only [x', sum_sub_distrib, hm s, sum_ite_eq, mem_univ, ite_true]
    have hsub : ∀ s, supp (x' s) ⊆ supp (x s) := by
      intro s p hp
      rw [mem_supp] at hp ⊢
      intro h0
      simp only [x', h0, zero_sub] at hp
      split_ifs at hp with h
      · subst h; exact (hpos s).ne' h0
      · exact hp (neg_zero)
    have hs₀' : b s₀ ∉ supp (x' s₀) := by
      rw [mem_supp, not_not]
      simp only [x', ite_true, ← hs₀, ← ht, sub_self]
    have hcard : ∑ s, (supp (x' s)).card ≤ n := by
      have hlt : ∑ s, (supp (x' s)).card < ∑ s, (supp (x s)).card :=
        sum_lt_sum (fun s _ => card_le_card (hsub s))
          ⟨s₀, mem_univ _, card_lt_card ((ssubset_iff_of_subset (hsub s₀)).2
            ⟨b s₀, hb s₀, hs₀'⟩)⟩
      omega
    obtain ⟨z', hz'0, hz'ch, hz'm, hz'supp⟩ := ih x' (m - t) hx' hm'
      (fun s => (hch s).mono (by exact_mod_cast hsub s)) hcard
    refine ⟨z' + fun c => if c = b then t else 0, fun c => ?_, ?_, fun s => ?_, ?_⟩
    · simp only [Pi.add_apply]
      split_ifs <;> linarith [hz'0 c]
    · have hsupp : supp (z' + fun c => if c = b then t else 0) ⊆ insert b (supp z') := by
        intro c hc
        rw [mem_supp] at hc
        rw [mem_insert, mem_supp]
        by_contra h
        push Not at h
        simp [h.1, h.2] at hc
      refine (IsChain.insert hz'ch fun c hc _ => Or.inl fun s => ?_).mono
        (by exact_mod_cast hsupp)
      exact hbmin s _ (hsub s (hz'supp c hc s))
    · rw [marg_add, hz'm]
      funext p
      simp only [Pi.add_apply, marg_single, x']
      ring
    · intro c hc s
      by_cases hcb : c = b
      · subst hcb; exact hb s
      · have : c ∈ supp z' := by
          rw [mem_supp] at hc ⊢
          simpa [hcb] using hc
        exact hsub s (hz'supp c this s)

/-- **Every family of points of `|Δ(P)|` is the family of marginals of a point of
`|Δ(P^κ)|`.** -/
theorem exists_marg_eq [Nonempty κ] {x : κ → P → ℝ} (hx : ∀ s, x s ∈ Realization (chains P)) :
    ∃ z ∈ Realization (chains (κ → P)), ∀ s, marg z s = x s := by
  obtain ⟨z, hz0, hzch, hzm, -⟩ := exists_marg_eq_aux (∑ s, (supp (x s)).card) x 1
    (fun s => (hx s).1) (fun s => (hx s).2.1) (fun s => (hx s).2.2.2) le_rfl
  have h1 : ∑ c, z c = 1 := by
    obtain ⟨s⟩ := ‹Nonempty κ›
    rw [← sum_marg z s, hzm s]
    exact (hx s).2.1
  exact ⟨z, ⟨hz0, h1, supp_nonempty_of_sum h1, hzch⟩, hzm⟩

end TopComb.ProductChains

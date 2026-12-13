module

public import TopComb.Por.StretchedTuples
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Gaps of cyclic sets and sets that are stable on average

Section 6 of arXiv:1607.01003 calls a `k`-subset `σ` of the cycle `{1, …, n}` *`t`-stable on
average* if, with `g₁, …, g_k` the sizes of the gaps of `σ` (the runs of non-elements between
cyclically successive elements) and `g_k` the largest one, `t ≤ (g₁ + ⋯ + g_{k-1})/(k - 1) + 1`.
Since the gaps add up to `n - k`, this is `(k - 1)(t - 1) ≤ n - k - g_k`.

* `fwd a b`: the forward cyclic distance from `a` to `b` in `Fin m`; `cycArc x ℓ`: the `ℓ`
  cyclically consecutive vertices starting at `x`.
* `maxGap σ`: the largest gap, the length of the longest cyclic arc disjoint from `σ`.
* `AvgStable t σ`, `avgStableSets n k t`: the sets that are `t`-stable on average and the vertex
  family of the hypergraph `KG^r(k, n; t)`.
* `Hits U L`: every cyclic arc of `L` vertices meets `U` (so the gaps of `U` are below `L`).
* `exists_subset_hits`: a set hitting every arc of length `L` keeps a subset of any size `k`
  with the same property if `2L ≤ m + 1` and `2m < (k + 1)(L + 1)` (removal lemma, by double
  counting).
* `hits_colorful`: every class of a colorful partition of the positions `0, …, (r-1)(d+1)` hits
  every cyclic arc of `2r - 1` positions.
* `exists_avgStable_of_isColorfulTuple`: **the combinatorial lemma** for the proof of Lemma 6.4
  and Theorem 6.5 with the stretched moment curve: if `(r - 1)d > r(k - 2)`, `k ≥ 4` and
  `(k - 1)(t - 1) ≤ r(k - 3)/2`, some class of a colorful tuple in `Fin n` contains a `k`-set
  that is `t`-stable on average.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {m : ℕ}

/-! ### Cyclic distances and arcs -/

/-- The forward cyclic distance from `a` to `b` in `Fin m`. -/
def fwd (a b : Fin m) : ℕ := if a.val ≤ b.val then b.val - a.val else b.val + m - a.val

theorem fwd_lt (a b : Fin m) : fwd a b < m := by
  have := a.isLt; have := b.isLt; unfold fwd; split_ifs <;> omega

theorem fwd_self (a : Fin m) : fwd a a = 0 := by simp [fwd]

theorem fwd_pos {a b : Fin m} (h : a ≠ b) : 0 < fwd a b := by
  have := a.isLt; have := b.isLt
  have h' : a.val ≠ b.val := fun h' => h (Fin.ext h')
  unfold fwd; split_ifs <;> omega

theorem fwd_inj {a b c : Fin m} (h : fwd a b = fwd a c) : b = c := by
  have := a.isLt; have := b.isLt; have := c.isLt
  apply Fin.ext
  unfold fwd at h; split_ifs at h <;> omega

/-- The cyclic arc of the `ℓ` consecutive vertices `x, x + 1, …, x + ℓ - 1`. -/
def cycArc (x : Fin m) (ℓ : ℕ) : Finset (Fin m) := univ.filter fun y => fwd x y < ℓ

theorem mem_cycArc {x y : Fin m} {ℓ : ℕ} : y ∈ cycArc x ℓ ↔ fwd x y < ℓ := by simp [cycArc]

/-- An arc of length `ℓ ≤ m` has `ℓ` vertices (at least). -/
theorem le_card_cycArc (x : Fin m) {ℓ : ℕ} (hℓ : ℓ ≤ m) : ℓ ≤ (cycArc x ℓ).card := by
  have hx := x.isLt
  let f : ℕ → Fin m := fun i => ⟨(x.val + i) % m, Nat.mod_lt _ (by omega)⟩
  have hmod : ∀ i < m, (x.val + i) % m = if x.val + i < m then x.val + i else x.val + i - m := by
    intro i hi
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hfwd : ∀ i < ℓ, fwd x (f i) = i := by
    intro i hi
    have := hmod i (by omega)
    simp only [fwd, f, this]
    split_ifs <;> omega
  calc ℓ = (range ℓ).card := (card_range ℓ).symm
    _ ≤ (cycArc x ℓ).card := by
      refine card_le_card_of_injOn f (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · have hi' := mem_range.mp hi
        exact mem_cycArc.mpr (by rw [hfwd i hi']; exact hi')
      · have hi' := mem_range.mp hi
        have hj' := mem_range.mp hj
        rw [← hfwd i hi', ← hfwd j hj', hij]

/-- The largest gap of `σ`: the largest number of cyclically consecutive vertices outside `σ`
(the maximum `g_k` of the gap sizes in Section 6 of arXiv:1607.01003). -/
def maxGap (σ : Finset (Fin m)) : ℕ :=
  ((range (m + 1)).filter fun ℓ => ∃ x : Fin m, Disjoint (cycArc x ℓ) σ).sup id

/-- **`t`-stable on average** (Section 6 of arXiv:1607.01003): with `g_max` the largest gap of
the `k`-set `σ`, `t ≤ (n - k - g_max)/(k - 1) + 1`, written without the division as
`(k - 1)(t - 1) ≤ n - k - g_max`. -/
def AvgStable (t : ℚ) (σ : Finset (Fin m)) : Prop :=
  ((σ.card : ℚ) - 1) * (t - 1) ≤ (m : ℚ) - σ.card - maxGap σ

/-- The `k`-subsets of `{1, …, n}` that are `t`-stable on average: the vertices of the
hypergraph `KG^r(k, n; t)` of Section 6 of arXiv:1607.01003. -/
def avgStableSets (n k : ℕ) (t : ℚ) : Set (Finset (Fin n)) := {σ | σ.card = k ∧ AvgStable t σ}

/-- `U` meets every cyclic arc of `L` consecutive vertices. -/
def Hits (U : Finset (Fin m)) (L : ℕ) : Prop := ∀ x : Fin m, ∃ u ∈ U, fwd x u < L

theorem Hits.mono {U : Finset (Fin m)} {L L' : ℕ} (h : Hits U L) (hL : L ≤ L') : Hits U L' :=
  fun x => (h x).imp fun _ hu => ⟨hu.1, lt_of_lt_of_le hu.2 hL⟩

theorem Hits.mono_set {U V : Finset (Fin m)} {L : ℕ} (h : Hits U L) (hUV : U ⊆ V) : Hits V L :=
  fun x => (h x).imp fun _ hu => ⟨hUV hu.1, hu.2⟩

/-- A set meeting every arc of `L + 1` vertices has gaps of at most `L` vertices. -/
theorem maxGap_le_of_hits {σ : Finset (Fin m)} {L : ℕ} (h : Hits σ (L + 1)) : maxGap σ ≤ L := by
  refine Finset.sup_le fun ℓ hℓ => ?_
  obtain ⟨-, x, hx⟩ := mem_filter.mp hℓ
  by_contra hlt
  obtain ⟨u, hu, hxu⟩ := h x
  exact disjoint_left.mp hx (mem_cycArc.mpr (by simp only [id] at hlt; omega)) hu

/-- The largest gap of `σ` has at most `m - |σ|` vertices. -/
theorem maxGap_add_card_le (σ : Finset (Fin m)) : maxGap σ + σ.card ≤ m := by
  suffices H : ∀ ℓ ∈ (range (m + 1)).filter (fun ℓ => ∃ x : Fin m, Disjoint (cycArc x ℓ) σ),
      ℓ ≤ m - σ.card by
    have := Finset.sup_le (f := id) H
    have hσ : σ.card ≤ m := by simpa using card_le_univ σ
    unfold maxGap
    omega
  intro ℓ hℓ
  obtain ⟨hℓm, x, hx⟩ := mem_filter.mp hℓ
  have hℓm' : ℓ ≤ m := by simpa [Nat.lt_succ_iff] using hℓm
  have h1 := le_card_cycArc x hℓm'
  have h2 : (cycArc x ℓ ∪ σ).card ≤ m := by simpa using card_le_univ (cycArc x ℓ ∪ σ)
  rw [card_union_of_disjoint hx] at h2
  omega

/-! ### The removal lemma -/

/-- Two vertices `y`, `u` in an arc of length `L` starting at `x`: one follows the other within
the arc. -/
theorem fwd_side {x y u : Fin m} {L : ℕ} (hy : fwd x y < L) (hu : fwd x u < L) :
    fwd y u < L ∨ fwd u y < L := by
  have := x.isLt; have := y.isLt; have := u.isLt
  unfold fwd at *; split_ifs at * <;> omega

theorem fwd_lt_of_after {x y u v : Fin m} {L : ℕ} (hL : 2 * L ≤ m + 1) (hy : fwd x y < L)
    (hv : fwd x v < L) (hyv : fwd y v < L) (huv : fwd y u < fwd y v) : fwd x u < L := by
  have := x.isLt; have := y.isLt; have := u.isLt; have := v.isLt
  unfold fwd at *; split_ifs at * <;> omega

theorem fwd_lt_of_before {x y u v : Fin m} {L : ℕ} (hL : 2 * L ≤ m + 1) (hy : fwd x y < L)
    (hv : fwd x v < L) (hvy : fwd v y < L) (huv : fwd u y < fwd v y) : fwd x u < L := by
  have := x.isLt; have := y.isLt; have := u.isLt; have := v.isLt
  unfold fwd at *; split_ifs at * <;> omega

/-- **Removal lemma**: if `U` meets every arc of `L` vertices, `2L ≤ m + 1` and
`2m < |U|(L + 1)`, some element of `U` can be removed keeping this property. Otherwise every
`u ∈ U` has an arc `A_u` of length `L` with `A_u ∩ U = {u}`; a vertex of `U` lies in at most one
of them and every other vertex in at most two, so `|U| L ≤ |U| + 2(m - |U|)`. -/
theorem exists_erase_hits {L : ℕ} {U : Finset (Fin m)} (hU : Hits U L) (hL : 2 * L ≤ m + 1)
    (hcard : 2 * m < U.card * (L + 1)) : ∃ u ∈ U, Hits (U.erase u) L := by
  classical
  by_contra hno
  push Not at hno
  have hx : ∀ u ∈ U, ∃ x : Fin m, ∀ v ∈ U, fwd x v < L → v = u := by
    intro u hu
    have := hno u hu
    simp only [Hits, not_forall, not_exists, not_and, not_lt] at this
    obtain ⟨x, hx⟩ := this
    refine ⟨x, fun v hv hvx => ?_⟩
    by_contra hvu
    exact absurd (hx v (mem_erase.mpr ⟨hvu, hv⟩)) (not_le.mpr hvx)
  choose! x hxU using hx
  have hxu : ∀ u ∈ U, fwd (x u) u < L := by
    intro u hu
    obtain ⟨v, hv, hvx⟩ := hU (x u)
    obtain rfl := hxU u hu v hv hvx
    exact hvx
  have hLm : L ≤ m := by omega
  -- Double counting.
  have hsum : ∑ u ∈ U, (cycArc (x u) L).card =
      ∑ y : Fin m, (U.filter fun u => fwd (x u) y < L).card := by
    simp only [cycArc, card_filter]
    rw [sum_comm]
  have hlow : U.card * L ≤ ∑ u ∈ U, (cycArc (x u) L).card := by
    calc U.card * L = ∑ _u ∈ U, L := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun u _ => le_card_cycArc (x u) hLm
  have hpoint : ∀ y : Fin m,
      (U.filter fun u => fwd (x u) y < L).card ≤ if y ∈ U then 1 else 2 := by
    intro y
    split_ifs with hyU
    · refine card_le_one.mpr fun a ha b hb => ?_
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      rw [← hxU a ha'.1 y hyU ha'.2, ← hxU b hb'.1 y hyU hb'.2]
    · by_contra hlt
      push Not at hlt
      obtain ⟨a, b, e, ha, hb, he, hab, hae, hbe⟩ := two_lt_card_iff.mp hlt
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      have he' := mem_filter.mp he
      -- two distinct elements on the same side of `y` give a contradiction
      have hpair : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → fwd (x u) y < L → fwd (x v) y < L →
          (fwd y u < L ∧ fwd y v < L) ∨ (fwd u y < L ∧ fwd v y < L) → False := by
        intro u hu v hv huv hyu hyv hside
        rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases lt_or_gt_of_ne (fun h => huv (fwd_inj h)) with hlt | hgt
          · exact huv (hxU v hv u hu (fwd_lt_of_after hL hyv (hxu v hv) h2 hlt))
          · exact huv.symm (hxU u hu v hv (fwd_lt_of_after hL hyu (hxu u hu) h1 hgt))
        · have hne : fwd u y ≠ fwd v y := by
            intro h
            have := y.isLt; have := u.isLt; have := v.isLt
            apply huv; apply Fin.ext; unfold fwd at h; split_ifs at h <;> omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact huv (hxU v hv u hu (fwd_lt_of_before hL hyv (hxu v hv) h2 hlt))
          · exact huv.symm (hxU u hu v hv (fwd_lt_of_before hL hyu (hxu u hu) h1 hgt))
      have sa := fwd_side ha'.2 (hxu a ha'.1)
      have sb := fwd_side hb'.2 (hxu b hb'.1)
      have se := fwd_side he'.2 (hxu e he'.1)
      rcases sa with sa | sa <;> rcases sb with sb | sb <;> rcases se with se | se
      · exact hpair a ha'.1 b hb'.1 hab ha'.2 hb'.2 (Or.inl ⟨sa, sb⟩)
      · exact hpair a ha'.1 b hb'.1 hab ha'.2 hb'.2 (Or.inl ⟨sa, sb⟩)
      · exact hpair a ha'.1 e he'.1 hae ha'.2 he'.2 (Or.inl ⟨sa, se⟩)
      · exact hpair b hb'.1 e he'.1 hbe hb'.2 he'.2 (Or.inr ⟨sb, se⟩)
      · exact hpair b hb'.1 e he'.1 hbe hb'.2 he'.2 (Or.inl ⟨sb, se⟩)
      · exact hpair a ha'.1 e he'.1 hae ha'.2 he'.2 (Or.inr ⟨sa, se⟩)
      · exact hpair a ha'.1 b hb'.1 hab ha'.2 hb'.2 (Or.inr ⟨sa, sb⟩)
      · exact hpair a ha'.1 b hb'.1 hab ha'.2 hb'.2 (Or.inr ⟨sa, sb⟩)
  have hup : ∑ y : Fin m, (U.filter fun u => fwd (x u) y < L).card + U.card ≤ 2 * m := by
    have h1 : ∑ y : Fin m, (U.filter fun u => fwd (x u) y < L).card ≤
        ∑ y : Fin m, (if y ∈ U then 1 else 2) := sum_le_sum fun y _ => hpoint y
    have h2 : ∑ y : Fin m, (if y ∈ U then 1 else 2) + ∑ y : Fin m, (if y ∈ U then 1 else 0) =
        2 * m := by
      rw [← sum_add_distrib]
      calc ∑ y : Fin m, ((if y ∈ U then 1 else 2) + if y ∈ U then 1 else 0)
          = ∑ _y : Fin m, 2 := sum_congr rfl fun y _ => by split_ifs <;> rfl
        _ = 2 * m := by simp [mul_comm]
    have h3 : ∑ y : Fin m, (if y ∈ U then 1 else 0) = U.card := by
      rw [sum_boole]
      simp
    omega
  have := Nat.mul_add U.card L 1
  omega

/-- Iterated removal: a set meeting every arc of `L` vertices has subsets of every size
`k ≤ |U|` with the same property, if `2L ≤ m + 1` and `2m < (k + 1)(L + 1)`. -/
theorem exists_subset_hits {L k : ℕ} (hL : 2 * L ≤ m + 1) (hk : 2 * m < (k + 1) * (L + 1)) :
    ∀ U : Finset (Fin m), Hits U L → k ≤ U.card → ∃ τ ⊆ U, τ.card = k ∧ Hits τ L := by
  suffices H : ∀ i, ∀ U : Finset (Fin m), U.card = k + i → Hits U L →
      ∃ τ ⊆ U, τ.card = k ∧ Hits τ L by
    intro U hU hkU
    exact H (U.card - k) U (by omega) hU
  intro i
  induction i with
  | zero => exact fun U hc hU => ⟨U, subset_rfl, hc, hU⟩
  | succ i ih =>
    intro U hc hU
    have hcard : 2 * m < U.card * (L + 1) :=
      lt_of_lt_of_le hk (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨u, hu, hU'⟩ := exists_erase_hits hU hL hcard
    obtain ⟨τ, hτ, hτc, hτH⟩ := ih (U.erase u) (by rw [card_erase_of_mem hu]; omega) hU'
    exact ⟨τ, hτ.trans (erase_subset u U), hτc, hτH⟩

/-! ### Transport along an order embedding -/

theorem sub_le_sub_orderEmb {P n : ℕ} (e : Fin P ↪o Fin n) {a b : Fin P} (hab : a ≤ b) :
    b.val - a.val ≤ (e b).val - (e a).val := by
  have h := card_le_card (show (Icc a b).map e.toEmbedding ⊆ Icc (e a) (e b) by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    obtain ⟨h1, h2⟩ := mem_Icc.mp hz
    exact mem_Icc.mpr ⟨e.monotone h1, e.monotone h2⟩)
  rw [card_map, Fin.card_Icc, Fin.card_Icc] at h
  have := e.monotone hab
  have : (e a).val ≤ (e b).val := this
  omega

/-- Forward distances grow by at most `n - P` along an order embedding `Fin P ↪o Fin n`. -/
theorem fwd_orderEmb_le {P n : ℕ} (e : Fin P ↪o Fin n) (a b : Fin P) :
    fwd (e a) (e b) ≤ fwd a b + (n - P) := by
  have hP : 0 < P := Fin.pos a
  have F1 : ∀ x : Fin P, x.val ≤ (e x).val := fun x => by
    have := sub_le_sub_orderEmb e (show (⟨0, hP⟩ : Fin P) ≤ x from Fin.le_def.mpr (Nat.zero_le _))
    simp only at this
    omega
  have F2 : ∀ x : Fin P, (e x).val + (P - 1 - x.val) + 1 ≤ n := fun x => by
    have hx := x.isLt
    have hxl : x ≤ (⟨P - 1, by omega⟩ : Fin P) := Fin.le_def.mpr (by simp only; omega)
    have := sub_le_sub_orderEmb e hxl
    have := (e ⟨P - 1, by omega⟩).isLt
    have := e.monotone hxl
    simp only [Fin.le_def] at *
    omega
  have h1 := F1 a; have h2 := F1 b; have h3 := F2 a; have h4 := F2 b
  have := a.isLt; have := b.isLt
  rcases le_total a b with hab | hab
  · have h := sub_le_sub_orderEmb e hab
    have hab' : a.val ≤ b.val := hab
    have heab : (e a).val ≤ (e b).val := e.monotone hab
    unfold fwd
    split_ifs
    omega
  · rcases hab.lt_or_eq with hlt | heq
    · have h := sub_le_sub_orderEmb e hab
      have hab' : b.val < a.val := hlt
      have heab : (e b).val < (e a).val := e.strictMono hlt
      unfold fwd
      split_ifs <;> omega
    · subst heq
      rw [fwd_self, fwd_self]
      omega

/-- In a set with at least two elements that meets every arc of `L` vertices, every element has
another one at forward distance at most `L`. -/
theorem Hits.exists_fwd_le {τ : Finset (Fin m)} {L : ℕ} (h : Hits τ L) (hτ : 2 ≤ τ.card)
    {a : Fin m} (ha : a ∈ τ) : ∃ b ∈ τ, b ≠ a ∧ fwd a b ≤ L := by
  have hm := a.isLt
  let x : Fin m := ⟨if a.val + 1 < m then a.val + 1 else 0, by split_ifs <;> omega⟩
  obtain ⟨b, hb, hxb⟩ := h x
  by_cases hba : b = a
  · subst hba
    have hxa : fwd x b = m - 1 := by
      simp only [fwd, x]; split_ifs <;> omega
    obtain ⟨b', hb', hb'a⟩ := exists_mem_ne (by omega : 1 < τ.card) b
    exact ⟨b', hb', hb'a, by have := fwd_lt b b'; omega⟩
  · refine ⟨b, hb, hba, ?_⟩
    have hba' : b.val ≠ a.val := fun h' => hba (Fin.ext h')
    have := b.isLt
    simp only [fwd, x] at hxb ⊢
    split_ifs at hxb ⊢ <;> omega

/-- Conversely, if every element of a nonempty set has another one at forward distance at most
`L`, the set meets every arc of `L` vertices. -/
theorem hits_of_forall_fwd_le {σ : Finset (Fin m)} {L : ℕ} (hσ : σ.Nonempty)
    (h : ∀ a ∈ σ, ∃ b ∈ σ, b ≠ a ∧ fwd a b ≤ L) : Hits σ L := by
  intro x
  obtain ⟨a, ha, hmin⟩ := exists_min_image σ (fun a => fwd a x) hσ
  by_cases hax : a = x
  · subst hax
    obtain ⟨b, -, hba, hab⟩ := h a ha
    have := fwd_pos (Ne.symm hba)
    exact ⟨a, ha, by rw [fwd_self]; omega⟩
  · obtain ⟨b, hb, hba, hab⟩ := h a ha
    have hmb := hmin b hb
    have := a.isLt; have := b.isLt; have := x.isLt
    have hba' : b.val ≠ a.val := fun h' => hba (Fin.ext h')
    have hax' : a.val ≠ x.val := fun h' => hax (Fin.ext h')
    refine ⟨b, hb, ?_⟩
    unfold fwd at *
    split_ifs at * <;> omega

/-- Meeting every arc passes along an order embedding `Fin P ↪o Fin n`, with arcs longer by
`n - P`. -/
theorem Hits.map_orderEmb {P n : ℕ} (e : Fin P ↪o Fin n) {τ : Finset (Fin P)} {L : ℕ}
    (h : Hits τ L) (hτ : 2 ≤ τ.card) : Hits (τ.map e.toEmbedding) (L + (n - P)) := by
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < τ.card)
  refine hits_of_forall_fwd_le ⟨e a₀, mem_map_of_mem _ ha₀⟩ fun a' ha' => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.mp ha'
  obtain ⟨b, hb, hba, hab⟩ := h.exists_fwd_le hτ ha
  refine ⟨e b, mem_map_of_mem _ hb, fun h' => hba (e.injective h'), ?_⟩
  have := fwd_orderEmb_le e a b
  simp only [RelEmbedding.coe_toEmbedding]
  omega

/-! ### Colorful partitions -/

/-- Every class of a colorful partition of the positions `0, …, (r - 1)(d + 1)` meets every
cyclic arc of `2r - 1` positions: such an arc contains a whole window. -/
theorem hits_colorful {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r} (hc : Colorful r d c) (j : Fin r) :
    Hits (univ.filter fun p => c p = j) (2 * r - 1) := by
  intro x
  have hP : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := by ring
  have hx := x.isLt
  by_cases hxd : x.val ≤ (r - 1) * d
  · set w := (x.val + r - 2) / (r - 1) with hw
    have h1 := Nat.div_add_mod (x.val + r - 2) (r - 1)
    have h2 := Nat.mod_lt (x.val + r - 2) (show 0 < r - 1 by omega)
    rw [← hw] at h1
    have hwd : w < d + 1 := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left (r - 1) h
      omega
    obtain ⟨i, hi⟩ := (hc ⟨w, hwd⟩).2 j
    refine ⟨⟨(r - 1) * w + i, window_lt hwd i.2⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
    have := i.isLt
    simp only [fwd]
    split_ifs <;> omega
  · obtain ⟨i, hi⟩ := (hc ⟨0, by omega⟩).2 j
    refine ⟨⟨(r - 1) * 0 + i, window_lt (by omega) i.2⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
    have := i.isLt
    have : r - 1 ≤ (r - 1) * d := Nat.le_mul_of_pos_right _ hd
    simp only [fwd, Nat.mul_zero, Nat.zero_add]
    split_ifs <;> omega

theorem arith_key {r k P c : ℤ} (hr : 3 ≤ r) (hk : 4 ≤ k) (hP : r * (k - 3) + 2 * r + 1 ≤ P)
    (hc : 2 * c ≤ r * (k - 3) + 1) : 2 * P < (k + 1) * (P + 2 - k - c) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ k - 1)
      (by linarith : (0 : ℤ) ≤ P - (r * (k - 3) + 2 * r + 1)),
    mul_nonneg (by linarith : (0 : ℤ) ≤ r - 3) (by nlinarith : (0 : ℤ) ≤ k ^ 2 - 2 * k + 5),
    mul_nonneg (by linarith : (0 : ℤ) ≤ k + 1) (by linarith : (0 : ℤ) ≤ r * (k - 3) + 1 - 2 * c),
    mul_nonneg (by linarith : (0 : ℤ) ≤ k) (by linarith : (0 : ℤ) ≤ k - 3)]

theorem arith_key_two {k A : ℤ} (hk : 4 ≤ k) (hA : 1 ≤ A) :
    2 * (2 * (k - 1) + A) < (k + 1) * (A + 3) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ k - 1) (by linarith : (0 : ℤ) ≤ A - 1)]

/-- The parameters of the combinatorial lemma: the arc length `L` and the bounds it needs. -/
theorem arith_bounds {r d k : ℕ} (hr : 2 ≤ r) (hk : 4 ≤ k) (hd : r * (k - 2) < (r - 1) * d) :
    let P := (r - 1) * (d + 1) + 1
    let L := P - k + 1 - (r * (k - 3) + 1) / 2
    k + (r * (k - 3) + 1) / 2 ≤ P + 1 ∧ 2 * r - 1 ≤ min L ((P + 1) / 2) ∧
      2 * P < (k + 1) * (min L ((P + 1) / 2) + 1) ∧ r * (k - 1) < P := by
  intro P L
  have hk2 : r * (k - 2) = r * (k - 3) + r := by
    rw [show k - 2 = (k - 3) + 1 by omega, Nat.mul_succ]
  have hk1 : r * (k - 1) = r * (k - 3) + 2 * r := by
    rw [show k - 1 = (k - 3) + 2 by omega, Nat.mul_add]; ring
  have hPD : P = (r - 1) * d + r := by
    simp only [P]
    rw [Nat.mul_succ]
    omega
  have ha2 : 2 * (k - 3) ≤ r * (k - 3) := Nat.mul_le_mul_right _ hr
  have ha1 : r ≤ r * (k - 3) := Nat.le_mul_of_pos_right _ (by omega)
  have hd3 : 3 * (r - 1) ≤ (r - 1) * d := by
    by_contra h
    push Not at h
    have hd2 : d ≤ 2 := by
      by_contra h'
      push Not at h'
      have := Nat.mul_le_mul_left (r - 1) h'
      omega
    have := Nat.mul_le_mul_left (r - 1) hd2
    omega
  have hr3 : 3 ≤ r → 3 * (k - 3) ≤ r * (k - 3) := fun h => Nat.mul_le_mul_right _ h
  have hr2 : r = 2 → r * (k - 3) = 2 * (k - 3) := fun h => by rw [h]
  set a := r * (k - 3) with ha
  set c := (a + 1) / 2 with hc
  have hc1 : a ≤ 2 * c := by omega
  have hc2 : 2 * c ≤ a + 1 := by omega
  have hLge : 2 * r - 1 ≤ L := by
    simp only [L]
    rcases Nat.lt_or_ge r 3 with h | h
    · have := hr2 (by omega); omega
    · have := hr3 h; omega
  refine ⟨by omega, le_min hLge (by omega), ?_, by omega⟩
  rcases le_total L ((P + 1) / 2) with h | h
  · rw [min_eq_left h]
    have hLeq : L + k + c = P + 1 := by simp only [L]; omega
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · have hr' : r = 2 := by omega
      have ha' := hr2 hr'
      -- `P = 2(k - 1) + A` and `L + 1 = A + 3`
      obtain ⟨A, hA⟩ : ∃ A, P = 2 * (k - 1) + A + 1 := ⟨P - 2 * (k - 1) - 1, by subst hr'; omega⟩
      have hL3 : L + 1 = (A + 1) + 3 := by subst hr'; omega
      rw [hL3, hA]
      have := arith_key_two (k := (k : ℤ)) (A := ((A + 1 : ℕ) : ℤ)) (by exact_mod_cast hk)
        (by push_cast; omega)
      have hk1' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
      zify
      rw [hk1']
      push_cast at this ⊢
      linarith
    · have hkey := arith_key (r := (r : ℤ)) (k := (k : ℤ)) (P := (P : ℤ)) (c := (c : ℤ))
        (by exact_mod_cast h3) (by exact_mod_cast hk)
        (by
          have h1 : (((r * (k - 3)) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - 3) := by
            push_cast [Nat.cast_sub (by omega : 3 ≤ k)]; ring
          have h2 : a + 2 * r + 1 ≤ P := by omega
          have h2' : ((a : ℕ) : ℤ) + 2 * r + 1 ≤ P := by exact_mod_cast h2
          rw [ha, h1] at h2'
          linarith)
        (by
          have h1 : (((r * (k - 3)) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - 3) := by
            push_cast [Nat.cast_sub (by omega : 3 ≤ k)]; ring
          have h2' : 2 * (c : ℤ) ≤ ((a : ℕ) : ℤ) + 1 := by exact_mod_cast hc2
          rw [ha, h1] at h2'
          linarith)
      have hL' : ((L : ℕ) : ℤ) + 1 = (P : ℤ) + 2 - k - c := by
        have : ((L + k + c : ℕ) : ℤ) = ((P + 1 : ℕ) : ℤ) := by rw [hLeq]
        push_cast at this
        linarith
      zify
      rw [hL']
      exact hkey
  · rw [min_eq_right h]
    have h5 : 5 * ((P + 1) / 2 + 1) ≤ (k + 1) * ((P + 1) / 2 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The combinatorial lemma, on positions**: if `(r - 1)d > r(k - 2)` and `k ≥ 4`, some class
of a colorful partition of the positions `0, …, (r - 1)(d + 1)` has a `k`-subset meeting every
cyclic arc of `L = P - k + 1 - ⌈r(k - 3)/2⌉` positions, `P = (r - 1)(d + 1) + 1`. -/
theorem exists_hits_class {r d k : ℕ} (hr : 2 ≤ r) (hk : 4 ≤ k) (hd : r * (k - 2) < (r - 1) * d)
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r} (hc : Colorful r d c) :
    ∃ j : Fin r, ∃ τ ⊆ univ.filter (fun p => c p = j), τ.card = k ∧
      Hits τ ((r - 1) * (d + 1) + 1 - k + 1 - (r * (k - 3) + 1) / 2) := by
  obtain ⟨-, hL0, hkL, hP⟩ := arith_bounds hr hk hd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hd
    · exact h
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := k - 1) c
    (by simp only [Fintype.card_fin]; exact hP)
  have hH := (hits_colorful hr hd1 hc j).mono hL0
  have h2 := min_le_right ((r - 1) * (d + 1) + 1 - k + 1 - (r * (k - 3) + 1) / 2)
    (((r - 1) * (d + 1) + 1 + 1) / 2)
  obtain ⟨τ, hτ, hτc, hτH⟩ := exists_subset_hits (by omega) hkL _ hH (by omega)
  exact ⟨j, τ, hτ, hτc, hτH.mono (min_le_left _ _)⟩

/-- **The combinatorial lemma** for Lemma 6.4 and Theorem 6.5 of arXiv:1607.01003 on the
stretched moment curve: if `(r - 1)d > r(k - 2)`, `k ≥ 4` and `(k - 1)(t - 1) ≤ r(k - 3)/2`, then
some class of a colorful `r`-tuple in `Fin n` contains a `k`-set that is `t`-stable on average. -/
theorem exists_avgStable_of_isColorfulTuple {r d k n : ℕ} (hr : 2 ≤ r) (hk : 4 ≤ k)
    (hd : r * (k - 2) < (r - 1) * d) {S : Fin r → Finset (Fin n)} (hS : IsColorfulTuple r d S)
    {t : ℚ} (ht : ((k : ℚ) - 1) * (t - 1) ≤ (r : ℚ) * (k - 3) / 2) :
    ∃ j, ∃ τ ⊆ S j, τ.card = k ∧ AvgStable t τ := by
  obtain ⟨e, c, hc, hSj⟩ := hS
  obtain ⟨h0, hL0, -, -⟩ := arith_bounds hr hk hd
  obtain ⟨j, τ, hτ, hτc, hτH⟩ := exists_hits_class hr hk hd hc
  have hPn : (r - 1) * (d + 1) + 1 ≤ n := by simpa using Fintype.card_le_of_embedding e.toEmbedding
  have hLpos := hL0.trans (min_le_left _ _)
  refine ⟨j, τ.map e.toEmbedding, ?_, by rw [card_map, hτc], ?_⟩
  · rw [hSj j]
    exact map_subset_map.mpr fun p hp => by simpa using hτ hp
  · have hmap := hτH.map_orderEmb e (by omega)
    have hgap := maxGap_le_of_hits (hmap.mono (L' := (((r - 1) * (d + 1) + 1 - k + 1 -
      (r * (k - 3) + 1) / 2) + (n - ((r - 1) * (d + 1) + 1)) - 1) + 1) (by omega))
    have hnat : maxGap (τ.map e.toEmbedding) + k + (r * (k - 3) + 1) / 2 ≤ n := by omega
    have hq : ((maxGap (τ.map e.toEmbedding) : ℕ) : ℚ) + k + (((r * (k - 3) + 1) / 2 : ℕ) : ℚ)
        ≤ n := by exact_mod_cast hnat
    have hcc2 : r * (k - 3) ≤ 2 * ((r * (k - 3) + 1) / 2) := by omega
    have hcc2' : (r : ℚ) * ((k : ℚ) - 3) ≤ 2 * (((r * (k - 3) + 1) / 2 : ℕ) : ℚ) := by
      have := (Nat.cast_le (α := ℚ)).mpr hcc2
      push_cast [Nat.cast_sub (by omega : 3 ≤ k)] at this
      linarith
    unfold AvgStable
    rw [card_map, hτc]
    linarith

end IntersectionPatterns

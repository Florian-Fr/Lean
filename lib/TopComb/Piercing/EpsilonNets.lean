module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SetFamily.Shatter
public import TopComb.Piercing.RandomFunctions

@[expose] public section

/-!
# ε-nets for set systems of bounded VC dimension

Let `𝒜` be a family of subsets of a finite set `α`. An *ε-net* for `𝒜` is a subset of `α` that meets
every member of `𝒜` with at least `ε |α|` elements. By a theorem of D. Haussler and E. Welzl there
are ε-nets whose size depends only on `ε` and the Vapnik–Chervonenkis dimension of `𝒜`.

* `TopComb.Piercing.exists_epsNet_of_lt`: the combinatorial form: there is an ε-net with at most `s`
  elements if `ε s ≥ 8` and `2 ∑_{i ≤ d} C(2 s, i) < 2^(ε s / 2)`.
* `TopComb.Piercing.exists_epsNet`: **the theorem of Haussler and Welzl**: for VC dimension at most
  `d ≥ 1` and `0 < ε ≤ 1` there is an ε-net with at most `⌈(8 d / ε) log₂ (8 d / ε)⌉` elements.
* `TopComb.Piercing.exists_epsNet_of_not_shatters`: the theorem for a family of subsets of an
  arbitrary set and a finite set `X` of points in it, none of whose subsets of `d + 1` elements is
  shattered.

The nets consist of points of the given set, in contrast to the weak ε-nets for convex sets in
`TopComb.Piercing.WeakNets`; the family of the convex sets has infinite VC dimension.

## The proof

Choose `s` random points `x` and `s` further random points `y`. If `x` is with probability one not
an ε-net, then with probability at least `1 / 2` some `S ∈ 𝒜` is missed by `x` and contains at least
`ε s / 2` of the points `y`. Now exchange `x i` and `y i` for a random set of indices `i`. For given
`x`, `y` and `S` the probability that all the points in `S` end up on the side of `y` is at most
`2^(-ε s / 2)`, and by the lemma of Sauer and Shelah only `∑_{i ≤ d} C(2 s, i)` intersections of
members of `𝒜` with the `2 s` points occur.

## References

* D. Haussler, E. Welzl, *ε-nets and simplex range queries*, Discrete Comput. Geom. 2 (1987),
  127–151.
* V. N. Vapnik, A. Ya. Chervonenkis, *On the uniform convergence of relative frequencies of events
  to their probabilities*, Theory Probab. Appl. 16 (1971), 264–280.
-/

noncomputable section

open Finset

namespace TopComb.Piercing

section Traces

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

/-- The traces of a family of sets on a sequence of points, as sets of indices. -/
def traces (𝒜 : Finset (Finset α)) (z : β → α) : Finset (Finset β) :=
  𝒜.image fun S => ({b | z b ∈ S} : Finset β)

/-- The VC dimension of the traces is at most the VC dimension of the family. -/
theorem vcDim_traces_le (𝒜 : Finset (Finset α)) (z : β → α) : (traces 𝒜 z).vcDim ≤ 𝒜.vcDim := by
  refine Finset.sup_le fun T hT => ?_
  have hT := mem_shatterer.1 hT
  have key (T' : Finset β) (h : T' ⊆ T) : ∃ S ∈ 𝒜, ∀ b ∈ T, z b ∈ S ↔ b ∈ T' := by
    obtain ⟨u, hu, hTu⟩ := hT h
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hu
    refine ⟨S, hS, fun b hb => ?_⟩
    rw [← hTu]
    simp [hb]
  have hinj : Set.InjOn z T := fun b hb b' hb' hbb => by
    obtain ⟨S, -, hS⟩ := key {b} (singleton_subset_iff.2 hb)
    have h1 := (hS b hb).2 (mem_singleton_self b)
    rw [hbb] at h1
    exact (mem_singleton.1 ((hS b' hb').1 h1)).symm
  rw [← card_image_of_injOn hinj]
  refine Shatters.card_le_vcDim fun t ht => ?_
  obtain ⟨S, hS, h⟩ := key {b ∈ T | z b ∈ t} (filter_subset _ _)
  refine ⟨S, hS, ?_⟩
  ext a
  rw [mem_inter]
  constructor
  · rintro ⟨ha, haS⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    exact (mem_filter.1 ((h b hb).1 haS)).2
  · intro ha
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (ht ha)
    exact ⟨mem_image_of_mem z hb, (h b hb).2 (mem_filter.2 ⟨hb, ha⟩)⟩

/-- **The number of traces** is bounded by the lemma of Sauer and Shelah. -/
theorem card_traces_le {𝒜 : Finset (Finset α)} {d : ℕ} (h : 𝒜.vcDim ≤ d) (z : β → α) :
    #(traces 𝒜 z) ≤ ∑ i ∈ Iic d, (Fintype.card β).choose i :=
  (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans
    (sum_le_sum_of_subset (Iic_subset_Iic.2 ((vcDim_traces_le 𝒜 z).trans h))))

end Traces

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The pairs `ω i`, exchanged for the indices with `σ i = true`. -/
private def swapPairs {ι : Type*} (σ : ι → Bool) (ω : ι → α × α) (i : ι) : α × α :=
  if σ i then (ω i).swap else ω i

omit [Fintype α] [DecidableEq α] in
private theorem swapPairs_swapPairs {ι : Type*} (σ : ι → Bool) (ω : ι → α × α) :
    swapPairs σ (swapPairs σ ω) = ω := by
  funext i
  unfold swapPairs
  split_ifs <;> simp

omit [Fintype α] in
/-- **Exchange of pairs.** For given pairs `ω i` and a set `S`, the number of exchanges for which
`S` contains none of the first and at least `k` of the second elements is at most `2^(-k)` times the
number of all exchanges. -/
private theorem card_filter_swapPairs_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → α × α)
    (S : Finset α) (k : ℕ) :
    #{σ : ι → Bool | (∀ i, (swapPairs σ ω i).1 ∉ S) ∧ k ≤ #{i | (swapPairs σ ω i).2 ∈ S}} * 2 ^ k ≤
      Fintype.card (ι → Bool) := by
  set A : Finset (ι → Bool) :=
    {σ | (∀ i, (swapPairs σ ω i).1 ∉ S) ∧ k ≤ #{i | (swapPairs σ ω i).2 ∈ S}} with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨σ₀, hσ₀⟩
  · simp [h0]
  -- the indices with an element of `S`; all exchanges in `A` agree there
  set T : Finset ι := {i | (swapPairs σ₀ ω i).2 ∈ S} with hT
  obtain ⟨h1, h2⟩ := (mem_filter.1 hσ₀).2
  have hsub : A ⊆ ({σ | ∀ i ∈ T, σ i = σ₀ i} : Finset (ι → Bool)) := by
    intro σ hσ
    refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
    have h3 := (mem_filter.1 hσ).2.1 i
    have h4 := (mem_filter.1 hi).2
    have h5 := h1 i
    unfold swapPairs at h3 h4 h5
    cases hs : σ i <;> cases hs0 : σ₀ i <;> simp_all
  calc #A * 2 ^ k ≤ #{σ : ι → Bool | ∀ i ∈ T, σ i = σ₀ i} * Fintype.card Bool ^ #T := by
        rw [Fintype.card_bool]
        exact Nat.mul_le_mul (card_le_card hsub) (Nat.pow_le_pow_right two_pos h2)
    _ = _ := card_filter_eqOn_mul_pow T σ₀

/-- **ε-nets from a bound for the number of traces.** Let `𝒜` be a family of subsets of a finite
nonempty set `α` with VC dimension at most `d`. If `ε s ≥ 8`, `k ≥ ε s / 2` and
`2 ∑_{i ≤ d} C(2 s, i) < 2^k` for `k = ⌈ε s / 2⌉`, then there are `s` points that meet all members
of `𝒜` with at least `ε |α|` elements. -/
theorem exists_epsNet_of_lt [Nonempty α] {𝒜 : Finset (Finset α)} {d s : ℕ} (h𝒜 : 𝒜.vcDim ≤ d)
    {ε : ℝ} (hs : 8 ≤ ε * s)
    (h : 2 * ∑ i ∈ Iic d, (2 * s).choose i < 2 ^ ⌈ε * s / 2⌉₊) :
    ∃ x : Fin s → α, ∀ S ∈ 𝒜, ε * Fintype.card α ≤ #S → ∃ i, x i ∈ S := by
  by_contra! hcon
  set k := ⌈ε * s / 2⌉₊ with hk
  set Φ := ∑ i ∈ Iic d, (2 * s).choose i with hΦ
  let W := Fin s → α
  have hW : 0 < Fintype.card W := Fintype.card_pos
  -- pairs of sequences for which a member of `𝒜` misses the first and is hit by the second
  let P (ω : Fin s → α × α) (S : Finset α) : Prop :=
    (∀ i, (ω i).1 ∉ S) ∧ k ≤ #{i | (ω i).2 ∈ S}
  let B : Finset (Fin s → α × α) := {ω | ∃ S ∈ 𝒜, P ω S}
  have hΩ : Fintype.card (Fin s → α × α) = Fintype.card W * Fintype.card W := by
    simp [W, mul_pow]
  -- the first estimate
  have h1 : Fintype.card W * Fintype.card W ≤ 2 * #B := by
    have h2 (x : W) : Fintype.card W ≤ 2 * #{y : W | (fun i => (x i, y i)) ∈ B} := by
      obtain ⟨S, hS, hSε, hxS⟩ := hcon x
      have h3 : 2 * #{y : W | (#{i | y i ∈ S} : ℝ) < ε * Fintype.card (Fin s) / 2} ≤
          Fintype.card W := card_filter_lt_mul_le (ι := Fin s) S hSε (by simpa using hs)
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset W))
        (fun y => (#{i | y i ∈ S} : ℝ) < ε * Fintype.card (Fin s) / 2)
      rw [card_univ] at h4
      have h5 : #{y : W | ¬ (#{i | y i ∈ S} : ℝ) < ε * Fintype.card (Fin s) / 2} ≤
          #{y : W | (fun i => (x i, y i)) ∈ B} := by
        refine card_le_card fun y hy => ?_
        refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, S, hS, hxS, ?_⟩⟩
        have := not_lt.1 (mem_filter.1 hy).2
        rw [Fintype.card_fin] at this
        exact Nat.ceil_le.2 this
      omega
    calc Fintype.card W * Fintype.card W = ∑ _x : W, Fintype.card W := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ x : W, 2 * #{y : W | (fun i => (x i, y i)) ∈ B} := sum_le_sum fun x _ => h2 x
      _ = 2 * #{q : W × W | (fun i => (q.1 i, q.2 i)) ∈ B} := by
          rw [← mul_sum]
          simp_rw [card_filter]
          rw [Fintype.sum_prod_type]
      _ ≤ 2 * #B := by
          refine Nat.mul_le_mul_left 2 (card_le_card_of_injOn (fun q : W × W => fun i =>
            (q.1 i, q.2 i)) (fun q hq => (mem_filter.1 hq).2) fun q _ q' _ hq => ?_)
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · exact congrArg Prod.fst (congrFun hq i)
          · exact congrArg Prod.snd (congrFun hq i)
  -- the second estimate
  have h2 : #B * 2 ^ k ≤ Fintype.card W * Fintype.card W * Φ := by
    let R := Fin s → Bool
    have hR : 0 < Fintype.card R := Fintype.card_pos
    have h3 (ω : Fin s → α × α) : #{σ : R | swapPairs σ ω ∈ B} * 2 ^ k ≤ Φ * Fintype.card R := by
      let z : Fin s × Bool → α := fun q => if q.2 then (ω q.1).2 else (ω q.1).1
      have hz : #(traces 𝒜 z) ≤ Φ := by
        refine (card_traces_le h𝒜 z).trans_eq ?_
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm s]
      -- representatives of the traces
      have hrep (t) (ht : t ∈ traces 𝒜 z) : ∃ S ∈ 𝒜, ({b | z b ∈ S} : Finset _) = t :=
        mem_image.1 ht
      choose! g hg hgt using hrep
      have hsub : ({σ : R | swapPairs σ ω ∈ B} : Finset R) ⊆ (traces 𝒜 z).biUnion fun t =>
          {σ : R | P (swapPairs σ ω) (g t)} := by
        intro σ hσ
        obtain ⟨S, hS, hPS⟩ := (mem_filter.1 (mem_filter.1 hσ).2).2
        have ht : ({b | z b ∈ S} : Finset _) ∈ traces 𝒜 z := mem_image.2 ⟨S, hS, rfl⟩
        refine mem_biUnion.2 ⟨_, ht, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have h4 (b) : z b ∈ g {b | z b ∈ S} ↔ z b ∈ S := by
          simpa using Finset.ext_iff.1 (hgt _ ht) b
        have h5 (i) : (swapPairs σ ω i).1 = z (i, σ i) ∧ (swapPairs σ ω i).2 = z (i, !σ i) := by
          unfold swapPairs
          cases σ i <;> simp [z]
        refine ⟨fun i => ?_, ?_⟩
        · rw [(h5 i).1, h4, ← (h5 i).1]
          exact hPS.1 i
        · refine hPS.2.trans (le_of_eq ?_)
          congr 1
          ext i
          simp only [mem_filter, mem_univ, true_and]
          rw [(h5 i).2, h4]
      calc #{σ : R | swapPairs σ ω ∈ B} * 2 ^ k
          ≤ (∑ t ∈ traces 𝒜 z, #{σ : R | P (swapPairs σ ω) (g t)}) * 2 ^ k :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ t ∈ traces 𝒜 z, #{σ : R | P (swapPairs σ ω) (g t)} * 2 ^ k := sum_mul _ _ _
        _ ≤ ∑ _t ∈ traces 𝒜 z, Fintype.card R :=
            sum_le_sum fun t _ => by convert card_filter_swapPairs_le ω (g t) k
        _ = #(traces 𝒜 z) * Fintype.card R := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hz
    -- double counting over the exchanges
    have h4 : ∑ σ : R, #{ω : Fin s → α × α | swapPairs σ ω ∈ B} = Fintype.card R * #B := by
      rw [← smul_eq_mul, ← card_univ, ← sum_const]
      refine sum_congr rfl fun σ _ => ?_
      refine card_bij' (fun ω _ => swapPairs σ ω) (fun ω _ => swapPairs σ ω)
        (fun ω hω => (mem_filter.1 hω).2) (fun ω hω => ?_) (fun ω _ => swapPairs_swapPairs σ ω)
        fun ω _ => swapPairs_swapPairs σ ω
      rw [mem_filter, swapPairs_swapPairs]
      exact ⟨mem_univ _, hω⟩
    have h5 : ∑ σ : R, #{ω : Fin s → α × α | swapPairs σ ω ∈ B} =
        ∑ ω : Fin s → α × α, #{σ : R | swapPairs σ ω ∈ B} := by
      simp_rw [card_filter]
      exact sum_comm
    refine Nat.le_of_mul_le_mul_left ?_ hR
    calc Fintype.card R * (#B * 2 ^ k) = (∑ ω, #{σ : R | swapPairs σ ω ∈ B}) * 2 ^ k := by
          rw [← h5, h4, mul_assoc]
      _ = ∑ ω, #{σ : R | swapPairs σ ω ∈ B} * 2 ^ k := sum_mul _ _ _
      _ ≤ ∑ _ω : Fin s → α × α, Φ * Fintype.card R := sum_le_sum fun ω _ => h3 ω
      _ = _ := by
          rw [sum_const, card_univ, hΩ, smul_eq_mul]
          ring
  have h3 : Fintype.card W * Fintype.card W * 2 ^ k ≤
      Fintype.card W * Fintype.card W * (2 * Φ) := by
    calc _ ≤ 2 * #B * 2 ^ k := Nat.mul_le_mul_right _ h1
      _ = 2 * (#B * 2 ^ k) := by ring
      _ ≤ 2 * (Fintype.card W * Fintype.card W * Φ) := Nat.mul_le_mul_left 2 h2
      _ = _ := by ring
  exact absurd (Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hW hW)) (not_le.2 h)

/-- `∑_{i ≤ d} C(n, i) ≤ (n + 1)^d`. -/
theorem sum_choose_le_pow (n d : ℕ) : ∑ i ∈ Iic d, n.choose i ≤ (n + 1) ^ d := by
  rw [add_pow, ← Nat.range_succ_eq_Iic]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact (Nat.choose_le_pow n i).trans (Nat.le_mul_of_pos_right _
    (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hi))))

/-- **The theorem of Haussler and Welzl on ε-nets** (*ε-nets and simplex range queries*, 1987). Let
`𝒜` be a family of subsets of a finite nonempty set `α` with VC dimension at most `d`, `d ≥ 1`, and
let `0 < ε ≤ 1`. There is a set `N` of at most `⌈(8 d / ε) log₂ (8 d / ε)⌉` elements of `α` that
meets all members of `𝒜` with at least `ε |α|` elements. -/
theorem exists_epsNet [Nonempty α] {𝒜 : Finset (Finset α)} {d : ℕ} (hd : 1 ≤ d)
    (h𝒜 : 𝒜.vcDim ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset α, #N ≤ ⌈8 * d / ε * Real.logb 2 (8 * d / ε)⌉₊ ∧
      ∀ S ∈ 𝒜, ε * Fintype.card α ≤ #S → ∃ x ∈ N, x ∈ S := by
  set L : ℝ := 8 * d / ε with hL
  set s := ⌈L * Real.logb 2 L⌉₊ with hs
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hεL : ε * L = 8 * d := by
    rw [hL]
    field_simp
  have hL8 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hlog3 : 3 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    norm_num
    exact hL8
  have hlog : (2 : ℝ) ^ Real.logb 2 L = L := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have hs1 : L * Real.logb 2 L ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) < L * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by positivity)
  -- `log₂ L ≤ L / 2`
  have hlogL : Real.logb 2 L ≤ L / 2 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    have h1 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := L / 2 - 1)
      (by linarith)
    have h2 : (2 : ℝ) ^ (L / 2) = 2 * 2 ^ (L / 2 - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
      ring
    rw [h2]
    norm_num at h1
    linarith
  have hεs : 8 ≤ ε * s := by
    have h1 : L * 3 ≤ s := (mul_le_mul_of_nonneg_left hlog3 (by linarith)).trans hs1
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
  obtain ⟨x, hx⟩ := exists_epsNet_of_lt (s := s) (ε := ε) h𝒜 hεs (by
    have h1 : ((2 * s + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
      push_cast
      nlinarith
    have h2 : ((2 * (2 * s + 1) ^ d : ℕ) : ℝ) < (2 ^ ⌈ε * s / 2⌉₊ : ℕ) := by
      have h3 : 4 * d * Real.logb 2 L ≤ (⌈ε * s / 2⌉₊ : ℝ) := by
        refine le_trans ?_ (Nat.le_ceil _)
        nlinarith [mul_le_mul_of_nonneg_left hs1 hε.le]
      have h4 : L ^ (4 * d) ≤ ((2 ^ ⌈ε * s / 2⌉₊ : ℕ) : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast 2, ← hlog, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        linarith
      refine lt_of_lt_of_le ?_ h4
      calc ((2 * (2 * s + 1) ^ d : ℕ) : ℝ) = 2 * ((2 * s + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
        _ ≤ 2 ^ d * (2 * L ^ 2) ^ d := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h1 d) (by positivity)
            (by positivity)
          exact le_self_pow₀ one_le_two (by omega)
        _ = (4 * L ^ 2) ^ d := by
          rw [← mul_pow]
          ring
        _ < (L ^ 4) ^ d := by
          refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
          nlinarith [sq_nonneg L, mul_self_nonneg (L ^ 2 - 4)]
        _ = _ := by rw [← pow_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (sum_choose_le_pow _ d)) (by exact_mod_cast h2))
  refine ⟨univ.image x, card_image_le.trans_eq (by simp), fun S hS hSε => ?_⟩
  obtain ⟨i, hi⟩ := hx S hS hSε
  exact ⟨x i, mem_image_of_mem x (mem_univ i), hi⟩

omit [Fintype α] [DecidableEq α] in
open scoped Classical in
/-- **The theorem of Haussler and Welzl for a finite set of points.** Let `U i` be an arbitrary
family of subsets of a set `α`, and let `X ⊆ α` be a finite nonempty set such that no subset `T` of
`X` with `d + 1` elements is shattered, that is, some subset of `T` is not of the form `T ∩ U i`.
Let `d ≥ 1` and `0 < ε ≤ 1`. Then some `N ⊆ X` with at most `⌈(8 d / ε) log₂ (8 d / ε)⌉` elements
meets all `U i` that contain at least `ε |X|` points of `X`. -/
theorem exists_epsNet_of_not_shatters {ι : Type*} (U : ι → Set α) {X : Finset α}
    (hX : X.Nonempty) {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ T ⊆ X, #T = d + 1 → ∃ T' ⊆ T, ∀ i, {x ∈ T | x ∈ U i} ≠ T') {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ N ⊆ X, #N ≤ ⌈8 * d / ε * Real.logb 2 (8 * d / ε)⌉₊ ∧
      ∀ i, ε * #X ≤ #{x ∈ X | x ∈ U i} → ∃ x ∈ N, x ∈ U i := by
  have : Nonempty X := hX.to_subtype
  let 𝒜 : Finset (Finset X) := {S | ∃ i, S = ({x | (x : α) ∈ U i} : Finset X)}
  have hvc : 𝒜.vcDim ≤ d := by
    refine Finset.sup_le fun T hT => ?_
    by_contra! hlt
    obtain ⟨T₁, hT₁, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    have hsh := (mem_shatterer.1 hT).mono_right hT₁
    obtain ⟨T', hT', hne⟩ := h (T₁.map (Function.Embedding.subtype _)) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2) (by rw [card_map, hc])
    obtain ⟨t, ht, rfl⟩ := subset_map_iff.1 hT'
    obtain ⟨u, hu, htu⟩ := hsh ht
    obtain ⟨i, rfl⟩ := (mem_filter.1 hu).2
    refine hne i ?_
    rw [← htu]
    ext x
    simp only [mem_filter, mem_map, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyU⟩
      exact ⟨y, ⟨hy, hyU⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyU⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hyU⟩
  obtain ⟨N, hN, hN'⟩ := exists_epsNet hd hvc hε hε1
  refine ⟨N.map (Function.Embedding.subtype _), fun x hx => ?_, by rwa [card_map], fun i hi => ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  · obtain ⟨x, hx, hxU⟩ := hN' {x | (x : α) ∈ U i} (mem_filter.2 ⟨mem_univ _, i, rfl⟩) (by
      rw [Fintype.card_coe]
      refine hi.trans (le_of_eq ?_)
      rw [← card_map (Function.Embedding.subtype _)]
      congr 2
      ext x
      simp [and_comm])
    exact ⟨x, mem_map_of_mem _ hx, (mem_filter.1 hxU).2⟩

end TopComb.Piercing

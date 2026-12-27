module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Logic.Equiv.Fintype
public import TopComb.Piercing.EpsilonNets

@[expose] public section

/-!
# Many disjoint ε-nets

Let `𝒜` be a family of subsets of a finite set `α` with VC dimension at most `d`. The proof of the
theorem of Haussler and Welzl shows more than the existence of an ε-net: most sets of `m` elements
are ε-nets if `m` is large with respect to `d` and `ε`. It follows that a large set `α` contains
many pairwise disjoint ε-nets, and the number of these nets is linear in `|α|`.

* `TopComb.Piercing.card_not_isEpsNet_mul_le`: among the sequences of `s` elements at most
  `2 Φ 2^(-⌈ε s / 2⌉) |α|^s` are not ε-nets, where `Φ = ∑_{i ≤ d} C(2 s, i)`.
* `TopComb.Piercing.card_powersetCard_not_isEpsNet_le`: for `m ≥ ⌈32 (d / ε) log₂ (2 / ε)⌉` at least
  three quarters of the subsets with `m` elements are ε-nets.
* `TopComb.Piercing.exists_pairwise_disjoint_epsNets`: if `|α| ≥ 2 s q` for
  `s = ⌈32 (d / ε) log₂ (2 / ε)⌉`, then there are `q` pairwise disjoint ε-nets with `s` elements.
* `TopComb.Piercing.sum_choose_le_exp_mul_div_pow`: `∑_{i ≤ d} C(n, i) ≤ (e n / d)^d`.

## The proof

The estimate for sequences is the symmetrization argument of `TopComb.Piercing.EpsilonNets`. It is
transferred to subsets as follows. The sets that are not ε-nets form a family that is closed under
subsets. For a random permutation `σ` of `α`, the image under `σ` of a fixed set with `m` elements
is a random subset with `m` elements. For each sequence `x` of `s ≤ m` elements choose a set `M`
with `m` elements that contains it. If `σ M` is not an ε-net, then `σ ∘ x` is not an ε-net. The
average over all `x` shows that the proportion of the subsets that are not ε-nets is at most the
proportion of the sequences. For the disjoint nets, fix `2 q` disjoint sets with `s` elements. On
average at least `q` of their images under `σ` are ε-nets.

## References

* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
* D. Haussler, E. Welzl, *ε-nets and simplex range queries*, Discrete Comput. Geom. 2 (1987),
  127–151.
-/

noncomputable section

open Finset
open scoped Function Nat

namespace TopComb.Piercing

variable {α : Type*} [Fintype α] [DecidableEq α] {d m q s : ℕ} {ε : ℝ}

/-- An *ε-net* for a family `𝒜` of subsets of a finite set `α`: a subset that meets all members of
`𝒜` with at least `ε |α|` elements. -/
def IsEpsNet (𝒜 : Finset (Finset α)) (ε : ℝ) (N : Finset α) : Prop :=
  ∀ S ∈ 𝒜, ε * Fintype.card α ≤ #S → ∃ x ∈ N, x ∈ S

omit [DecidableEq α] in
/-- A set that contains an ε-net is an ε-net. -/
theorem IsEpsNet.mono {𝒜 : Finset (Finset α)} {N N' : Finset α} (h : IsEpsNet 𝒜 ε N)
    (hN : N ⊆ N') : IsEpsNet 𝒜 ε N' := fun S hS hSε =>
  (h S hS hSε).imp fun _ hx => ⟨hN hx.1, hx.2⟩

/-! ### Sequences that are not ε-nets -/

/-- The pairs `ω i`, exchanged for the indices with `σ i = true`. -/
private def exchange {ι : Type*} (σ : ι → Bool) (ω : ι → α × α) (i : ι) : α × α :=
  if σ i then (ω i).swap else ω i

omit [Fintype α] [DecidableEq α] in
private theorem exchange_exchange {ι : Type*} (σ : ι → Bool) (ω : ι → α × α) :
    exchange σ (exchange σ ω) = ω := by
  funext i
  unfold exchange
  split_ifs <;> simp

omit [Fintype α] in
/-- For given pairs `ω i` and a set `S`, the number of exchanges for which `S` contains none of the
first and at least `k` of the second elements is at most `2^(-k)` times the number of all
exchanges. -/
private theorem card_filter_exchange_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → α × α)
    (S : Finset α) (k : ℕ) :
    #{σ : ι → Bool | (∀ i, (exchange σ ω i).1 ∉ S) ∧ k ≤ #{i | (exchange σ ω i).2 ∈ S}} * 2 ^ k ≤
      Fintype.card (ι → Bool) := by
  set A : Finset (ι → Bool) :=
    {σ | (∀ i, (exchange σ ω i).1 ∉ S) ∧ k ≤ #{i | (exchange σ ω i).2 ∈ S}} with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨σ₀, hσ₀⟩
  · simp [h0]
  -- the indices with an element of `S`; all exchanges in `A` agree there
  set T : Finset ι := {i | (exchange σ₀ ω i).2 ∈ S} with hT
  obtain ⟨h1, h2⟩ := (mem_filter.1 hσ₀).2
  have hsub : A ⊆ ({σ | ∀ i ∈ T, σ i = σ₀ i} : Finset (ι → Bool)) := by
    intro σ hσ
    refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
    have h3 := (mem_filter.1 hσ).2.1 i
    have h4 := (mem_filter.1 hi).2
    have h5 := h1 i
    unfold exchange at h3 h4 h5
    cases hs : σ i <;> cases hs0 : σ₀ i <;> simp_all
  calc #A * 2 ^ k ≤ #{σ : ι → Bool | ∀ i ∈ T, σ i = σ₀ i} * Fintype.card Bool ^ #T := by
        rw [Fintype.card_bool]
        exact Nat.mul_le_mul (card_le_card hsub) (Nat.pow_le_pow_right two_pos h2)
    _ = _ := card_filter_eqOn_mul_pow T σ₀

/-- The number of pairs of sequences for which some member of `𝒜` misses the first sequence and
contains at least `k` entries of the second one. -/
private theorem card_pairs_mul_pow_le {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.vcDim ≤ d) (s k : ℕ) :
    #{ω : Fin s → α × α | ∃ S ∈ 𝒜, (∀ i, (ω i).1 ∉ S) ∧ k ≤ #{i | (ω i).2 ∈ S}} * 2 ^ k ≤
      Fintype.card (Fin s → α) * Fintype.card (Fin s → α) *
        ∑ i ∈ Iic d, (2 * s).choose i := by
  set Φ := ∑ i ∈ Iic d, (2 * s).choose i with hΦ
  let P (ω : Fin s → α × α) (S : Finset α) : Prop :=
    (∀ i, (ω i).1 ∉ S) ∧ k ≤ #{i | (ω i).2 ∈ S}
  set B : Finset (Fin s → α × α) := {ω | ∃ S ∈ 𝒜, P ω S} with hB
  have hΩ : Fintype.card (Fin s → α × α) = Fintype.card (Fin s → α) * Fintype.card (Fin s → α) := by
    simp [mul_pow]
  let R := Fin s → Bool
  have hR : 0 < Fintype.card R := Fintype.card_pos
  have h3 (ω : Fin s → α × α) : #{σ : R | exchange σ ω ∈ B} * 2 ^ k ≤ Φ * Fintype.card R := by
    let z : Fin s × Bool → α := fun q => if q.2 then (ω q.1).2 else (ω q.1).1
    have hz : #(traces 𝒜 z) ≤ Φ := by
      refine (card_traces_le h𝒜 z).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm s]
    -- representatives of the traces
    have hrep (t) (ht : t ∈ traces 𝒜 z) : ∃ S ∈ 𝒜, ({b | z b ∈ S} : Finset _) = t :=
      mem_image.1 ht
    choose! g hg hgt using hrep
    have hsub : ({σ : R | exchange σ ω ∈ B} : Finset R) ⊆ (traces 𝒜 z).biUnion fun t =>
        {σ : R | P (exchange σ ω) (g t)} := by
      intro σ hσ
      obtain ⟨S, hS, hPS⟩ := (mem_filter.1 (mem_filter.1 hσ).2).2
      have ht : ({b | z b ∈ S} : Finset _) ∈ traces 𝒜 z := mem_image.2 ⟨S, hS, rfl⟩
      refine mem_biUnion.2 ⟨_, ht, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have h4 (b) : z b ∈ g {b | z b ∈ S} ↔ z b ∈ S := by
        simpa using Finset.ext_iff.1 (hgt _ ht) b
      have h5 (i) : (exchange σ ω i).1 = z (i, σ i) ∧ (exchange σ ω i).2 = z (i, !σ i) := by
        unfold exchange
        cases σ i <;> simp [z]
      refine ⟨fun i => ?_, ?_⟩
      · rw [(h5 i).1, h4, ← (h5 i).1]
        exact hPS.1 i
      · refine hPS.2.trans (le_of_eq ?_)
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        rw [(h5 i).2, h4]
    calc #{σ : R | exchange σ ω ∈ B} * 2 ^ k
        ≤ (∑ t ∈ traces 𝒜 z, #{σ : R | P (exchange σ ω) (g t)}) * 2 ^ k :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ t ∈ traces 𝒜 z, #{σ : R | P (exchange σ ω) (g t)} * 2 ^ k := sum_mul _ _ _
      _ ≤ ∑ _t ∈ traces 𝒜 z, Fintype.card R :=
          sum_le_sum fun t _ => by convert card_filter_exchange_le ω (g t) k
      _ = #(traces 𝒜 z) * Fintype.card R := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hz
  -- double counting over the exchanges
  have h4 : ∑ σ : R, #{ω : Fin s → α × α | exchange σ ω ∈ B} = Fintype.card R * #B := by
    rw [← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun σ _ => ?_
    refine card_bij' (fun ω _ => exchange σ ω) (fun ω _ => exchange σ ω)
      (fun ω hω => (mem_filter.1 hω).2) (fun ω hω => ?_) (fun ω _ => exchange_exchange σ ω)
      fun ω _ => exchange_exchange σ ω
    rw [mem_filter, exchange_exchange]
    exact ⟨mem_univ _, hω⟩
  have h5 : ∑ σ : R, #{ω : Fin s → α × α | exchange σ ω ∈ B} =
      ∑ ω : Fin s → α × α, #{σ : R | exchange σ ω ∈ B} := by
    simp_rw [card_filter]
    exact sum_comm
  refine Nat.le_of_mul_le_mul_left ?_ hR
  calc Fintype.card R * (#B * 2 ^ k) = (∑ ω, #{σ : R | exchange σ ω ∈ B}) * 2 ^ k := by
        rw [← h5, h4, mul_assoc]
    _ = ∑ ω, #{σ : R | exchange σ ω ∈ B} * 2 ^ k := sum_mul _ _ _
    _ ≤ ∑ _ω : Fin s → α × α, Φ * Fintype.card R := sum_le_sum fun ω _ => h3 ω
    _ = _ := by
        rw [sum_const, card_univ, hΩ, smul_eq_mul]
        ring

open scoped Classical in
/-- **The number of sequences that are not ε-nets** (D. Haussler, E. Welzl 1987). Let `𝒜` be a
family of subsets of a finite set `α` with VC dimension at most `d`, and let `ε s ≥ 8`. At most
`2 Φ 2^(-⌈ε s / 2⌉) |α|^s` of the sequences of `s` elements are not ε-nets, where
`Φ = ∑_{i ≤ d} C(2 s, i)`. -/
theorem card_not_isEpsNet_mul_le {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.vcDim ≤ d) (hs : 8 ≤ ε * s) :
    #{x : Fin s → α | ¬ IsEpsNet 𝒜 ε (univ.image x)} * 2 ^ ⌈ε * s / 2⌉₊ ≤
      2 * (∑ i ∈ Iic d, (2 * s).choose i) * Fintype.card α ^ s := by
  set k := ⌈ε * s / 2⌉₊ with hk
  let W := Fin s → α
  set N : Finset W := {x | ¬ IsEpsNet 𝒜 ε (univ.image x)} with hN
  let B : Finset (Fin s → α × α) :=
    {ω | ∃ S ∈ 𝒜, (∀ i, (ω i).1 ∉ S) ∧ k ≤ #{i | (ω i).2 ∈ S}}
  have hWc : Fintype.card W = Fintype.card α ^ s := by simp [W]
  rcases N.eq_empty_or_nonempty with h0 | ⟨x₀, -⟩
  · simp [h0]
  have hW : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨x₀⟩
  have h1 : #N * Fintype.card W ≤ 2 * #B := by
    have h2 (x : W) (hx : x ∈ N) :
        Fintype.card W ≤ 2 * #{y : W | (fun i => (x i, y i)) ∈ B} := by
      have hx := (mem_filter.1 hx).2
      simp only [IsEpsNet, not_forall, not_exists, not_and] at hx
      obtain ⟨S, hS, hSε, hxS⟩ := hx
      have h3 : 2 * #{y : W | (#{i | y i ∈ S} : ℝ) < ε * Fintype.card (Fin s) / 2} ≤
          Fintype.card W := card_filter_lt_mul_le (ι := Fin s) S hSε (by simpa using hs)
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset W))
        (fun y => (#{i | y i ∈ S} : ℝ) < ε * Fintype.card (Fin s) / 2)
      rw [card_univ] at h4
      have h5 : #{y : W | ¬ (#{i | y i ∈ S} : ℝ) < ε * Fintype.card (Fin s) / 2} ≤
          #{y : W | (fun i => (x i, y i)) ∈ B} := by
        refine card_le_card fun y hy => ?_
        refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, S, hS,
          fun i => hxS _ (mem_image_of_mem x (mem_univ i)), ?_⟩⟩
        have := not_lt.1 (mem_filter.1 hy).2
        rw [Fintype.card_fin] at this
        exact Nat.ceil_le.2 this
      omega
    calc #N * Fintype.card W = ∑ _x ∈ N, Fintype.card W := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ N, 2 * #{y : W | (fun i => (x i, y i)) ∈ B} := sum_le_sum h2
      _ ≤ ∑ x : W, 2 * #{y : W | (fun i => (x i, y i)) ∈ B} :=
          sum_le_sum_of_subset (subset_univ N)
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
  have h2 : #B * 2 ^ k ≤ Fintype.card W * Fintype.card W * ∑ i ∈ Iic d, (2 * s).choose i := by
    convert card_pairs_mul_pow_le h𝒜 s k
  rw [← hWc]
  refine Nat.le_of_mul_le_mul_left ?_ hW
  calc Fintype.card W * (#N * 2 ^ k) = #N * Fintype.card W * 2 ^ k := by ring
    _ ≤ 2 * #B * 2 ^ k := Nat.mul_le_mul_right _ h1
    _ = 2 * (#B * 2 ^ k) := by ring
    _ ≤ 2 * (Fintype.card W * Fintype.card W * ∑ i ∈ Iic d, (2 * s).choose i) :=
        Nat.mul_le_mul_left 2 h2
    _ = _ := by ring

/-! ### From sequences to subsets -/

section Permutations

variable {P : Finset α → Prop} [DecidablePred P]

omit [DecidableEq α] in
/-- For sets `M` and `M'` with the same number of elements, equally many permutations map `M` and
`M'` to a set with the property `P`. -/
theorem card_perm_map_eq [DecidableEq α] {M M' : Finset α} (h : #M = #M') :
    #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} =
      #{σ : Equiv.Perm α | P (M'.map σ.toEmbedding)} := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h
  have key (σ : Equiv.Perm α) : M'.map σ.toEmbedding = M.map (σ * τ).toEmbedding := by
    rw [← hτ, map_map]
    rfl
  refine (card_bij' (fun σ _ => σ * τ) (fun σ _ => σ * τ⁻¹) (fun σ hσ => ?_) (fun σ hσ => ?_)
    (fun σ _ => by simp) fun σ _ => by simp).symm
  · rw [mem_filter, ← key]
    exact ⟨mem_univ _, (mem_filter.1 hσ).2⟩
  · rw [mem_filter, key, inv_mul_cancel_right]
    exact ⟨mem_univ _, (mem_filter.1 hσ).2⟩

/-- **From sequences to sets.** Let `P` be a property of sets that is inherited by subsets, and let
`M` have at least `s` elements. The proportion of the permutations that map `M` to a set with the
property `P` is at most the proportion of the sequences of `s` elements with this property. -/
theorem card_perm_map_mul_pow_le (hP : ∀ N N' : Finset α, N' ⊆ N → P N → P N') {M : Finset α}
    (hs : s ≤ #M) :
    #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} * Fintype.card α ^ s ≤
      (Fintype.card α)! * #{x : Fin s → α | P (univ.image x)} := by
  have h1 (x : Fin s → α) : #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} ≤
      #{σ : Equiv.Perm α | P (univ.image (σ ∘ x))} := by
    obtain ⟨M', hM', hc⟩ := exists_superset_card_eq
      ((card_image_le (s := univ) (f := x)).trans (by simpa using hs)) (card_le_univ M)
    rw [card_perm_map_eq hc.symm]
    refine card_le_card fun σ hσ => mem_filter.2 ⟨mem_univ _, hP _ _ ?_ (mem_filter.1 hσ).2⟩
    rw [← image_image, map_eq_image]
    exact image_subset_image hM'
  have h2 (σ : Equiv.Perm α) : #{x : Fin s → α | P (univ.image (σ ∘ x))} =
      #{x : Fin s → α | P (univ.image x)} :=
    card_bij' (fun x _ => σ ∘ x) (fun x _ => σ.symm ∘ x)
      (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
      (fun x hx => mem_filter.2 ⟨mem_univ _, by
        have h3 : σ ∘ (σ.symm ∘ x) = x := by
          funext i
          simp
        rw [h3]
        exact (mem_filter.1 hx).2⟩)
      (fun x _ => by
        funext i
        simp) fun x _ => by
        funext i
        simp
  calc #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} * Fintype.card α ^ s
      = ∑ _x : Fin s → α, #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm, Fintype.card_fun, Fintype.card_fin]
    _ ≤ ∑ x : Fin s → α, #{σ : Equiv.Perm α | P (univ.image (σ ∘ x))} :=
        sum_le_sum fun x _ => h1 x
    _ = ∑ σ : Equiv.Perm α, #{x : Fin s → α | P (univ.image (σ ∘ x))} := by
        simp_rw [card_filter]
        exact sum_comm
    _ = _ := by
        rw [sum_congr rfl fun σ _ => h2 σ, sum_const, card_univ, Fintype.card_perm, smul_eq_mul]

/-- The proportion of the permutations that map a set `M` with `m` elements to a set with the
property `P` is the proportion of the sets with `m` elements that have this property. -/
theorem card_powersetCard_filter_mul_factorial {M : Finset α} (hM : #M = m) :
    #{N ∈ powersetCard m (univ : Finset α) | P N} * (Fintype.card α)! =
      (Fintype.card α).choose m * #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} := by
  have h1 (σ : Equiv.Perm α) : #{N ∈ powersetCard m (univ : Finset α) | P (N.map σ.toEmbedding)} =
      #{N ∈ powersetCard m (univ : Finset α) | P N} :=
    card_bij' (fun N _ => N.map σ.toEmbedding) (fun N _ => N.map σ.symm.toEmbedding)
      (fun N hN => by
        rw [mem_filter, mem_powersetCard_univ] at hN ⊢
        rwa [card_map])
      (fun N hN => by
        rw [mem_filter, mem_powersetCard_univ] at hN ⊢
        rw [card_map]
        simpa [map_map] using hN)
      (fun N _ => by simp [map_map]) fun N _ => by simp [map_map]
  calc #{N ∈ powersetCard m (univ : Finset α) | P N} * (Fintype.card α)!
      = ∑ σ : Equiv.Perm α, #{N ∈ powersetCard m (univ : Finset α) | P (N.map σ.toEmbedding)} := by
        rw [sum_congr rfl fun σ _ => h1 σ, sum_const, card_univ, Fintype.card_perm, smul_eq_mul,
          mul_comm]
    _ = ∑ N ∈ powersetCard m (univ : Finset α),
        #{σ : Equiv.Perm α | P (N.map σ.toEmbedding)} := by
        simp_rw [card_filter]
        exact sum_comm
    _ = _ := by
        rw [sum_congr rfl fun N hN => card_perm_map_eq
          ((mem_powersetCard_univ.1 hN).trans hM.symm), sum_const, card_powersetCard, card_univ,
          smul_eq_mul]

/-- **Disjoint sets without the property `P`.** If at most half of the permutations map a set with
`s` elements to a set with the property `P`, and `|α| ≥ 2 s q`, then there are `q` pairwise disjoint
sets with `s` elements that do not have the property `P`. -/
theorem exists_pairwise_disjoint_not (hP : ∀ M : Finset α, #M = s →
      2 * #{σ : Equiv.Perm α | P (M.map σ.toEmbedding)} ≤ (Fintype.card α)!)
    (hα : 2 * s * q ≤ Fintype.card α) :
    ∃ N : Fin q → Finset α, Pairwise (Disjoint on N) ∧ (∀ j, #(N j) = s) ∧ ∀ j, ¬ P (N j) := by
  obtain ⟨e⟩ : Nonempty (Fin (2 * q) × Fin s ↪ α) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (by ring : 2 * q * s = 2 * s * q).trans_le hα)
  let M (b : Fin (2 * q)) : Finset α := univ.map ((Function.Embedding.sectR b (Fin s)).trans e)
  have hMc (b) : #(M b) = s := by simp [M]
  have hMd : Pairwise (Disjoint on M) := fun b c hbc => disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    obtain ⟨j, -, hj⟩ := mem_map.1 hx'
    exact hbc (congrArg Prod.fst (e.injective hj)).symm
  -- on average half of the images do not have the property
  obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ (univ : Finset (Equiv.Perm α)),
      q ≤ #{b | ¬ P ((M b).map σ.toEmbedding)} := by
    refine exists_le_of_sum_le univ_nonempty ?_
    have h1 (b) : (Fintype.card α)! ≤
        2 * #{σ : Equiv.Perm α | ¬ P ((M b).map σ.toEmbedding)} := by
      have h2 := hP (M b) (hMc b)
      have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm α)))
        (fun σ => P ((M b).map σ.toEmbedding))
      rw [card_univ, Fintype.card_perm] at h3
      omega
    have h4 : ∑ σ : Equiv.Perm α, #{b | ¬ P ((M b).map σ.toEmbedding)} =
        ∑ b, #{σ : Equiv.Perm α | ¬ P ((M b).map σ.toEmbedding)} := by
      simp_rw [card_filter]
      exact sum_comm
    rw [h4, sum_const, card_univ, Fintype.card_perm, smul_eq_mul]
    refine Nat.le_of_mul_le_mul_left ?_ two_pos
    calc 2 * ((Fintype.card α)! * q) = ∑ _b : Fin (2 * q), (Fintype.card α)! := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ _ := by
          rw [mul_sum]
          exact sum_le_sum fun b _ => h1 b
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hσ
  let g := t.equivFinOfCardEq htc
  refine ⟨fun j => (M (g.symm j)).map σ.toEmbedding, fun i j hij => ?_, fun j => ?_, fun j =>
    (mem_filter.1 (ht (g.symm j).2)).2⟩
  · refine (disjoint_map _).2 (hMd fun h => hij ?_)
    exact g.symm.injective (Subtype.ext h)
  · rw [card_map, hMc]

end Permutations

/-! ### The number of elements -/

/-- **A bound for sums of binomial coefficients**: `∑_{i ≤ d} C(n, i) ≤ (e n / d)^d` for
`1 ≤ d ≤ n`. Multiply the sum by `(d / n)^d` and compare it with the binomial expansion of
`(1 + d / n)^n ≤ e^d`. -/
theorem sum_choose_le_exp_mul_div_pow {n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((∑ i ∈ Iic d, n.choose i : ℕ) : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hd.trans hdn
  set x : ℝ := d / n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hdn)
  have h1 : ((∑ i ∈ Iic d, n.choose i : ℕ) : ℝ) * x ^ d ≤ (1 + x) ^ n := by
    rw [add_comm, add_pow, Nat.cast_sum, sum_mul]
    calc ∑ i ∈ Iic d, (n.choose i : ℝ) * x ^ d ≤ ∑ i ∈ Iic d, (n.choose i : ℝ) * x ^ i :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hx0.le hx1 (mem_Iic.1 hi)) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * x ^ i :=
          sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2
            (Nat.lt_succ_iff.2 ((mem_Iic.1 hi).trans hdn))) fun i _ _ => by positivity
      _ = _ := sum_congr rfl fun i _ => by
          rw [one_pow]
          ring
  have h2 : (1 + x) ^ n ≤ Real.exp 1 ^ d := by
    calc (1 + x) ^ n ≤ Real.exp x ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) n
      _ = Real.exp 1 ^ d := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hx, mul_div_cancel₀ _ hn0.ne', mul_one]
  have h3 : Real.exp 1 * n / d = Real.exp 1 / x := by
    rw [hx]
    field_simp
  rw [h3, div_pow, le_div_iff₀ (pow_pos hx0 d)]
  exact h1.trans h2

/-- The number `⌈32 (d / ε) log₂ (2 / ε)⌉`. For families of VC dimension at most `d`, most sets with
at least this number of elements are ε-nets. -/
def netSize (d : ℕ) (ε : ℝ) : ℕ := ⌈32 * (d / ε) * Real.logb 2 (2 / ε)⌉₊

/-- The two conditions on the number of elements of a random ε-net hold for `netSize d ε`. -/
theorem netSize_spec (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    8 ≤ ε * netSize d ε ∧
      8 * ∑ i ∈ Iic d, (2 * netSize d ε).choose i ≤ 2 ^ ⌈ε * netSize d ε / 2⌉₊ := by
  set s := netSize d ε with hs
  set y : ℝ := 2 / ε with hy
  set L := Real.logb 2 y with hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hy2 : 2 ≤ y := by
    rw [hy, le_div_iff₀ hε]
    linarith
  have hεy : ε * y = 2 := by
    rw [hy]
    field_simp
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    exact hy2
  have hLy : L ≤ 2 * y := by
    rw [hL, Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
    nlinarith [Real.log_two_gt_d9]
  have h2L : (2 : ℝ) ^ L = y := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have hsdef : 32 * (d / ε) * L = 16 * d * y * L := by
    rw [hy]
    ring
  have hs1 : 16 * d * y * L ≤ s := hsdef ▸ Nat.le_ceil _
  have hdyL : 4 ≤ d * y * L * 2 := by nlinarith [mul_le_mul hd' hy2 zero_le_two (by linarith)]
  have hs2 : (s : ℝ) ≤ 17 * d * y * L := by
    have h1 : (s : ℝ) < 16 * d * y * L + 1 := by
      rw [← hsdef]
      exact Nat.ceil_lt_add_one (by rw [hsdef]; positivity)
    linarith
  have hεs : 32 * d * L ≤ ε * s := by
    calc 32 * d * L = ε * (16 * d * y * L) := by linear_combination (-16 * d * L) * hεy
      _ ≤ ε * s := mul_le_mul_of_nonneg_left hs1 hε.le
  have hdL : 1 ≤ d * L := one_le_mul_of_one_le_of_one_le hd' hL1
  refine ⟨by linarith, ?_⟩
  have hds : d ≤ 2 * s := by
    have h1 : (d : ℝ) ≤ s := by
      refine le_trans ?_ hs1
      nlinarith [mul_le_mul hy2 hL1 zero_le_one (by linarith)]
    have h2 : d ≤ s := by exact_mod_cast h1
    omega
  -- the base of the power
  have hbase : Real.exp 1 * (2 * s : ℕ) / d ≤ 200 * y ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have h1 : (s : ℝ) ≤ 34 * d * y ^ 2 := by
      have h2 : d * y * L ≤ d * y * (2 * y) := mul_le_mul_of_nonneg_left hLy (by positivity)
      linarith
    have h3 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h4 : Real.exp 1 * (2 * s) ≤ 2.72 * (2 * (34 * d * y ^ 2)) :=
      mul_le_mul h3 (by linarith) (by positivity) (by norm_num)
    have h5 : (0 : ℝ) ≤ d * y ^ 2 := by positivity
    linarith
  have hpow : 8 * (200 * y ^ 2) ≤ y ^ 16 := by
    have h1 : (2 : ℝ) ^ 14 ≤ y ^ 14 := pow_le_pow_left₀ zero_le_two hy2 14
    calc 8 * (200 * y ^ 2) ≤ 2 ^ 14 * y ^ 2 := by nlinarith [sq_nonneg y]
      _ ≤ y ^ 14 * y ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
      _ = y ^ 16 := by ring
  have hfin : ((8 * ∑ i ∈ Iic d, (2 * s).choose i : ℕ) : ℝ) ≤ ((2 ^ ⌈ε * s / 2⌉₊ : ℕ) : ℝ) := by
    calc ((8 * ∑ i ∈ Iic d, (2 * s).choose i : ℕ) : ℝ)
        = 8 * ((∑ i ∈ Iic d, (2 * s).choose i : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ 8 ^ d * (200 * y ^ 2) ^ d := by
          refine mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) ?_ (Nat.cast_nonneg _)
            (by positivity)
          exact (sum_choose_le_exp_mul_div_pow hd hds).trans
            (pow_le_pow_left₀ (by positivity) hbase d)
      _ = (8 * (200 * y ^ 2)) ^ d := (mul_pow _ _ _).symm
      _ ≤ (y ^ 16) ^ d := pow_le_pow_left₀ (by positivity) hpow d
      _ = 2 ^ (L * (16 * d : ℕ)) := by
          rw [Real.rpow_mul zero_le_two, h2L, Real.rpow_natCast, pow_mul]
      _ ≤ 2 ^ ((⌈ε * s / 2⌉₊ : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans ?_ (Nat.le_ceil _))
          push_cast
          linarith
      _ = _ := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
  exact_mod_cast hfin

/-- For VC dimension at most `d` at least three quarters of the sequences of `netSize d ε` elements
are ε-nets. -/
theorem four_mul_card_not_isEpsNet_le {𝒜 : Finset (Finset α)} (hd : 1 ≤ d) (h𝒜 : 𝒜.vcDim ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) [DecidablePred (IsEpsNet 𝒜 ε)] :
    4 * #{x : Fin (netSize d ε) → α | ¬ IsEpsNet 𝒜 ε (univ.image x)} ≤
      Fintype.card α ^ netSize d ε := by
  classical
  obtain ⟨h1, h2⟩ := netSize_spec hd hε hε1
  have h3 := card_not_isEpsNet_mul_le (ε := ε) h𝒜 h1
  set s := netSize d ε
  set Φ := ∑ i ∈ Iic d, (2 * s).choose i with hΦ
  have hΦ0 : 0 < Φ := sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_Iic.2 (Nat.zero_le d), by simp⟩
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos two_pos hΦ0)
  refine le_trans ?_ h3
  calc 2 * Φ * (4 * #{x : Fin s → α | ¬ IsEpsNet 𝒜 ε (univ.image x)})
      = #{x : Fin s → α | ¬ IsEpsNet 𝒜 ε (univ.image x)} * (8 * Φ) := by ring
    _ ≤ #{x : Fin s → α | ¬ IsEpsNet 𝒜 ε (univ.image x)} * 2 ^ ⌈ε * s / 2⌉₊ :=
        Nat.mul_le_mul_left _ h2
    _ = _ := by congr!

/-- For VC dimension at most `d` and a set `M` with at least `netSize d ε` elements, at least three
quarters of the permutations map `M` to an ε-net. -/
theorem four_mul_card_perm_not_isEpsNet_le {𝒜 : Finset (Finset α)} (hd : 1 ≤ d)
    (h𝒜 : 𝒜.vcDim ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) [DecidablePred (IsEpsNet 𝒜 ε)] {M : Finset α}
    (hM : netSize d ε ≤ #M) :
    4 * #{σ : Equiv.Perm α | ¬ IsEpsNet 𝒜 ε (M.map σ.toEmbedding)} ≤ (Fintype.card α)! := by
  have h1 := card_perm_map_mul_pow_le (P := fun N => ¬ IsEpsNet 𝒜 ε N)
    (fun N N' hN h h' => h (h'.mono hN)) hM
  have h2 := four_mul_card_not_isEpsNet_le hd h𝒜 hε hε1
  rcases Nat.eq_zero_or_pos (Fintype.card α ^ netSize d ε) with h0 | h0
  · -- the set `α` is empty and `M` has elements
    have h3 : Fintype.card α = 0 := (pow_eq_zero_iff'.1 h0).1
    have h4 : netSize d ε ≠ 0 := (pow_eq_zero_iff'.1 h0).2
    have := card_le_univ M
    omega
  refine Nat.le_of_mul_le_mul_right ?_ h0
  calc 4 * #{σ : Equiv.Perm α | ¬ IsEpsNet 𝒜 ε (M.map σ.toEmbedding)} *
        Fintype.card α ^ netSize d ε
      = 4 * (#{σ : Equiv.Perm α | ¬ IsEpsNet 𝒜 ε (M.map σ.toEmbedding)} *
        Fintype.card α ^ netSize d ε) := by ring
    _ ≤ 4 * ((Fintype.card α)! *
        #{x : Fin (netSize d ε) → α | ¬ IsEpsNet 𝒜 ε (univ.image x)}) := Nat.mul_le_mul_left 4 h1
    _ = (Fintype.card α)! *
        (4 * #{x : Fin (netSize d ε) → α | ¬ IsEpsNet 𝒜 ε (univ.image x)}) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- **Most sets of the right size are ε-nets** (Lemma 5.2(1) of arXiv:2607.29403; the theorem of
D. Haussler and E. Welzl). Let `𝒜` be a family of subsets of a finite set `α` with VC dimension at
most `d`, let `0 < ε ≤ 1` and `m ≥ ⌈32 (d / ε) log₂ (2 / ε)⌉`. At most a quarter of the subsets with
`m` elements are not ε-nets. -/
theorem card_powersetCard_not_isEpsNet_le {𝒜 : Finset (Finset α)} (hd : 1 ≤ d)
    (h𝒜 : 𝒜.vcDim ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) [DecidablePred (IsEpsNet 𝒜 ε)]
    (hm : netSize d ε ≤ m) :
    4 * #{N ∈ powersetCard m (univ : Finset α) | ¬ IsEpsNet 𝒜 ε N} ≤
      (Fintype.card α).choose m := by
  rcases le_or_gt m (Fintype.card α) with hmα | hmα
  · obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset α)) hmα
    have h1 := card_powersetCard_filter_mul_factorial (P := fun N => ¬ IsEpsNet 𝒜 ε N) hM
    have h2 := four_mul_card_perm_not_isEpsNet_le hd h𝒜 hε hε1 (hm.trans_eq hM.symm)
    refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card α).factorial_pos
    rw [mul_assoc, h1, ← mul_assoc, mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul_left _ h2
  · rw [powersetCard_eq_empty.2 (by simpa using hmα)]
    simp

/-- **Many disjoint ε-nets** (Lemma 5.2(2) of arXiv:2607.29403). Let `𝒜` be a family of subsets of
a finite set `α` with VC dimension at most `d`, let `d ≥ 1`, `0 < ε ≤ 1` and
`s = ⌈32 (d / ε) log₂ (2 / ε)⌉`. If `α` has at least `2 s q` elements, then it contains `q` pairwise
disjoint ε-nets with `s` elements. -/
theorem exists_pairwise_disjoint_epsNets {𝒜 : Finset (Finset α)} (hd : 1 ≤ d) (h𝒜 : 𝒜.vcDim ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 2 * netSize d ε * q ≤ Fintype.card α) :
    ∃ N : Fin q → Finset α, Pairwise (Disjoint on N) ∧ (∀ j, #(N j) = netSize d ε) ∧
      ∀ j, IsEpsNet 𝒜 ε (N j) := by
  classical
  obtain ⟨N, h1, h2, h3⟩ := exists_pairwise_disjoint_not (P := fun N => ¬ IsEpsNet 𝒜 ε N)
    (fun M hM => by
      have := four_mul_card_perm_not_isEpsNet_le hd h𝒜 hε hε1 hM.ge
      omega) hα
  exact ⟨N, h1, h2, fun j => not_not.1 (h3 j)⟩

end TopComb.Piercing

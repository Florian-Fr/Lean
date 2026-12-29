module

public import TopComb.Piercing.ManyNets

/-!
# Avoidance nets

A *partial labeling* of a finite set `U` with labels in `α` is a map `h : U → Option α`, where
`none` marks a deleted element. A family `H` of partial labelings *fully shatters* a set `W` of
elements if every labeling of `W` is the restriction of a member of `H`. An *avoidance net* of `H`
is a set of total labelings such that every `h ∈ H` differs from one of them on all elements that
have a label.

* `TopComb.TolerantTverberg.exists_isAvoidanceNet_fin`: a family that fully shatters no set of
  `v + 1` elements has an avoidance net with at most `netBound r v n` elements, where `n` is the
  number of elements of `U` and `r` the number of labels.
* `TopComb.TolerantTverberg.log_two_mul_netBound_le`: the estimate (4.1),
  `log (2 B_{r,v}(n)) ≤ 2 r v log² (e n / v)`.

The numbers `S_v(n)`, `k_{r,v}(n)` and `B_{r,v}(n)` before Lemma 4.1 are `shatterBound v n`,
`netExponent r v n` and `netBound r v n`; `netBound_eq_sum_logb` is the formula of the paper.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {U α : Type*} {r v n : ℕ}

/-! ### Definitions -/

/-- The family `H` of partial labelings fully shatters the set `W`: every labeling of `W` is the
restriction of a member of `H`. -/
def FullyShatters (H : Set (U → Option α)) (W : Finset U) : Prop :=
  ∀ y : W → α, ∃ h ∈ H, ∀ u : W, h u = some (y u)

/-- The set `F` of total labelings is an avoidance net of the family `H` of partial labelings: every
`h ∈ H` is avoided by some `g ∈ F`, that is `g u ≠ h u` for all `u` that have a label in `h`. -/
def IsAvoidanceNet (F : Finset (U → α)) (H : Set (U → Option α)) : Prop :=
  ∀ h ∈ H, ∃ g ∈ F, ∀ u, h u ≠ some (g u)

/-- The number `S_v(n) = ∑_{j ≤ v} C(n, j)`. -/
def shatterBound (v n : ℕ) : ℕ := ∑ j ∈ range (v + 1), n.choose j

/-- The number `k_{r,v}(n) = min {n, ⌊log S_v(n) / log (r / (r - 1))⌋}`. -/
noncomputable def netExponent (r v n : ℕ) : ℕ :=
  min n ⌊Real.log (shatterBound v n) / Real.log (r / (r - 1))⌋₊

/-- The number `B_{r,v}(n) = ∑_{j ≤ k_{r,v}(n)} C(n, j)`. -/
noncomputable def netBound (r v n : ℕ) : ℕ := ∑ j ∈ range (netExponent r v n + 1), n.choose j

/-! ### Shattered sets -/

/-- Full shattering with labelings of the whole set. -/
theorem fullyShatters_iff [Nonempty α] {H : Set (U → Option α)} {W : Finset U} :
    FullyShatters H W ↔ ∀ y : U → α, ∃ h ∈ H, ∀ u ∈ W, h u = some (y u) := by
  classical
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · obtain ⟨g, hg, hgy⟩ := h fun u => y u
    exact ⟨g, hg, fun u hu => hgy ⟨u, hu⟩⟩
  · obtain ⟨g, hg, hgy⟩ := h fun u => if hu : u ∈ W then y ⟨u, hu⟩ else Classical.arbitrary α
    exact ⟨g, hg, fun u => by simpa using hgy u u.2⟩

/-- Subsets of fully shattered sets are fully shattered. -/
theorem FullyShatters.anti [Nonempty α] {H : Set (U → Option α)} {W W' : Finset U}
    (h : FullyShatters H W) (hW : W' ⊆ W) : FullyShatters H W' := by
  rw [fullyShatters_iff] at h ⊢
  exact fun y => (h y).imp fun g hg => ⟨hg.1, fun u hu => hg.2 u (hW hu)⟩

/-- Larger families fully shatter more sets. -/
theorem FullyShatters.mono {H H' : Set (U → Option α)} {W : Finset U}
    (h : FullyShatters H W) (hH : H ⊆ H') : FullyShatters H' W :=
  fun y => (h y).imp fun _ hg => ⟨hH hg.1, hg.2⟩

/-- A nonempty family fully shatters the empty set. -/
theorem fullyShatters_empty {H : Set (U → Option α)} (hH : H.Nonempty) : FullyShatters H ∅ :=
  fun _ => hH.imp fun _ hh => ⟨hh, fun u => absurd u.2 (notMem_empty _)⟩

section Count

variable [Fintype U]

open Classical in
/-- The sets that are fully shattered by `H`. -/
noncomputable def shattered (H : Set (U → Option α)) : Finset (Finset U) := {W | FullyShatters H W}

theorem mem_shattered {H : Set (U → Option α)} {W : Finset U} :
    W ∈ shattered H ↔ FullyShatters H W := by simp [shattered]

/-- A family that fully shatters no set of `v + 1` elements fully shatters at most `S_v(n)` sets. -/
theorem card_shattered_le [Nonempty α] {H : Set (U → Option α)}
    (hH : ∀ W : Finset U, #W = v + 1 → ¬ FullyShatters H W) :
    #(shattered H) ≤ shatterBound v (Fintype.card U) := by
  classical
  calc #(shattered H) ≤ #((range (v + 1)).biUnion fun j => powersetCard j (univ : Finset U)) := by
        refine card_le_card fun W hW => ?_
        simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and,
          exists_eq_right']
        by_contra! hlt
        obtain ⟨W', hW', hc⟩ := exists_subset_card_eq hlt
        exact hH W' hc ((mem_shattered.1 hW).anti hW')
    _ ≤ ∑ j ∈ range (v + 1), #(powersetCard j (univ : Finset U)) := card_biUnion_le
    _ = _ := by simp [shatterBound]

variable [Fintype α]

/-- **The counting step.** For an element `i` consider the subfamilies of the `h ∈ K` with
`h i = j`, for the `r` labels `j`. Together they fully shatter at most `r - 1` times as many sets as
`K`. -/
theorem sum_card_shattered_le (hα : 2 ≤ Fintype.card α) (K : Set (U → Option α)) (i : U) :
    ∑ j, #(shattered {h ∈ K | h i = some j}) ≤ (Fintype.card α - 1) * #(shattered K) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hα
  set P : Finset (Finset U) := (univ.erase i).powerset with hP
  have h1 : ∑ j, #(shattered {h ∈ K | h i = some j}) =
      ∑ S ∈ P, #{j | FullyShatters {h ∈ K | h i = some j} S} := by
    have h2 : ∀ j, #(shattered {h ∈ K | h i = some j}) =
        ∑ S ∈ P, if FullyShatters {h ∈ K | h i = some j} S then 1 else 0 := fun j => by
      rw [← card_filter]
      congr 1
      ext S
      rw [mem_shattered, mem_filter, hP, mem_powerset]
      refine ⟨fun h => ⟨fun u hu => mem_erase.2 ⟨?_, mem_univ _⟩, h⟩, fun h => h.2⟩
      rintro rfl
      obtain ⟨a, ha⟩ := exists_ne j
      obtain ⟨h, hh, hu'⟩ := fullyShatters_iff.1 h fun _ => a
      exact ha (Option.some_injective _ ((hu' u hu).symm.trans hh.2))
    rw [sum_congr rfl fun j _ => h2 j, sum_comm]
    exact sum_congr rfl fun S _ => (card_filter _ _).symm
  have h3 : #(shattered K) = ∑ S ∈ P, ((if FullyShatters K S then 1 else 0) +
      if FullyShatters K (insert i S) then 1 else 0) := by
    rw [sum_add_distrib, hP, ← sum_powerset_insert (notMem_erase i univ)
      fun S => if FullyShatters K S then 1 else 0, insert_erase (mem_univ i), powerset_univ,
      ← card_filter]
    rfl
  rw [h1, h3, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rcases Nat.eq_zero_or_pos #{j | FullyShatters {h ∈ K | h i = some j} S} with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  obtain ⟨j₀, hj₀⟩ := card_pos.1 h0
  have hS : FullyShatters K S := (mem_filter.1 hj₀).2.mono fun _ h => h.1
  rw [ite_eq_left hS]
  by_cases hall : ∀ j, FullyShatters {h ∈ K | h i = some j} S
  · have hSi : FullyShatters K (insert i S) := by
      refine fullyShatters_iff.2 fun y => ?_
      obtain ⟨h, hh, hy⟩ := fullyShatters_iff.1 (hall (y i)) y
      refine ⟨h, hh.1, fun u hu => ?_⟩
      rcases mem_insert.1 hu with rfl | hu
      · exact hh.2
      · exact hy u hu
    rw [ite_eq_left hSi]
    refine (card_le_univ _).trans ?_
    omega
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have : #{j | FullyShatters {h ∈ K | h i = some j} S} < Fintype.card α :=
      card_lt_univ_of_notMem (x := j) (by simpa using hj)
    split_ifs <;> omega

/-! ### Construction of the net -/

/-- **The scan of the coordinates**, as an induction on the set `T` of the coordinates that are
still to be labeled. The number `k` bounds how often the label of `h` can agree with the chosen
label. -/
theorem exists_partial_net (hα : 2 ≤ Fintype.card α) (T : Finset U) :
    ∀ (K : Set (U → Option α)) (k : ℕ),
      #(shattered K) * (Fintype.card α - 1) ^ (k + 1) < Fintype.card α ^ (k + 1) →
      ∃ F : Finset (U → α), (∀ h ∈ K, ∃ g ∈ F, ∀ u ∈ T, h u ≠ some (g u)) ∧
        #F ≤ ∑ j ∈ range (k + 1), (#T).choose j := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hα
  induction T using Finset.induction_on with
  | empty =>
    refine fun K k _ => ⟨{fun _ => Classical.arbitrary α}, fun h _ => ⟨_, mem_singleton_self _,
      by simp⟩, ?_⟩
    rw [card_singleton, sum_range_succ']
    simp
  | insert i T hi ih =>
    intro K k hk
    -- a label `j` for which few sets are shattered
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card α * #(shattered {h ∈ K | h i = some j}) ≤
        (Fintype.card α - 1) * #(shattered K) := by
      by_contra! hlt
      have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := α)) fun j _ => hlt j
      rw [sum_const, ← mul_sum, card_univ, smul_eq_mul] at h1
      exact absurd (lt_of_mul_lt_mul_left h1 (Nat.zero_le _))
        (not_lt.2 (sum_card_shattered_le hα K i))
    obtain ⟨j', hj'⟩ := exists_ne j
    obtain ⟨F₁, hF₁, hc₁⟩ := ih K k hk
    -- the labelings with the label `j` at `i`
    obtain ⟨F₂, hF₂, hc₂⟩ : ∃ F : Finset (U → α),
        (∀ h ∈ {h ∈ K | h i = some j}, ∃ g ∈ F, ∀ u ∈ T, h u ≠ some (g u)) ∧
          #F ≤ ∑ j ∈ range k, (#T).choose j := by
      have h2 : #(shattered {h ∈ K | h i = some j}) * (Fintype.card α - 1) ^ k <
          Fintype.card α ^ k := by
        refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le (Fintype.card α))
        calc Fintype.card α * (#(shattered {h ∈ K | h i = some j}) * (Fintype.card α - 1) ^ k)
            = Fintype.card α * #(shattered {h ∈ K | h i = some j}) * (Fintype.card α - 1) ^ k :=
              (mul_assoc _ _ _).symm
          _ ≤ (Fintype.card α - 1) * #(shattered K) * (Fintype.card α - 1) ^ k :=
              Nat.mul_le_mul_right _ hj
          _ = #(shattered K) * (Fintype.card α - 1) ^ (k + 1) := by ring
          _ < _ := hk
          _ = _ := pow_succ' _ _
      rcases k with _ | k
      · refine ⟨∅, fun h hh => ?_, by simp⟩
        have h3 : 0 < #(shattered {h ∈ K | h i = some j}) :=
          card_pos.2 ⟨∅, mem_shattered.2 (fullyShatters_empty ⟨h, hh⟩)⟩
        simp only [pow_zero, mul_one] at h2
        omega
      · exact ih _ k h2
    refine ⟨F₁.image (fun g => Function.update g i j) ∪ F₂.image fun g => Function.update g i j',
      fun h hh => ?_, ?_⟩
    · have key : ∀ (g : U → α) (a : α), h i ≠ some a → (∀ u ∈ T, h u ≠ some (g u)) →
          ∀ u ∈ insert i T, h u ≠ some (Function.update g i a u) := by
        intro g a ha hg u hu
        rcases mem_insert.1 hu with rfl | hu
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hi)]
          exact hg u hu
      by_cases hij : h i = some j
      · obtain ⟨g, hg, hgh⟩ := hF₂ h ⟨hh, hij⟩
        refine ⟨_, mem_union_right _ (mem_image_of_mem _ hg), key g j' ?_ hgh⟩
        rw [hij]
        exact fun h => hj' (Option.some_injective _ h).symm
      · obtain ⟨g, hg, hgh⟩ := hF₁ h hh
        exact ⟨_, mem_union_left _ (mem_image_of_mem _ hg), key g j hij hgh⟩
    · refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans
        ((add_le_add hc₁ hc₂).trans (le_of_eq ?_)))
      rw [card_insert_of_notMem hi, sum_range_succ' (fun j => (#T + 1).choose j),
        sum_range_succ' (fun j => (#T).choose j)]
      simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right]
      ring

/-- **Lemma 4.1 of arXiv:2612.30206**, for any set `α` of `r` labels. -/
theorem exists_isAvoidanceNet (hr : 2 ≤ r) (hα : Fintype.card α = r) (H : Set (U → Option α))
    (hH : ∀ W : Finset U, #W = v + 1 → ¬ FullyShatters H W) :
    ∃ F : Finset (U → α), IsAvoidanceNet F H ∧ #F ≤ netBound r v (Fintype.card U) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  subst hα
  set r := Fintype.card α
  set n := Fintype.card U with hn
  set S := shatterBound v n with hS
  set k := ⌊Real.log S / Real.log (r / (r - 1))⌋₊ with hk
  have hr1 : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hS1 : 1 ≤ S := by
    rw [hS, shatterBound, sum_range_succ', Nat.choose_zero_right]
    exact Nat.le_add_left _ _
  have hq : 1 < (r : ℝ) / (r - 1) := (one_lt_div hr1).2 (by linarith)
  have h1 : (S : ℝ) < (r / (r - 1) : ℝ) ^ (k + 1) := by
    have h2 := Nat.lt_floor_add_one (Real.log S / Real.log (r / (r - 1)))
    rw [← hk, div_lt_iff₀ (Real.log_pos hq)] at h2
    rw [← Real.log_lt_log_iff (by exact_mod_cast hS1) (by positivity), Real.log_pow]
    exact_mod_cast h2
  have h3 : S * (r - 1) ^ (k + 1) < r ^ (k + 1) := by
    rw [div_pow, lt_div_iff₀ (by positivity)] at h1
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    exact h1
  obtain ⟨F, hF, hc⟩ := exists_partial_net hr univ H k
    ((Nat.mul_le_mul_right _ (card_shattered_le hH)).trans_lt h3)
  refine ⟨F, fun h hh => (hF h hh).imp fun g hg => ⟨hg.1, fun u => hg.2 u (mem_univ u)⟩,
    hc.trans ?_⟩
  rw [card_univ, ← hn, netBound, netExponent, ← hS, ← hk]
  refine sum_le_sum_of_ne_zero fun j hj hj0 => ?_
  have h4 : j ≤ n := by
    by_contra! hlt
    exact hj0 (Nat.choose_eq_zero_of_lt hlt)
  rw [mem_range] at hj ⊢
  exact Nat.lt_succ_of_le (le_min h4 (Nat.le_of_lt_succ hj))

end Count

/-- **Lemma 4.1 of arXiv:2612.30206** (Gao, Ma, Rong, Tran). Let `r ≥ 2` and `n ≥ v ≥ 1`. A nonempty
family of partial labelings of a set of `n` elements with `r` labels that fully shatters no set of
`v + 1` elements has an avoidance net with at most `B_{r,v}(n)` elements. The hypotheses `1 ≤ v`,
`v ≤ n` and that `H` is nonempty are not needed, see `exists_isAvoidanceNet`. -/
theorem exists_isAvoidanceNet_fin [Fintype U] (hr : 2 ≤ r) (H : Set (U → Option (Fin r)))
    (hH : ∀ W : Finset U, #W = v + 1 → ¬ FullyShatters H W) :
    ∃ F : Finset (U → Fin r), IsAvoidanceNet F H ∧ #F ≤ netBound r v (Fintype.card U) :=
  exists_isAvoidanceNet hr (Fintype.card_fin r) H hH

/-! ### The estimate (4.1) -/

theorem one_le_shatterBound (v n : ℕ) : 1 ≤ shatterBound v n := by
  rw [shatterBound, sum_range_succ', Nat.choose_zero_right]
  exact Nat.le_add_left _ _

theorem one_le_netBound (r v n : ℕ) : 1 ≤ netBound r v n := one_le_shatterBound _ n

/-- The number `B_{r,v}(n)` is the sum of the binomial coefficients `C(n, j)` over all
`0 ≤ j ≤ log_{r/(r-1)} S_v(n)`, as in the definition before Lemma 4.1 of arXiv:2612.30206. -/
theorem netBound_eq_sum_logb (hr : 2 ≤ r) (v n : ℕ) :
    netBound r v n = ∑ j ∈ range (n + 1) with
      ((j : ℕ) : ℝ) ≤ Real.logb (r / (r - 1)) (shatterBound v n), n.choose j := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : 0 ≤ Real.log (shatterBound v n) / Real.log (r / (r - 1) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_shatterBound v n))
      (Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith)))
  rw [netBound, netExponent]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  rw [mem_filter, mem_range, mem_range, Nat.lt_succ_iff, le_min_iff, Nat.le_floor_iff h0,
    Nat.lt_succ_iff, Real.logb]

/-- The logarithm of a sum of binomial coefficients: `log S_v(n) ≤ v log (e n / v)`. -/
theorem log_shatterBound_le (hv : 1 ≤ v) (hvn : v ≤ n) :
    Real.log (shatterBound v n) ≤ v * Real.log (Real.exp 1 * n / v) := by
  have h := TopComb.Piercing.sum_choose_le_exp_mul_div_pow hv hvn
  rw [show Iic v = range (v + 1) by ext; simp] at h
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast one_le_shatterBound v n) h

/-- `log (e n / v) ≥ 1` for `n ≥ v ≥ 1`. -/
theorem one_le_log_exp_mul_div {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    1 ≤ Real.log (Real.exp 1 * x / y) := by
  rw [Real.le_log_iff_exp_le (by have := hy.trans_le hyx; positivity), mul_div_assoc]
  exact le_mul_of_one_le_right (Real.exp_nonneg _) ((one_le_div hy).2 hyx)

/-- **The estimate (4.1) of arXiv:2612.30206**: `log (2 B_{r,v}(n)) ≤ 2 r v log² (e n / v)` for
`r ≥ 2` and `n ≥ v ≥ 1`. -/
theorem log_two_mul_netBound_le (hr : 2 ≤ r) (hv : 1 ≤ v) (hvn : v ≤ n) :
    Real.log (2 * netBound r v n) ≤ 2 * r * v * Real.log (Real.exp 1 * n / v) ^ 2 := by
  set L := Real.log (Real.exp 1 * n / v) with hL
  have hv0 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hvn' : (v : ℝ) ≤ n := by exact_mod_cast hvn
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : 1 ≤ L := one_le_log_exp_mul_div (by linarith) hvn'
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hvL : 1 ≤ v * L := by nlinarith
  have hS := log_shatterBound_le hv hvn
  rw [← hL] at hS
  set k := netExponent r v n with hk
  have hkn : k ≤ n := min_le_left _ _
  -- the exponent is at most `r v L`
  have hkL : (k : ℝ) ≤ r * v * L := by
    have h1 : 1 / (r : ℝ) ≤ Real.log (r / (r - 1)) := by
      have h2 := Real.log_le_sub_one_of_pos (x := (r - 1) / (r : ℝ)) (by
        apply div_pos <;> linarith)
      rw [← inv_div ((r : ℝ) - 1) r, Real.log_inv]
      have h3 : ((r : ℝ) - 1) / r = 1 - 1 / r := by field_simp
      linarith
    have h0 : 0 < 1 / (r : ℝ) := by positivity
    have h4 : 0 ≤ Real.log (shatterBound v n) :=
      Real.log_nonneg (by exact_mod_cast one_le_shatterBound v n)
    calc (k : ℝ) ≤ (⌊Real.log (shatterBound v n) / Real.log (r / (r - 1))⌋₊ : ℝ) := by
          exact Nat.cast_le.2 (min_le_right _ _)
      _ ≤ Real.log (shatterBound v n) / Real.log (r / (r - 1)) :=
          Nat.floor_le (div_nonneg h4 (h0.le.trans h1))
      _ ≤ (v * L) / (1 / r) := div_le_div₀ (by linarith) hS h0 h1
      _ = r * v * L := by field_simp
  have key : Real.log (netBound r v n) ≤ r * v * L ^ 2 := by
    rcases le_total k v with hkv | hkv
    · have h1 : Real.log (netBound r v n) ≤ Real.log (shatterBound v n) := by
        refine Real.log_le_log (by exact_mod_cast one_le_netBound r v n) ?_
        exact_mod_cast sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hkv))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v) (sub_nonneg.2 hLL)]
    · have hk0 : (v : ℝ) ≤ k := by exact_mod_cast hkv
      have h1 : Real.log (netBound r v n) ≤ k * Real.log (Real.exp 1 * n / k) :=
        log_shatterBound_le (hv.trans hkv) hkn
      have hk1 : (0 : ℝ) < k := by linarith
      have h2 : Real.log (Real.exp 1 * n / k) ≤ L := by
        refine Real.log_le_log ?_ ?_
        · exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
        · exact div_le_div_of_nonneg_left (by positivity) (by linarith) hk0
      calc _ ≤ k * L := h1.trans (mul_le_mul_of_nonneg_left h2 hk1.le)
        _ ≤ r * v * L * L := mul_le_mul_of_nonneg_right hkL (by linarith)
        _ = _ := by ring
  have h5 : (0 : ℝ) < netBound r v n := by exact_mod_cast one_le_netBound r v n
  rw [Real.log_mul two_ne_zero h5.ne']
  have h6 := Real.log_two_lt_d9
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v * L - 1) (by linarith : (0 : ℝ) ≤ L)]

end TopComb.TolerantTverberg

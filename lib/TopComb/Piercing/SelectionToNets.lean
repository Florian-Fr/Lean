module

public import TopComb.Piercing.Duality

/-!
# From a selection lemma to weak ε-nets

Let `𝓕` be a family of subsets of a set `X`. The *`𝓕`-hull* of points is the intersection of all
members of `𝓕` that contain them. A *selection lemma* for `𝓕` says that for all families of `n ≥ a`
points of `X` some point lies in the `𝓕`-hulls of a fixed fraction of the subfamilies of `a` points.
This module shows that such a lemma implies weak ε-nets, and it bounds the number of points that
meet all members of a subfamily of `𝓕` by a function of the fractional transversal number.

* `TopComb.Piercing.HasSelection`: the selection property with `a` points and the fraction `c`.
* `TopComb.Piercing.hasSelection_of_forall_le`: it suffices to consider large families of points.
* `TopComb.Piercing.HasSelection.exists_weakNet`: **weak ε-nets** with at most `(a / ε)^a / c`
  points, for finite families of points;
  `TopComb.Piercing.HasSelection.exists_weakNet_mass` for finitely supported probability weights.
* `TopComb.Piercing.HasSelection.exists_piercing_of_isFractionalTransversal`,
  `TopComb.Piercing.HasSelection.exists_piercing_le_fractionalTransversalNumber`: the members of a
  subfamily with fractional transversal number `t` are met by at most `(a^a / c) t^a` points.

The points of a net are chosen one after another. If a member of `𝓕` contains at least `ε n` of the
points and none of the points chosen before, then by the selection lemma some point lies in a fixed
fraction of the hulls of `a` of the points in this member, and none of these hulls contains a point
chosen before.

## References

* N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman, *Point selections and weak ε-nets for convex
  hulls*, Combin. Probab. Comput. 1 (1992), 189–200.
* N. Alon, G. Kalai, J. Matoušek, R. Meshulam, *Transversal numbers for hypergraphs arising in
  geometry*, Adv. in Appl. Math. 29 (2002), 79–101.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

variable {X ι : Type*} {𝓕 : Set (Set X)} {a : ℕ} {c : ℝ}

/-! ### An estimate -/

/-- `(n / a)^a ≤ C(n, a)` for `a ≤ n`. -/
theorem pow_le_pow_mul_choose {a n : ℕ} (h : a ≤ n) : n ^ a ≤ a ^ a * n.choose a := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : (n + 1) ^ a ≤ (a + 1) ^ a * n.choose a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos ha a)
      calc (n + 1) ^ a * a ^ a = ((n + 1) * a) ^ a := (mul_pow _ _ _).symm
        _ ≤ ((a + 1) * n) ^ a := Nat.pow_le_pow_left (by nlinarith) a
        _ = (a + 1) ^ a * n ^ a := mul_pow _ _ _
        _ ≤ (a + 1) ^ a * (a ^ a * n.choose a) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ring
    calc (n + 1) ^ (a + 1) = (n + 1) ^ a * (n + 1) := pow_succ _ _
      _ ≤ (a + 1) ^ a * n.choose a * (n + 1) := Nat.mul_le_mul_right _ h1
      _ = (a + 1) ^ a * ((n + 1) * n.choose a) := by ring
      _ = (a + 1) ^ a * ((n + 1).choose (a + 1) * (a + 1)) := by
        rw [Nat.add_one_mul_choose_eq]
      _ = _ := by ring

/-! ### The selection property -/

/-- **The selection property** of a family `𝓕` of subsets of `X`: for every family of `n ≥ a` points
some point `x` lies in the `𝓕`-hulls of at least `c C(n, a)` of the subfamilies `S` of `a` points,
that is, in all members of `𝓕` that contain the points of `S`. The points may coincide. -/
def HasSelection (𝓕 : Set (Set X)) (a : ℕ) (c : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ (v : Fin n → X), a ≤ n → ∃ x, c * n.choose a ≤
    {S : Finset (Fin n) | #S = a ∧ ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → x ∈ A}.ncard

/-- The selection property for a family of points indexed by a finite set. -/
theorem HasSelection.exists_mul_choose_le (h : HasSelection 𝓕 a c) (v : ι → X) {J : Finset ι}
    (hJ : a ≤ #J) : ∃ x, c * (#J).choose a ≤
      {S : Finset ι | S ⊆ J ∧ #S = a ∧ ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → x ∈ A}.ncard := by
  let e := J.equivFin
  obtain ⟨x, hx⟩ := h (fun i => v (e.symm i)) hJ
  have hf : {S : Finset ι | S ⊆ J ∧ #S = a ∧ ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → x ∈ A}.Finite :=
    J.powerset.finite_toSet.subset fun S hS => mem_coe.2 (mem_powerset.2 hS.1)
  refine ⟨x, hx.trans (Nat.cast_le.2 ?_)⟩
  refine Set.ncard_le_ncard_of_injOn
    (fun S => S.map (e.symm.toEmbedding.trans (Function.Embedding.subtype _))) ?_
    (map_injective _).injOn hf
  rintro S ⟨hS, hx⟩
  refine ⟨fun i hi => ?_, by rw [card_map, hS], fun A hA hSA => hx A hA fun i hi => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hi
    exact (e.symm i).2
  · exact hSA _ (mem_map_of_mem _ hi)

/-- The fraction in the selection property is at most `1`. -/
theorem HasSelection.le_one [Nonempty X] (h : HasSelection 𝓕 a c) : c ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx⟩ := h (fun _ : Fin a => x₀) le_rfl
  rw [Nat.choose_self, Nat.cast_one, mul_one] at hx
  refine hx.trans ?_
  have h1 : {S : Finset (Fin a) | #S = a ∧ ∀ A ∈ 𝓕, (∀ i ∈ S, x₀ ∈ A) → x ∈ A} ⊆ {univ} := by
    rintro S ⟨hS, -⟩
    exact (card_eq_iff_eq_univ S).1 (by simpa using hS)
  exact_mod_cast (Set.ncard_le_ncard h1 (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- **The selection property for large families of points suffices.** If every family of `n ≥ b`
points has a point in the hulls of at least `c C(n, a)` of the subfamilies of `a ≥ 1` points, then
the selection property holds with the constant `min c (1 / C(b, a))`: for `n < b` one hull is
enough. -/
theorem hasSelection_of_forall_le {b : ℕ} (ha : 0 < a)
    (h : ∀ ⦃n : ℕ⦄ (v : Fin n → X), b ≤ n → ∃ x, c * n.choose a ≤
      {S : Finset (Fin n) | #S = a ∧ ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → x ∈ A}.ncard) :
    HasSelection 𝓕 a (min c (1 / b.choose a)) := by
  intro n v hn
  rcases le_or_gt b n with hb | hb
  · obtain ⟨x, hx⟩ := h v hb
    exact ⟨x, (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hx⟩
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a)
      (by simpa using hn)
    obtain ⟨i, hi⟩ := card_pos.1 (hS ▸ ha)
    refine ⟨v i, ?_⟩
    have h1 : 1 ≤ {S : Finset (Fin n) | #S = a ∧
        ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → v i ∈ A}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨S, hS, fun A _ hA => hA i hi⟩
    have h2 : (n.choose a : ℝ) ≤ b.choose a := by exact_mod_cast Nat.choose_le_choose a hb.le
    have h3 : (0 : ℝ) < b.choose a := by exact_mod_cast Nat.choose_pos (hn.trans hb.le)
    calc min c (1 / b.choose a) * (n.choose a : ℝ) ≤ 1 / b.choose a * b.choose a := by
          refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_
          gcongr
      _ = 1 := by field_simp
      _ ≤ _ := by exact_mod_cast h1

/-! ### Weak nets -/

/-- **A selection lemma implies weak ε-nets.** Let `𝓕` have the selection property with `a ≥ 1`
points and the fraction `c > 0`. For every family of `n ≥ 1` points and every `ε > 0` there is a set
`N` of at most `(a / ε)^a / c` points that meets every member of `𝓕` which contains at least `ε n`
of the given points. -/
theorem HasSelection.exists_weakNet (h : HasSelection 𝓕 a c) (ha : 0 < a) (hc : 0 < c)
    [Fintype ι] [Nonempty ι] (v : ι → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset X, (#N : ℝ) ≤ (a / ε) ^ a / c ∧
      ∀ A ∈ 𝓕, ε * Fintype.card ι ≤ {i | v i ∈ A}.ncard → ∃ x ∈ N, x ∈ A := by
  classical
  have : Nonempty X := ⟨v (Classical.arbitrary ι)⟩
  have hc1 := h.le_one
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hncard (A : Set X) : {i | v i ∈ A}.ncard = #{i | v i ∈ A} := by
    rw [← Set.ncard_coe_finset]
    simp
  simp only [hncard]
  rcases lt_or_ge 1 ε with hε1 | hε1
  · -- no set contains more than `n` points
    refine ⟨∅, by simpa using by positivity, fun A _ hA => ?_⟩
    have h1 : (#{i | v i ∈ A} : ℝ) ≤ n := by exact_mod_cast card_le_univ _
    nlinarith
  rcases lt_or_ge (ε * n) a with hs | hs
  · -- few points: all points are taken
    refine ⟨univ.image v, ?_, fun A _ hA => ?_⟩
    · have h1 : (#(univ.image v) : ℝ) ≤ n := by exact_mod_cast card_image_le
      have h2 : (n : ℝ) ≤ a / ε := by
        rw [le_div_iff₀ hε, mul_comm]
        exact hs.le
      have h3 : 1 ≤ (a : ℝ) / ε := by
        rw [one_le_div hε]
        exact hε1.trans ha1
      calc (#(univ.image v) : ℝ) ≤ a / ε := h1.trans h2
        _ ≤ (a / ε) ^ a := le_self_pow₀ h3 ha.ne'
        _ ≤ _ := le_div_self (by positivity) hc hc1
    · have h1 : (0 : ℝ) < #{i | v i ∈ A} := lt_of_lt_of_le (by positivity) hA
      obtain ⟨i, hi⟩ := card_pos.1 (by exact_mod_cast h1 : 0 < #{i | v i ∈ A})
      exact ⟨v i, mem_image_of_mem v (mem_univ i), (mem_filter.1 hi).2⟩
  -- the greedy choice
  set K : ℝ := c * (ε * n / a) ^ a with hK
  have hK0 : 0 < K := by positivity
  let T : X → Finset ι → Prop := fun x S => ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → x ∈ A
  let B : Finset X → Finset (Finset ι) := fun N => {S ∈ univ.powersetCard a | ∃ x ∈ N, T x S}
  have hbound (N : Finset X) (hN : #N * K ≤ #(B N)) : (#N : ℝ) ≤ (a / ε) ^ a / c := by
    have h1 : (#(B N) : ℝ) ≤ n ^ a := by
      have : #(B N) ≤ n ^ a := by
        refine le_trans ?_ (Nat.choose_le_pow n a)
        rw [hn, ← card_univ, ← card_powersetCard]
        exact card_filter_le _ _
      exact_mod_cast this
    have h2 : (n : ℝ) ^ a = (a / ε) ^ a / c * K := by
      rw [hK, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hc.ne', ← mul_pow]
      congr 1
      field_simp
    exact le_of_mul_le_mul_right ((hN.trans h1).trans_eq h2) hK0
  let s : Set ℕ := {k | ∃ N : Finset X, #N = k ∧ #N * K ≤ #(B N)}
  have hs1 : s.Nonempty := ⟨0, ∅, rfl, by simp⟩
  have hs2 : BddAbove s := ⟨⌊((a : ℝ) / ε) ^ a / c⌋₊, by
    rintro _ ⟨N, rfl, hN⟩
    exact Nat.le_floor (hbound N hN)⟩
  obtain ⟨N, hNs, hN⟩ := Nat.sSup_mem hs1 hs2
  refine ⟨N, hbound N hN, fun A hA hAn => ?_⟩
  by_contra! hNA
  set J : Finset ι := {i | v i ∈ A} with hJ
  have hJa : a ≤ #J := by exact_mod_cast hs.trans hAn
  obtain ⟨x, hx⟩ := h.exists_mul_choose_le v hJa
  set D := {S ∈ J.powersetCard a | T x S} with hD
  have hDc : {S : Finset ι | S ⊆ J ∧ #S = a ∧
      ∀ A ∈ 𝓕, (∀ i ∈ S, v i ∈ A) → x ∈ A}.ncard = #D := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S
    simp [hD, T, mem_powersetCard, and_assoc]
  rw [hDc] at hx
  have hKD : K ≤ #D := by
    refine le_trans ?_ hx
    rw [hK]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h1 : (#J : ℝ) ^ a ≤ a ^ a * (#J).choose a := by exact_mod_cast pow_le_pow_mul_choose hJa
    calc (ε * n / a) ^ a ≤ ((#J : ℝ) / a) ^ a := by gcongr
      _ ≤ _ := by
        rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
        exact h1
  have hSA {y : X} {S : Finset ι} (hS : S ∈ D) (hy : T y S) : y ∈ A := hy A hA fun i hi =>
    (mem_filter.1 ((mem_powersetCard.1 (mem_filter.1 hS).1).1 hi)).2
  have hxA : x ∈ A := by
    obtain ⟨S, hS⟩ := card_pos.1 (by exact_mod_cast hK0.trans_le hKD : 0 < #D)
    exact hSA hS (mem_filter.1 hS).2
  have hxN : x ∉ N := fun h => hNA x h hxA
  have hBD : Disjoint (B N) D := disjoint_left.2 fun S hS hSD => by
    obtain ⟨y, hy, hyS⟩ := (mem_filter.1 hS).2
    exact hNA y hy (hSA hSD hyS)
  have hsub : B N ∪ D ⊆ B (insert x N) := union_subset
    (fun S hS => by
      obtain ⟨h1, y, hy, hyS⟩ := mem_filter.1 hS
      exact mem_filter.2 ⟨h1, y, mem_insert_of_mem hy, hyS⟩)
    fun S hS => mem_filter.2 ⟨powersetCard_mono (subset_univ J) (mem_filter.1 hS).1, x,
      mem_insert_self x N, (mem_filter.1 hS).2⟩
  have h1 : #(insert x N) ∈ s := ⟨insert x N, rfl, by
    calc (#(insert x N) : ℝ) * K = #N * K + K := by
          rw [card_insert_of_notMem hxN]
          push_cast
          ring
      _ ≤ #(B N) + #D := add_le_add hN hKD
      _ ≤ _ := by
          rw [← Nat.cast_add, ← card_union_of_disjoint hBD]
          exact_mod_cast card_le_card hsub⟩
  have h2 := le_csSup hs2 h1
  rw [← hNs, card_insert_of_notMem hxN] at h2
  omega

/-- **Weak ε-nets for weighted points.** Let `𝓕` have the selection property with `a ≥ 1` points and
the fraction `c > 0`. For finitely supported probability weights `w` on the points and every `ε > 0`
there is a set `N` of at most `(a / ε)^a / c` points that meets every member of `𝓕` of weight at
least `ε`. -/
theorem HasSelection.exists_weakNet_mass (h : HasSelection 𝓕 a c) (ha : 0 < a) (hc : 0 < c)
    {w : X →₀ ℝ} (hw : 0 ≤ w) (hw1 : mass w Set.univ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset X, (#N : ℝ) ≤ (a / ε) ^ a / c ∧
      ∀ A ∈ 𝓕, ε ≤ mass w A → ∃ x ∈ N, x ∈ A := by
  classical
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  set l : ℕ := Fintype.card w.support with hl
  -- the bound for `ε' = ε M / (M + l)` tends to the bound for `ε`
  have hlim : Filter.Tendsto (fun M : ℕ => ((a : ℝ) / (ε * ((M : ℝ) / (M + l)))) ^ a / c)
      Filter.atTop (nhds ((a / (ε * 1)) ^ a / c)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_natCast_div_add_atTop
      (l : ℝ))) (by positivity)).pow a).div_const c
  rw [mul_one] at hlim
  obtain ⟨M, hM, hM0⟩ := ((hlim.eventually (gt_mem_nhds (Nat.lt_floor_add_one
    ((a / ε) ^ a / c)))).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨m, hm⟩ := exists_multiplicities (y := fun x : w.support => w x) (fun x => hw x) M
  have hsum : ∑ x : w.support, w x = 1 := by
    rw [← hw1, mass_univ]
    exact sum_coe_sort _ _
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hcard : Fintype.card (Σ x : w.support, Fin (m x)) = ∑ x, m x := by simp
  have h1 := (hm univ).1
  have h2 := (hm univ).2
  rw [hsum, mul_one] at h1 h2
  have : Nonempty (Σ x : w.support, Fin (m x)) := by
    rw [← Fintype.card_pos_iff, hcard]
    exact_mod_cast hM0'.trans_le h1
  have hε' : 0 < ε * ((M : ℝ) / (M + l)) := by positivity
  obtain ⟨N, hN, hN'⟩ :=
    h.exists_weakNet ha hc (fun e : Σ x : w.support, Fin (m x) => (e.1 : X)) hε'
  refine ⟨N, ?_, fun A hA hAw => hN' A hA ?_⟩
  · refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ (a / ε) ^ a / c))
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hN.trans_lt hM)
  · have h4 : {e : Σ x : w.support, Fin (m x) | (e.1 : X) ∈ A}.ncard =
        #{e : Σ x : w.support, Fin (m x) | (e.1 : X) ∈ A} := by
      rw [← Set.ncard_coe_finset]
      simp
    rw [h4, hcard, card_filter_sigma m (fun x : w.support => (x : X) ∈ A)]
    refine le_trans ?_ (hm _).1
    have h3 : mass w A = ∑ x ∈ ({x | (x : X) ∈ A} : Finset w.support), w x := by
      rw [mass, sum_filter, sum_filter, ← sum_coe_sort w.support]
    rw [← h3]
    calc ε * ((M : ℝ) / (M + l)) * (∑ x, m x : ℕ) ≤ ε * ((M : ℝ) / (M + l)) * (M + l) :=
          mul_le_mul_of_nonneg_left h2 hε'.le
      _ = M * ε := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hAw hM0'.le

/-! ### Transversal numbers and fractional transversal numbers -/

/-- **From fractional transversals to transversals.** Let `𝓕` have the selection property with
`a ≥ 1` points and the fraction `c > 0`. If a family of members of `𝓕` has a fractional transversal
of total weight `t`, then at most `(a^a / c) t^a` points meet all its members. -/
theorem HasSelection.exists_piercing_of_isFractionalTransversal (h : HasSelection 𝓕 a c)
    (ha : 0 < a) (hc : 0 < c) {U : ι → Set X} (hU : ∀ i, U i ∈ 𝓕) {w : X →₀ ℝ}
    (hw : IsFractionalTransversal U w) :
    ∃ N : Finset X, (#N : ℝ) ≤ a ^ a / c * mass w Set.univ ^ a ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := mass_nonneg hw.1 Set.univ
    exact ⟨∅, by simpa using by positivity, fun i => hι.elim i⟩
  set t := mass w Set.univ with ht
  have ht1 : 0 < t := by
    refine (zero_lt_one.trans_le (hw.2 i₀)).trans_le ?_
    rw [ht, mass_univ, mass]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw.1 x
  obtain ⟨N, hN, hNU⟩ := h.exists_weakNet_mass ha hc (w := t⁻¹ • w)
    (smul_nonneg (inv_nonneg.2 ht1.le) hw.1)
    (by rw [mass_smul (inv_ne_zero ht1.ne'), ← ht, inv_mul_cancel₀ ht1.ne']) (inv_pos.2 ht1)
  refine ⟨N, hN.trans_eq ?_, fun i => hNU _ (hU i) ?_⟩
  · rw [div_inv_eq_mul, mul_pow]
    ring
  · rw [mass_smul (inv_ne_zero ht1.ne')]
    exact le_mul_of_one_le_right (inv_nonneg.2 ht1.le) (hw.2 i)

/-- **The transversal number is bounded by a power of the fractional transversal number.** Let `𝓕`
have the selection property with `a ≥ 1` points and the fraction `c > 0`. For every finite family of
nonempty members of `𝓕` with fractional transversal number `τ*` at most `(a^a / c) (τ*)^a` points
meet all members. -/
theorem HasSelection.exists_piercing_le_fractionalTransversalNumber (h : HasSelection 𝓕 a c)
    (ha : 0 < a) (hc : 0 < c) [Finite ι] {U : ι → Set X} (hU : ∀ i, U i ∈ 𝓕)
    (hne : ∀ i, (U i).Nonempty) :
    ∃ N : Finset X, (#N : ℝ) ≤ a ^ a / c * fractionalTransversalNumber U ^ a ∧
      ∀ i, ∃ x ∈ N, x ∈ U i := by
  have := Fintype.ofFinite ι
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hne
  have h1 : IsLeast {t | ∃ w : X →₀ ℝ, IsFractionalTransversal U w ∧ mass w Set.univ = t}
      (mass w Set.univ) := ⟨⟨w, hw, rfl⟩, by
    rintro _ ⟨w', hw', rfl⟩
    exact hwy.trans_le (hy.sum_le hw')⟩
  rw [fractionalTransversalNumber, h1.csInf_eq]
  exact h.exists_piercing_of_isFractionalTransversal ha hc hU hw

end TopComb.Piercing

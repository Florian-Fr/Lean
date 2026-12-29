module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import TopComb.MatroidHVectors.PureOSequences

/-!
# Order ideals of partial transversals and powers

Let `c : β → γ` assign classes to the elements of a finite set `β`, and let `a` be a natural number.
The monomials in the variables `x_0, …, x_{a-1}` and `y_b` for `b : β` that are squarefree in the
`y_b`, with at most one `y_b` for every class, form the order ideals of J. DeLoera, Y. Kemper and
S. Klee, *h-vectors of small matroid complexes* (arXiv:1106.2576), Sections 2 and 4. Such a monomial
is given by a pair of a set `J : Finset β` on which `c` is injective and an exponent
`m : Fin a → ℕ`.

* `TopComb.MatroidHVectors.layer c a k`: these monomials of degree `k`;
* `TopComb.MatroidHVectors.card_layer`: their number;
* `TopComb.MatroidHVectors.isPureOSequence_of_cover`: the monomials of degree less than `r` together
  with a set `K` of monomials of degree `r` that covers them form a pure order ideal;
* `TopComb.MatroidHVectors.isPureOSequence_layer`: the monomials of degree at most `r` form a pure
  order ideal;
* `TopComb.MatroidHVectors.exists_cover`, `TopComb.MatroidHVectors.exists_cover_of_forall_eq`: small
  sets of monomials of degree `3` that cover those of degree `2`.
-/

@[expose] public section

open Finset

namespace TopComb.MatroidHVectors

variable {β γ : Type*} [Fintype β] {c : β → γ} {a k r : ℕ}

open Classical in
/-- The sets of `j` elements that contain at most one element of every class. -/
noncomputable def transversals (c : β → γ) (j : ℕ) : Finset (Finset β) :=
  {J ∈ powersetCard j univ | Set.InjOn c J}

theorem mem_transversals {j : ℕ} {J : Finset β} :
    J ∈ transversals c j ↔ #J = j ∧ Set.InjOn c J := by
  simp [transversals]

theorem card_transversals_zero (c : β → γ) : #(transversals c 0) = 1 := by
  rw [card_eq_one]
  refine ⟨∅, Finset.ext fun J => ?_⟩
  rw [mem_transversals, mem_singleton, card_eq_zero]
  exact ⟨fun h => h.1, by rintro rfl; simp⟩

theorem card_transversals_one (c : β → γ) : #(transversals c 1) = Fintype.card β := by
  rw [← card_univ, ← Nat.choose_one_right #(univ : Finset β), ← card_powersetCard]
  congr 1
  ext J
  rw [mem_transversals, mem_powersetCard_univ, and_iff_left_iff_imp]
  intro h
  obtain ⟨b, rfl⟩ := card_eq_one.mp h
  simp

open Classical in
/-- The monomials of degree `k` in the order ideal. -/
noncomputable def layer (c : β → γ) (a k : ℕ) : Finset (Finset β × (Fin a → ℕ)) :=
  (antidiagonal k).biUnion fun p => transversals c p.1 ×ˢ piAntidiag univ p.2

theorem mem_layer {p : Finset β × (Fin a → ℕ)} :
    p ∈ layer c a k ↔ Set.InjOn c p.1 ∧ #p.1 + ∑ i, p.2 i = k := by
  simp only [layer, mem_biUnion, mem_product, mem_transversals, mem_piAntidiag, mem_antidiagonal,
    Prod.exists]
  constructor
  · rintro ⟨i, j, rfl, ⟨rfl, h⟩, rfl, -⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, h2, ⟨rfl, h1⟩, rfl, fun i _ => mem_univ i⟩

theorem card_piAntidiag_univ (a n : ℕ) :
    #(piAntidiag (univ : Finset (Fin a)) n) = a.multichoose n := by
  have h := card_finsuppAntidiag_nat_eq_multichoose (s := (univ : Finset (Fin a))) n
  rw [Finset.card_fin] at h
  rw [← h, finsuppAntidiag, card_map, card_attach]

/-- The number of monomials of degree `k`. -/
theorem card_layer (c : β → γ) (a k : ℕ) :
    #(layer c a k) = ∑ p ∈ antidiagonal k, #(transversals c p.1) * a.multichoose p.2 := by
  classical
  rw [layer, card_biUnion]
  · exact sum_congr rfl fun p _ => by rw [card_product, card_piAntidiag_univ]
  · intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_product, mem_transversals, mem_piAntidiag] at hx hx'
    exact hpq (Prod.ext (hx.1.1.symm.trans hx'.1.1) (hx.2.1.symm.trans hx'.2.1))

theorem card_layer_zero (c : β → γ) (a : ℕ) : #(layer c a 0) = 1 := by
  simp [card_layer, card_transversals_zero]

theorem card_layer_one (c : β → γ) (a : ℕ) : #(layer c a 1) = a + Fintype.card β := by
  rw [card_layer, show antidiagonal 1 = {(0, 1), (1, 0)} from rfl, sum_pair (by simp)]
  simp [card_transversals_zero, card_transversals_one]

theorem card_layer_two (c : β → γ) (a : ℕ) :
    #(layer c a 2) = a.multichoose 2 + Fintype.card β * a + #(transversals c 2) := by
  rw [card_layer, show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl, sum_insert (by simp),
    sum_pair (by simp)]
  simp [card_transversals_zero, card_transversals_one, add_assoc]

theorem card_layer_three (c : β → γ) (a : ℕ) :
    #(layer c a 3) = a.multichoose 3 + Fintype.card β * a.multichoose 2 +
      #(transversals c 2) * a + #(transversals c 3) := by
  rw [card_layer, show antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} from rfl,
    sum_insert (by simp), sum_insert (by simp), sum_pair (by simp)]
  simp [card_transversals_zero, card_transversals_one, add_assoc]

/-! ### Pure order ideals -/

/-- The monomials of degree less than `r` together with a set `K` of monomials of degree `r` form a
pure order ideal, if every monomial of smaller degree divides an element of `K`. -/
theorem isPureOSequence_of_cover {K : Finset (Finset β × (Fin a → ℕ))} (hK : K ⊆ layer c a r)
    (hcov : ∀ k < r, ∀ p ∈ layer c a k, ∃ q ∈ K, p ≤ q) (hne : K.Nonempty) {h : ℕ → ℤ}
    (h1 : ∀ k < r, h k = #(layer c a k)) (h2 : h r = #K) (h3 : ∀ k, r < k → h k = 0) :
    IsPureOSequence h := by
  classical
  let deg : Finset β × (Fin a → ℕ) → ℕ := fun p => #p.1 + ∑ i, p.2 i
  let O := (range r).biUnion (fun k => layer c a k) ∪ K
  have hO : ∀ p, p ∈ O ↔ (Set.InjOn c p.1 ∧ deg p < r) ∨ p ∈ K := by
    intro p
    simp only [O, mem_union, mem_biUnion, mem_range, mem_layer]
    refine or_congr ⟨?_, fun h => ⟨_, h.2, h.1, rfl⟩⟩ Iff.rfl
    rintro ⟨k, hk, h, rfl⟩
    exact ⟨h, hk⟩
  have hdegK : ∀ p ∈ K, deg p = r := fun p hp => (mem_layer.mp (hK hp)).2
  have hmono : ∀ p q : Finset β × (Fin a → ℕ), p ≤ q → deg p ≤ deg q := fun p q h =>
    add_le_add (card_le_card h.1) (sum_le_sum fun i _ => h.2 i)
  refine isPureOSequence_of_embedding (ι := Fin a ⊕ β) (O := O) (deg := deg) (e := r)
    (Φ := fun p => Finsupp.equivFunOnFinite.symm
      (Sum.elim p.2 fun b => if b ∈ p.1 then 1 else 0))
    (fun p q => ?_) (fun m p hm => ?_) (fun p => ?_) ?_ (fun p q hqp hp => ?_) (fun p hp => ?_)
    fun k => ?_
  · constructor
    · refine fun h => ⟨fun b hb => ?_, fun i => by simpa using h (.inl i)⟩
      have h1 := h (.inr b)
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr, ite_eq_left hb] at h1
      by_contra h2
      rw [ite_eq_right h2] at h1
      omega
    · rintro ⟨h1, h2⟩ (i | b)
      · simpa using h2 i
      · simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr]
        split_ifs with h3 h4
        · exact le_rfl
        · exact (h4 (h1 h3)).elim
        · exact zero_le
        · exact le_rfl
  · refine ⟨(univ.filter fun b => m (.inr b) ≠ 0, fun i => m (.inl i)), ?_⟩
    ext (i | b)
    · simp
    · have h1 := hm (.inr b)
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr] at h1
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr, mem_filter, mem_univ,
        true_and]
      split_ifs at h1 ⊢ <;> omega
  · rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    simp [deg, add_comm]
  · exact hne.mono subset_union_right
  · rw [mem_coe, hO] at hp ⊢
    have hinj : Set.InjOn c q.1 := by
      have h1 : Set.InjOn c p.1 := hp.elim (·.1) fun h => (mem_layer.mp (hK h)).1
      exact h1.mono (coe_subset.mpr hqp.1)
    have hdeg : deg q ≤ deg p := hmono q p hqp
    rcases hp with hp | hp
    · exact .inl ⟨hinj, hdeg.trans_lt hp.2⟩
    · rcases hdeg.eq_or_lt with h | h
      · have hc : #q.1 ≤ #p.1 := card_le_card hqp.1
        have hs : ∑ i, q.2 i ≤ ∑ i, p.2 i := sum_le_sum fun i _ => hqp.2 i
        have h' : #q.1 + ∑ i, q.2 i = #p.1 + ∑ i, p.2 i := h
        have e1 : q.1 = p.1 := eq_of_subset_of_card_le hqp.1 (by omega)
        have e2 : q.2 = p.2 := funext fun i =>
          (sum_eq_sum_iff_of_le fun i _ => hqp.2 i).mp (by omega) i (mem_univ i)
        exact .inr (Prod.ext e1 e2 ▸ hp)
      · exact .inl ⟨hinj, h.trans_eq (hdegK p hp)⟩
  · rcases (hO p).mp hp with h | h
    · obtain ⟨q, hq, hpq⟩ := hcov _ h.2 p (mem_layer.mpr ⟨h.1, rfl⟩)
      exact ⟨q, (hO q).mpr (.inr hq), hpq, hdegK q hq⟩
    · exact ⟨p, hp, le_rfl, hdegK p h⟩
  · rcases lt_trichotomy k r with h | rfl | h
    · rw [h1 k h]
      congr 2
      ext p
      rw [mem_filter, hO, mem_layer]
      constructor
      · exact fun h' => ⟨.inl ⟨h'.1, h'.2.trans_lt h⟩, h'.2⟩
      · rintro ⟨h' | h', h''⟩
        · exact ⟨h'.1, h''⟩
        · exact absurd (hdegK p h') (by omega)
    · rw [h2]
      congr 2
      ext p
      rw [mem_filter, hO]
      constructor
      · exact fun h' => ⟨.inr h', hdegK p h'⟩
      · rintro ⟨h' | h', h''⟩
        · omega
        · exact h'
    · rw [h3 k h, eq_comm, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hp h'
      rcases (hO p).mp hp with h'' | h''
      · omega
      · have := hdegK p h''
        omega

/-- A monomial that contains no variable `y_b` of some class, or a monomial for `a ≥ 1`, divides a
monomial whose degree is larger by one. -/
theorem exists_le_layer_succ [DecidableEq γ] (h : 0 < a ∨ k < #(univ.image c))
    {p : Finset β × (Fin a → ℕ)} (hp : p ∈ layer c a k) : ∃ q ∈ layer c a (k + 1), p ≤ q := by
  classical
  rw [mem_layer] at hp
  by_cases ha : 0 < a
  · refine ⟨(p.1, p.2 + Pi.single ⟨0, ha⟩ 1), mem_layer.mpr ⟨hp.1, ?_⟩, le_rfl, ?_⟩
    · simp [sum_add_distrib, ← add_assoc, hp.2]
    · exact le_add_of_nonneg_right fun i => zero_le
  · have hk := h.resolve_left ha
    have h1 : ¬ univ.image c ⊆ p.1.image c := fun h1 => by
      have := (card_le_card h1).trans card_image_le
      omega
    obtain ⟨x, hx, hx'⟩ := not_subset.mp h1
    obtain ⟨b, -, rfl⟩ := mem_image.mp hx
    have hb : b ∉ p.1 := fun h => hx' (mem_image_of_mem c h)
    refine ⟨(insert b p.1, p.2), mem_layer.mpr ⟨?_, ?_⟩, subset_insert _ _, le_rfl⟩
    · rw [coe_insert, Set.injOn_insert (by simpa using hb)]
      refine ⟨hp.1, ?_⟩
      rintro ⟨b', hb', h2⟩
      exact hx' (h2 ▸ mem_image_of_mem c hb')
    · dsimp only
      rw [card_insert_of_notMem hb]
      omega

/-- Every monomial divides monomials of all larger degrees up to `r`, for `a ≥ 1` or if there are at
least `r` classes. -/
theorem exists_le_layer [DecidableEq γ] (h : 0 < a ∨ r ≤ #(univ.image c)) (hk : k ≤ r)
    {p : Finset β × (Fin a → ℕ)} (hp : p ∈ layer c a k) : ∃ q ∈ layer c a r, p ≤ q := by
  induction r, hk using Nat.le_induction with
  | base => exact ⟨p, hp, le_rfl⟩
  | succ r hr ih =>
    obtain ⟨q, hq, hpq⟩ := ih (h.imp_right fun h => by omega)
    obtain ⟨q', hq', hqq⟩ := exists_le_layer_succ (h.imp_right fun h => by omega) hq
    exact ⟨q', hq', hpq.trans hqq⟩

/-- The monomials of degree at most `r` form a pure order ideal. -/
theorem isPureOSequence_layer (c : β → γ) (a r : ℕ) :
    IsPureOSequence fun k => if k ≤ r then (#(layer c a k) : ℤ) else 0 := by
  classical
  have key : ∀ e ≤ r, (0 < a ∨ e ≤ #(univ.image c)) → (∀ k, e < k → k ≤ r → layer c a k = ∅) →
      IsPureOSequence fun k => if k ≤ r then (#(layer c a k) : ℤ) else 0 := by
    intro e he h h0
    refine isPureOSequence_of_cover (c := c) (a := a) (r := e) Subset.rfl
      (fun k hk p hp => exists_le_layer h hk.le hp) ?_ (fun k hk => ite_eq_left (by omega))
      (ite_eq_left he) fun k hk => ?_
    · obtain ⟨q, hq, -⟩ := exists_le_layer (c := c) (a := a) (k := 0) (p := (∅, 0)) h (zero_le)
        (mem_layer.mpr (by simp))
      exact ⟨q, hq⟩
    · split_ifs with hkr
      · rw [h0 k hk hkr, card_empty, Nat.cast_zero]
      · rfl
  by_cases h : 0 < a ∨ r ≤ #(univ.image c)
  · exact key r le_rfl h fun k h1 h2 => by omega
  · push Not at h
    refine key _ h.2.le (.inr le_rfl) fun k hk _ => ?_
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_layer] at hp
    have h1 : ∑ i, p.2 i = 0 := by
      have : a = 0 := by omega
      subst this
      simp
    have h2 : #p.1 = #(p.1.image c) := (card_image_of_injOn hp.1).symm
    have h3 := card_le_card (image_subset_image (f := c) (subset_univ p.1))
    omega

/-! ### Covers of the monomials of degree two -/

theorem exists_eq_add_single {m : Fin a → ℕ} {n : ℕ} (h : ∑ i, m i = n + 1) :
    ∃ (i : Fin a) (m' : Fin a → ℕ), m = m' + Pi.single i 1 ∧ ∑ i, m' i = n := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne n.succ_ne_zero)
  have hm : m = (m - Pi.single i 1) + Pi.single i 1 := funext fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [hj]
  refine ⟨i, m - Pi.single i 1, hm, ?_⟩
  have h1 := congrArg (fun f : Fin a → ℕ => ∑ i, f i) hm
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true] at h1
  omega

theorem exists_eq_single {m : Fin a → ℕ} (h : ∑ i, m i = 1) : ∃ i, m = Pi.single i 1 := by
  obtain ⟨i, m', rfl, h'⟩ := exists_eq_add_single h
  refine ⟨i, ?_⟩
  have : m' = 0 := funext fun j => (sum_eq_zero_iff.mp h') j (mem_univ j)
  rw [this, zero_add]

theorem single_le_single_of_le (i : Fin a) {x y : ℕ} (h : x ≤ y) :
    (Pi.single i x : Fin a → ℕ) ≤ Pi.single i y := fun j => by
  by_cases hj : j = i
  · subst hj
    simpa using h
  · simp [hj]

/-- The monomials of degree `2` are covered by at most `|L_2| - |L_1| + 1` monomials of degree `3`,
where `L_k` is the set of the monomials of degree `k`, if `a ≥ 2`, or if `a = 1` and no class
contains all elements. -/
theorem exists_cover (ha : 0 < a) (h : 2 ≤ a ∨ ∀ b, ∃ b', c b ≠ c b') :
    ∃ K ⊆ layer c a 3, #K + #(layer c a 1) ≤ #(layer c a 2) + 1 ∧
      ∀ p ∈ layer c a 2, ∃ q ∈ K, p ≤ q := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  let A := (transversals c 2).image fun J => (J, (Pi.single 0 1 : Fin (n + 1) → ℕ))
  let B := (univ : Finset (β × Fin n)).image fun p =>
    (({p.1} : Finset β), (Pi.single 0 1 + Pi.single p.2.succ 1 : Fin (n + 1) → ℕ))
  let D := (univ : Finset (Σ j : Fin (n + 1), Fin j)).image fun p =>
    ((∅ : Finset β), (Pi.single ⟨p.2, p.2.2.trans p.1.2⟩ 2 + Pi.single p.1 1 : Fin (n + 1) → ℕ))
  let E : Finset (Finset β × (Fin (n + 1) → ℕ)) := {(∅, Pi.single (Fin.last n) 3)}
  have hD : (Fintype.card (Σ j : Fin (n + 1), Fin j)) * 2 = (n + 1) * n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range fun i => i, sum_range_id_mul_two, Nat.add_sub_cancel]
  refine ⟨A ∪ B ∪ D ∪ E, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_union, or_assoc] at hp
    rw [mem_layer]
    rcases hp with hp | hp | hp | hp
    · obtain ⟨J, hJ, rfl⟩ := mem_image.mp hp
      rw [mem_transversals] at hJ
      simp [hJ]
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      simp [sum_add_distrib]
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      simp [sum_add_distrib]
    · rw [mem_singleton.mp hp]
      simp
  · have h1 : #A ≤ #(transversals c 2) := card_image_le
    have h2 : #B ≤ Fintype.card β * n := card_image_le.trans (by simp)
    have h3 : #D ≤ Fintype.card (Σ j : Fin (n + 1), Fin j) := card_image_le
    have h4 : #(A ∪ B ∪ D ∪ E) ≤ #A + #B + #D + #E :=
      (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _)
    have h5 : #E = 1 := card_singleton _
    have h6 : (n + 1).multichoose 2 * 2 = (n + 2) * (n + 1) := by
      rw [Nat.multichoose_eq, Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    rw [card_layer_one, card_layer_two]
    nlinarith
  · rintro ⟨J, m⟩ hp
    rw [mem_layer] at hp
    obtain ⟨hJ, hm⟩ := hp
    dsimp only at hJ hm
    have hcard : #J ≤ 2 := by omega
    obtain hJ' | hJ' | hJ' : #J = 0 ∨ #J = 1 ∨ #J = 2 := by omega
    · rw [card_eq_zero.mp hJ']
      obtain ⟨i, m', rfl, hm'⟩ := exists_eq_add_single (m := m) (n := 1) (by omega)
      obtain ⟨j, rfl⟩ := exists_eq_single hm'
      have key : ∀ i j : Fin (n + 1), i < j → ∃ q ∈ A ∪ B ∪ D ∪ E,
          ((∅ : Finset β), (Pi.single i 1 + Pi.single j 1 : Fin (n + 1) → ℕ)) ≤ q := by
        intro i j hij
        refine ⟨(∅, Pi.single i 2 + Pi.single j 1), ?_, le_rfl, add_le_add_left ?_ _⟩
        · simp only [mem_union]
          exact .inl (.inr (mem_image.mpr ⟨⟨j, ⟨i, hij⟩⟩, mem_univ _, rfl⟩))
        · exact single_le_single_of_le i one_le_two
      rcases lt_trichotomy i j with hij | rfl | hij
      · obtain ⟨q, hq, hq'⟩ := key i j hij
        exact ⟨q, hq, by rwa [add_comm (Pi.single j 1 : Fin (n + 1) → ℕ)]⟩
      · rw [← Pi.single_add]
        rcases (Fin.le_last i).eq_or_lt with rfl | hi
        · exact ⟨_, mem_union_right _ (mem_singleton_self _), le_rfl,
            single_le_single_of_le _ (by norm_num)⟩
        · refine ⟨(∅, Pi.single i 2 + Pi.single (Fin.last n) 1), ?_, le_rfl,
            le_add_of_nonneg_right fun _ => zero_le⟩
          simp only [mem_union]
          exact .inl (.inr (mem_image.mpr ⟨⟨Fin.last n, ⟨i, hi⟩⟩, mem_univ _, rfl⟩))
      · exact key j i hij
    · obtain ⟨b, rfl⟩ := card_eq_one.mp hJ'
      obtain ⟨i, rfl⟩ := exists_eq_single (by omega : ∑ i, m i = 1)
      have hB : ∀ j : Fin n, (({b} : Finset β),
          (Pi.single 0 1 + Pi.single j.succ 1 : Fin (n + 1) → ℕ)) ∈ A ∪ B ∪ D ∪ E := by
        intro j
        simp only [mem_union]
        exact .inl (.inl (.inr (mem_image.mpr ⟨(b, j), mem_univ _, rfl⟩)))
      refine Fin.cases ?_ (fun j => ?_) i
      · by_cases hn : 0 < n
        · exact ⟨_, hB ⟨0, hn⟩, le_rfl, le_add_of_nonneg_right fun _ => zero_le⟩
        · obtain ⟨b', hb'⟩ := h.resolve_left (by omega) b
          have hne : b ≠ b' := fun h => hb' (congrArg c h)
          refine ⟨({b, b'}, Pi.single 0 1), ?_, by simp, le_rfl⟩
          simp only [mem_union]
          refine .inl (.inl (.inl (mem_image.mpr ⟨_, mem_transversals.mpr ⟨card_pair hne, ?_⟩,
            rfl⟩)))
          rw [coe_pair, Set.injOn_pair]
          exact fun h => absurd h hb'
      · exact ⟨_, hB j, le_rfl, le_add_of_nonneg_left fun _ => zero_le⟩
    · have hm0 : m = 0 := funext fun j => (sum_eq_zero_iff.mp (by omega : ∑ i, m i = 0)) j
        (mem_univ j)
      refine ⟨(J, Pi.single 0 1), ?_, le_rfl, hm0 ▸ fun _ => zero_le⟩
      simp only [mem_union]
      exact .inl (.inl (.inl (mem_image.mpr ⟨J, mem_transversals.mpr ⟨hJ', hJ⟩, rfl⟩)))

/-- If `a = 1` and all elements are in one class, the monomials of degree `2` are covered by `|β|`
monomials of degree `3`. -/
theorem exists_cover_of_forall_eq [Nonempty β] (h : ∀ b b', c b = c b') :
    ∃ K ⊆ layer c 1 3, #K ≤ Fintype.card β ∧ ∀ p ∈ layer c 1 2, ∃ q ∈ K, p ≤ q := by
  classical
  let K := (univ : Finset β).image fun b => (({b} : Finset β), (Pi.single 0 2 : Fin 1 → ℕ))
  have hK : ∀ b, (({b} : Finset β), (Pi.single 0 2 : Fin 1 → ℕ)) ∈ K := fun b =>
    mem_image.mpr ⟨b, mem_univ b, rfl⟩
  refine ⟨K, fun p hp => ?_, card_image_le, ?_⟩
  · obtain ⟨b, -, rfl⟩ := mem_image.mp hp
    rw [mem_layer]
    simp
  · rintro ⟨J, m⟩ hp
    rw [mem_layer] at hp
    obtain ⟨hJ, hm⟩ := hp
    dsimp only at hJ hm
    have hm' : m ≤ Pi.single 0 2 := fun i => by
      have h1 : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
      have h2 : (Pi.single 0 2 : Fin 1 → ℕ) i = 2 := by
        rw [Subsingleton.elim i 0, Pi.single_eq_same]
      exact (by omega : m i ≤ 2).trans_eq h2.symm
    rcases J.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨_, hK (Classical.arbitrary β), empty_subset _, hm'⟩
    · refine ⟨_, hK b, fun b' hb' => ?_, hm'⟩
      exact mem_singleton.mpr (hJ hb' hb (h b' b))

end TopComb.MatroidHVectors

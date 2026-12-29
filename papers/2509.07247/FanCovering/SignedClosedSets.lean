module

public import FanCovering.EvenDistribution
public import FanCovering.ColorfulCorollaries
import Mathlib.Logic.Equiv.Fintype

/-!
# Signed closed sets on spheres and balls

K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*, Ann. of
Math. 56 (1952), 431–437, has the following consequences of the combinatorial lemma. They are
derived here from the covering theorem `FanCovering.theorem_1_1`.

* `fan_signed_closed_sets` (Theorem 1): closed sets `F i`, `F' i` in `Sⁿ`, disjoint for each `i`,
  such that every point `p` has an `i` with `p ∈ F i`, `-p ∈ F' i` or `p ∈ F' i`, `-p ∈ F i`;
* `fan_odd_functions` (Corollary 1): odd continuous functions on `Sⁿ` without a common zero;
* `fan_signed_closed_sets_ball` (Corollary 2): closed sets `A i`, `A' i` that cover the ball `Bⁿ`,
  are disjoint for each `i` and satisfy the condition of Theorem 1 on the boundary sphere;
* `exists_mem_iff_neg_mem_of_card_eq` (remark after Theorem 2): for `n + 2` closed sets that cover
  `Sⁿ` and contain no antipodal points, any `⌊(n + 3) / 2⌋` of the sets have a common point whose
  antipode is common to the other sets.

For Corollary 2 the ball is enlarged by a collar, on which only the points `p` of the boundary with
`p ∈ A i` and `-p ∈ A' i` are used, and the sphere is covered by the enlarged sets on the upper
hemisphere and their antipodal copies on the lower one.
-/

@[expose] public section

noncomputable section

open Set Metric TopComb TopComb.Examples

namespace FanCovering

/-- A strictly increasing sequence of `k` indices below `m` has `k ≤ m`. -/
theorem le_of_strictMono_fin {k m : ℕ} {i : Fin k → Fin m} (hi : StrictMono i) : k ≤ m := by
  simpa using Fintype.card_le_of_injective i hi.injective

/-- **Theorem 1 of Fan (1952)**. Let `F i`, `F' i`, `i < m`, be closed subsets of `Sⁿ` with
`F i ∩ F' i = ∅`, such that for every point `p` there is an index `i` with `p ∈ F i` and `-p ∈ F' i`
or with `p ∈ F' i` and `-p ∈ F i`. Then there are indices `i 0 < i 1 < ⋯ < i n` and a point in
`F (i 0) ∩ F' (i 1) ∩ F (i 2) ∩ ⋯`. In particular `m ≥ n + 1` (`le_of_strictMono_fin`). The sets
`F' i` are the sets with negative index of the paper. -/
theorem fan_signed_closed_sets {n m : ℕ} {F F' : Fin m → Set (Sphere n)}
    (hF : ∀ i, IsClosed (F i)) (hF' : ∀ i, IsClosed (F' i)) (hdisj : ∀ i, Disjoint (F i) (F' i))
    (hcov : ∀ p, ∃ i, (p ∈ F i ∧ -p ∈ F' i) ∨ (p ∈ F' i ∧ -p ∈ F i)) :
    ∃ i : Fin (n + 1) → Fin m, StrictMono i ∧
      ∃ p, ∀ j : Fin (n + 1), p ∈ if Even (j : ℕ) then F (i j) else F' (i j) := by
  obtain ⟨p₀⟩ := sphere_nonempty n
  obtain ⟨i₀, -⟩ := hcov p₀
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by have := i₀.pos; omega⟩
  let C : AntipodalCover n M :=
    { A := fun i => F i ∩ (fun p => -p) ⁻¹' F' i
      closed := fun i => (hF i).inter ((hF' i).preimage continuous_neg)
      disj := fun i x hx hx' => by
        have h1 : - -x ∈ F' i := hx'.2
        rw [neg_neg] at h1
        exact Set.disjoint_left.1 (hdisj i) hx.1 h1
      cover := fun x => by
        obtain ⟨i, hi | hi⟩ := hcov x
        · exact ⟨i, Or.inl ⟨hi.1, hi.2⟩⟩
        · refine ⟨i, Or.inr ⟨hi.2, ?_⟩⟩
          change - -x ∈ F' i
          rw [neg_neg]
          exact hi.1 }
  obtain ⟨i, hi, y, hy⟩ := theorem_1_1 C
  refine ⟨i, hi, -y, fun j => ?_⟩
  have h := hy j
  split_ifs at h ⊢
  · exact h.1
  · exact h.2

/-- **Corollary 1 of Fan (1952)**. Let `f i`, `i < m`, be odd continuous real functions on `Sⁿ`
without a common zero. Then there are indices `i 0 < i 1 < ⋯ < i n` and a point `p` such that
`f (i j) p = (-1) ^ j * max |f k p|` for all `j`, the maximum over all `k`. In particular
`m ≥ n + 1` (`le_of_strictMono_fin`). -/
theorem fan_odd_functions {n m : ℕ} {f : Fin m → Sphere n → ℝ} (hf : ∀ i, Continuous (f i))
    (hodd : ∀ i p, f i (-p) = -f i p) (hzero : ∀ p, ∃ i, f i p ≠ 0) :
    ∃ i : Fin (n + 1) → Fin m, StrictMono i ∧
      ∃ p, ∀ j : Fin (n + 1), f (i j) p = (-1) ^ (j : ℕ) * ⨆ k, |f k p| := by
  have hbdd : ∀ p, BddAbove (Set.range fun k => |f k p|) := fun p => (Set.finite_range _).bddAbove
  have hpos : ∀ p, 0 < ⨆ k, |f k p| := fun p => by
    obtain ⟨i, hi⟩ := hzero p
    exact (abs_pos.2 hi).trans_le (le_ciSup (hbdd p) i)
  have hneg : ∀ p, ⨆ k, |f k (-p)| = ⨆ k, |f k p| := fun p => by simp only [hodd, abs_neg]
  -- the sets where `s * f i` is the largest absolute value
  let F : ℝ → Fin m → Set (Sphere n) := fun s i => {p | ∀ k, |f k p| ≤ s * f i p}
  have hFmem : ∀ s i p, p ∈ F s i → (s = 1 ∨ s = -1) → s * f i p = ⨆ k, |f k p| := by
    intro s i p hp hs
    have : Nonempty (Fin m) := ⟨i⟩
    refine le_antisymm (le_trans ?_ (le_ciSup (hbdd p) i)) (ciSup_le hp)
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _
  have hclosed : ∀ s i, IsClosed (F s i) := fun s i => by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (hf k).abs (continuous_const.mul (hf i))
  obtain ⟨i, hi, p, hp⟩ := fan_signed_closed_sets (F := F 1) (F' := F (-1)) (hclosed 1)
    (hclosed (-1)) (fun i => Set.disjoint_left.2 fun p hp hp' => by
      have h1 := hFmem 1 i p hp (Or.inl rfl)
      have h2 := hFmem (-1) i p hp' (Or.inr rfl)
      have h3 := hpos p
      linarith) (fun p => by
      obtain ⟨i₀, -⟩ := hzero p
      have : Nonempty (Fin m) := ⟨i₀⟩
      obtain ⟨i, hi⟩ := Finite.exists_max fun k => |f k p|
      refine ⟨i, ?_⟩
      rcases abs_choice (f i p) with h | h
      · refine Or.inl ⟨fun k => ?_, fun k => ?_⟩
        · rw [one_mul, ← h]
          exact hi k
        · rw [hodd, hodd, abs_neg, neg_mul_neg, one_mul, ← h]
          exact hi k
      · refine Or.inr ⟨fun k => ?_, fun k => ?_⟩
        · rw [neg_one_mul, ← h]
          exact hi k
        · rw [hodd, hodd, abs_neg, one_mul, ← h]
          exact hi k)
  refine ⟨i, hi, p, fun j => ?_⟩
  have h := hp j
  split_ifs at h with hj
  · rw [← hFmem 1 _ _ h (Or.inl rfl), hj.neg_one_pow, one_mul, one_mul]
  · rw [← hFmem (-1) _ _ h (Or.inr rfl), (Nat.not_even_iff_odd.1 hj).neg_one_pow]
    ring

/-! ### Closed sets in the ball -/

/-- The last `n` coordinates of a point of `Sⁿ`, moved radially to the boundary of the unit ball if
their norm is at least `1 / 2`, and doubled otherwise. -/
def ballCollarMap {n : ℕ} (p : Sphere n) : EuclideanSpace ℝ (Fin n) :=
  (max ‖(WithLp.toLp 2 fun i : Fin n => p.val i.succ : EuclideanSpace ℝ (Fin n))‖ (1 / 2))⁻¹ •
    WithLp.toLp 2 fun i : Fin n => p.val i.succ

theorem continuous_collarMap {n : ℕ} : Continuous (ballCollarMap (n := n)) := by
  have h : Continuous fun p : Sphere n =>
      (WithLp.toLp 2 fun i : Fin n => p.val i.succ : EuclideanSpace ℝ (Fin n)) := by fun_prop
  refine Continuous.smul (Continuous.inv₀ (h.norm.max continuous_const) fun p => ?_) h
  exact (lt_of_lt_of_le one_half_pos (le_max_right _ _)).ne'

theorem collarMap_neg {n : ℕ} (p : Sphere n) : ballCollarMap (-p) = -ballCollarMap p := by
  have h : (WithLp.toLp 2 fun i : Fin n => (-p).val i.succ : EuclideanSpace ℝ (Fin n)) =
      -WithLp.toLp 2 fun i : Fin n => p.val i.succ := rfl
  rw [ballCollarMap, h, norm_neg, smul_neg]
  rfl

theorem norm_collarMap_le {n : ℕ} (p : Sphere n) : ‖ballCollarMap p‖ ≤ 1 := by
  have h := lt_of_lt_of_le one_half_pos (le_max_right
    ‖(WithLp.toLp 2 fun i : Fin n => p.val i.succ : EuclideanSpace ℝ (Fin n))‖ (1 / 2 : ℝ))
  rw [ballCollarMap, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
  exact le_max_left _ _

theorem norm_collarMap_eq {n : ℕ} {p : Sphere n}
    (hp : 1 / 2 ≤ ‖(WithLp.toLp 2 fun i : Fin n => p.val i.succ : EuclideanSpace ℝ (Fin n))‖) :
    ‖ballCollarMap p‖ = 1 := by
  rw [ballCollarMap, max_eq_left hp, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (one_half_pos.trans_le hp).ne'

/-- The other coordinates of a point of the equator form a unit vector. -/
theorem norm_eq_one_of_equator {n : ℕ} {p : Sphere n} (hp : p.val 0 = 0) :
    ‖(WithLp.toLp 2 fun i : Fin n => p.val i.succ : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have h1 : ‖p.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hp, zero_pow two_ne_zero, zero_add] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
  exact h1

/-- **Corollary 2 of Fan (1952)**. Let `A i`, `A' i`, `i < m`, be closed sets that cover the closed
unit ball `Bⁿ`, with `A i ∩ A' i = ∅` in the ball, such that for every point `p` of the boundary
sphere there is an index `i` with `p ∈ A i` and `-p ∈ A' i` or with `p ∈ A' i` and `-p ∈ A i`. Then
there are indices `i 0 < i 1 < ⋯ < i n` and a point of the ball in
`A (i 0) ∩ A' (i 1) ∩ A (i 2) ∩ ⋯` or in `A' (i 0) ∩ A (i 1) ∩ A' (i 2) ∩ ⋯`. The sets `A' i` are
the sets with negative index of the paper. -/
theorem fan_signed_closed_sets_ball {n m : ℕ} {A A' : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ i, IsClosed (A i)) (hA' : ∀ i, IsClosed (A' i))
    (hcov : ∀ x, ‖x‖ ≤ 1 → ∃ i, x ∈ A i ∨ x ∈ A' i)
    (hbd : ∀ x, ‖x‖ = 1 → ∃ i, (x ∈ A i ∧ -x ∈ A' i) ∨ (x ∈ A' i ∧ -x ∈ A i))
    (hdisj : ∀ i x, ‖x‖ ≤ 1 → x ∈ A i → x ∉ A' i) :
    ∃ i : Fin (n + 1) → Fin m, StrictMono i ∧ ∃ x, ‖x‖ ≤ 1 ∧
      ((∀ j : Fin (n + 1), x ∈ if Even (j : ℕ) then A (i j) else A' (i j)) ∨
        ∀ j : Fin (n + 1), x ∈ if Even (j : ℕ) then A' (i j) else A (i j)) := by
  let y : Sphere n → EuclideanSpace ℝ (Fin n) := fun p => WithLp.toLp 2 fun i => p.val i.succ
  have hy : Continuous y := by fun_prop
  have hc := continuous_collarMap (n := n)
  have h0 : Continuous fun p : Sphere n => p.val 0 := by fun_prop
  -- the enlarged sets on the upper hemisphere
  let D : (Fin m → Set (EuclideanSpace ℝ (Fin n))) → (Fin m → Set (EuclideanSpace ℝ (Fin n))) →
      Fin m → Set (Sphere n) := fun X X' i =>
    {p | 0 ≤ p.val 0} ∩ (ballCollarMap ⁻¹' X i ∩ ({p | ‖y p‖ ≤ 1 / 2} ∪ (-ballCollarMap) ⁻¹' X' i))
  have hD : ∀ X X', (∀ i, IsClosed (X i)) → (∀ i, IsClosed (X' i)) → ∀ i, IsClosed (D X X' i) :=
    fun X X' hX hX' i => (isClosed_le continuous_const h0).inter (((hX i).preimage hc).inter
      ((isClosed_le hy.norm continuous_const).union ((hX' i).preimage hc.neg)))
  -- the point `p` belongs to the first or the second kind of sets
  let F : Fin m → Set (Sphere n) := fun i => D A A' i ∪ (fun p => -p) ⁻¹' D A' A i
  let F' : Fin m → Set (Sphere n) := fun i => D A' A i ∪ (fun p => -p) ⁻¹' D A A' i
  have hneg0 : ∀ p : Sphere n, (-p).val 0 = -p.val 0 := fun _ => rfl
  -- on the equator both descriptions agree
  have hsign : ∀ i p, p ∈ F i → 0 ≤ p.val 0 → ballCollarMap p ∈ A i := by
    rintro i p (h | h) hp
    · exact h.2.1
    · have h1 : 0 ≤ (-p).val 0 := h.1
      have h2 : p.val 0 = 0 := le_antisymm (by rw [hneg0] at h1; linarith) hp
      rcases h.2.2 with h3 | h3
      · have h4 : ‖y (-p)‖ = 1 := norm_eq_one_of_equator (by rw [hneg0, h2, neg_zero])
        have h5 : ‖y (-p)‖ ≤ 1 / 2 := h3
        norm_num [h4] at h5
      · have h4 : -ballCollarMap (-p) ∈ A i := h3
        rwa [collarMap_neg, neg_neg] at h4
  have hsign' : ∀ i p, p ∈ F' i → 0 ≤ p.val 0 → ballCollarMap p ∈ A' i := by
    rintro i p (h | h) hp
    · exact h.2.1
    · have h1 : 0 ≤ (-p).val 0 := h.1
      have h2 : p.val 0 = 0 := le_antisymm (by rw [hneg0] at h1; linarith) hp
      rcases h.2.2 with h3 | h3
      · have h4 : ‖y (-p)‖ = 1 := norm_eq_one_of_equator (by rw [hneg0, h2, neg_zero])
        have h5 : ‖y (-p)‖ ≤ 1 / 2 := h3
        norm_num [h4] at h5
      · have h4 : -ballCollarMap (-p) ∈ A' i := h3
        rwa [collarMap_neg, neg_neg] at h4
  have hswap : ∀ i p, -p ∈ F i ↔ p ∈ F' i := fun i p => by
    simp only [F, F', Set.mem_union, Set.mem_preimage, neg_neg]
    exact or_comm
  have hswap' : ∀ i p, -p ∈ F' i ↔ p ∈ F i := fun i p => by
    rw [← hswap, neg_neg]
  have hcovD : ∀ p : Sphere n, 0 ≤ p.val 0 → ∃ i, p ∈ D A A' i ∨ p ∈ D A' A i := by
    intro p hp
    by_cases h1 : ‖y p‖ ≤ 1 / 2
    · obtain ⟨i, hi | hi⟩ := hcov _ (norm_collarMap_le p)
      · exact ⟨i, Or.inl ⟨hp, hi, Or.inl h1⟩⟩
      · exact ⟨i, Or.inr ⟨hp, hi, Or.inl h1⟩⟩
    · obtain ⟨i, hi | hi⟩ := hbd _ (norm_collarMap_eq (not_le.1 h1).le)
      · exact ⟨i, Or.inl ⟨hp, hi.1, Or.inr hi.2⟩⟩
      · exact ⟨i, Or.inr ⟨hp, hi.1, Or.inr hi.2⟩⟩
  obtain ⟨i, hi, p, hp⟩ := fan_signed_closed_sets (F := F) (F' := F')
    (fun i => (hD A A' hA hA' i).union ((hD A' A hA' hA i).preimage continuous_neg))
    (fun i => (hD A' A hA' hA i).union ((hD A A' hA hA' i).preimage continuous_neg))
    (fun i => Set.disjoint_left.2 fun p hp hp' => by
      rcases le_total 0 (p.val 0) with h | h
      · exact hdisj i _ (norm_collarMap_le p) (hsign i p hp h) (hsign' i p hp' h)
      · have h1 : 0 ≤ (-p).val 0 := by rw [hneg0]; linarith
        exact hdisj i _ (norm_collarMap_le (-p)) (hsign i (-p) ((hswap i p).2 hp') h1)
          (hsign' i (-p) ((hswap' i p).2 hp) h1))
    (fun p => by
      rcases le_total 0 (p.val 0) with h | h
      · obtain ⟨i, h1 | h1⟩ := hcovD p h
        · exact ⟨i, Or.inl ⟨Or.inl h1, (hswap' i p).2 (Or.inl h1)⟩⟩
        · exact ⟨i, Or.inr ⟨Or.inl h1, (hswap i p).2 (Or.inl h1)⟩⟩
      · obtain ⟨i, h1 | h1⟩ := hcovD (-p) (by rw [hneg0]; linarith)
        · exact ⟨i, Or.inr ⟨(hswap i p).1 (Or.inl h1), Or.inl h1⟩⟩
        · exact ⟨i, Or.inl ⟨(hswap' i p).1 (Or.inl h1), Or.inl h1⟩⟩)
  refine ⟨i, hi, ?_⟩
  rcases le_total 0 (p.val 0) with h | h
  · refine ⟨ballCollarMap p, norm_collarMap_le p, Or.inl fun j => ?_⟩
    have h1 := hp j
    split_ifs at h1 ⊢
    · exact hsign _ p h1 h
    · exact hsign' _ p h1 h
  · have h0 : 0 ≤ (-p).val 0 := by rw [hneg0]; linarith
    refine ⟨ballCollarMap (-p), norm_collarMap_le (-p), Or.inr fun j => ?_⟩
    have h1 := hp j
    split_ifs at h1 ⊢
    · exact hsign' _ (-p) ((hswap' _ p).2 h1) h0
    · exact hsign _ (-p) ((hswap _ p).2 h1) h0

/-! ### Coverings of the sphere by `n + 2` sets -/

/-- **Remark after Theorem 2 of Fan (1952)**, a theorem of A. W. Tucker: let `n + 2` closed sets
cover `Sⁿ` such that none of them contains two antipodal points. For any `⌊(n + 3) / 2⌋` of the sets
there is a point that belongs to all of them and whose antipode belongs to all the other sets. -/
theorem exists_mem_iff_neg_mem_of_card_eq {n : ℕ} (F : Fin (n + 2) → Set (Sphere n))
    (hcov : ⋃ i, F i = univ) (hclosed : ∀ i, IsClosed (F i)) (hdisj : ∀ i, ∀ p ∈ F i, -p ∉ F i)
    (S : Finset (Fin (n + 2))) (hS : S.card = (n + 3) / 2) :
    ∃ p, (∀ i ∈ S, p ∈ F i) ∧ ∀ i ∉ S, -p ∈ F i := by
  classical
  have hcard : (Finset.univ.filter fun j : Fin (n + 2) => Even (j : ℕ)).card = S.card := by
    rw [card_filter_even, hS]
  -- a numbering of the sets with the members of `S` in the even places
  let e : Equiv.Perm (Fin (n + 2)) := (Finset.equivOfCardEq hcard).extendSubtype
  have he : ∀ j : Fin (n + 2), Even (j : ℕ) ↔ e j ∈ S := fun j => by
    constructor
    · intro hj
      exact (Finset.equivOfCardEq hcard).extendSubtype_mem j (by simpa using hj)
    · intro hj
      by_contra h
      exact (Finset.equivOfCardEq hcard).extendSubtype_not_mem j (by simpa using h) hj
  obtain ⟨i, hi, p, hp⟩ := alternating_closed_cover (by omega) (fun j => F (e j))
    (Set.eq_univ_of_forall fun p => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ p : p ∈ ⋃ i, F i)
      exact Set.mem_iUnion.2 ⟨e.symm k, by rwa [Equiv.apply_symm_apply]⟩)
    (fun j => hclosed _) fun j => hdisj _
  have hid : ∀ j, i j = j := fun j => by
    have h1 : i = id := by
      refine StrictMono.range_inj_of_wellFoundedLT hi strictMono_id |>.1 ?_
      rw [(Finite.injective_iff_surjective.1 hi.injective).range_eq, Set.range_id]
    rw [h1, id]
  refine ⟨-p, fun k hk => ?_, fun k hk => ?_⟩
  · have h := hp (e.symm k)
    rwa [hid, Equiv.apply_symm_apply, ite_eq_left ((he _).2 (by
      rwa [Equiv.apply_symm_apply]))] at h
  · have h := hp (e.symm k)
    rw [hid, Equiv.apply_symm_apply, ite_eq_right (fun h' => hk (by
      have := (he _).1 h'
      rwa [Equiv.apply_symm_apply] at this))] at h
    rwa [neg_neg]

end FanCovering

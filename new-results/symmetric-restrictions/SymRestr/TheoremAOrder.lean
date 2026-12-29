module

public import SymRestr.TheoremAUpper
public import SymRestr.TorusLower
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The order of the threshold in Theorem A

For fixed `d ≥ 2` and `s → ∞`, both bounds of Theorem A are asymptotically powers of `s`.

* `SymRestr.weightDegree_asymptotic`: `D_d(s) = (2s)^{d-1}/(d-1)! + O_d(s^{d-2})`, and
  `SymRestr.weightDegree_degree_one`: `D_1(s) = 1`;
* `SymRestr.torusRank_asymptotic`: `rk E_d / (2s) = (2s)^{d-1}/d! + O_d(s^{d-2})`;
* `SymRestr.lowerBound_le_threshold`: `s + 1 + ∑ᵢ rk E_{dᵢ} / (2s) ≤ n_{Tˢ}(d₁, …, dₘ)`;
* `SymRestr.theorem_A_order`: `n_{Tˢ}(d, …, d) = Θ_d(s + m s^{d-1})`, uniformly in `s, m ≥ 1`;
* `SymRestr.theorem_A_ratio`: the ratio of the upper bound `2s + m D_d(s)` and the lower bound
  `s + 1 + m rk E_d / (2s)` differs from `d` by at most `K_d / s`, uniformly in `m ≥ 1`;
* `SymRestr.theorem_A_ratio_tendsto`: the ratio tends to `d` as `s → ∞`.
-/

@[expose] public section

noncomputable section

open Set Module Filter Asymptotics

namespace SymRestr

/-! ### Binomial coefficients -/

theorem isBigO_pow_of_mul {f : ℕ → ℝ} {k : ℕ}
    (h : (fun s : ℕ => f s * s) =O[atTop] fun s : ℕ => (s : ℝ) ^ (k + 1)) :
    f =O[atTop] fun s : ℕ => (s : ℝ) ^ k := by
  have h1 := h.mul (isBigO_refl (fun s : ℕ => (s : ℝ)⁻¹) atTop)
  refine (h1.congr' ?_ ?_)
  · filter_upwards [eventually_ne_atTop 0] with s hs
    have : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    rw [mul_assoc, mul_inv_cancel₀ this, mul_one]
  · filter_upwards [eventually_ne_atTop 0] with s hs
    have : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ this, mul_one]

theorem isBigO_of_mul {f : ℕ → ℝ} {k : ℕ}
    (h : (fun s : ℕ => f s * s) =O[atTop] fun s : ℕ => (s : ℝ) ^ k) :
    f =O[atTop] fun s : ℕ => (s : ℝ) ^ k := by
  refine IsBigO.trans (.of_bound 1 ?_) h
  filter_upwards [eventually_ge_atTop 1] with s hs
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [one_mul, norm_mul, Real.norm_of_nonneg (zero_le_one.trans this)]
  exact le_mul_of_one_le_right (norm_nonneg _) this

theorem isBigO_pow_pow {k l : ℕ} (h : k ≤ l) :
    (fun s : ℕ => (s : ℝ) ^ k) =O[atTop] fun s : ℕ => (s : ℝ) ^ l := by
  refine .of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ this h

/-- If `g(s) = 2s + a` for large `s`, then `C(g(s), k) = (2s)ᵏ/k! + O(s^{k-1})`. -/
theorem choose_asymptotic {g : ℕ → ℕ} {a : ℝ} (hg : ∀ᶠ s : ℕ in atTop, (g s : ℝ) = 2 * s + a)
    (k : ℕ) : (fun s : ℕ => (((g s).choose k : ℝ) - (2 * s) ^ k / k.factorial) * s) =O[atTop]
      fun s : ℕ => (s : ℝ) ^ k := by
  induction k with
  | zero => exact (isBigO_zero (E' := ℝ) _ _).congr_left fun s => by simp
  | succ k ih =>
    have h1 := isBigO_of_mul ih
    have h2 : (fun s : ℕ => ((g s).choose k : ℝ)) =O[atTop] fun s : ℕ => (s : ℝ) ^ k := by
      have h3 : (fun s : ℕ => (2 * (s : ℝ)) ^ k / k.factorial) =O[atTop]
          fun s : ℕ => (s : ℝ) ^ k := by
        refine (isBigO_const_mul_self ((2 : ℝ) ^ k / k.factorial) _ _).congr_left fun s => ?_
        rw [mul_pow]
        ring
      exact (h1.add h3).congr_left fun s => by ring
    have h3 := (ih.mul (isBigO_refl (fun s : ℕ => (s : ℝ)) atTop)).const_mul_left (2 / (k + 1))
    have h4 := (h2.mul (isBigO_refl (fun s : ℕ => (s : ℝ)) atTop)).const_mul_left
      ((a - k) / (k + 1))
    refine ((h3.add h4).congr' ?_ (.of_forall fun s => (pow_succ _ _).symm))
    have hlarge : ∀ᶠ s : ℕ in atTop, k ≤ g s := by
      have ht : Tendsto (fun s : ℕ => 2 * (s : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      filter_upwards [hg, ht.eventually_ge_atTop (k : ℝ)] with s h h'
      rw [← h] at h'
      exact_mod_cast h'
    filter_upwards [hg, hlarge] with s hs hk
    have h5 : ((g s).choose (k + 1) : ℝ) * (k + 1) = (g s).choose k * (2 * s + a - k) := by
      rw [← hs, ← Nat.cast_sub hk]
      exact_mod_cast Nat.choose_succ_right_eq (g s) k
    have h6 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h7 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h8 : ((g s).choose (k + 1) : ℝ) = (g s).choose k * (2 * s + a - k) / (k + 1) := by
      rw [eq_div_iff h6, h5]
    rw [h8, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

theorem choose_isBigO (b k : ℕ) :
    (fun s : ℕ => ((s + b).choose k : ℝ)) =O[atTop] fun s : ℕ => (s : ℝ) ^ k := by
  refine .of_bound (2 ^ k) ?_
  filter_upwards [eventually_ge_atTop b] with s hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_pow]
  norm_cast
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) k)

/-! ### The number `D_d(s)` -/

/-- The pairs `(α, β)` with `|α| + |β| = d` and `α₁ = β₁ = 0` are the pairs in one variable less. -/
theorem ncard_zero_pairs (t d : ℕ) :
    {m : ExpPair (t + 1) | m.degree = d ∧ m (.inl 0) = 0 ∧ m (.inr 0) = 0}.ncard =
      {m : ExpPair t | m.degree = d}.ncard := by
  let φ : Fin t ⊕ Fin t → Fin (t + 1) ⊕ Fin (t + 1) := Sum.map Fin.succ Fin.succ
  have hφ : Function.Injective φ := (Fin.succ_injective t).sumMap (Fin.succ_injective t)
  let F : ExpPair t → ExpPair (t + 1) := Finsupp.mapDomain φ
  have hl (a : ExpPair t) (j : Fin t) : F a (.inl j.succ) = a (.inl j) :=
    Finsupp.mapDomain_apply_of_injective hφ a (.inl j)
  have hr (a : ExpPair t) (j : Fin t) : F a (.inr j.succ) = a (.inr j) :=
    Finsupp.mapDomain_apply_of_injective hφ a (.inr j)
  have hl0 (a : ExpPair t) : F a (.inl 0) = 0 := Finsupp.mapDomain_of_notMem_range a _ (by
    rintro ⟨j | j, h⟩
    · exact Fin.succ_ne_zero j (Sum.inl_injective h)
    · exact absurd h (by simp [φ]))
  have hr0 (a : ExpPair t) : F a (.inr 0) = 0 := Finsupp.mapDomain_of_notMem_range a _ (by
    rintro ⟨j | j, h⟩
    · exact absurd h (by simp [φ])
    · exact Fin.succ_ne_zero j (Sum.inr_injective h))
  rw [← ncard_image_of_injective _ (Finsupp.mapDomain_injective hφ : Function.Injective F)]
  congr 1
  ext m
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => m (φ i), ?_, ?_⟩
    · rw [degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, h2, h3, zero_add, zero_add] at h1
      exact (degree_eq_sum _).trans h1
    · ext i
      rcases i with j | j <;> refine Fin.cases ?_ (fun j => ?_) j
      · rw [hl0, h2]
      · exact hl _ j
      · rw [hr0, h3]
      · exact hr _ j
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, hl0 a, hr0 a⟩
    rw [degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, hl0, hr0, zero_add, zero_add]
    refine Eq.trans ?_ ((degree_eq_sum a).symm.trans ha)
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => hl a j)
      (Finset.sum_congr rfl fun j _ => hr a j)

/-- Up to the number of the pairs with `α₁ = β₁ ≥ 1`, which is at most the number of the pairs of
degree `d - 2`, the number `2 D_d(s)` is the number of the pairs with `(α₁, β₁) ≠ (0, 0)`. -/
theorem exists_two_mul_weightDegree (t e : ℕ) :
    ∃ z ≤ (2 * t + e + 1).choose e,
      2 * weightDegree (e + 2) (t + 1) + z = (2 * t + e + 2).choose (e + 1) +
        (2 * t + e + 1).choose (e + 1) := by
  let A : Set (ExpPair (t + 1)) := activePairs (t + 1) (e + 2) 0
  let Z₀ : Set (ExpPair (t + 1)) := {m | m.degree = e + 2 ∧ m (.inl 0) = 0 ∧ m (.inr 0) = 0}
  let Z₁ : Set (ExpPair (t + 1)) :=
    {m | m.degree = e + 2 ∧ m (.inl 0) = m (.inr 0) ∧ m (.inl 0) ≠ 0}
  have hfin := finite_degree_eq (t + 1) (e + 2)
  have hA : A.Finite := hfin.subset fun m h => h.1
  have hZ₀ : Z₀.Finite := hfin.subset fun m h => h.1
  have hZ₁ : Z₁.Finite := hfin.subset fun m h => h.1
  have hw (m : ExpPair (t + 1)) : weight m 0 ≠ 0 ↔ m (.inl 0) ≠ m (.inr 0) := by
    simp [weight, sub_eq_zero]
  have h1 : {m : ExpPair (t + 1) | m.degree = e + 2} = (A ∪ Z₀) ∪ Z₁ := by
    ext m
    simp only [A, Z₀, Z₁, activePairs, hw, mem_union, mem_ofPred_eq]
    by_cases h : m.degree = e + 2
    · simp only [h, true_and, true_iff]
      omega
    · simp [h]
  have h2 : Disjoint A Z₀ := by
    rw [Set.disjoint_left]
    rintro m ⟨-, h⟩ ⟨-, h', h''⟩
    exact (hw m).1 h (h'.trans h''.symm)
  have h3 : Disjoint (A ∪ Z₀) Z₁ := by
    rw [Set.disjoint_left]
    rintro m (⟨-, h⟩ | ⟨-, h, -⟩) ⟨-, h', h''⟩
    · exact (hw m).1 h h'
    · exact h'' h
  have h4 := congrArg ncard h1
  rw [ncard_union_eq h3 (hA.union hZ₀) hZ₁, ncard_union_eq h2 hA hZ₀, ncard_zero_pairs,
    ncard_degree_eq, ncard_degree_eq, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, ncard_activePairs, ncard_weight_ne_zero] at h4
  refine ⟨Z₁.ncard, ?_, ?_⟩
  · let u : ExpPair (t + 1) := Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 0) 1
    have h5 : Z₁ ⊆ (· + u) '' {m | m.degree = e} := by
      rintro m ⟨hd, hm, hm'⟩
      have hu : u ≤ m := by
        intro i
        rcases i with j | j <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [u] <;> omega
      refine ⟨m - u, ?_, tsub_add_cancel_of_le hu⟩
      have h6 := congrArg Finsupp.degree (tsub_add_cancel_of_le hu)
      rw [map_add, hd] at h6
      have h7 : u.degree = 2 := by
        rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      rw [h7] at h6
      change (m - u).degree = e
      omega
    refine (ncard_le_ncard h5 ((finite_degree_eq _ _).image _)).trans
      ((ncard_image_le (finite_degree_eq _ _)).trans (le_of_eq ?_))
    rw [ncard_degree_eq, Fintype.card_sum, Fintype.card_fin]
    congr 1
    omega
  · rw [show t + 1 + (t + 1) + (e + 2) - 1 = 2 * t + e + 3 by omega,
      show t + t + (e + 2) - 1 = 2 * t + e + 1 by omega,
      show (2 * t + e + 3).choose (e + 2) = (2 * t + e + 2).choose (e + 1) +
        (2 * t + e + 2).choose (e + 2) from Nat.choose_succ_succ _ _,
      show (2 * t + e + 2).choose (e + 2) = (2 * t + e + 1).choose (e + 1) +
        (2 * t + e + 1).choose (e + 2) from Nat.choose_succ_succ _ _] at h4
    omega

/-- For `d = 1` the number is `D_1(s) = 1 = (2s)⁰/0!`. -/
theorem weightDegree_degree_one (s : ℕ) [NeZero s] : weightDegree 1 s = 1 := by
  have h1 : activePairs s 1 0 =
      {Finsupp.single (.inl 0) 1, Finsupp.single (.inr 0) 1} := by
    have key (m : ExpPair s) (hm : m.degree = 1) (x : Fin s ⊕ Fin s) (hx : m x ≠ 0) :
        m = Finsupp.single x 1 := by
      have h2 := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx))
      have h3 := congrArg Finsupp.degree h2
      rw [map_add, Finsupp.degree_single, hm] at h3
      rw [(Finsupp.degree_eq_zero_iff _).1 (Nat.succ_injective h3), zero_add] at h2
      exact h2.symm
    ext m
    constructor
    · rintro ⟨hd, hw⟩
      by_cases h0 : m (.inl 0) = 0
      · refine .inr (key m hd _ fun h => hw ?_)
        simp [weight, h0, h]
      · exact .inl (key m hd _ h0)
    · rintro (rfl | rfl)
      · exact ⟨Finsupp.degree_single _ _, by simp [weight]⟩
      · exact ⟨Finsupp.degree_single _ _, by simp [weight]⟩
  have h2 := ncard_activePairs (s := s) (d := 1) 0
  rw [ncard_weight_ne_zero, h1, ncard_pair (fun h => by
    simpa using DFunLike.congr_fun h (Sum.inl 0))] at h2
  omega

/-- **The number `D_d(s)`.** For fixed `d ≥ 2`, `D_d(s) = (2s)^{d-1}/(d-1)! + O_d(s^{d-2})`. -/
theorem weightDegree_asymptotic {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (s : ℕ) [NeZero s],
    |(weightDegree d s : ℝ) - (2 * s) ^ (d - 1) / (d - 1).factorial| ≤ C * s ^ (d - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [show e + 2 - 1 = e + 1 by omega, Nat.add_sub_cancel]
  -- the variable `s = t + 1`
  let D (s : ℕ) : ℝ := if h : s ≠ 0 then haveI : NeZero s := ⟨h⟩; weightDegree (e + 2) s else 0
  have hD (s : ℕ) [NeZero s] : D s = weightDegree (e + 2) s := by
    simp only [D, dite_eq_left (NeZero.ne s)]
  have key : (fun s : ℕ => D s - (2 * s) ^ (e + 1) / (e + 1).factorial) =O[atTop]
      fun s : ℕ => (s : ℝ) ^ e := by
    have h1 := isBigO_pow_of_mul (choose_asymptotic (g := fun s => 2 * s + e) (a := e)
      (.of_forall fun s => by push_cast; ring) (e + 1))
    have h2 := isBigO_pow_of_mul (choose_asymptotic (g := fun s => 2 * s + e - 1) (a := e - 1)
      ((eventually_ge_atTop 1).mono fun s hs => by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring) (e + 1))
    have h3 : (fun s : ℕ => ((2 * s + e).choose e : ℝ)) =O[atTop] fun s : ℕ => (s : ℝ) ^ e := by
      have h4 := isBigO_of_mul (choose_asymptotic (g := fun s => 2 * s + e) (a := e)
        (.of_forall fun s => by push_cast; ring) e)
      refine (h4.add (isBigO_const_mul_self ((2 : ℝ) ^ e / e.factorial) _ _)).congr_left
        fun s => ?_
      rw [mul_pow]
      ring
    have h5 : (fun s : ℕ => 2 * D s - ((2 * s + e).choose (e + 1) : ℝ) -
        ((2 * s + e - 1).choose (e + 1) : ℝ)) =O[atTop] fun s : ℕ => (s : ℝ) ^ e := by
      refine IsBigO.trans (.of_bound 1 ?_) h3
      filter_upwards [eventually_ge_atTop 1] with s hs
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      obtain ⟨z, hz, h⟩ := exists_two_mul_weightDegree t e
      have h' : 2 * (weightDegree (e + 2) (t + 1) : ℝ) + z = (2 * t + e + 2).choose (e + 1) +
        (2 * t + e + 1).choose (e + 1) := by exact_mod_cast h
      rw [hD, show 2 * (t + 1) + e = 2 * t + e + 2 by ring,
        show 2 * t + e + 2 - 1 = 2 * t + e + 1 by omega, one_mul,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_le]
      have h6 : (z : ℝ) ≤ (2 * t + e + 2).choose e := by
        exact_mod_cast hz.trans (Nat.choose_le_choose e (by omega))
      have h7 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
      constructor <;> linarith
    refine (((h1.add h2).add h5).const_mul_left (1 / 2)).congr_left fun s => ?_
    ring
  obtain ⟨C, -, hC⟩ := bound_of_isBigO_nat_atTop key
  refine ⟨C, fun s _ => ?_⟩
  have h1 := hC (x := s) (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne s)))
  rwa [hD, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1

/-! ### The rank -/

/-- **The rank.** For fixed `d ≥ 2`, `rk E_d / (2s) = (2s)^{d-1}/d! + O_d(s^{d-2})`. -/
theorem torusRank_asymptotic {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ s : ℕ, s ≠ 0 →
    |(torusRank d s : ℝ) / (2 * s) - (2 * s) ^ (d - 1) / d.factorial| ≤ C * s ^ (d - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [show e + 2 - 1 = e + 1 by omega, Nat.add_sub_cancel]
  have h1 := choose_asymptotic (g := fun s => 2 * s + (e + 2) - 1) (a := e + 1)
    (.of_forall fun s => by
      rw [show 2 * s + (e + 2) - 1 = 2 * s + e + 1 by omega]
      push_cast
      ring) (e + 2)
  have h2 : (fun s : ℕ => ((torusRank (e + 2) s : ℝ) - (2 * s + (e + 2) - 1 : ℕ).choose (e + 2)) *
      s) =O[atTop] fun s : ℕ => (s : ℝ) ^ (e + 2) := by
    have h3 : (fun s : ℕ => ((torusRank (e + 2) s : ℝ) -
        (2 * s + (e + 2) - 1 : ℕ).choose (e + 2))) =O[atTop] fun s : ℕ => (s : ℝ) ^ (e + 1) := by
      refine IsBigO.trans (.of_bound 1 (.of_forall fun s => ?_))
        ((choose_isBigO ((e + 2) / 2) ((e + 2) / 2)).trans (isBigO_pow_pow (by omega)))
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, torusRank]
      have h4 : (s + (e + 2) / 2 - 1).choose ((e + 2) / 2) ≤
          (s + (e + 2) / 2).choose ((e + 2) / 2) := Nat.choose_le_choose _ (Nat.sub_le _ _)
      set a := (2 * s + (e + 2) - 1).choose (e + 2)
      set b := if Even (e + 2) then (s + (e + 2) / 2 - 1).choose ((e + 2) / 2) else 0
      have h5 : b ≤ (s + (e + 2) / 2).choose ((e + 2) / 2) := by
        simp only [b]
        split_ifs
        · exact h4
        · exact Nat.zero_le _
      have h6 : a ≤ a - b + b := by omega
      have h7 : a - b ≤ a := Nat.sub_le _ _
      have h5' : (b : ℝ) ≤ (s + (e + 2) / 2).choose ((e + 2) / 2) := by exact_mod_cast h5
      have h6' : (a : ℝ) ≤ (a - b : ℕ) + b := by exact_mod_cast h6
      have h7' : ((a - b : ℕ) : ℝ) ≤ a := by exact_mod_cast h7
      rw [abs_le]
      constructor <;> linarith
    exact (h3.mul (isBigO_refl (fun s : ℕ => (s : ℝ)) atTop)).congr_right
      fun s => (pow_succ _ _).symm
  have h3 : (fun s : ℕ => (torusRank (e + 2) s : ℝ) - (2 * s) ^ (e + 2) / (e + 2).factorial)
      =O[atTop] fun s : ℕ => (s : ℝ) ^ (e + 1) :=
    isBigO_pow_of_mul ((h1.add h2).congr_left fun s => by ring)
  have h4 : (fun s : ℕ => (torusRank (e + 2) s : ℝ) / (2 * s) -
      (2 * s) ^ (e + 1) / (e + 2).factorial) =O[atTop] fun s : ℕ => (s : ℝ) ^ e := by
    refine isBigO_pow_of_mul ((h3.const_mul_left (1 / 2)).congr' ?_ .rfl)
    filter_upwards [eventually_ne_atTop 0] with s hs
    have : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp
    ring
  obtain ⟨C, -, hC⟩ := bound_of_isBigO_nat_atTop h4
  refine ⟨C, fun s hs => ?_⟩
  have h1 := hC (x := s) (pow_ne_zero _ (Nat.cast_ne_zero.2 hs))
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1

theorem torusRank_pos {d s : ℕ} (hd : d ≠ 0) [NeZero s] : 0 < torusRank d s := by
  rw [← two_mul_card_weightIndex]
  have : Nonempty (WeightIndex s d) := by
    refine ⟨⟨Finsupp.single (.inl 0) d, Finsupp.degree_single _ _, 0, ?_, fun i hi => ?_⟩⟩
    · simpa [weight] using Nat.pos_of_ne_zero hd
    · exact absurd hi (Fin.not_lt_zero i)
  exact Nat.mul_pos two_pos Fintype.card_pos

/-- For `d ≥ 2` there is a constant `c > 0` with `rk E_d / (2s) ≥ c s^{d-1}` for all `s ≥ 1`. -/
theorem exists_le_torusRank {d : ℕ} (hd : 2 ≤ d) : ∃ c > 0, ∀ s : ℕ, s ≠ 0 →
    c * (s : ℝ) ^ (d - 1) ≤ torusRank d s / (2 * s) := by
  obtain ⟨C, hC⟩ := torusRank_asymptotic hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [show e + 2 - 1 = e + 1 by omega] at hC ⊢
  rw [Nat.add_sub_cancel] at hC
  have h : (fun s : ℕ => (s : ℝ) ^ (e + 1)) =O[atTop]
      fun s : ℕ => (torusRank (e + 2) s : ℝ) / (2 * s) := by
    set A : ℝ := 2 ^ (e + 1) / (e + 2).factorial with hA
    have hA0 : 0 < A := by positivity
    refine .of_bound (2 / A) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * C / A)
    filter_upwards [eventually_ge_atTop N, eventually_ne_atTop 0] with s hs hs0
    have h1 := (abs_le.1 (hC s hs0)).1
    have h2 : (2 * C / A) ≤ s := hN.trans (by exact_mod_cast hs)
    rw [div_le_iff₀ hA0] at h2
    have h3 : (2 * (s : ℝ)) ^ (e + 1) / (e + 2).factorial = A * s ^ (e + 1) := by
      rw [mul_pow, hA]
      ring
    have h4 : 2 * (C * (s : ℝ) ^ e) ≤ A * s ^ (e + 1) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ s ^ e)
      rw [pow_succ]
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, le_div_iff₀ hA0]
    rw [h3] at h1
    linarith
  obtain ⟨C', hC'0, hC'⟩ := bound_of_isBigO_nat_atTop h
  refine ⟨C'⁻¹, inv_pos.2 hC'0, fun s hs => ?_⟩
  have : NeZero s := ⟨hs⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have h0 : (0 : ℝ) < torusRank (e + 2) s / (2 * s) :=
    div_pos (by exact_mod_cast torusRank_pos (by omega)) (by positivity)
  have h1 := hC' (x := s) h0.ne'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0.le] at h1
  rwa [inv_mul_le_iff₀ hC'0]

/-! ### The order of the threshold -/

/-- The lower bound of Theorem A as a lower bound for the real number `n_{Tˢ}(d₁, …, dₘ)`. -/
theorem lowerBound_le_threshold (s : ℕ) [NeZero s] {m : ℕ} (d : Fin m → ℕ) :
    (s : ℝ) + 1 + (∑ i, (torusRank (d i) s : ℝ)) / (2 * s) ≤ threshold (torusGroup s) d := by
  have hs : (0 : ℝ) < 2 * s := by
    have : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    exact_mod_cast Nat.mul_pos two_pos this
  have h : ∑ i, torusRank (d i) s + 2 * s * (s + 1) ≤ 2 * s * threshold (torusGroup s) d := by
    by_contra h
    refine not_alwaysRestricts_torus (s := s) (not_le.1 h) ?_
    exact (alwaysRestricts_iff (theorem_A_upper (s := s) (d := d) le_rfl)).2 le_rfl
  have h' : (∑ i, (torusRank (d i) s : ℝ)) + 2 * s * (s + 1) ≤
      2 * s * threshold (torusGroup s) d := by exact_mod_cast h
  rw [← le_sub_iff_add_le', div_le_iff₀ hs]
  linarith

/-- The upper bound of Theorem A for `m` forms of one degree. -/
theorem threshold_le_upperBound (s : ℕ) [NeZero s] (m d : ℕ) :
    (threshold (torusGroup s) (fun _ : Fin m => d) : ℝ) ≤ 2 * s + m * weightDegree d s := by
  have h := threshold_torus_le (s := s) fun _ : Fin m => d
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact_mod_cast h

/-- The lower bound of Theorem A for `m` forms of one degree. -/
theorem lowerBound_le_threshold_const (s : ℕ) [NeZero s] (m d : ℕ) :
    (s : ℝ) + 1 + m * (torusRank d s / (2 * s)) ≤
      threshold (torusGroup s) (fun _ : Fin m => d) := by
  have h := lowerBound_le_threshold s fun _ : Fin m => d
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc] at h

/-- **Theorem A, the order.** For every `d ≥ 2` there are constants `c, C > 0` such that
`c (s + m s^{d-1}) ≤ n_{Tˢ}(d, …, d) ≤ C (s + m s^{d-1})` for `m` forms of degree `d` and all
`s ≥ 1` and all `m`. -/
theorem theorem_A_order {d : ℕ} (hd : 2 ≤ d) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ s m : ℕ, 1 ≤ s →
    c * (s + m * s ^ (d - 1)) ≤ threshold (torusGroup s) (fun _ : Fin m => d) ∧
      threshold (torusGroup s) (fun _ : Fin m => d) ≤ C * (s + m * s ^ (d - 1)) := by
  obtain ⟨c, hc, h1⟩ := exists_le_torusRank hd
  obtain ⟨C, h2⟩ := weightDegree_asymptotic hd
  set B : ℝ := 2 ^ (d - 1) / (d - 1).factorial
  refine ⟨min c 1, lt_min hc one_pos, max 2 (B + |C|), lt_max_of_lt_left two_pos,
    fun s m hs => ?_⟩
  have : NeZero s := ⟨by omega⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp : (0 : ℝ) ≤ (s : ℝ) ^ (d - 1) := by positivity
  constructor
  · refine le_trans ?_ (lowerBound_le_threshold_const s m d)
    have h3 := mul_le_mul_of_nonneg_left (h1 s (NeZero.ne s)) hm
    have h4 := mul_le_mul_of_nonneg_right (min_le_right c 1) (zero_le_one.trans hs1)
    have h5 := mul_le_mul_of_nonneg_right (min_le_left c 1) (mul_nonneg hm hp)
    linarith
  · refine (threshold_le_upperBound s m d).trans ?_
    have h3 : (weightDegree d s : ℝ) ≤ (B + |C|) * s ^ (d - 1) := by
      have h4 := (abs_le.1 (h2 s)).2
      have h5 : (2 * (s : ℝ)) ^ (d - 1) / (d - 1).factorial = B * s ^ (d - 1) := by
        rw [mul_pow]
        ring
      have h6 : C * (s : ℝ) ^ (d - 2) ≤ |C| * s ^ (d - 1) :=
        mul_le_mul (le_abs_self C) (pow_le_pow_right₀ hs1 (by omega)) (by positivity)
          (abs_nonneg C)
      rw [h5] at h4
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hm
    have h5 := mul_le_mul_of_nonneg_right (le_max_left 2 (B + |C|)) (zero_le_one.trans hs1)
    have h6 := mul_le_mul_of_nonneg_right (le_max_right 2 (B + |C|)) (mul_nonneg hm hp)
    linarith

/-- **Theorem A, the ratio of the bounds.** For every `d ≥ 2` there is a constant `K` such that the
ratio of the upper bound `2s + m D_d(s)` and the lower bound `s + 1 + m rk E_d / (2s)` for `m` forms
of degree `d` differs from `d` by at most `K / s`, for all `s, m ≥ 1`. -/
theorem theorem_A_ratio {d : ℕ} (hd : 2 ≤ d) : ∃ K : ℝ, ∀ (s m : ℕ) [NeZero s], 1 ≤ m →
    |(2 * s + m * weightDegree d s : ℝ) / (s + 1 + m * (torusRank d s / (2 * s))) - d| ≤ K / s := by
  obtain ⟨c, hc, h1⟩ := exists_le_torusRank hd
  obtain ⟨C, h2⟩ := weightDegree_asymptotic hd
  obtain ⟨C', h3⟩ := torusRank_asymptotic hd
  refine ⟨2 * d / c + 2 + (|C| + d * |C'|) / c, fun s m _ hm => ?_⟩
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := (weightDegree d s : ℝ)
  set R : ℝ := torusRank d s / (2 * s)
  set L : ℝ := s + 1 + m * R
  have hR : c * (s : ℝ) ^ (d - 1) ≤ R := h1 s (NeZero.ne s)
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hL : 0 < L := by positivity
  have hsp : (s : ℝ) ^ (d - 1) = s * s ^ (d - 2) := by
    rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
  -- the difference of `D` and `d R` is of lower order
  have h4 : |D - d * R| ≤ (|C| + d * |C'|) * s ^ (d - 2) := by
    have h5 : (2 * (s : ℝ)) ^ (d - 1) / (d - 1).factorial =
        d * ((2 * s) ^ (d - 1) / d.factorial) := by
      have h6 : d.factorial = d * (d - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      rw [h6]
      push_cast
      field_simp
    have h6 := h2 s
    have h7 := h3 s (NeZero.ne s)
    rw [h5] at h6
    have h8 : C * (s : ℝ) ^ (d - 2) ≤ |C| * s ^ (d - 2) := by gcongr; exact le_abs_self C
    have h9 : C' * (s : ℝ) ^ (d - 2) ≤ |C'| * s ^ (d - 2) := by gcongr; exact le_abs_self C'
    have h10 : D - d * R = (D - d * ((2 * s) ^ (d - 1) / d.factorial)) -
        d * (R - (2 * s) ^ (d - 1) / d.factorial) := by ring
    rw [h10]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d)]
    have h11 := mul_le_mul_of_nonneg_left (h7.trans h9) (by positivity : (0 : ℝ) ≤ d)
    linarith
  have h5 : m * |D - d * R| * s ≤ (|C| + d * |C'|) / c * L := by
    have h6 : m * (c * (s : ℝ) ^ (d - 1)) ≤ L := by
      have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ m)
      linarith
    calc m * |D - d * R| * s ≤ m * ((|C| + d * |C'|) * s ^ (d - 2)) * s := by gcongr
      _ = (|C| + d * |C'|) / c * (m * (c * (s : ℝ) ^ (d - 1))) := by
        rw [hsp]
        field_simp
      _ ≤ _ := by gcongr
  have h6 : |(2 - d) * (s : ℝ) - d| * s ≤ (2 * d / c + 2) * L := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hd3
    · have h7 : |(2 - (2 : ℕ)) * (s : ℝ) - (2 : ℕ)| = 2 := by norm_num
      rw [h7]
      have h8 : (s : ℝ) ≤ L := by linarith [mul_nonneg (zero_le_one.trans hm') hR0]
      have h9 : 0 ≤ 2 * ((2 : ℕ) : ℝ) / c * L := by positivity
      linarith
    · have h7 : |(2 - d) * (s : ℝ) - d| ≤ 2 * d * s := by
        rw [abs_le]
        constructor
        · nlinarith
        · nlinarith
      have h8 : c * ((s : ℝ) * s) ≤ L := by
        have h9 : (s : ℝ) * s ≤ s ^ (d - 1) := by
          rw [← sq]
          exact pow_le_pow_right₀ hs (by omega)
        have h10 : R ≤ m * R := le_mul_of_one_le_left hR0 hm'
        have := mul_le_mul_of_nonneg_left h9 hc.le
        linarith
      calc |(2 - d) * (s : ℝ) - d| * s ≤ 2 * d * s * s := by gcongr
        _ = 2 * d / c * (c * ((s : ℝ) * s)) := by field_simp
        _ ≤ 2 * d / c * L := by gcongr
        _ ≤ _ := by linarith
  have h7 : (2 * s + m * D) / L - d = ((2 - d) * (s : ℝ) - d + m * (D - d * R)) / L := by
    rw [eq_div_iff hL.ne', sub_mul, div_mul_cancel₀ _ hL.ne']
    simp only [L]
    ring
  rw [h7, abs_div, abs_of_pos hL, div_le_div_iff₀ hL (by positivity)]
  have h8 : |(2 - d) * (s : ℝ) - d + m * (D - d * R)| ≤
      |(2 - d) * (s : ℝ) - d| + m * |D - d * R| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
  have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ s)
  linarith

/-- **Theorem A, the limit of the ratio.** For `d ≥ 2`, the ratio of the upper bound `2s + m D_d(s)`
and the lower bound `s + 1 + m rk E_d / (2s)` tends to `d` as `s → ∞`, for any numbers
`m = m(s) ≥ 1` of forms. -/
theorem theorem_A_ratio_tendsto {d : ℕ} (hd : 2 ≤ d) (m : ℕ → ℕ) (hm : ∀ s, 1 ≤ m s) :
    Tendsto (fun s : ℕ => (2 * (s + 1 : ℕ) + m s * weightDegree d (s + 1) : ℝ) /
      ((s + 1 : ℕ) + 1 + m s * (torusRank d (s + 1) / (2 * (s + 1 : ℕ))))) atTop (nhds d) := by
  obtain ⟨K, hK⟩ := theorem_A_ratio hd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => hK (s + 1) (m s) (hm s)) ?_
  exact (tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)

end SymRestr

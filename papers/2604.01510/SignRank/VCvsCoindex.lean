module

public import SignRank.VC
public import TopologicalFLM.ExchangePolytope
public import TopologicalFLM.PairOne

@[expose] public section

/-!
# Separating VC dimension and coindex

Proposition 8 of arXiv:2604.01510 (`proposition_8`): for large `N` there is a partial sign matrix
with `N` columns, VC dimension `1` and coindex `Ω(log² N / log log N)`; with explicit constants,
`proposition_8_explicit`: VC dimension at most `1` and coindex at least
`log² N / (100 log² 2) − 2` for every `N`.

The matrix is the facet incidence matrix of the polytope (12) of arXiv:2609.10402 for the cograph
families of its Theorem 5: the unit ball of a normed space of dimension `⌊(log₂ N / 10)²⌋` without
an isometric copy of `ℓ₁²`, with at most `N` antipodal pairs of vertices. Its sign complex has
coindex `dim − 1` (`Ball.coindex`), and an antipodally shattered pair of columns would span an
isometric `ℓ₁²` (`Ball.pair_one_iff`), so `ω_◇ ≤ 1` and `VC ≤ 1` by Theorem 26. The rows are reduced
to their finitely many sign patterns and the columns padded by stars to `N` columns.
-/

noncomputable section
open Set Function

namespace SignRank
open TopComb TopologicalFLM Signed Examples

/-! ### Embedding a matrix into a larger one -/

section Embed

variable {I J I' J' : Type*} [Fintype J] [Fintype J']

omit [Fintype J] [Fintype J'] in
theorem base_map (c : J → J') (x : Label J) : base (Sum.map c c x) = c (base x) := by
  cases x <;> rfl

omit [Fintype J] [Fintype J'] in
theorem sgn_map (c : J → J') (x : Label J) : sgn (Sum.map c c x) = sgn x := by
  cases x <;> rfl

/-- If every row of `A` is dominated by a row of `A'` along an injective map of columns, then a
coindex bound for `S(A)` holds for `S(A')`: extend barycentric coordinates by zero. -/
theorem coindexGE_of_embed (A : I → J → ℝ) (A' : I' → J' → ℝ) {c : J → J'} (hc : Injective c)
    (h : ∀ i, ∃ i', ∀ j, A i j = 1 ∨ A i j = -1 → A' i' (c j) = A i j) {d : ℕ}
    (hd : CoindexGE (Sign.neg A) d) : CoindexGE (Sign.neg A') d := by
  classical
  let e : Label J → Label J' := Sum.map c c
  have he : Injective e := Sum.map_injective.mpr ⟨hc, hc⟩
  have hflip (x : Label J) : e (flip J x) = flip J' (e x) := by cases x <;> rfl
  let F : (Label J → ℝ) → (Label J' → ℝ) := fun p => extend e p 0
  have hF (p : Label J → ℝ) (x : Label J) : F p (e x) = p x := he.extend_apply _ _ _
  have hF0 (p : Label J → ℝ) (y : Label J') (hy : ∀ x, e x ≠ y) : F p y = 0 := by
    simp only [F, extend_apply' _ _ _ fun ⟨x, hx⟩ => hy x hx, Pi.zero_apply]
  have hFc : Continuous F := by
    refine continuous_pi fun y => ?_
    by_cases hy : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hy
      simp only [hF]
      exact continuous_apply x
    · push Not at hy
      simp only [hF0 _ y hy]
      exact continuous_const
  have hmem (p : Sign.points A) : F p.val ∈ Sign.points A' := by
    obtain ⟨⟨hp0, hp1⟩, a, ha⟩ := p.property
    have hrow : ∃ a' : Label I', ∀ x, Sign.hit A a x → Sign.hit A' a' (e x) := by
      obtain ⟨i', hi'⟩ := h (base a)
      refine ⟨Sum.elim (fun _ => .inl i') (fun _ => .inr i') a, fun x hx => ?_⟩
      have h1 := (hit_iff A a x).mp hx
      rw [hit_iff, base_map, sgn_map]
      have hpm : A (base a) (base x) = 1 ∨ A (base a) (base x) = -1 := by
        rw [h1]; exact sgn_mul_sgn_eq a x
      rcases a with a | a
      · exact (hi' _ hpm).trans h1
      · exact (hi' _ hpm).trans h1
    obtain ⟨a', ha'⟩ := hrow
    refine ⟨⟨fun y => ?_, ?_⟩, a', fun y hy => ?_⟩
    · by_cases hy : ∃ x, e x = y
      · obtain ⟨x, rfl⟩ := hy; rw [hF]; exact hp0 x
      · push Not at hy; rw [hF0 _ y hy]
    · rw [← hp1]
      exact Finset.sum_extend_zero_of_injective _ he fun _ => Finset.mem_univ _
    · by_cases hy' : ∃ x, e x = y
      · obtain ⟨x, rfl⟩ := hy'
        rw [hF] at hy
        exact ha' x (ha x hy)
      · push Not at hy'; exact absurd (hF0 _ y hy') hy
  obtain ⟨f, hf⟩ := hd
  refine ⟨⟨fun z => ⟨F (f z).val, hmem (f z)⟩,
    (hFc.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩, fun z => ?_⟩
  apply Subtype.ext
  change F (f (-z)).val = F (f z).val ∘ flip J'
  rw [hf z]
  change F ((f z).val ∘ flip J) = _
  funext y
  by_cases hy : ∃ x, e x = y
  · obtain ⟨x, rfl⟩ := hy
    simp only [comp_apply, hF, ← hflip]
  · push Not at hy
    have hy' : ∀ x, e x ≠ flip J' y := fun x hx => hy (flip J x) (by rw [hflip, hx, twice])
    simp only [comp_apply, hF0 _ y hy, hF0 _ _ hy']

/-- If every specified entry of `A'` is an entry of a row of `A` along an injective map of
columns, then every antipodally shattered set of `A'` comes from one of `A`. -/
theorem omegaSign_le_of_embed (A : I → J → ℝ) (A' : I' → J' → ℝ) {c : J → J'} (hc : Injective c)
    (h : ∀ i', ∃ i, ∀ j', A' i' j' = 1 ∨ A' i' j' = -1 → ∃ j, c j = j' ∧ A i j = A' i' j') :
    Sign.dimension (AntiShattered A') ≤ Sign.dimension (AntiShattered A) := by
  classical
  refine Finset.sup_le fun T' hT' => ?_
  have hS := (Finset.mem_filter.mp hT').2
  -- every column of `T'` is a column of `A`
  have hsub : ∀ j' ∈ T', ∃ j, c j = j' := by
    intro j' hj'
    obtain ⟨a', ha'⟩ := hS fun _ => true
    have h1 := (hit_signed A' a' true j').mp (ha' j' hj')
    obtain ⟨i, hi⟩ := h (base a')
    have hpm : A' (base a') j' = 1 ∨ A' (base a') j' = -1 := by
      rw [h1]; rcases a' with a | a <;> norm_num [sgn]
    obtain ⟨j, hj, -⟩ := hi j' hpm
    exact ⟨j, hj⟩
  let T := T'.preimage c hc.injOn
  have hcard : T.card = T'.card := by
    refine Finset.card_bij (fun j _ => c j) (fun j hj => Finset.mem_preimage.mp hj)
      (fun _ _ _ _ h => hc h) fun j' hj' => ?_
    obtain ⟨j, rfl⟩ := hsub j' hj'
    exact ⟨j, Finset.mem_preimage.mpr hj', rfl⟩
  rw [← hcard]
  refine Sign.dim_le fun s => ?_
  let s' : J' → Bool := fun j' => if hj : ∃ j, c j = j' then s hj.choose else true
  have hs' (j : J) : s' (c j) = s j := by
    have hj : ∃ j0, c j0 = c j := ⟨j, rfl⟩
    simp only [s', hj, dite_true]
    rw [hc hj.choose_spec]
  obtain ⟨a', ha'⟩ := hS s'
  obtain ⟨i, hi⟩ := h (base a')
  refine ⟨Sum.elim (fun _ => .inl i) (fun _ => .inr i) a', fun j hj => ?_⟩
  have h1 := (hit_signed A' a' _ _).mp (ha' (c j) (Finset.mem_preimage.mp hj))
  rw [hs'] at h1
  have hpm : A' (base a') (c j) = 1 ∨ A' (base a') (c j) = -1 := by
    rw [h1]; rcases a' with a | a <;> cases s j <;> norm_num [sgn]
  obtain ⟨j0, hj0, he⟩ := hi (c j) hpm
  rw [hc hj0] at he
  rw [hit_signed]
  rcases a' with a | a <;> exact he.trans h1

end Embed

/-! ### Proposition 8 -/

/-- The sign of an entry: `1`, `-1`, or `0` for a star. -/
def signOf (x : ℝ) : ℝ := if x = 1 then 1 else if x = -1 then -1 else 0

/-- A partial sign matrix with columns `J`, at most `N ≥ |J|` of them used, becomes a matrix with
finitely many rows and `N` columns with the same sign complex up to all-star columns. -/
theorem exists_fintype_pad {I J : Type*} [Fintype J] {N : ℕ} (A : I → J → ℝ) (c : J → Fin N)
    (hc : Injective c) :
    ∃ (I' : Type) (_ : Fintype I') (A' : I' → Fin N → ℝ),
      Sign.dimension (AntiShattered A') ≤ Sign.dimension (AntiShattered A) ∧
      ∀ d, CoindexGE (Sign.neg A) d → CoindexGE (Sign.neg A') d := by
  classical
  let pad : I → Fin N → ℝ := fun i j' =>
    if hj : ∃ j, c j = j' then signOf (A i hj.choose) else 0
  have hfin : (Set.range pad).Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin N => ({1, -1, 0} : Set ℝ))
      fun _ => Set.toFinite _).subset ?_
    rintro _ ⟨i, rfl⟩ j' -
    simp only [pad, signOf]
    split_ifs <;> simp
  let _ : Fintype (Set.range pad) := hfin.fintype
  have hpad (i : I) (j : J) : pad i (c j) = signOf (A i j) := by
    have hj : ∃ j0, c j0 = c j := ⟨j, rfl⟩
    simp only [pad, hj, dite_true]
    rw [hc hj.choose_spec]
  refine ⟨Set.range pad, inferInstance, fun r => r.val, omegaSign_le_of_embed A _ hc ?_,
    fun d hd => coindexGE_of_embed A _ hc ?_ hd⟩
  · rintro ⟨_, i, rfl⟩
    refine ⟨i, fun j' hj' => ?_⟩
    by_cases hj : ∃ j, c j = j'
    · obtain ⟨j, rfl⟩ := hj
      refine ⟨j, rfl, ?_⟩
      change pad i (c j) = 1 ∨ pad i (c j) = -1 at hj'
      change A i j = pad i (c j)
      rw [hpad] at hj' ⊢
      unfold signOf at hj' ⊢
      split_ifs at hj' ⊢ <;> first | assumption | norm_num at hj'
    · change pad i j' = 1 ∨ pad i j' = -1 at hj'
      simp only [pad, hj, dite_false] at hj'
      norm_num at hj'
  · intro i
    refine ⟨⟨pad i, i, rfl⟩, fun j hj => ?_⟩
    change pad i (c j) = A i j
    rw [hpad]
    unfold signOf
    rcases hj with hj | hj <;> norm_num [hj]

/-- **Proposition 8** of arXiv:2604.01510 with explicit constants: for every `N` there is a partial
sign matrix with finitely many rows and `N` columns, VC dimension at most `1`, and coindex at least
`log² N / (100 log² 2) − 2`. -/
theorem proposition_8_explicit (N : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Fin N → ℝ), Sign.vc A ≤ 1 ∧
      ∀ d : ℕ, (d : ℝ) ≤ Real.log N ^ 2 / (100 * Real.log 2 ^ 2) - 2 →
        CoindexGE (Sign.neg A) d := by
  classical
  let t : ℝ := Real.logb 2 N / 10
  have ht : 0 ≤ t := by
    refine div_nonneg ?_ (by norm_num)
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  let n := ⌊t ^ 2⌋₊
  have hlt : t ^ 2 - 1 < n := by have := Nat.lt_floor_add_one (t ^ 2); linarith
  have ht2 : Real.log N ^ 2 / (100 * Real.log 2 ^ 2) = t ^ 2 := by
    simp only [t, Real.logb]; ring
  rw [ht2]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no coindex bound is claimed; the empty matrix has VC dimension `0`
    refine ⟨Empty, inferInstance, fun e => e.elim, ?_, fun d hd => ?_⟩
    · refine (Finset.sup_le fun T hT => ?_).trans zero_le_one
      obtain ⟨a, -⟩ := (Finset.mem_filter.mp hT).2 fun _ => true
      exact a.elim
    · have : (n : ℝ) = 0 := by exact_mod_cast hn
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨F, hF⟩ := Exchange.small (α := Fin n)
  let B := Exchange.body F
  let m := F.sets.card
  have hmN : m ≤ N := by
    have hN : (0 : ℝ) < N := by
      by_contra hN
      have : (N : ℝ) = 0 := le_antisymm (not_lt.mp hN) (Nat.cast_nonneg N)
      have : t = 0 := by simp [t, this]
      have : n = 0 := by simp [n, this]
      omega
    have hsq : Real.sqrt n ≤ t := by
      rw [Real.sqrt_le_left ht]
      exact Nat.floor_le (sq_nonneg t)
    have : (m : ℝ) ≤ N := by
      refine hF.trans ?_
      rw [Fintype.card_fin]
      calc (2 : ℝ) ^ (10 * Real.sqrt n) ≤ 2 ^ (Real.logb 2 N) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [t] at hsq; linarith)
        _ = N := Real.rpow_logb (by norm_num) (by norm_num) hN
    exact_mod_cast this
  have hm : 0 < m := Finset.card_pos.mpr ⟨_, F.atom ⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let e := F.sets.equivFin
  let v : Fin m → B.Space := fun k => Exchange.gen F (e.symm k)
  have hrange : range (Ball.signed v) = range (Ball.signed (Exchange.gen F)) := by
    ext z
    constructor
    · rintro ⟨(k | k), rfl⟩
      · exact ⟨.inl (e.symm k), rfl⟩
      · exact ⟨.inr (e.symm k), rfl⟩
    · rintro ⟨(A | A), rfl⟩
      · exact ⟨.inl (e A), show Exchange.gen F (e.symm (e A)) = _ by
          rw [Equiv.symm_apply_apply]; rfl⟩
      · exact ⟨.inr (e A), show -Exchange.gen F (e.symm (e A)) = _ by
          rw [Equiv.symm_apply_apply]; rfl⟩
  have hball : Ball.PolyBall v := by
    unfold Ball.PolyBall
    rw [B.closedBall_eq, hrange]
    rfl
  let A0 := Ball.incidence v
  have hdim : Module.finrank ℝ B.Space = (n - 1) + 1 := by
    rw [Nat.sub_add_cancel hn]
    exact Module.finrank_fin_fun ℝ
  have hco : CoindexGE (Sign.neg A0) (n - 1) := Ball.coindex v hball hdim
  -- no antipodally shattered pair of columns
  have homega : Sign.dimension (AntiShattered A0) ≤ 1 := by
    refine Finset.sup_le fun T hT => ?_
    have hS := (Finset.mem_filter.mp hT).2
    by_contra! h2
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
    have hpair : Sign.pair A0 (.inl i) (.inl j) ∧ Sign.pair A0 (.inl i) (.inr j) := by
      obtain ⟨a, ha⟩ := hS fun _ => true
      obtain ⟨b, hb⟩ := hS fun k => decide (k ≠ j)
      refine ⟨⟨a, ha i hi, ha j hj⟩, ⟨b, ?_, ?_⟩⟩
      · simpa [signed, hij] using hb i hi
      · simpa [signed] using hb j hj
    exact Exchange.no_pair F (v i) (v j) ((Ball.pair_one_iff v hball i j).mp hpair)
  obtain ⟨I', _, A', hω, hc⟩ := exists_fintype_pad A0 (Fin.castLE hmN) (Fin.castLE_injective hmN)
  refine ⟨I', inferInstance, A', ?_, fun d hd => ?_⟩
  · exact ((theorem_26 A').2.1.trans_eq (omegaDiamond_faces A')).trans (hω.trans homega)
  · refine hc d (hco.of_le ?_)
    have : (d : ℝ) < n - 1 := by linarith
    have : d < n - 1 + 1 := by
      rw [Nat.sub_add_cancel hn]; exact_mod_cast (by linarith : (d : ℝ) < n)
    omega

/-- The VC dimension is `1` once the sign complex contains a circle. -/
theorem vc_pos_of_coindexGE {I J : Type*} [Fintype J] (A : I → J → ℝ)
    (h : CoindexGE (Sign.neg A) 1) : 1 ≤ Sign.vc A := by
  by_contra h0
  have h0 : Sign.vc A = 0 := by omega
  have h1 := h.le_index.trans (Sign.vc_zero_bound A h0)
  have h2 : ((1 : ℕ) : ℝ) ≤ (0 : ℝ) := WithTop.coe_le_coe.mp h1
  norm_num at h2

/-- **Proposition 8** of arXiv:2604.01510: there are partial sign matrices `A` with `N` columns,
`VC(A) = 1` and `coind(S(A)) = Ω(log² N / log log N)`: for `N ≥ 2^20`, every
`d ≤ log² N / (200 log² 2 · log log N)` has `coind(S(A)) ≥ d`. -/
theorem proposition_8 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (I : Type) (_ : Fintype I) (A : I → Fin N → ℝ),
      Sign.vc A = 1 ∧ ∀ d : ℕ, (d : ℝ) ≤ c * Real.log N ^ 2 / Real.log (Real.log N) →
        CoindexGE (Sign.neg A) d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (200 * Real.log 2 ^ 2), by positivity, 2 ^ 20, fun N hN => ?_⟩
  obtain ⟨I, _, A, hvc, hA⟩ := proposition_8_explicit N
  have hL : 20 * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hN)
  have hL0 : 0 ≤ Real.log N := le_trans (by positivity) hL
  have hLL : 1 ≤ Real.log (Real.log N) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) (le_trans ?_ hL)
    have := Real.exp_one_lt_d9
    have := Real.log_two_gt_d9
    linarith
  have key : 1 / (200 * Real.log 2 ^ 2) * Real.log N ^ 2 ≤
      Real.log N ^ 2 / (100 * Real.log 2 ^ 2) - 2 := by
    have h400 : 400 * Real.log 2 ^ 2 ≤ Real.log N ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, div_add' _ _ _ (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Real.log 2)]
  have hd (d : ℕ) (hd : (d : ℝ) ≤ 1 / (200 * Real.log 2 ^ 2) * Real.log N ^ 2 /
      Real.log (Real.log N)) : CoindexGE (Sign.neg A) d := by
    refine hA d (le_trans hd (le_trans ?_ key))
    exact div_le_self (by positivity) hLL
  refine ⟨I, inferInstance, A, le_antisymm hvc (vc_pos_of_coindexGE A (hA 1 ?_)), hd⟩
  have h300 : 300 * Real.log 2 ^ 2 ≤ Real.log N ^ 2 := by nlinarith
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  push_cast
  linarith

end SignRank

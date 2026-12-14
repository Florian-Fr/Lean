module

public import SignRank.Height
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Random sign matrices

A uniformly random `N × N` sign matrix is a uniformly random element of
`Fin N → Fin N → Bool` (`true` for the entry `1`); "with probability `1 − o(1)`" means that the
fraction of the `2^{N²}` matrices without the property tends to `0`.

* `cell A T s` (`C(T, s)` of the proof of Theorem 29): the columns on which the rows `T` have the
  pattern `s`.
* `toSign A`: the matrix with entries `±1`, and `constRows A S`: the rows constant on a set of
  columns.
* `lemma_30` (Lemma 30 of arXiv:2604.01510): for `ε > 0` there is `C₁` such that with probability
  `1 − o(1)` every cell of at least `(1 + ε) log₂ N` rows has at most `C₁ log₂ N` columns, with
  `C₁ = 2(1 + ε)/ε`. The union bound runs over sets of exactly `⌈(1 + ε) log₂ N⌉` rows, patterns
  on them and sets of `⌊C₁ log₂ N⌋ + 1` columns.
* `theorem_29` (Theorem 29, the height bound): with probability `1 − o(1)`, `h(A) ≤ C log₂ N`.
  A member `S` of `𝓘(A)` is the cell of the rows constant on it, and these shrink strictly along a
  strict chain; this splits the chain into members with at least `(3/2) log₂ N` constant rows (at
  most `C₁ log₂ N` columns each, by Lemma 30) and the others.
-/

noncomputable section
open Finset Filter Topology

namespace SignRank

/-- The cell `C(T, s)`: the columns `j` with `A_{ij} = s(i)` for all rows `i ∈ T`. -/
def cell {N : ℕ} (A : Fin N → Fin N → Bool) (T : Finset (Fin N)) (s : Fin N → Bool) :
    Finset (Fin N) :=
  univ.filter fun j => ∀ i ∈ T, A i j = s i

/-- The matrices with a large cell: at least `a` rows and more than `b` columns. -/
def largeCell (N : ℕ) (a b : ℝ) : Finset (Fin N → Fin N → Bool) :=
  univ.filter fun A => ∃ (T : Finset (Fin N)) (s : Fin N → Bool),
    a ≤ T.card ∧ b < (cell A T s).card

/-- Fixing the entries on `T × S` leaves at most `2^{N² - |T||S|}` matrices. -/
theorem card_fixed_le {N : ℕ} (T S : Finset (Fin N)) (s : Fin N → Bool) :
    (univ.filter fun A : Fin N → Fin N → Bool => ∀ i ∈ T, ∀ j ∈ S, A i j = s i).card ≤
      2 ^ (N * N - T.card * S.card) := by
  classical
  let D := {p : Fin N × Fin N // p ∉ T ×ˢ S}
  have hD : Fintype.card D = N * N - T.card * S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      card_product]
  rw [← hD]
  have := Finset.card_le_card_of_injOn (s := univ.filter fun A : Fin N → Fin N → Bool =>
      ∀ i ∈ T, ∀ j ∈ S, A i j = s i) (t := (univ : Finset (D → Bool)))
    (fun A (p : D) => A p.1.1 p.1.2) (fun _ _ => mem_univ _) ?_
  · simpa using this
  intro A hA A' hA' he
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA hA'
  funext i j
  by_cases hp : (i, j) ∈ T ×ˢ S
  · obtain ⟨hi, hj⟩ := mem_product.mp hp
    rw [hA i hi j hj, hA' i hi j hj]
  · exact congrFun he ⟨(i, j), hp⟩

/-- The union bound: matrices with a cell of exactly `t` rows and at least `L` columns. -/
theorem card_largeCell_le {N : ℕ} (t L : ℕ) :
    (univ.filter fun A : Fin N → Fin N → Bool => ∃ (T : Finset (Fin N)) (s : Fin N → Bool),
      T.card = t ∧ L ≤ (cell A T s).card).card ≤
      N.choose t * 2 ^ t * N.choose L * 2 ^ (N * N - t * L) := by
  classical
  let σ (T : Finset (Fin N)) : ∀ _ : Fin N, Finset Bool := fun i => if i ∈ T then univ else {false}
  have hσ (T : Finset (Fin N)) : (Fintype.piFinset (σ T)).card = 2 ^ T.card := by
    rw [Fintype.card_piFinset]
    simp only [σ, apply_ite Finset.card, card_univ, Fintype.card_bool, card_singleton]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hsub : (univ.filter fun A : Fin N → Fin N → Bool => ∃ (T : Finset (Fin N))
      (s : Fin N → Bool), T.card = t ∧ L ≤ (cell A T s).card) ⊆
      (powersetCard t univ).biUnion fun T => (Fintype.piFinset (σ T)).biUnion fun s =>
        (powersetCard L univ).biUnion fun S =>
          univ.filter fun A : Fin N → Fin N → Bool => ∀ i ∈ T, ∀ j ∈ S, A i j = s i := by
    intro A hA
    obtain ⟨T, s, hT, hL⟩ := (mem_filter.mp hA).2
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hL
    let s' : Fin N → Bool := fun i => if i ∈ T then s i else false
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ]
    refine ⟨T, hT, s', Fintype.mem_piFinset.mpr fun i => ?_, S, hSc, fun i hi j hj => ?_⟩
    · by_cases hi : i ∈ T <;> simp [σ, s', hi]
    · have := (mem_filter.mp (hS hj)).2 i hi
      simp [s', hi, this]
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ T ∈ powersetCard t univ, #((Fintype.piFinset (σ T)).biUnion fun s =>
          (powersetCard L univ).biUnion fun S =>
            univ.filter fun A : Fin N → Fin N → Bool => ∀ i ∈ T, ∀ j ∈ S, A i j = s i)
        ≤ ∑ _T ∈ powersetCard t univ, 2 ^ t * (N.choose L * 2 ^ (N * N - t * L)) := by
          refine sum_le_sum fun T hT => (card_biUnion_le).trans ?_
          have hTc : T.card = t := (mem_powersetCard.mp hT).2
          calc ∑ s ∈ Fintype.piFinset (σ T), #((powersetCard L univ).biUnion fun S =>
                  univ.filter fun A : Fin N → Fin N → Bool => ∀ i ∈ T, ∀ j ∈ S, A i j = s i)
              ≤ ∑ _s ∈ Fintype.piFinset (σ T), N.choose L * 2 ^ (N * N - t * L) := by
                refine sum_le_sum fun s _ => (card_biUnion_le).trans ?_
                calc ∑ S ∈ powersetCard L univ, #(univ.filter fun A : Fin N → Fin N → Bool =>
                        ∀ i ∈ T, ∀ j ∈ S, A i j = s i)
                    ≤ ∑ _S ∈ powersetCard L (univ : Finset (Fin N)), 2 ^ (N * N - t * L) := by
                      refine sum_le_sum fun S hS => ?_
                      have hSc : S.card = L := (mem_powersetCard.mp hS).2
                      have := card_fixed_le T S s
                      rwa [hTc, hSc] at this
                  _ = N.choose L * 2 ^ (N * N - t * L) := by
                      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
            _ = 2 ^ t * (N.choose L * 2 ^ (N * N - t * L)) := by
                rw [sum_const, hσ, hTc, smul_eq_mul]
    _ = N.choose t * 2 ^ t * N.choose L * 2 ^ (N * N - t * L) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **Lemma 30** of arXiv:2604.01510: for every `ε > 0` there is `C₁ > 0` such that, with
probability `1 − o(1)`, every cell `C(T, s)` of a random `N × N` sign matrix with
`|T| ≥ (1 + ε) log₂ N` has at most `C₁ log₂ N` columns. -/
theorem lemma_30 (ε : ℝ) (hε : 0 < ε) : ∃ C₁ : ℝ, 0 < C₁ ∧
    Tendsto (fun N : ℕ => ((largeCell N ((1 + ε) * Real.logb 2 N)
      (C₁ * Real.logb 2 N)).card : ℝ) / 2 ^ (N * N)) atTop (𝓝 0) := by
  set C₁ : ℝ := 2 * (1 + ε) / ε with hC₁
  have hC₁ε : C₁ * ε = 2 * (1 + ε) := by rw [hC₁]; field_simp
  have hC₁2 : 2 ≤ C₁ := by
    rw [hC₁, le_div_iff₀ hε]; linarith
  refine ⟨C₁, by linarith, ?_⟩
  -- the fraction is at most `1 / N` for `N ≥ 4`
  have key : ∀ N : ℕ, 4 ≤ N → ((largeCell N ((1 + ε) * Real.logb 2 N)
      (C₁ * Real.logb 2 N)).card : ℝ) / 2 ^ (N * N) ≤ 1 / N := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    set ℓ := Real.logb 2 N with hℓ
    have hNℓ : (N : ℝ) = 2 ^ ℓ := (Real.rpow_logb (by norm_num) (by norm_num) hN0).symm
    have hℓ2 : 2 ≤ ℓ := by
      rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hN0]
      norm_num; exact_mod_cast hN
    set t := ⌈(1 + ε) * ℓ⌉₊ with ht
    set L := ⌊C₁ * ℓ⌋₊ + 1 with hL
    have htℓ : (1 + ε) * ℓ ≤ t := Nat.le_ceil _
    have hLℓ : C₁ * ℓ < L := by rw [hL]; push_cast; exact Nat.lt_floor_add_one _
    have hsub : largeCell N ((1 + ε) * ℓ) (C₁ * ℓ) ⊆
        univ.filter fun A : Fin N → Fin N → Bool => ∃ (T : Finset (Fin N)) (s : Fin N → Bool),
          T.card = t ∧ L ≤ (cell A T s).card := by
      intro A hA
      obtain ⟨T, s, hT, hC⟩ := (mem_filter.mp hA).2
      obtain ⟨T', hT', hT'c⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hT)
      refine mem_filter.mpr ⟨mem_univ _, T', s, hT'c, ?_⟩
      refine le_trans (Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hC))
        (card_le_card (s := cell A T s) (t := cell A T' s) fun j hj => ?_)
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hj).2 i (hT' hi)⟩
    have hcount := (card_le_card hsub).trans (card_largeCell_le (N := N) t L)
    have hpos : (0 : ℝ) < 2 ^ (N * N) := by positivity
    rw [div_le_iff₀ hpos]
    -- if the cell is too large for `N` there is nothing to count
    by_cases htL : t * L ≤ N * N
    · have hreal : ((largeCell N ((1 + ε) * ℓ) (C₁ * ℓ)).card : ℝ) ≤
          (N : ℝ) ^ t * 2 ^ t * (N : ℝ) ^ L * 2 ^ (N * N - t * L) := by
        refine (Nat.cast_le.mpr hcount).trans ?_
        push_cast
        gcongr
        · exact_mod_cast Nat.choose_le_pow N t
        · exact_mod_cast Nat.choose_le_pow N L
      refine hreal.trans ?_
      have hsplit : (2 : ℝ) ^ (N * N) = 2 ^ (N * N - t * L) * 2 ^ (t * L) := by
        rw [← pow_add, Nat.sub_add_cancel htL]
      rw [hsplit]
      -- compare exponents of `2`
      have hexp : (N : ℝ) ^ t * 2 ^ t * (N : ℝ) ^ L ≤ 1 / N * 2 ^ (t * L) := by
        have hE : (ℓ + 1) * t + ℓ * L ≤ -ℓ + t * L := by
          have hLℓ' : ℓ + 1 ≤ L := by nlinarith
          have h1 : (ℓ + 1 - L) * t ≤ (ℓ + 1 - L) * ((1 + ε) * ℓ) :=
            mul_le_mul_of_nonpos_left htℓ (by linarith)
          have h2 : ε * ℓ * (C₁ * ℓ) ≤ ε * ℓ * L :=
            mul_le_mul_of_nonneg_left hLℓ.le (by positivity)
          have h3 : ε * ℓ * (C₁ * ℓ) = 2 * (1 + ε) * ℓ ^ 2 := by
            rw [← hC₁ε]; ring
          have h4 : 0 ≤ ℓ * (ℓ - 2) * (1 + ε) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have h5 : 0 ≤ ε * ℓ := by positivity
          linarith [h1, h2, h3, h4, h5]
        have e1 : (N : ℝ) ^ t = (2 : ℝ) ^ (ℓ * t) := by
          rw [hNℓ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have e2 : (2 : ℝ) ^ t = (2 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast 2 t).symm
        have e3 : (N : ℝ) ^ L = (2 : ℝ) ^ (ℓ * L) := by
          rw [hNℓ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have e4 : (2 : ℝ) ^ (t * L) = (2 : ℝ) ^ ((t : ℝ) * L) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        have e5 : 1 / (N : ℝ) = (2 : ℝ) ^ (-ℓ) := by
          rw [hNℓ, Real.rpow_neg (by norm_num), one_div]
        rw [e1, e2, e3, e4, e5, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith [hE]
      calc (N : ℝ) ^ t * 2 ^ t * (N : ℝ) ^ L * 2 ^ (N * N - t * L)
          = (N : ℝ) ^ t * 2 ^ t * (N : ℝ) ^ L * 2 ^ (N * N - t * L) := rfl
        _ ≤ 1 / N * 2 ^ (t * L) * 2 ^ (N * N - t * L) := by gcongr
        _ = 1 / N * (2 ^ (N * N - t * L) * 2 ^ (t * L)) := by ring
    · -- no matrix has a cell of `t` rows and `L` columns
      have hempty : (univ.filter fun A : Fin N → Fin N → Bool => ∃ (T : Finset (Fin N))
          (s : Fin N → Bool), T.card = t ∧ L ≤ (cell A T s).card) = ∅ := by
        refine filter_false_of_mem fun A _ ⟨T, s, hT, hc⟩ => htL ?_
        have h1 : t ≤ N := hT ▸ (card_le_univ T).trans_eq (Fintype.card_fin N)
        have h2 : L ≤ N := hc.trans ((card_le_univ _).trans_eq (Fintype.card_fin N))
        exact Nat.mul_le_mul h1 h2
      have : (largeCell N ((1 + ε) * ℓ) (C₁ * ℓ)).card = 0 := by
        have := card_le_card hsub
        rw [hempty, card_empty] at this
        omega
      rw [this, Nat.cast_zero]
      positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  exact key N hN

/-! ### Theorem 29 -/

/-- The real sign matrix of a Boolean matrix: `true` is `1` and `false` is `-1`. -/
def toSign {N : ℕ} (A : Fin N → Fin N → Bool) : Fin N → Fin N → ℝ :=
  fun i j => if A i j then 1 else -1

open Classical in
/-- The rows that are constant on a set `S` of columns. -/
def constRows {N : ℕ} (A : Fin N → Fin N → Bool) (S : Set (Fin N)) : Finset (Fin N) :=
  univ.filter fun i => ∀ j ∈ S, ∀ j' ∈ S, A i j = A i j'

theorem mem_constRows {N : ℕ} {A : Fin N → Fin N → Bool} {S : Set (Fin N)} {i : Fin N} :
    i ∈ constRows A S ↔ ∀ j ∈ S, ∀ j' ∈ S, A i j = A i j' := by
  simp [constRows]

theorem shore_toSign {N : ℕ} {A : Fin N → Fin N → Bool} {T : Set (Fin N)}
    (h : T ∈ shores (toSign A)) : ∃ i b, T = {j | A i j = b} := by
  obtain ⟨i, rfl | rfl⟩ := h
  · refine ⟨i, true, Set.ext fun j => ?_⟩
    simp only [Set.mem_ofPred_eq, toSign]
    cases A i j <;> norm_num
  · refine ⟨i, false, Set.ext fun j => ?_⟩
    simp only [Set.mem_ofPred_eq, toSign]
    cases A i j <;> norm_num

/-- A member of `𝓘(A)` is the cell of the rows constant on it, with their values at any of its
columns, and some row is constant on it. -/
theorem eq_cell_of_mem_interFamily {N : ℕ} {A : Fin N → Fin N → Bool} {S : Set (Fin N)}
    (hS : S ∈ interFamily (toSign A)) {j₀ : Fin N} (hj₀ : j₀ ∈ S) :
    S = ↑(cell A (constRows A S) fun i => A i j₀) ∧ (constRows A S).Nonempty := by
  obtain ⟨-, F, hF, hFs, rfl⟩ := hS
  have hconst (T : Set (Fin N)) (hT : T ∈ F) : ∃ i, i ∈ constRows A (⋂ T ∈ F, T) ∧
      ∀ j, j ∈ T ↔ A i j = A i j₀ := by
    obtain ⟨i, b, rfl⟩ := shore_toSign (hFs hT)
    have hb : A i j₀ = b := (Set.mem_iInter₂.mp hj₀) _ hT
    refine ⟨i, mem_constRows.mpr fun j hj j' hj' => ?_, fun j => ?_⟩
    · rw [(Set.mem_iInter₂.mp hj) _ hT, (Set.mem_iInter₂.mp hj') _ hT]
    · simp [hb]
  refine ⟨Set.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, fun i hi => mem_constRows.mp hi j hj j₀ hj₀⟩
  · refine Set.mem_iInter₂.mpr fun T hT => ?_
    obtain ⟨i, hi, hiT⟩ := hconst T hT
    exact (hiT j).mpr ((mem_filter.mp hj).2 i hi)
  · obtain ⟨T, hT⟩ := hF
    obtain ⟨i, hi, -⟩ := hconst T hT
    exact ⟨i, hi⟩

/-- Along a strict inclusion in `𝓘(A)` the set of constant rows shrinks strictly. -/
theorem constRows_ssubset {N : ℕ} {A : Fin N → Fin N → Bool} {S S' : Set (Fin N)}
    (hS : S ∈ interFamily (toSign A)) (hS' : S' ∈ interFamily (toSign A)) (h : S ⊂ S') :
    constRows A S' ⊂ constRows A S := by
  obtain ⟨j₀, hj₀⟩ := hS.1
  have hsub : constRows A S' ⊆ constRows A S := fun i hi =>
    mem_constRows.mpr fun j hj j' hj' => mem_constRows.mp hi j (h.1 hj) j' (h.1 hj')
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => h.2 ?_⟩
  rw [(eq_cell_of_mem_interFamily hS hj₀).1, (eq_cell_of_mem_interFamily hS' (h.1 hj₀)).1, he]

/-- On a matrix without large cells, a strict chain in `𝓘(A)` has at most
`(a + C₁) log₂ N` members: the sets of constant rows shrink along the chain; members with at least
`a log₂ N` constant rows are cells with at most `C₁ log₂ N` columns, and the others have between
`1` and `a log₂ N` constant rows. -/
theorem hasChain_le_of_not_mem_largeCell {N : ℕ} {A : Fin N → Fin N → Bool} {a C₁ : ℝ}
    (ha : 0 ≤ a) (hC₁ : 0 ≤ C₁) (hℓ : 0 ≤ Real.logb 2 N)
    (hA : A ∉ largeCell N (a * Real.logb 2 N) (C₁ * Real.logb 2 N))
    {k : ℕ} (h : HasChain (toSign A) k) : (k : ℝ) ≤ (a + C₁) * Real.logb 2 N := by
  classical
  obtain ⟨c, hc, hmem⟩ := h
  set ℓ := Real.logb 2 N
  have hgood : ∀ (T : Finset (Fin N)) (s : Fin N → Bool), a * ℓ ≤ T.card →
      ((cell A T s).card : ℝ) ≤ C₁ * ℓ := by
    intro T s hT
    by_contra hlt
    exact hA (mem_filter.mpr ⟨mem_univ _, T, s, hT, lt_of_not_ge hlt⟩)
  let r : Fin k → ℕ := fun i => (constRows A (c i)).card
  have hr : StrictAnti r := fun i j hij =>
    card_lt_card (constRows_ssubset (hmem i) (hmem j) (hc hij))
  have hr1 (i : Fin k) : 1 ≤ r i := card_pos.mpr (eq_cell_of_mem_interFamily (hmem i)
    (hmem i).1.some_mem).2
  let big := univ.filter fun i : Fin k => a * ℓ ≤ r i
  let small := univ.filter fun i : Fin k => ¬ a * ℓ ≤ r i
  have hk : k = big.card + small.card := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  -- members with many constant rows have few columns, and their sizes increase
  have hbig : (big.card : ℝ) ≤ C₁ * ℓ := by
    have hsz (i : Fin k) (hi : i ∈ big) : (c i).ncard ∈ Icc 1 ⌊C₁ * ℓ⌋₊ := by
      obtain ⟨j₀, hj₀⟩ := (hmem i).1
      have he := (eq_cell_of_mem_interFamily (hmem i) hj₀).1
      have hcard := congrArg Set.ncard he
      rw [Set.ncard_coe_finset] at hcard
      refine mem_Icc.mpr ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨j₀, hj₀⟩, ?_⟩
      rw [hcard]
      exact Nat.le_floor (hgood _ _ (mem_filter.mp hi).2)
    have hinj : Set.InjOn (fun i => (c i).ncard) big := by
      intro i _ j _ hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (Set.ncard_lt_ncard (hc hlt) (Set.toFinite _)).ne hij
      · exact (Set.ncard_lt_ncard (hc hlt) (Set.toFinite _)).ne hij.symm
    have := card_le_card_of_injOn _ (fun i hi => hsz i hi) hinj
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  -- the others have between `1` and `a log₂ N` constant rows, all distinct
  have hsmall : (small.card : ℝ) ≤ a * ℓ := by
    have hsz (i : Fin k) (hi : i ∈ small) : r i ∈ Ico 1 ⌈a * ℓ⌉₊ := by
      refine mem_Ico.mpr ⟨hr1 i, ?_⟩
      have := (mem_filter.mp hi).2
      exact Nat.lt_ceil.mpr (lt_of_not_ge this)
    have := card_le_card_of_injOn r (fun i hi => hsz i hi) hr.injective.injOn
    rw [Nat.card_Ico] at this
    rcases Nat.eq_zero_or_pos ⌈a * ℓ⌉₊ with h0 | hpos
    · rw [h0] at this
      have h0' : small.card = 0 := by omega
      rw [h0', Nat.cast_zero]
      positivity
    · have h1 : ((small.card : ℕ) : ℝ) + 1 ≤ ⌈a * ℓ⌉₊ := by
        exact_mod_cast (by omega : small.card + 1 ≤ ⌈a * ℓ⌉₊)
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * ℓ)
      linarith
  rw [hk]
  push_cast
  linarith

/-- **Theorem 29** of arXiv:2604.01510: there is `C > 0` such that a random `N × N` sign matrix has
height `h(A) ≤ C log₂ N` with probability `1 − o(1)`. -/
theorem theorem_29 : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun N : ℕ => ((univ.filter fun A : Fin N → Fin N → Bool =>
      C * Real.logb 2 N < height (toSign A)).card : ℝ) / 2 ^ (N * N)) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hlim⟩ := lemma_30 (1 / 2) (by norm_num)
  refine ⟨3 / 2 + C₁, by linarith, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.mpr (card_le_card fun A hA => ?_)
  by_contra hA'
  have hℓ : 0 ≤ Real.logb 2 N :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  have hle : height (toSign A) ≤ ⌊(3 / 2 + C₁) * Real.logb 2 N⌋₊ :=
    height_le fun k hk => Nat.le_floor (by
      have := hasChain_le_of_not_mem_largeCell (a := 1 + 1 / 2) (by norm_num) hC₁.le hℓ hA' hk
      norm_num at this ⊢; linarith)
  have hlt := (mem_filter.mp hA).2
  have := (Nat.cast_le (α := ℝ)).mpr hle
  have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (3 / 2 + C₁) * Real.logb 2 N)
  linarith

end SignRank

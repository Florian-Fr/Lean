module

public import NerveArcs.FundamentalCycle
public import NerveArcs.HomologyAction

/-!
# A dual generator for the odd-dimensional homology

Remark 5.10 of arXiv:1410.4336. Suppose `l/(l+1) < k/n < (l+1)/(l+2)` and write `q = n - k`. A set
`Q = {a₁ < ⋯ < a_{2l+2}}` of vertices is `(n,k)`-admissible (`IsAdmissible`) if, with `a₀ = 0`,
`a_{i+1} - a_i < q`, `a_{2i+2} - a_{2i} ≥ q` and `a_{2l+2} - a₁ ≤ k`. The cochain `β̃ = ∑_Q Q^∨`
(`oddBeta`) is a cocycle of `N(n,k)` (`isCocycle_oddBeta`, the computation the paper omits), and
the only facet of `∂C_{2l+2}(n)` in its support is `⋃ᵢ {i q - 1, i q}` (`remark_5_10_facet`).
Hence `⟨β̃, [∂C_{2l+2}(n)]⟩ = ±1` for the fundamental cycle `fundCycle`, and both classes generate
(`remark_5_10`).

The cocycle property is the following telescoping argument. Let `σ = {u₁ < ⋯ < u_{2l+3}}` be a face
of `N(n,k)` not containing `0`, `u₀ = 0`, and let `A_m` say that `σ ∖ {u_m}` is admissible. If some
`A_m` holds, all gaps of `{u₀, …, u_{2l+3}}` are smaller than `q`, so the gap of `σ` through `0`
is at least `q`. Write `E_j` for `u_{j+2} - u_j ≥ q` and `X_p` for "`E_{2i}` for `i < p` and
`E_{2i+1}` for `p ≤ i ≤ l`". Then `[A_{2p+1}] - [A_{2p+2}] = [X_p] - [X_{p+1}]` and
`[A_{2l+3}] = [X_{l+1}]`, and `X_0` fails since the `l + 2` steps `u_{2i+3} - u_{2i+1}`
(cyclically) add up to `n < (l+2) q`. So `∑_m (-1)^m [A_m] = 0` (`sum_skip_eq_zero`).
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Polytope TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast Fin.CommRing

namespace NerveArcs

/-! ### Admissible sets -/

/-- The conditions of Remark 5.10 on `0 = a₀ < a₁ < ⋯ < a_{2l+2} < n`: consecutive gaps less
than `n - k`, steps `a_{2i+2} - a_{2i}` at least `n - k`, and `a_{2l+2} - a₁ ≤ k`. -/
def IsAdmissibleSeq (n k l : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ (∀ i < 2 * l + 2, a i < a (i + 1)) ∧ a (2 * l + 2) < n ∧
    (∀ i < 2 * l + 2, a (i + 1) - a i < n - k) ∧ (∀ i ≤ l, n - k ≤ a (2 * i + 2) - a (2 * i)) ∧
    a (2 * l + 2) - a 1 ≤ k

/-- `Q = {a₁, …, a_{2l+2}}` is `(n,k)`-admissible (Remark 5.10). -/
def IsAdmissible (n k l : ℕ) [NeZero n] (Q : Finset (Fin n)) : Prop :=
  ∃ a, IsAdmissibleSeq n k l a ∧ Q = (range (2 * l + 2)).image fun i => ((a (i + 1) : ℕ) : Fin n)

open Classical in
/-- The cochain `β̃ = ∑_{Q admissible} Q^∨` of Remark 5.10 (each `Q` in increasing order). -/
def oddBeta (n k l : ℕ) [NeZero n] (t : Finset (Fin n)) : ℤ := if IsAdmissible n k l t then 1 else 0

/-! ### The telescoping sum on sequences -/

/-- The sequence `u` with the entry `u_m` removed. -/
def skipSeq (u : ℕ → ℕ) (m : ℕ) (i : ℕ) : ℕ := if i < m then u i else u (i + 1)

section Core

variable {n k l q : ℕ} {u : ℕ → ℕ}

theorem skipSeq_lt {m i : ℕ} (h : i < m) : skipSeq u m i = u i := by simp [skipSeq, h]

theorem skipSeq_ge {m i : ℕ} (h : m ≤ i) : skipSeq u m i = u (i + 1) := by
  simp [skipSeq, show ¬ i < m by omega]

/-- `a_{2i} ≥ i (n - k)` for an admissible sequence. -/
theorem IsAdmissibleSeq.mul_le {a : ℕ → ℕ} (ha : IsAdmissibleSeq n k l a) {i : ℕ}
    (hi : i ≤ l + 1) : i * (n - k) ≤ a (2 * i) := by
  obtain ⟨h0, hmono, -, -, hstep, -⟩ := ha
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hstep i (by omega)
    have h3 : a (2 * i) ≤ a (2 * i + 2) :=
      (hmono (2 * i) (by omega)).le.trans (hmono (2 * i + 1) (by omega)).le
    rw [show 2 * (i + 1) = 2 * i + 2 by ring]
    rw [Nat.succ_mul]
    omega

variable (hq : n = k + q) (hl₁ : (l + 1) * q < n) (hl₂ : n < (l + 2) * q)
  (hu0 : u 0 = 0) (hmono : ∀ i < 2 * l + 3, u i < u (i + 1)) (hun : u (2 * l + 3) < n)
include hq hl₁ hl₂ hu0 hmono hun

omit hl₁ hu0 in
/-- If some `σ ∖ {u_m}` is admissible, every gap of `{0} ∪ σ` is less than `q`. -/
theorem gaps_of_skip {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ 2 * l + 3)
    (h : IsAdmissibleSeq n k l (skipSeq u m)) :
    (∀ i < 2 * l + 3, u (i + 1) < u i + q) ∧ n < u (2 * l + 3) + q := by
  have hlow := h.mul_le (le_refl (l + 1))
  obtain ⟨-, -, -, hgap, -, -⟩ := h
  have hend : skipSeq u m (2 * (l + 1)) ≤ u (2 * l + 3) := by
    rcases Nat.lt_or_ge (2 * (l + 1)) m with h' | h'
    · rw [skipSeq_lt h']
      have := hmono (2 * l + 2) (by omega)
      rw [show 2 * l + 2 + 1 = 2 * l + 3 from rfl] at this
      rw [show 2 * (l + 1) = 2 * l + 2 by ring]
      omega
    · rw [skipSeq_ge h', show 2 * (l + 1) + 1 = 2 * l + 3 by ring]
  have hqk : n - k = q := by omega
  refine ⟨fun i hi => ?_, by
    rw [hqk] at hlow
    nlinarith⟩
  have hmi := hmono i hi
  rcases lt_trichotomy (i + 1) m with h' | h' | h'
  · have := hgap i (by omega)
    rw [skipSeq_lt h', skipSeq_lt (by omega)] at this
    omega
  · rcases Nat.lt_or_ge m (2 * l + 3) with hm | hm
    · have := hgap i (by omega)
      rw [skipSeq_ge (by omega), skipSeq_lt (by omega)] at this
      have := hmono (i + 1) (by omega)
      omega
    · -- `m = 2l + 3`: `u_{2l+2} ≥ (l + 1) q`
      have hi' : i = 2 * l + 2 := by omega
      subst hi'
      rw [show 2 * (l + 1) = 2 * l + 2 by ring, skipSeq_lt (by omega), hqk] at hlow
      nlinarith
  · have hg := hgap (i - 1) (by omega)
    rw [skipSeq_ge (show m ≤ i - 1 + 1 by omega), show i - 1 + 1 + 1 = i + 1 by omega] at hg
    rcases Nat.eq_or_lt_of_le (show m ≤ i by omega) with h'' | h''
    · rw [skipSeq_lt (show i - 1 < m by omega)] at hg
      have := hmono (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      omega
    · rw [skipSeq_ge (show m ≤ i - 1 by omega), show i - 1 + 1 = i by omega] at hg
      omega

omit hq hl₁ hl₂ hu0 hun in
theorem mono_two {i : ℕ} (hi : i + 2 ≤ 2 * l + 3) : u i < u (i + 2) :=
  (hmono i (by omega)).trans (hmono (i + 1) (by omega))

/-- `u_{j+2} - u_j ≥ q`. -/
def StepGe (u : ℕ → ℕ) (q j : ℕ) : Prop := u j + q ≤ u (j + 2)

/-- `X_p`: the steps `u_{2i+2} - u_{2i}` for `i < p` and `u_{2i+3} - u_{2i+1}` for `p ≤ i ≤ l` are
at least `q`. -/
def StepsX (u : ℕ → ℕ) (q l p : ℕ) : Prop :=
  (∀ i < p, StepGe u q (2 * i)) ∧ ∀ i, p ≤ i → i ≤ l → StepGe u q (2 * i + 1)

variable (hG : ∀ i < 2 * l + 3, u (i + 1) < u i + q) (hW : u (2 * l + 3) + q ≤ n + u 1)
include hG hW

omit hl₁ hl₂ in
/-- `σ ∖ {u_m}` for `m = 2p + 1` or `m = 2p + 2`, `p ≤ l`, is admissible iff the gap
`u_{m+1} - u_{m-1}` is less than `q`, the steps before `p` and after `p` are at least `q`, and
`u_{2p+3} - u_{2p} ≥ q`. -/
theorem adm_mid {m p : ℕ} (hm : m = 2 * p + 1 ∨ m = 2 * p + 2) (hp : p ≤ l) :
    IsAdmissibleSeq n k l (skipSeq u m) ↔ u (m + 1) < u (m - 1) + q ∧
      (∀ i < p, StepGe u q (2 * i)) ∧ u (2 * p) + q ≤ u (2 * p + 3) ∧
      ∀ i, p < i → i ≤ l → StepGe u q (2 * i + 1) := by
  have hqk : n - k = q := by omega
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 2 * l + 2 := by omega
  have L : ∀ {i}, i < m → skipSeq u m i = u i := fun h => skipSeq_lt h
  have R : ∀ {i}, m ≤ i → skipSeq u m i = u (i + 1) := fun h => skipSeq_ge h
  constructor
  · rintro ⟨-, -, -, hgap, hstep, -⟩
    refine ⟨?_, fun i hi => ?_, ?_, fun i hi hil => ?_⟩
    · have := hgap (m - 1) (by omega)
      rw [R (i := m - 1 + 1) (by omega), L (i := m - 1) (by omega),
        show m - 1 + 1 + 1 = m + 1 by omega] at this
      have h1 := hmono (m - 1) (by omega)
      have h2 := hmono m (by omega)
      rw [show m - 1 + 1 = m by omega] at h1
      omega
    · have := hstep i (by omega)
      rw [L (i := 2 * i + 2) (by omega), L (i := 2 * i) (by omega)] at this
      have := mono_two hmono (i := 2 * i) (by omega)
      unfold StepGe
      omega
    · have := hstep p hp
      rw [R (i := 2 * p + 2) (by omega), L (i := 2 * p) (by omega)] at this
      have := mono_two hmono (i := 2 * p) (by omega)
      have := hmono (2 * p + 2) (by omega)
      rw [show 2 * p + 2 + 1 = 2 * p + 3 from rfl] at *
      omega
    · have hs := hstep i hil
      rw [R (i := 2 * i + 2) (by omega), R (i := 2 * i) (by omega),
        show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring] at hs
      have := mono_two hmono (i := 2 * i + 1) (by omega)
      unfold StepGe
      omega
  · rintro ⟨hmerge, hbefore, hpiv, hafter⟩
    refine ⟨by rw [L (i := 0) (by omega), hu0], fun i hi => ?_, ?_, fun i hi => ?_,
      fun i hi => ?_, ?_⟩
    · rcases Nat.lt_or_ge (i + 1) m with h | h
      · rw [L (i := i) (by omega), L h]; exact hmono i (by omega)
      · rcases Nat.lt_or_ge i m with h' | h'
        · rw [L h', R h]
          exact (hmono i (by omega)).trans (hmono (i + 1) (by omega))
        · rw [R h', R h]; exact hmono (i + 1) (by omega)
    · rw [R (i := 2 * l + 2) (by omega)]; exact hun
    · rw [hqk]
      rcases Nat.lt_or_ge (i + 1) m with h | h
      · rw [L (i := i) (by omega), L h]
        have := hG i (by omega); have := hmono i (by omega); omega
      · rcases Nat.lt_or_ge i m with h' | h'
        · rw [L h', R h]
          have hi' : i = m - 1 := by omega
          have := hmono i (by omega); have := hmono (i + 1) (by omega)
          rw [show i + 1 + 1 = m + 1 by omega] at *
          rw [show m - 1 = i by omega] at hmerge
          omega
        · rw [R h', R h]
          have := hG (i + 1) (by omega); have := hmono (i + 1) (by omega); omega
    · rw [hqk]
      rcases lt_trichotomy i p with h | rfl | h
      · rw [L (i := 2 * i + 2) (by omega), L (i := 2 * i) (by omega)]
        have := hbefore i h; unfold StepGe at this; omega
      · rw [R (i := 2 * i + 2) (by omega), L (i := 2 * i) (by omega)]
        rw [show 2 * i + 2 + 1 = 2 * i + 3 from rfl]; omega
      · rw [R (i := 2 * i + 2) (by omega), R (i := 2 * i) (by omega)]
        have := hafter i h hi; unfold StepGe at this
        rw [show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]; omega
    · rw [R (i := 2 * l + 2) (by omega), show 2 * l + 2 + 1 = 2 * l + 3 by ring]
      have : u 1 ≤ skipSeq u m 1 := by
        rcases Nat.lt_or_ge 1 m with h | h
        · rw [L h]
        · rw [R h]; exact (hmono 1 (by omega)).le
      omega

omit hl₁ hl₂ in
/-- `σ ∖ {u_{2l+3}}` is admissible iff the steps `u_{2i+2} - u_{2i}`, `i ≤ l`, are at least `q`. -/
theorem adm_last : IsAdmissibleSeq n k l (skipSeq u (2 * l + 3)) ↔
    ∀ i ≤ l, StepGe u q (2 * i) := by
  have hqk : n - k = q := by omega
  have hs : ∀ i ≤ 2 * l + 2, skipSeq u (2 * l + 3) i = u i := fun i hi => skipSeq_lt (by omega)
  constructor
  · rintro ⟨-, -, -, -, hstep, -⟩ i hi
    have := hstep i hi
    rw [hs _ (by omega), hs _ (by omega)] at this
    have := mono_two hmono (i := 2 * i) (by omega)
    unfold StepGe; omega
  · intro h
    refine ⟨by rw [hs 0 (by omega), hu0], fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [hs _ (by omega), hs _ (by omega)]; exact hmono i (by omega)
    · rw [hs _ le_rfl]; exact (hmono _ (by omega)).trans hun
    · rw [hs _ (by omega), hs _ (by omega), hqk]
      have := hG i (by omega); have := hmono i (by omega); omega
    · rw [hs _ (by omega), hs _ (by omega), hqk]
      have := h i hi; unfold StepGe at this; omega
    · rw [hs _ le_rfl, hs _ (by omega)]
      have := hmono (2 * l + 2) (by omega)
      rw [show 2 * l + 2 + 1 = 2 * l + 3 from rfl] at this
      omega

end Core

/-- `[¬a ∧ P ∧ D ∧ S] - [¬b ∧ P ∧ D ∧ S] = [P ∧ b ∧ S] - [P ∧ a ∧ S]` when `a` and `b` imply `D`. -/
theorem ite_telescope (a b P D S : Prop) [Decidable a] [Decidable b] [Decidable P] [Decidable D]
    [Decidable S] (ha : a → D) (hb : b → D) :
    ((if ¬a ∧ P ∧ D ∧ S then 1 else 0 : ℤ) - if ¬b ∧ P ∧ D ∧ S then 1 else 0) =
      (if P ∧ b ∧ S then 1 else 0 : ℤ) - if P ∧ a ∧ S then 1 else 0 := by
  by_cases h1 : a <;> by_cases h2 : b <;> by_cases h3 : P <;> by_cases h4 : D <;>
    by_cases h5 : S <;> simp_all

/-- `∑_{j < 2N} (-1)^j g_j = ∑_{p < N} (g_{2p} - g_{2p+1})`. -/
theorem sum_range_two_mul_neg_one_pow (g : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ range (2 * N), (-1 : ℤ) ^ j * g j = ∑ p ∈ range N, (g (2 * p) - g (2 * p + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul, mul_neg, mul_one, neg_mul]
    ring

section Sum

variable {n k l q : ℕ} {u : ℕ → ℕ}
  (hq : n = k + q) (hl₁ : (l + 1) * q < n) (hl₂ : n < (l + 2) * q)
  (hu0 : u 0 = 0) (hmono : ∀ i < 2 * l + 3, u i < u (i + 1)) (hun : u (2 * l + 3) < n)
include hq hl₁ hl₂ hu0 hmono hun

omit hl₁ in
open Classical in
/-- **The cocycle computation of Remark 5.10, on sequences.** Let `0 = u₀ < u₁ < ⋯ < u_{2l+3} < n`
with some cyclic gap of `{u₁, …, u_{2l+3}}` at least `q` (it is a face of `N(n, k)`). Then
`∑_{m=1}^{2l+3} (-1)^{m-1} [σ ∖ {u_m} admissible] = 0`. -/
theorem sum_skip_eq_zero
    (hN : (∃ i, 1 ≤ i ∧ i ≤ 2 * l + 2 ∧ u i + q ≤ u (i + 1)) ∨ u (2 * l + 3) + q ≤ n + u 1) :
    ∑ j ∈ range (2 * l + 3),
      (-1 : ℤ) ^ j * (if IsAdmissibleSeq n k l (skipSeq u (j + 1)) then 1 else 0) = 0 := by
  classical
  by_cases hG : (∀ i < 2 * l + 3, u (i + 1) < u i + q) ∧ n < u (2 * l + 3) + q
  · have hW : u (2 * l + 3) + q ≤ n + u 1 := by
      rcases hN with ⟨i, hi1, hi2, hi⟩ | h
      · have := hG.1 i (by omega); omega
      · exact h
    set g : ℕ → ℤ := fun j => if IsAdmissibleSeq n k l (skipSeq u (j + 1)) then 1 else 0
    set f : ℕ → ℤ := fun p => if StepsX u q l p then 1 else 0
    have hX : ∀ p ≤ l, (StepsX u q l p ↔ (∀ i < p, StepGe u q (2 * i)) ∧
        StepGe u q (2 * p + 1) ∧ ∀ i, p < i → i ≤ l → StepGe u q (2 * i + 1)) := by
      intro p hp
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 p le_rfl hp, fun i hi hil => h2 i hi.le hil⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun i hi hil => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · exact h2
        · exact h3 i hi hil
    have hX' : ∀ p, (StepsX u q l (p + 1) ↔ (∀ i < p, StepGe u q (2 * i)) ∧
        StepGe u q (2 * p) ∧ ∀ i, p < i → i ≤ l → StepGe u q (2 * i + 1)) := by
      intro p
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => h1 i (by omega), h1 p (by omega), fun i hi hil => h2 i hi hil⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i hi => ?_, fun i hi hil => h3 i hi hil⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · exact h2
    have key1 : ∀ p ∈ range (l + 1), g (2 * p) - g (2 * p + 1) = f p - f (p + 1) := by
      intro p hp
      rw [mem_range] at hp
      simp only [g, f]
      rw [if_congr (adm_mid hq hu0 hmono hun hG.1 hW (Or.inl rfl) (by omega)) rfl rfl,
        if_congr (adm_mid hq hu0 hmono hun hG.1 hW (Or.inr rfl) (by omega)) rfl rfl,
        if_congr (hX p (by omega)) rfl rfl, if_congr (hX' p) rfl rfl]
      have e1 : (u (2 * p + 1 + 1) < u (2 * p + 1 - 1) + q) ↔ ¬ StepGe u q (2 * p) := by
        rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring, show 2 * p + 1 - 1 = 2 * p by omega]
        unfold StepGe; omega
      have e2 : (u (2 * p + 1 + 1 + 1) < u (2 * p + 1 + 1 - 1) + q) ↔
          ¬ StepGe u q (2 * p + 1) := by
        rw [show 2 * p + 1 + 1 + 1 = 2 * p + 1 + 2 by ring,
          show 2 * p + 1 + 1 - 1 = 2 * p + 1 by omega]
        unfold StepGe; omega
      rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring] at e2 ⊢
      rw [if_congr (and_congr_left' e1) rfl rfl, if_congr (and_congr_left' e2) rfl rfl]
      refine ite_telescope _ _ _ _ _ (fun h => ?_) (fun h => ?_)
      · unfold StepGe at h
        have := hmono (2 * p + 2) (by omega)
        rw [show 2 * p + 2 + 1 = 2 * p + 3 from rfl] at this
        omega
      · unfold StepGe at h
        have := hmono (2 * p) (by omega)
        rw [show 2 * p + 1 + 2 = 2 * p + 3 by ring] at h
        omega
    have key2 : g (2 * l + 2) = f (l + 1) := by
      simp only [g, f]
      rw [if_congr (adm_last hq hu0 hmono hun hG.1 hW) rfl rfl]
      refine if_congr ⟨fun h => ⟨fun i hi => h i (by omega), fun i hi hil => by omega⟩,
        fun h i hi => h.1 i (by omega)⟩ rfl rfl
    have key3 : f 0 = 0 := by
      simp only [f, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨-, h⟩
      have hind : ∀ i ≤ l + 1, u 1 + i * q ≤ u (2 * i + 1) := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          have := h i (by omega) (by omega)
          unfold StepGe at this
          have := ih (by omega)
          rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, Nat.succ_mul]
          omega
      have := hind (l + 1) le_rfl
      rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at this
      nlinarith
    rw [show 2 * l + 3 = 2 * (l + 1) + 1 by ring, sum_range_succ,
      sum_range_two_mul_neg_one_pow g (l + 1), sum_congr rfl key1, sum_range_sub', pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    rw [show 2 * (l + 1) = 2 * l + 2 by ring]
    change f 0 - f (l + 1) + g (2 * l + 2) = 0
    rw [key2, key3]
    ring
  · refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    have h' : ¬ IsAdmissibleSeq n k l (skipSeq u (j + 1)) := fun h =>
      hG (gaps_of_skip hq hl₂ hmono hun (by omega) (by omega) h)
    simp [h']

end Sum

/-! ### Faces of `N(n, k)` and their gaps -/

/-- A sequence increasing on `0, …, r` is monotone there. -/
theorem le_of_lt_succ_of_le {c : ℕ → ℕ} {r : ℕ} (hmono : ∀ j < r, c j < c (j + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : c i ≤ c j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega) (by omega)).trans (hmono _ (by omega)).le

/-- A discrete intermediate value step: if `c₀ < X ≤ c_r`, then `c_j < X ≤ c_{j+1}` for some
`j < r`. -/
theorem exists_lt_le_succ (c : ℕ → ℕ) {X : ℕ} {r : ℕ} (h0 : c 0 < X) (hr : X ≤ c r) :
    ∃ j < r, c j < X ∧ X ≤ c (j + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : X ≤ c r
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨r, by omega, by omega, hr⟩

/-- A set of vertices `c₀ < ⋯ < c_r` of `ℤ/n` all of whose cyclic gaps are less than `q = n - k`
is not a face of `N(n, k)`: the `q - 1` vertices outside an arc `[x, x + k]` would lie in one
gap. -/
theorem notMem_nerveComplex_of_gaps {n k q : ℕ} [NeZero n] (hq : n = k + q) {c : ℕ → ℕ} {r : ℕ}
    (hmono : ∀ j < r, c j < c (j + 1)) (hlt : c r < n) (hgap : ∀ j < r, c (j + 1) < c j + q)
    (hwrap : n + c 0 < c r + q) :
    (range (r + 1)).image (fun j => ((c j : ℕ) : Fin n)) ∉ nerveComplex n k := by
  intro hmem
  obtain ⟨-, x, hsub⟩ := mem_nerveComplex_iff.1 hmem
  have hcr : ∀ j ≤ r, c j ≤ c r := fun j hj => le_of_lt_succ_of_le hmono hj le_rfl
  have hkn : k < n := by have := hcr 0 (Nat.zero_le _); omega
  have hval : ∀ j ≤ r, ((c j : ℕ) : Fin n).val = c j := fun j hj => by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt ((hcr j hj).trans_lt hlt)]
  have hin : ∀ j ≤ r, (x.val ≤ c j ∧ c j ≤ x.val + k) ∨ (c j < x.val ∧ c j + n ≤ x.val + k) := by
    intro j hj
    have := (mem_cyclicInterval_iff hkn).1 (hsub (mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩))
    rwa [hval j hj] at this
  have hx := x.isLt
  by_cases h0 : x.val ≤ c 0
  · have := hin r le_rfl
    have := hcr 0 (Nat.zero_le _)
    omega
  · have h0' := hin 0 (Nat.zero_le _)
    by_cases hr : x.val ≤ c r
    · obtain ⟨j, hj, h1, h2⟩ := exists_lt_le_succ c (by omega) hr
      have := hin j hj.le
      have := hgap j hj
      omega
    · have := hin r le_rfl
      omega

/-- An admissible set misses the vertex `0`. -/
theorem zero_notMem_of_isAdmissible {n k l : ℕ} [NeZero n] {Q : Finset (Fin n)}
    (hQ : IsAdmissible n k l Q) : (0 : Fin n) ∉ Q := by
  obtain ⟨a, ⟨h0, hmono, hlt, -⟩, rfl⟩ := hQ
  simp only [mem_image, mem_range, not_exists, not_and]
  intro i hi h
  have hai : a (i + 1) < n :=
    (le_of_lt_succ_of_le hmono (show i + 1 ≤ 2 * l + 2 by omega) le_rfl).trans_lt hlt
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hai, Fin.val_zero] at this
  have h1 : a 0 < a (i + 1) := by
    have : ∀ j ≤ i, a 0 < a (j + 1) := by
      intro j hj
      induction j with
      | zero => exact hmono 0 (by omega)
      | succ j ih => exact (ih (by omega)).trans (hmono _ (by omega))
    exact this i le_rfl
  omega

/-- Adding the vertex `0` to an admissible set gives a non-face of `N(n, k)`. -/
theorem insert_zero_notMem_of_isAdmissible {n k l : ℕ} [NeZero n]
    (hl₂ : n < (l + 2) * (n - k)) {Q : Finset (Fin n)} (hQ : IsAdmissible n k l Q) :
    insert (0 : Fin n) Q ∉ nerveComplex n k := by
  obtain ⟨a, ha, rfl⟩ := hQ
  have hlow := ha.mul_le (le_refl (l + 1))
  obtain ⟨h0, hmono, hlt, hgap, -, -⟩ := ha
  have hkn : k ≤ n := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at hl₂
    omega
  have heq : insert (0 : Fin n) ((range (2 * l + 2)).image fun i => ((a (i + 1) : ℕ) : Fin n)) =
      (range (2 * l + 2 + 1)).image fun j => ((a j : ℕ) : Fin n) := by
    ext x
    simp only [mem_insert, mem_image, mem_range]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by rw [h0, Nat.cast_zero]⟩
      · exact ⟨i + 1, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; rw [h0, Nat.cast_zero]
      | succ j => right; exact ⟨j, by omega, rfl⟩
  rw [heq]
  refine notMem_nerveComplex_of_gaps (q := n - k) (by omega) hmono hlt (fun j hj => ?_) ?_
  · have := hgap j hj; have := hmono j hj; omega
  · rw [h0, show 2 * (l + 1) = 2 * l + 2 by ring] at *
    nlinarith

/-! ### The cocycle -/

/-- The vertices of a face as the sequence `u₀ = 0 < u₁ < ⋯ < u_{2l+3}`. -/
def faceSeq {n m : ℕ} {s : Finset (Fin n)} (h : s.card = m) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if hi : i - 1 < m then (s.orderEmbOfFin h ⟨i - 1, hi⟩).val else n

theorem faceSeq_succ {n m : ℕ} {s : Finset (Fin n)} (h : s.card = m) {i : ℕ} (hi : i < m) :
    faceSeq h (i + 1) = (s.orderEmbOfFin h ⟨i, hi⟩).val := by
  simp [faceSeq, hi]

/-- The position of the `j`-th vertex of a face is `j`. -/
theorem pos_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ} (h : s.card = m)
    (j : Fin m) : pos s (s.orderEmbOfFin h j) = j := by
  classical
  have : s.filter (· < s.orderEmbOfFin h j) =
      (Finset.Iio j).map (s.orderEmbOfFin h).toEmbedding := by
    ext w
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hw, hlt⟩
      have : w ∈ Set.range (s.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hw
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem s h i, (s.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [pos, this, card_map, Fin.card_Iio]

/-- Admissibility depends only on `a₀, …, a_{2l+2}`. -/
theorem IsAdmissibleSeq.congr {n k l : ℕ} {a b : ℕ → ℕ} (h : ∀ i ≤ 2 * l + 2, a i = b i)
    (ha : IsAdmissibleSeq n k l a) : IsAdmissibleSeq n k l b := by
  obtain ⟨h0, hmono, hlt, hgap, hstep, hw⟩ := ha
  refine ⟨by rw [← h 0 (by omega), h0], fun i hi => ?_, by rw [← h _ le_rfl]; exact hlt,
    fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [← h i (by omega), ← h (i + 1) (by omega)]; exact hmono i hi
  · rw [← h i (by omega), ← h (i + 1) (by omega)]; exact hgap i hi
  · rw [← h (2 * i) (by omega), ← h (2 * i + 2) (by omega)]; exact hstep i hi
  · rw [← h _ le_rfl, ← h 1 (by omega)]; exact hw

section Bridge

variable {n k l : ℕ} {s : Finset (Fin n)} (hs : s.card = 2 * l + 3)

theorem faceSeq_zero : faceSeq hs 0 = 0 := by simp [faceSeq]

theorem faceSeq_mono [NeZero n] (h0 : (0 : Fin n) ∉ s) :
    ∀ i < 2 * l + 3, faceSeq hs i < faceSeq hs (i + 1) := by
  intro i hi
  rw [faceSeq_succ hs hi]
  cases i with
  | zero =>
    rw [faceSeq_zero]
    refine Nat.pos_of_ne_zero fun h => h0 ?_
    have := orderEmbOfFin_mem s hs ⟨0, hi⟩
    rwa [show s.orderEmbOfFin hs ⟨0, hi⟩ = 0 from Fin.ext h] at this
  | succ i =>
    rw [faceSeq_succ hs (by omega)]
    exact (s.orderEmbOfFin hs).strictMono (Fin.mk_lt_mk.2 (by omega))

theorem faceSeq_lt : faceSeq hs (2 * l + 3) < n := by
  rw [faceSeq_succ hs (by omega)]; exact Fin.isLt _

/-- The `j`-th vertex of the face removed: the remaining vertices in increasing order. -/
def eraseEmb (j : Fin (2 * l + 3)) (i : Fin (2 * l + 2)) : Fin n :=
  s.orderEmbOfFin hs (if (i : ℕ) < j then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩)

theorem val_eraseEmb (j : Fin (2 * l + 3)) (i : Fin (2 * l + 2)) :
    (eraseEmb hs j i).val = skipSeq (faceSeq hs) (j + 1) (i + 1) := by
  unfold eraseEmb skipSeq
  by_cases h : (i : ℕ) < j
  · simp only [h, show (i : ℕ) + 1 < j + 1 by omega, ↓reduceIte,
      faceSeq_succ hs (show (i : ℕ) < 2 * l + 3 by omega)]
  · simp only [h, show ¬ (i : ℕ) + 1 < j + 1 by omega, ↓reduceIte,
      faceSeq_succ hs (show (i : ℕ) + 1 < 2 * l + 3 by omega)]

theorem strictMono_eraseEmb (j : Fin (2 * l + 3)) : StrictMono (eraseEmb hs j) := by
  refine (s.orderEmbOfFin hs).strictMono.comp fun i i' h => ?_
  rw [Fin.lt_def] at h
  split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega

theorem eraseEmb_mem (j : Fin (2 * l + 3)) (i : Fin (2 * l + 2)) :
    eraseEmb hs j i ∈ s.erase (s.orderEmbOfFin hs j) := by
  refine mem_erase.2 ⟨fun h => ?_, orderEmbOfFin_mem s hs _⟩
  have := (s.orderEmbOfFin hs).injective h
  unfold eraseEmb at h
  split_ifs at this with hij <;> rw [Fin.ext_iff] at this <;> simp at this <;> omega

theorem natCast_val_eraseEmb [NeZero n] (j : Fin (2 * l + 3)) (i : Fin (2 * l + 2)) :
    ((skipSeq (faceSeq hs) (j + 1) (i + 1) : ℕ) : Fin n) = eraseEmb hs j i := by
  rw [← val_eraseEmb, Fin.cast_val_eq_self]

theorem erase_eq_image [NeZero n] (j : Fin (2 * l + 3)) :
    s.erase (s.orderEmbOfFin hs j) =
      (range (2 * l + 2)).image fun i => ((skipSeq (faceSeq hs) (j + 1) (i + 1) : ℕ) : Fin n) := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · intro hx
    have hxs := mem_of_mem_erase hx
    have : x ∈ Set.range (s.orderEmbOfFin hs) := by rw [range_orderEmbOfFin]; exact hxs
    obtain ⟨t, rfl⟩ := this
    have htj : t ≠ j := fun h => by rw [h] at hx; exact notMem_erase _ _ hx
    rcases Nat.lt_or_ge (t : ℕ) j with h | h
    · refine ⟨t, by omega, ?_⟩
      rw [natCast_val_eraseEmb hs j ⟨t, by omega⟩, eraseEmb]
      simp only [h, ↓reduceIte]
    · have ht : (j : ℕ) < t := lt_of_le_of_ne h (fun h' => htj (Fin.ext h'.symm))
      refine ⟨(t : ℕ) - 1, by omega, ?_⟩
      rw [natCast_val_eraseEmb hs j ⟨(t : ℕ) - 1, by omega⟩, eraseEmb]
      have h' : ¬ (t : ℕ) - 1 < (j : ℕ) := by omega
      simp only [h', ↓reduceIte]
      congr 1
      ext
      simp only
      omega
  · rintro ⟨i, hi, rfl⟩
    rw [natCast_val_eraseEmb hs j ⟨i, hi⟩]
    exact eraseEmb_mem hs j _

/-- `σ ∖ {u_{j+1}}` is admissible iff the sequence `u` with `u_{j+1}` removed is. -/
theorem isAdmissible_erase_iff [NeZero n] (j : Fin (2 * l + 3)) :
    IsAdmissible n k l (s.erase (s.orderEmbOfFin hs j)) ↔
      IsAdmissibleSeq n k l (skipSeq (faceSeq hs) (j + 1)) := by
  constructor
  · rintro ⟨a, ha, heq⟩
    refine ha.congr fun i hi => ?_
    cases i with
    | zero => rw [ha.1, skipSeq_lt (by omega), faceSeq_zero]
    | succ i =>
      have hcard : (s.erase (s.orderEmbOfFin hs j)).card = 2 * l + 2 := by
        rw [card_erase_of_mem (orderEmbOfFin_mem s hs j), hs]; rfl
      have hlt : ∀ t ≤ 2 * l + 2, a t < n := fun t ht =>
        (le_of_lt_succ_of_le ha.2.1 ht le_rfl).trans_lt ha.2.2.1
      let f : Fin (2 * l + 2) → Fin n := fun t => ((a ((t : ℕ) + 1) : ℕ) : Fin n)
      have hf : StrictMono f := by
        intro t t' htt'
        rw [Fin.lt_def] at htt' ⊢
        simp only [f, Fin.val_natCast,
          Nat.mod_eq_of_lt (hlt _ (show (t : ℕ) + 1 ≤ 2 * l + 2 by omega)),
          Nat.mod_eq_of_lt (hlt _ (show (t' : ℕ) + 1 ≤ 2 * l + 2 by omega))]
        have h1 := ha.2.1 ((t : ℕ) + 1) (by omega)
        have h2 := le_of_lt_succ_of_le ha.2.1 (show (t : ℕ) + 1 + 1 ≤ t' + 1 by omega) (by omega)
        omega
      have hfmem : ∀ t, f t ∈ s.erase (s.orderEmbOfFin hs j) := fun t => by
        rw [heq]; exact mem_image.2 ⟨t, mem_range.2 t.isLt, rfl⟩
      have h1 := orderEmbOfFin_unique hcard hfmem hf
      have h2 := orderEmbOfFin_unique hcard (eraseEmb_mem hs j) (strictMono_eraseEmb hs j)
      have := congrFun (h1.trans h2.symm) ⟨i, by omega⟩
      have := congrArg Fin.val this
      simp only [f, Fin.val_natCast, Nat.mod_eq_of_lt (hlt _ hi)] at this
      rw [this, val_eraseEmb]
  · intro h
    exact ⟨_, h, erase_eq_image hs j⟩

end Bridge

/-- The odd regime `l/(l+1) < k/n < (l+1)/(l+2)` through `q = n - k`:
`(l + 1) q < n < (l + 2) q`. -/
theorem odd_regime {n k l : ℕ} (h₁ : l * n < k * (l + 1)) (h₂ : k * (l + 2) < (l + 1) * n) :
    n = k + (n - k) ∧ (l + 1) * (n - k) < n ∧ n < (l + 2) * (n - k) := by
  have hkn : k < n := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  rw [Nat.add_sub_cancel_left]
  refine ⟨rfl, by nlinarith, by nlinarith⟩

/-- **Remark 5.10 of arXiv:1410.4336, the cocycle.** For `l/(l+1) < k/n < (l+1)/(l+2)` the
cochain `β̃ = ∑_{Q (n,k)-admissible} Q^∨` is a `(2l+1)`-cocycle of `N(n, k)`. -/
theorem isCocycle_oddBeta {n k l : ℕ} [NeZero n] (h₁ : l * n < k * (l + 1))
    (h₂ : k * (l + 2) < (l + 1) * n) :
    IsCocycle (nerveFaces n k) (oddBeta n k l) (2 * l + 1) := by
  classical
  obtain ⟨hq, hl₁, hl₂⟩ := odd_regime h₁ h₂
  refine isCocycle_of_forall _ _ fun s hs => ?_
  obtain ⟨hsK, hcard⟩ := hs
  have hcard' : s.card = 2 * l + 3 := by rw [hcard]
  have hsN : s ∈ nerveComplex n k := by
    rcases hsK with h | h
    · rw [h, card_empty] at hcard'; omega
    · exact h
  rw [pair_bdFace]
  by_cases h0 : (0 : Fin n) ∈ s
  · refine sum_eq_zero fun v hv => ?_
    have : oddBeta n k l (s.erase v) = 0 := by
      have hna : ¬ IsAdmissible n k l (s.erase v) := by
        intro hadm
        by_cases hv0 : v = 0
        · subst hv0
          exact insert_zero_notMem_of_isAdmissible hl₂ hadm (by rwa [insert_erase h0])
        · exact zero_notMem_of_isAdmissible hadm (mem_erase.2 ⟨Ne.symm hv0, h0⟩)
      simp [oddBeta, hna]
    rw [this, mul_zero]
  · set e := s.orderEmbOfFin hcard'
    set u := faceSeq hcard'
    have hsum : ∑ v ∈ s, sgn ℤ s v * oddBeta n k l (s.erase v) =
        ∑ i : Fin (2 * l + 3), sgn ℤ s (e i) * oddBeta n k l (s.erase (e i)) := by
      have := sum_map (univ : Finset (Fin (2 * l + 3))) e.toEmbedding
        (fun v => sgn ℤ s v * oddBeta n k l (s.erase v))
      rw [map_orderEmbOfFin_univ] at this
      exact this
    have hterm : ∀ i : Fin (2 * l + 3), sgn ℤ s (e i) * oddBeta n k l (s.erase (e i)) =
        (fun j : ℕ => (-1 : ℤ) ^ j *
          (if IsAdmissibleSeq n k l (skipSeq u (j + 1)) then 1 else 0)) i := by
      intro i
      simp only [sgn, e, pos_orderEmbOfFin, oddBeta, u]
      rw [if_congr (isAdmissible_erase_iff hcard' i) rfl rfl]
    rw [hsum, sum_congr rfl fun i _ => hterm i,
      Fin.sum_univ_eq_sum_range (fun j : ℕ => (-1 : ℤ) ^ j *
      (if IsAdmissibleSeq n k l (skipSeq u (j + 1)) then 1 else 0)) (2 * l + 3)]
    refine sum_skip_eq_zero hq hl₂ (faceSeq_zero hcard') (faceSeq_mono hcard' h0)
      (faceSeq_lt hcard') ?_
    -- `σ` is a face of `N(n, k)`, so one of its cyclic gaps is at least `n - k`
    by_contra hN
    push Not at hN
    obtain ⟨hgaps, hwrap⟩ := hN
    apply notMem_nerveComplex_of_gaps (n := n) (k := k) hq (c := fun j => u (j + 1))
      (r := 2 * l + 2)
      (fun j hj => faceSeq_mono hcard' h0 (j + 1) (by omega)) (faceSeq_lt hcard')
      (fun j hj => hgaps (j + 1) (by omega) (by omega)) hwrap
    convert hsN using 1
    ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [show u (j + 1) = (e ⟨j, hj⟩).val from faceSeq_succ hcard' hj, Fin.cast_val_eq_self]
      exact orderEmbOfFin_mem s hcard' _
    · intro hx
      have : x ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, j.isLt, by rw [show u (j + 1) = (e j).val from faceSeq_succ hcard' j.isLt,
        Fin.cast_val_eq_self]⟩

/-! ### The common facet with `∂C_{2l+2}(n)` -/

/-- The facet `⋃_{i=1}^{l+1} {i(n-k) - 1, i(n-k)}` of `∂C_{2l+2}(n)` (Remark 5.10). -/
def oddDeltaSet (n k l : ℕ) [NeZero n] : Finset (Fin n) :=
  (Icc 1 (l + 1)).biUnion fun i => {((i * (n - k) - 1 : ℕ) : Fin n), ((i * (n - k) : ℕ) : Fin n)}

/-- The sequence `0, q - 1, q, 2q - 1, 2q, …`. -/
def oddSeq (q i : ℕ) : ℕ := (i + 1) / 2 * q - i % 2

theorem oddSeq_even (q j : ℕ) : oddSeq q (2 * j) = j * q := by
  rw [oddSeq, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega, Nat.sub_zero]

theorem oddSeq_odd (q j : ℕ) : oddSeq q (2 * j + 1) = (j + 1) * q - 1 := by
  rw [oddSeq, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) % 2 = 1 by omega]

theorem natCast_inj_of_lt {n : ℕ} [NeZero n] {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (x : Fin n) = (y : Fin n)) : x = y := by
  have := congrArg Fin.val h
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem natCast_sub_one_add_one {n m : ℕ} [NeZero n] (hm : 1 ≤ m) :
    ((m - 1 : ℕ) : Fin n) + 1 = (m : Fin n) := by
  rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]

section Common

variable {n k l : ℕ} [NeZero n] (h₁ : l * n < k * (l + 1)) (h₂ : k * (l + 2) < (l + 1) * n)
include h₁ h₂

omit [NeZero n] in
theorem two_le_sub : 2 ≤ n - k := by
  obtain ⟨hq, hl₁, hl₂⟩ := odd_regime h₁ h₂
  by_contra h
  interval_cases hq' : n - k <;> nlinarith

omit h₁ h₂ in
theorem image_oddSeq :
    ((range (2 * l + 2)).image fun i => ((oddSeq (n - k) (i + 1) : ℕ) : Fin n)) =
      oddDeltaSet n k l := by
  ext x
  simp only [mem_image, mem_range, oddDeltaSet, mem_biUnion, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
    · exact ⟨j + 1, ⟨by omega, by omega⟩, Or.inl (by rw [oddSeq_odd])⟩
    · exact ⟨j + 1, ⟨by omega, by omega⟩, Or.inr (by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, oddSeq_even])⟩
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl | rfl⟩
    · refine ⟨2 * (i - 1), by omega, ?_⟩
      rw [oddSeq_odd, show i - 1 + 1 = i by omega]
    · refine ⟨2 * (i - 1) + 1, by omega, ?_⟩
      rw [show 2 * (i - 1) + 1 + 1 = 2 * i by omega, oddSeq_even]

omit [NeZero n] in
theorem isAdmissibleSeq_oddSeq : IsAdmissibleSeq n k l (oddSeq (n - k)) := by
  obtain ⟨hq, hl₁, hl₂⟩ := odd_regime h₁ h₂
  have h2 := two_le_sub h₁ h₂
  set q := n - k
  have hsucc : ∀ j, (j + 1) * q = j * q + q := fun j => by ring
  refine ⟨by simp [oddSeq], fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [oddSeq_even, oddSeq_odd, hsucc]; omega
    · rw [oddSeq_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, oddSeq_even, hsucc]; omega
  · rw [show 2 * l + 2 = 2 * (l + 1) by ring, oddSeq_even]; exact hl₁
  · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [oddSeq_even, oddSeq_odd, hsucc]; omega
    · rw [oddSeq_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, oddSeq_even, hsucc]; omega
  · rw [show 2 * i + 2 = 2 * (i + 1) by ring, oddSeq_even, oddSeq_even, hsucc]; omega
  · rw [show 2 * l + 2 = 2 * (l + 1) by ring, oddSeq_even,
      show (1 : ℕ) = 2 * 0 + 1 from rfl, oddSeq_odd, hsucc, hsucc]
    simp only [zero_mul, zero_add]
    have := hsucc l
    omega

/-- `⋃ᵢ {i(n-k) - 1, i(n-k)}` is `(n, k)`-admissible. -/
theorem isAdmissible_oddDeltaSet : IsAdmissible n k l (oddDeltaSet n k l) :=
  ⟨_, isAdmissibleSeq_oddSeq h₁ h₂, (image_oddSeq (n := n) (k := k) (l := l)).symm⟩

/-- `⋃ᵢ {i(n-k) - 1, i(n-k)}` is a facet of `∂C_{2l+2}(n)`. -/
theorem isEvenBlockSet_oddDeltaSet : IsEvenBlockSet (l + 1) (oddDeltaSet n k l) := by
  obtain ⟨hq, hl₁, hl₂⟩ := odd_regime h₁ h₂
  have h2 := two_le_sub h₁ h₂
  set q := n - k with hqdef
  have hle : ∀ i ≤ l + 1, i * q ≤ (l + 1) * q := fun i hi => Nat.mul_le_mul_right q hi
  let s₀ : Finset (Fin n) := (Icc 1 (l + 1)).image fun i => ((i * q - 1 : ℕ) : Fin n)
  have hinj : Set.InjOn (fun i => ((i * q - 1 : ℕ) : Fin n)) (Icc 1 (l + 1) : Set ℕ) := by
    intro i hi i' hi' h
    simp only [coe_Icc, Set.mem_Icc] at hi hi'
    have := natCast_inj_of_lt (n := n) (by have := hle i hi.2; omega)
      (by have := hle i' hi'.2; omega) h
    have h1 : 1 * q ≤ i * q := Nat.mul_le_mul_right q hi.1
    have h1' : 1 * q ≤ i' * q := Nat.mul_le_mul_right q hi'.1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)
  refine ⟨s₀, by rw [card_image_of_injOn hinj, Nat.card_Icc]; omega, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨i', hi', h⟩ := mem_image.1 hx'
    rw [mem_Icc] at hi hi'
    have hiq : 1 * q ≤ i * q := Nat.mul_le_mul_right q hi.1
    have hiq' : 1 * q ≤ i' * q := Nat.mul_le_mul_right q hi'.1
    have : ((i * q - 1 : ℕ) : Fin n) + 1 = ((i * q : ℕ) : Fin n) :=
      natCast_sub_one_add_one (n := n) (m := i * q) (by omega)
    rw [this] at h
    have := natCast_inj_of_lt (n := n) (by have := hle i' hi'.2; omega)
      (by have := hle i hi.2; omega) h
    -- `i' q - 1 = i q` is impossible for `q ≥ 2`
    rcases Nat.lt_or_ge i' (i + 1) with h' | h'
    · have : i' * q ≤ i * q := Nat.mul_le_mul_right q (by omega)
      omega
    · have : (i + 1) * q ≤ i' * q := Nat.mul_le_mul_right q h'
      rw [Nat.succ_mul] at this
      omega
  · ext x
    simp only [oddDeltaSet, mem_biUnion, mem_Icc, mem_insert, mem_singleton, mem_union, mem_image,
      s₀]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · refine Or.inr ⟨_, ⟨i, hi, rfl⟩, ?_⟩
        have hiq : 1 * (n - k) ≤ i * (n - k) := Nat.mul_le_mul_right _ hi.1
        exact natCast_sub_one_add_one (n := n) (m := i * (n - k)) (by omega)
    · rintro (⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨i, hi, Or.inl rfl⟩
      · refine ⟨i, hi, Or.inr ?_⟩
        have hiq : 1 * (n - k) ≤ i * (n - k) := Nat.mul_le_mul_right _ hi.1
        exact natCast_sub_one_add_one (n := n) (m := i * (n - k)) (by omega)

/-- **The common facet.** The only `(n, k)`-admissible facet of `∂C_{2l+2}(n)` is
`⋃ᵢ {i(n-k) - 1, i(n-k)}`: the blocks of an admissible even block set are the pairs
`{a_{2j+1}, a_{2j+2}}`, so all steps `a_{2j+2} - a_{2j}` equal `n - k`. -/
theorem eq_oddDeltaSet_of_isAdmissible {σ : Finset (Fin n)} (hσ : IsEvenBlockSet (l + 1) σ)
    (h : IsAdmissible n k l σ) : σ = oddDeltaSet n k l := by
  have h2 := two_le_sub h₁ h₂
  have h0σ := zero_notMem_of_isAdmissible h
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨s, -, hst, hσs⟩ := hσ
  rw [← blockSet] at hσs
  obtain ⟨ha0, hmono, hlt, hgap, hstep, -⟩ := ha
  have hlt' : ∀ t ≤ 2 * l + 2, a t < n := fun t ht =>
    (le_of_lt_succ_of_le hmono ht le_rfl).trans_lt hlt
  have hmem : ∀ y : ℕ, y < n → (((y : ℕ) : Fin n) ∈
      (range (2 * l + 2)).image (fun i => ((a (i + 1) : ℕ) : Fin n)) ↔
        ∃ t < 2 * l + 2, y = a (t + 1)) := by
    intro y hy
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨t, ht, hteq⟩
      exact ⟨t, ht, natCast_inj_of_lt hy (hlt' _ (by omega)) hteq.symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  have hidx : ∀ i j, i ≤ 2 * l + 2 → j ≤ 2 * l + 2 → a i < a j → i < j := by
    intro i j hi hj hij
    by_contra hc
    push Not at hc
    have := le_of_lt_succ_of_le hmono hc hi
    omega
  have hpos : ∀ j ≤ 2 * l + 1, 1 ≤ a (j + 1) := fun j hj => by
    have := le_of_lt_succ_of_le hmono (show 1 ≤ j + 1 by omega) (by omega)
    have h01 : a 0 < a 1 := hmono 0 (by omega)
    omega
  -- the blocks of the facet are `{a_{2j+1}, a_{2j+2}}`
  have key : ∀ j ≤ l, ((a (2 * j + 1) : ℕ) : Fin n) ∈ s ∧ a (2 * j + 2) = a (2 * j + 1) + 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hxσ : ((a (2 * j + 1) : ℕ) : Fin n) ∈ blockSet s := by
        rw [← hσs]; exact (hmem _ (hlt' _ (by omega))).2 ⟨2 * j, by omega, rfl⟩
      have hxs : ((a (2 * j + 1) : ℕ) : Fin n) ∈ s := by
        rcases mem_blockSet.1 hxσ with h | h
        · exact h
        · exfalso
          have hx1 := hpos (2 * j) (by omega)
          have hcast : ((a (2 * j + 1) : ℕ) : Fin n) - 1 = ((a (2 * j + 1) - 1 : ℕ) : Fin n) := by
            rw [Nat.cast_sub hx1, Nat.cast_one]
          rw [hcast] at h
          have hmemσ : ((a (2 * j + 1) - 1 : ℕ) : Fin n) ∈ blockSet s := mem_blockSet.2 (Or.inl h)
          rw [← hσs] at hmemσ
          obtain ⟨t, ht, hteq⟩ := (hmem _ (by have := hlt' (2 * j + 1) (by omega); omega)).1 hmemσ
          have h1 : t + 1 < 2 * j + 1 := hidx _ _ (by omega) (by omega) (by omega)
          have h3 := hmono (2 * j) (by omega)
          have h4 : t + 1 = 2 * j := by
            by_contra hc
            have := le_of_lt_succ_of_le hmono (show t + 1 + 1 ≤ 2 * j by omega) (by omega)
            have := hmono (t + 1) (by omega)
            omega
          obtain ⟨hs', heq'⟩ := ih (j - 1) (by omega) (by omega)
          rw [show 2 * (j - 1) + 1 = 2 * j - 1 by omega] at hs' heq'
          rw [show 2 * (j - 1) + 2 = 2 * j by omega] at heq'
          apply hst _ hs'
          have : ((a (2 * j - 1) : ℕ) : Fin n) + 1 = ((a (2 * j + 1) - 1 : ℕ) : Fin n) := by
            rw [← Nat.cast_add_one, ← heq', hteq, h4]
          rw [this]
          exact h
      refine ⟨hxs, ?_⟩
      have hx1 : ((a (2 * j + 1) : ℕ) : Fin n) + 1 ∈ blockSet s :=
        mem_union_right _ (mem_image_of_mem _ hxs)
      have hxn : a (2 * j + 1) + 1 < n := by
        by_contra hc
        have : a (2 * j + 1) + 1 = n := by have := hlt' (2 * j + 1) (by omega); omega
        apply h0σ
        rw [hσs]
        rw [← Nat.cast_add_one, this, Fin.natCast_self] at hx1
        exact hx1
      rw [← Nat.cast_add_one, ← hσs] at hx1
      obtain ⟨t, ht, hteq⟩ := (hmem _ hxn).1 hx1
      have h1 : 2 * j + 1 < t + 1 := hidx _ _ (by omega) (by omega) (by omega)
      have h2' : a (2 * j + 2) ≤ a (t + 1) := le_of_lt_succ_of_le hmono (by omega) (by omega)
      have h3 : a (2 * j + 1) < a (2 * j + 2) := hmono (2 * j + 1) (by omega)
      omega
  have hval : ∀ j ≤ l + 1, a (2 * j) = j * (n - k) := by
    intro j hj
    induction j with
    | zero => simpa using ha0
    | succ j ih =>
      have h1 := ih (by omega)
      obtain ⟨-, hb⟩ := key j (by omega)
      have h3 := hstep j (by omega)
      have h4 := hgap (2 * j) (by omega)
      have h5 := hmono (2 * j) (by omega)
      rw [show 2 * (j + 1) = 2 * j + 2 by ring,
        show (j + 1) * (n - k) = j * (n - k) + (n - k) by ring]
      omega
  have hseq : ∀ i ≤ 2 * l + 2, a i = oddSeq (n - k) i := by
    intro i hi
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [hval j (by omega), oddSeq_even]
    · obtain ⟨-, hb⟩ := key j (by omega)
      rw [oddSeq_odd]
      have := hval (j + 1) (by omega)
      rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this
      omega
  rw [← image_oddSeq (n := n) (k := k) (l := l)]
  refine image_congr fun i hi => ?_
  simp only [coe_range, Set.mem_Iio] at hi
  rw [hseq (i + 1) (by omega)]

/-- **Remark 5.10, the common facet.** The support of `β̃` has exactly one maximal simplex in
common with `∂C_{2l+2}(n)`: the facet `⋃_{i=1}^{l+1} {i(n-k) - 1, i(n-k)}`. -/
theorem remark_5_10_facet : IsEvenBlockSet (l + 1) (oddDeltaSet n k l) ∧
    ∀ σ, IsEvenBlockSet (l + 1) σ → (IsAdmissible n k l σ ↔ σ = oddDeltaSet n k l) :=
  ⟨isEvenBlockSet_oddDeltaSet h₁ h₂, fun _ hσ => ⟨eq_oddDeltaSet_of_isAdmissible h₁ h₂ hσ,
    fun h => h ▸ isAdmissible_oddDeltaSet h₁ h₂⟩⟩

end Common

/-! ### The fundamental class and the dual generator -/

section Pairing

variable {n k l : ℕ} [NeZero n] (h₁ : l * n < k * (l + 1)) (h₂ : k * (l + 2) < (l + 1) * n)
include h₁ h₂

omit [NeZero n] in
theorem two_mul_succ_lt : 2 * (l + 1) < n := by
  obtain ⟨-, hl₁, -⟩ := odd_regime h₁ h₂
  have h2 := two_le_sub h₁ h₂
  have : (l + 1) * 2 ≤ (l + 1) * (n - k) := Nat.mul_le_mul_left _ h2
  linarith

/-- `⟨β̃, [∂C_{2l+2}(n)]⟩ = ±1`: the fundamental cycle has coefficient `±1` on the only admissible
facet. -/
theorem pair_oddBeta_fundCycle :
    pair ℤ (oddBeta n k l) (fundCycle n (l + 1)) = 1 ∨
      pair ℤ (oddBeta n k l) (fundCycle n (l + 1)) = -1 := by
  classical
  have hΔ := isEvenBlockSet_oddDeltaSet h₁ h₂
  have hcoef := fundCycle_apply_of_isEvenBlockSet (two_mul_succ_lt h₁ h₂) hΔ
  have : pair ℤ (oddBeta n k l) (fundCycle n (l + 1)) =
      fundCycle n (l + 1) (oddDeltaSet n k l) := by
    rw [pair_apply, Finsupp.sum, Finset.sum_eq_single (oddDeltaSet n k l)]
    · simp [oddBeta, isAdmissible_oddDeltaSet h₁ h₂]
    · intro σ hσ hne
      have hσ' : IsEvenBlockSet (l + 1) σ := by
        by_contra h
        exact (Finsupp.mem_support_iff.1 hσ) (fundCycle_apply_of_not h)
      have : ¬ IsAdmissible n k l σ := fun h => hne (((remark_5_10_facet h₁ h₂).2 σ hσ').1 h)
      simp [oddBeta, this]
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  rw [this]
  exact hcoef

omit h₂ in
/-- The facets of `∂C_{2l+2}(n)` are faces of `N(n, k)` (Lemma 5.8). -/
theorem mem_nerveFaces_of_isEvenBlockSet {σ : Finset (Fin n)} (hσ : IsEvenBlockSet (l + 1) σ) :
    σ ∈ nerveFaces n k := by
  have hne : σ.Nonempty := by
    rw [← card_pos, hσ.card]
    omega
  exact Or.inr (lemma_5_8 h₁ (mem_cyclicBoundary.2 ⟨hne, σ, hσ, subset_rfl⟩))

/-- The fundamental class `[∂C_{2l+2}(n)]` of the embedded sphere in `H̃_{2l+1}(N(n, k); ℤ)`. -/
def fundClass : RedHom ℤ (nerveFaces n k) (2 * l + 1) :=
  homClass ℤ _ _ ⟨fundCycle n (l + 1),
    fundCycle_mem_cycles fun _ hσ => mem_nerveFaces_of_isEvenBlockSet h₁ hσ⟩

/-- **Remark 5.10 of arXiv:1410.4336.** Suppose `l/(l+1) < k/n < (l+1)/(l+2)`. The cochain
`β̃ = ∑_{Q (n,k)-admissible} Q^∨` is a `(2l+1)`-cocycle of `N(n, k)`, it pairs to `±1` with the
fundamental class `[∂C_{2l+2}(n)]` of the embedded sphere, and the two are generators: the
fundamental class generates `H_{2l+1}(N(n, k); ℤ) = ℤ`, and the Kronecker pairing with `[β̃]` is
an isomorphism `H_{2l+1}(N(n, k); ℤ) → ℤ`. -/
theorem remark_5_10 :
    ∃ hβ : IsCocycle (nerveFaces n k) (oddBeta n k l) (2 * l + 1),
      (RedHom.pairing hβ (fundClass (k := k) h₁) = 1 ∨
        RedHom.pairing hβ (fundClass (k := k) h₁) = -1) ∧
      Submodule.span ℤ {fundClass (k := k) h₁} = ⊤ ∧ Function.Bijective (RedHom.pairing hβ) := by
  have hβ := isCocycle_oddBeta (n := n) h₁ h₂
  refine ⟨hβ, ?_⟩
  have hpair : RedHom.pairing hβ (fundClass (k := k) h₁) = 1 ∨
      RedHom.pairing hβ (fundClass (k := k) h₁) = -1 := by
    rw [fundClass, RedHom.pairing_homClass]
    exact pair_oddBeta_fundCycle h₁ h₂
  refine ⟨hpair, ?_⟩
  -- `H̃_{2l+1}(N(n, k); ℤ) ≅ ℤ`
  let e : RedHom ℤ (nerveFaces n k) (2 * l + 1) ≃ₗ[ℤ] ℤ :=
    (redHomSingularLinearEquiv (nerveComplex n k) ℤ (2 * l)).trans
      (proposition_7_3 h₁ h₂).1.some
  set φ := RedHom.pairing hβ
  set z := fundClass (k := k) h₁
  set c := φ (e.symm 1)
  have hφ : ∀ x, φ x = e x * c := by
    intro x
    calc φ x = φ (e.symm (e x)) := by rw [e.symm_apply_apply]
      _ = φ (e x • e.symm 1) := by rw [← map_smul, smul_eq_mul, mul_one]
      _ = e x * c := by rw [map_smul, smul_eq_mul]
  have hz := hφ z
  have hunit : (e z = 1 ∨ e z = -1) ∧ (c = 1 ∨ c = -1) := by
    rcases hpair with h | h <;> rw [hz] at h
    · exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one h, Int.eq_one_or_neg_one_of_mul_eq_one'
        (by rw [mul_comm]; exact h) |>.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    · exact ⟨Int.eq_one_or_neg_one_of_mul_eq_neg_one h, Int.eq_one_or_neg_one_of_mul_eq_neg_one
        (by rw [mul_comm]; exact h)⟩
  obtain ⟨hez, hc⟩ := hunit
  have hez2 : e z * e z = 1 := by rcases hez with h | h <;> rw [h] <;> norm_num
  have hc2 : c * c = 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have : x = (e x * e z) • z := by
      apply e.injective
      rw [map_smul, smul_eq_mul, mul_assoc, hez2, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro x y hxy
    rw [hφ, hφ] at hxy
    apply e.injective
    have : e x * c * c = e y * c * c := by rw [hxy]
    rwa [mul_assoc, mul_assoc, hc2, mul_one, mul_one] at this
  · intro t
    refine ⟨e.symm (t * c), ?_⟩
    rw [hφ, e.apply_symm_apply, mul_assoc, hc2, mul_one]

end Pairing

end NerveArcs

module

public import TopComb.Por.Defs
public import TopComb.Por.Ramsey
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Dominant sequences

Pór's Section 4 (arXiv:1805.07197): dominance of the coordinate ratios of an ordered
`q`-increasing sequence, and the inequality it gives for products along an interval of
transitions.

For a sequence `b` and a transition `u` (between the coordinates `u` and `u + 1`),
`fr b u i j` is the growth of the ratio `b (u + 1) / b u` from position `i` to position `j`
(Pór's `f_a(u + 1, i, j)`). It is multiplicative, and `OrdQ q D b` says that `fr b u i j > q`
for `i < j`.

* `EarlyBeats q b t s`: on every triple `i < j < k`, the step of `t` from `i` to `j` beats the step
  of `s` from `j` to `k` by a factor `q`; `LateBeats q b t s`: the step of `t` from `j` to `k`
  beats the step of `s` from `i` to `j`.
* `Dom q D b`: for distinct transitions `s, t`, either `EarlyBeats q b t s` or
  `LateBeats q b s t` (Pór's "dominant"). Every long ordered `q`-increasing sequence has a long
  dominant subsequence (`exists_dom_subseq`, Pór's Lemma 4.1, by Ramsey's theorem).
* `Beats q b τ v`: Pór's `v ⊢ τ`: `LateBeats q b τ v` if `v < τ`, `EarlyBeats q b τ v` if
  `v > τ`. For a dominant sequence this is a tournament without cycles (Pór's Lemma 4.2), hence a
  linear order, whose rank is the `w` below.
* `SuperDom q D u`: `u` is a subsequence of a dominant sequence of length at least `6` with gaps
  of at least `D` positions (Pór's "super-dominant").
* `CruxRank q d u w`: for an interval of transitions `s, …, t` with `w`-maximum `τ`, and
  nondecreasing positions `i v`, `j v` with `i τ < j τ`, the product of the
  `fr u v (i v) (j v)` exceeds `q` (Pór's Lemma 4.3 and Corollary 4.4).

Main results: `exists_dom_subseq` and `SuperDom.exists_cruxRank` (namespace `TopComb.Por`).
-/

noncomputable section

open Finset

namespace TopComb

namespace Por

variable {L : ℕ}

/-- The growth of the ratio of the coordinates `u + 1` and `u` of `b` from position `i` to
position `j`. -/
def fr (b : Fin L → ℕ → ℝ) (u : ℕ) (i j : Fin L) : ℝ :=
  b j (u + 1) * b i u / (b j u * b i (u + 1))

/-- On every triple `i < j < k`, the step of `t` from `i` to `j` beats the step of `s` from `j`
to `k`. -/
def EarlyBeats (q : ℝ) (b : Fin L → ℕ → ℝ) (t s : ℕ) : Prop :=
  ∀ i j k : Fin L, i < j → j < k → q * fr b s j k < fr b t i j

/-- On every triple `i < j < k`, the step of `t` from `j` to `k` beats the step of `s` from `i`
to `j`. -/
def LateBeats (q : ℝ) (b : Fin L → ℕ → ℝ) (t s : ℕ) : Prop :=
  ∀ i j k : Fin L, i < j → j < k → q * fr b s i j < fr b t j k

/-- The sequence is *dominant*: for distinct transitions `s, t`, either `EarlyBeats q b t s` or
`LateBeats q b s t`. -/
def Dom (q : ℝ) (D : ℕ) (b : Fin L → ℕ → ℝ) : Prop :=
  ∀ s t, s + 1 < D → t + 1 < D → s ≠ t → EarlyBeats q b t s ∨ LateBeats q b s t

/-- `u` is *super-dominant*: a subsequence of a dominant sequence of length at least `6` with
gaps of at least `D` positions. -/
def SuperDom {n : ℕ} (q : ℝ) (D : ℕ) (u : Fin n → ℕ → ℝ) : Prop :=
  ∃ (L : ℕ) (b : Fin L → ℕ → ℝ) (ι : Fin n ↪o Fin L), 6 ≤ L ∧ OrdQ q D b ∧ Dom q D b ∧
    (∀ i j : Fin n, i < j → (ι i : ℕ) + D ≤ ι j) ∧ ∀ i, u i = b (ι i)

/-- The interval crux, with a rank `w` realizing Pór's order `⊢`. -/
def CruxRank {n : ℕ} (q : ℝ) (d : ℕ) (u : Fin n → ℕ → ℝ) (w : ℕ → ℕ) : Prop :=
  ∀ s τ t, s ≤ τ → τ ≤ t → t < d → (∀ v, s ≤ v → v ≤ t → w v ≤ w τ) →
    ∀ i j : ℕ → Fin n, MonotoneOn i (Set.Icc s t) → MonotoneOn j (Set.Icc s t) → i τ < j τ →
      q < ∏ v ∈ Finset.Icc s t, fr u v (i v) (j v)

/-- Pór's order `v ⊢ τ`: the transition `τ` beats `v` on the side of `v`. -/
def Beats (q : ℝ) (b : Fin L → ℕ → ℝ) (τ v : ℕ) : Prop :=
  (v < τ → LateBeats q b τ v) ∧ (τ < v → EarlyBeats q b τ v)

/-! ### The ratios `fr` -/

section Ratios

variable {q : ℝ} {D : ℕ} {b : Fin L → ℕ → ℝ}

theorem fr_pos (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) (i j : Fin L) : 0 < fr b u i j := by
  have := hO.1 i u (by omega)
  have := hO.1 i (u + 1) hu
  have := hO.1 j u (by omega)
  have := hO.1 j (u + 1) hu
  unfold fr
  positivity

theorem fr_mul (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) (i j k : Fin L) :
    fr b u i j * fr b u j k = fr b u i k := by
  have := hO.1 i u (by omega)
  have := hO.1 i (u + 1) hu
  have := hO.1 j u (by omega)
  have := hO.1 j (u + 1) hu
  have := hO.1 k u (by omega)
  have := hO.1 k (u + 1) hu
  unfold fr
  field_simp

theorem fr_self (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) (i : Fin L) : fr b u i i = 1 := by
  have := hO.1 i u (by omega)
  have := hO.1 i (u + 1) hu
  unfold fr
  field_simp

theorem fr_mul_symm (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) (i j : Fin L) :
    fr b u i j * fr b u j i = 1 := by
  rw [fr_mul hO hu, fr_self hO hu]

theorem lt_fr (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) {i j : Fin L} (hij : i < j) :
    q < fr b u i j := by
  have h1 := hO.2 i j hij u hu
  have := hO.1 i (u + 1) hu
  have := hO.1 j u (by omega)
  unfold fr
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem one_le_fr (hq : 1 < q) (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) {i j : Fin L}
    (hij : i ≤ j) : 1 ≤ fr b u i j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (lt_fr hO hu h).le.trans' hq.le
  · exact (fr_self hO hu i).ge

theorem fr_le_fr_right (hq : 1 < q) (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) (i : Fin L)
    {j k : Fin L} (hjk : j ≤ k) : fr b u i j ≤ fr b u i k := by
  rw [← fr_mul hO hu i j k]
  have := fr_pos hO hu i j
  have := one_le_fr hq hO hu hjk
  nlinarith

theorem fr_le_fr_left (hq : 1 < q) (hO : OrdQ q D b) {u : ℕ} (hu : u + 1 < D) {i j : Fin L}
    (hij : i ≤ j) (k : Fin L) : fr b u j k ≤ fr b u i k := by
  rw [← fr_mul hO hu i j k]
  have := fr_pos hO hu j k
  have := one_le_fr hq hO hu hij
  nlinarith

end Ratios

/-! ### Pór's order `⊢` -/

section Order

variable {q : ℝ} {D : ℕ} {b : Fin L → ℕ → ℝ}

/-- Three ratios that beat each other cyclically by factors `q > 1` cannot exist. -/
private theorem no_cycle_three (hq : 1 < q) {x y z : ℝ} (hx : 0 < x) (h1 : q * y < x)
    (h2 : q * z < y) (h3 : q * x ≤ z) : False := by
  have e1 := mul_lt_mul_of_pos_right hq hx
  have hz : x < z := by linarith
  have e2 := mul_lt_mul_of_pos_right hq (hx.trans hz)
  have hy : z < y := by linarith
  have e3 := mul_lt_mul_of_pos_right hq ((hx.trans hz).trans hy)
  linarith

private theorem no_cycle_two (hq : 1 < q) {x y : ℝ} (hx : 0 < x) (h1 : q * x < y)
    (h2 : q * y < x) : False := by
  have e1 := mul_lt_mul_of_pos_right hq hx
  have e2 := mul_lt_mul_of_pos_right hq (show 0 < y by linarith)
  linarith

theorem not_late_early (hq : 1 < q) (hO : OrdQ q D b) (hL : 3 ≤ L) {t s : ℕ} (hs : s + 1 < D) :
    ¬ (LateBeats q b t s ∧ EarlyBeats q b s t) := by
  rintro ⟨h1, h2⟩
  set p0 : Fin L := ⟨0, by omega⟩
  set p1 : Fin L := ⟨1, by omega⟩
  set p2 : Fin L := ⟨2, by omega⟩
  have a1 := h1 p0 p1 p2 (by simp [p0, p1, Fin.lt_def]) (by simp [p1, p2, Fin.lt_def])
  have a2 := h2 p0 p1 p2 (by simp [p0, p1, Fin.lt_def]) (by simp [p1, p2, Fin.lt_def])
  exact no_cycle_two hq (fr_pos hO hs p0 p1) a1 a2

theorem beats_asymm (hq : 1 < q) (hO : OrdQ q D b) (hL : 3 ≤ L) {τ v : ℕ} (hτ : τ + 1 < D)
    (hv : v + 1 < D) (hne : v ≠ τ) : ¬ (Beats q b τ v ∧ Beats q b v τ) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact not_late_early hq hO hL hv ⟨h1.1 h, h2.2 h⟩
  · exact not_late_early hq hO hL hτ ⟨h2.1 h, h1.2 h⟩

theorem beats_total (hD : Dom q D b) {τ v : ℕ} (hτ : τ + 1 < D) (hv : v + 1 < D) (hne : v ≠ τ) :
    Beats q b τ v ∨ Beats q b v τ := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases hD τ v hτ hv (Ne.symm hne) with h' | h'
    · exact Or.inr ⟨fun h'' => absurd h (by omega), fun _ => h'⟩
    · exact Or.inl ⟨fun _ => h', fun h'' => absurd h (by omega)⟩
  · rcases hD v τ hv hτ hne with h' | h'
    · exact Or.inl ⟨fun h'' => absurd h (by omega), fun _ => h'⟩
    · exact Or.inr ⟨fun _ => h', fun h'' => absurd h (by omega)⟩

/-- No cycles of length three (Pór, arXiv:1805.07197, Lemma 4.2). -/
theorem beats_noCycle (hq : 1 < q) (hO : OrdQ q D b) (hL : 4 ≤ L) {x y z : ℕ} (hxy : x < y)
    (hyz : y < z) (hz : z + 1 < D) :
    ¬ (Beats q b x y ∧ Beats q b y z ∧ Beats q b z x) ∧
      ¬ (Beats q b y x ∧ Beats q b z y ∧ Beats q b x z) := by
  set p0 : Fin L := ⟨0, by omega⟩
  set p1 : Fin L := ⟨1, by omega⟩
  set p2 : Fin L := ⟨2, by omega⟩
  set p3 : Fin L := ⟨3, by omega⟩
  have h01 : p0 < p1 := by simp [p0, p1, Fin.lt_def]
  have h12 : p1 < p2 := by simp [p1, p2, Fin.lt_def]
  have h23 : p2 < p3 := by simp [p2, p3, Fin.lt_def]
  constructor
  · rintro ⟨hxy', hyz', hzx'⟩
    have a1 := hzx'.1 (by omega) p0 p2 p3 (h01.trans h12) h23
    have a2 := hxy'.2 hxy p0 p1 p2 h01 h12
    have a3 := hyz'.2 hyz p1 p2 p3 h12 h23
    have a4 := fr_le_fr_right hq hO (u := x) (by omega) p0 h12.le
    exact no_cycle_three hq (fr_pos hO hz p2 p3) a1 (by nlinarith) a3.le
  · rintro ⟨hyx', hzy', hxz'⟩
    have a1 := hyx'.1 hxy p0 p1 p2 h01 h12
    have a2 := hzy'.1 hyz p1 p2 p3 h12 h23
    have a3 := hxz'.2 (hxy.trans hyz) p0 p1 p3 h01 (h12.trans h23)
    have a4 := fr_le_fr_left hq hO hz h12.le p3
    exact no_cycle_three hq (fr_pos hO (u := x) (by omega) p0 p1) (by nlinarith) a2 a1.le

theorem beats_trans (hq : 1 < q) (hO : OrdQ q D b) (hD : Dom q D b) (hL : 4 ≤ L) {a e c : ℕ}
    (ha : a + 1 < D) (he : e + 1 < D) (hc : c + 1 < D) (hae : a ≠ e) (hec : e ≠ c)
    (hac : a ≠ c) (h1 : Beats q b a e) (h2 : Beats q b e c) : Beats q b a c := by
  by_contra h3
  have h4 := (beats_total hD ha hc (Ne.symm hac)).resolve_left h3
  rcases Nat.lt_or_gt_of_ne hae with i1 | i1 <;> rcases Nat.lt_or_gt_of_ne hec with i2 | i2 <;>
    rcases Nat.lt_or_gt_of_ne hac with i3 | i3
  · exact (beats_noCycle hq hO hL i1 i2 hc).1 ⟨h1, h2, h4⟩
  · omega
  · exact (beats_noCycle hq hO hL i3 i2 he).2 ⟨h4, h2, h1⟩
  · exact (beats_noCycle hq hO hL i3 i1 he).1 ⟨h4, h1, h2⟩
  · exact (beats_noCycle hq hO hL i1 i3 hc).2 ⟨h1, h4, h2⟩
  · exact (beats_noCycle hq hO hL i2 i3 ha).1 ⟨h2, h4, h1⟩
  · omega
  · exact (beats_noCycle hq hO hL i2 i1 ha).2 ⟨h2, h1, h4⟩

end Order

/-! ### The crux inequality -/

section Crux

variable {q : ℝ} {D : ℕ} {b : Fin L → ℕ → ℝ}

/-- The steps of `τ` from `A` to `B` absorb one factor `g v` for each `v ∈ S`, with one step to
spare. -/
theorem crux_steps (hq : 1 < q) (hO : OrdQ q D b) {τ : ℕ} (hτ : τ + 1 < D) (g : ℕ → ℝ)
    (S : Finset ℕ) (hg : ∀ v ∈ S, 1 ≤ g v) : ∀ A B : Fin L, (A : ℕ) + #S + 1 ≤ B →
      (∀ v ∈ S, ∀ p p' : Fin L, A ≤ p → (p' : ℕ) = p + 1 → p' ≤ B → q * g v < fr b τ p p') →
        q * ∏ v ∈ S, g v < fr b τ A B := by
  induction S using Finset.induction_on with
  | empty =>
    intro A B hAB _
    rw [prod_empty, mul_one]
    exact lt_fr hO hτ (Fin.lt_def.2 (by simp at hAB; omega))
  | insert v S hv ih =>
    intro A B hAB hstep
    rw [card_insert_of_notMem hv] at hAB
    set A' : Fin L := ⟨A + 1, by omega⟩ with hA'
    have h1 := hstep v (mem_insert_self _ _) A A' le_rfl rfl (Fin.le_def.2 (by simp [A']; omega))
    have h2 := ih (fun v' hv' => hg v' (mem_insert_of_mem hv')) A' B (by simp [A']; omega)
      (fun v' hv' p p' hp hp' hpB => hstep v' (mem_insert_of_mem hv') p p'
        (le_trans (Fin.le_def.2 (by simp [A'])) hp) hp' hpB)
    rw [prod_insert hv, ← fr_mul hO hτ A A' B]
    have hgv := hg v (mem_insert_self _ _)
    have hP : 0 < ∏ v ∈ S, g v :=
      prod_pos fun v' hv' => by linarith [hg v' (mem_insert_of_mem hv')]
    have hF2 := fr_pos hO hτ A' B
    have hg' : g v < fr b τ A A' := by nlinarith
    calc q * (g v * ∏ v ∈ S, g v) = g v * (q * ∏ v ∈ S, g v) := by ring
      _ < g v * fr b τ A' B := mul_lt_mul_of_pos_left h2 (by linarith)
      _ < fr b τ A A' * fr b τ A' B := mul_lt_mul_of_pos_right hg' hF2

end Crux

/-! ### Dominant subsequences (Pór's Lemma 4.1) -/

theorem Dom.comp {q : ℝ} {D M : ℕ} {b : Fin L → ℕ → ℝ} (h : Dom q D b) (e : Fin M ↪o Fin L) :
    Dom q D (b ∘ e) := by
  intro s t hs ht hst
  rcases h s t hs ht hst with h' | h'
  · exact Or.inl fun i j k hij hjk => h' (e i) (e j) (e k) (e.strictMono hij) (e.strictMono hjk)
  · exact Or.inr fun i j k hij hjk => h' (e i) (e j) (e k) (e.strictMono hij) (e.strictMono hjk)

private theorem ite3_cases {A B : Prop} [Decidable A] [Decidable B] {v : Fin 3}
    (h : (if A then (2 : Fin 3) else if B then 0 else 1) = v) :
    (v = 2 → A) ∧ (v = 0 → B) ∧ (v = 1 → ¬ A ∧ ¬ B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB] at h <;> subst h <;> simp [hA, hB]

/-- The order embedding of `Fin 3` onto `i < j < k`. -/
private def tri {M : ℕ} (i j k : Fin M) (hij : i < j) (hjk : j < k) : Fin 3 ↪o Fin M :=
  OrderEmbedding.ofStrictMono ![i, j, k] (Fin.strictMono_iff_lt_succ.2 fun a => by
    fin_cases a
    · exact hij
    · exact hjk)

/-- The color of a triple: for each ordered pair `(t, s)` of transitions, whether the step of
`t` before the middle point beats the step of `s` after it (`2`), is beaten by it (`0`), or
neither (`1`). -/
private def domColor (q : ℝ) (D : ℕ) {N : ℕ} (b : Fin N → ℕ → ℝ) (e : Fin 3 ↪o Fin N) :
    Fin D → Fin D → Fin 3 :=
  fun t s => if q * fr b s (e 1) (e 2) < fr b t (e 0) (e 1) then 2
    else if q * fr b t (e 0) (e 1) < fr b s (e 1) (e 2) then 0 else 1

/-- **Pór's Lemma 4.1** (arXiv:1805.07197). Every long enough ordered `q`-increasing sequence
has a dominant subsequence of length `n`. -/
theorem exists_dom_subseq (q : ℝ) (hq : 1 < q) (D n : ℕ) : ∃ N, ∀ b : Fin N → ℕ → ℝ,
    OrdQ q D b → ∃ e : Fin n ↪o Fin N, Dom q D (b ∘ e) := by
  obtain ⟨N, hN⟩ := ramsey_fin 3 (Fin D → Fin D → Fin 3) (n + 5)
  refine ⟨N, fun b hb => ?_⟩
  obtain ⟨e, c0, hc⟩ := hN N le_rfl (domColor q D b)
  have hO : OrdQ q D (b ∘ e) :=
    ⟨fun i => hb.1 (e i), fun i j hij => hb.2 (e i) (e j) (e.strictMono hij)⟩
  have hdom : Dom q D (b ∘ e) := by
    intro s t hs ht hst
    set t' : Fin D := ⟨t, by omega⟩ with ht'
    set s' : Fin D := ⟨s, by omega⟩ with hs'
    have key : ∀ (i j k : Fin (n + 5)) (hij : i < j) (hjk : j < k),
        domColor q D b ((tri i j k hij hjk).trans e) t' s' = c0 t' s' :=
      fun i j k hij hjk => by rw [hc]
    have hcol : ∀ (i j k : Fin (n + 5)) (hij : i < j) (hjk : j < k),
        domColor q D b ((tri i j k hij hjk).trans e) t' s' =
          if q * fr (b ∘ e) s j k < fr (b ∘ e) t i j then 2
          else if q * fr (b ∘ e) t i j < fr (b ∘ e) s j k then 0 else 1 := fun _ _ _ _ _ => rfl
    generalize c0 t' s' = v at key
    fin_cases v
    · right
      intro i j k hij hjk
      have := key i j k hij hjk
      rw [hcol] at this
      exact (ite3_cases this).2.1 rfl
    · exfalso
      have hlt : ∀ (a a' : ℕ) (h1 : a < a') (h2 : a' < n + 5),
          (⟨a, by omega⟩ : Fin (n + 5)) < ⟨a', h2⟩ := fun a a' h _ => Fin.lt_def.2 h
      have k1 := key ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (hlt 0 3 (by omega) (by omega))
        (hlt 3 4 (by omega) (by omega))
      have k2 := key ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (hlt 2 3 (by omega) (by omega))
        (hlt 3 4 (by omega) (by omega))
      rw [hcol] at k1 k2
      have a1 := ((ite3_cases k1).2.2 rfl).1
      have a3 := ((ite3_cases k2).2.2 rfl).2
      push Not at a1 a3
      have hm := fr_mul hO (u := t) (by omega) ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      have hm2 := fr_mul hO (u := t) (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      have l1 := lt_fr hO (u := t) (by omega) (hlt 0 1 (by omega) (by omega))
      have l2 := lt_fr hO (u := t) (by omega) (hlt 1 2 (by omega) (by omega))
      have p23 := fr_pos hO (u := t) (by omega) ⟨2, by omega⟩ ⟨3, by omega⟩
      have hq2 : q * q < fr (b ∘ e) t ⟨0, by omega⟩ ⟨2, by omega⟩ := by
        rw [← hm2]
        exact mul_lt_mul'' l1 l2 (by linarith) (by linarith)
      have h5 : q * q * fr (b ∘ e) t ⟨2, by omega⟩ ⟨3, by omega⟩ <
          fr (b ∘ e) t ⟨0, by omega⟩ ⟨3, by omega⟩ := by
        rw [← hm]
        exact mul_lt_mul_of_pos_right hq2 p23
      nlinarith
    · left
      intro i j k hij hjk
      have := key i j k hij hjk
      rw [hcol] at this
      exact (ite3_cases this).1 rfl
  exact ⟨(Fin.castLEOrderEmb (by omega : n ≤ n + 5)).trans e, by
    have := hdom.comp (Fin.castLEOrderEmb (by omega : n ≤ n + 5))
    exact this⟩

/-- **Pór's Lemma 4.3 and Corollary 4.4** (arXiv:1805.07197). A super-dominant sequence
satisfies the interval crux for the rank of Pór's order `⊢` on its transitions. -/
theorem SuperDom.exists_cruxRank {n : ℕ} {q : ℝ} {d : ℕ} {u : Fin n → ℕ → ℝ} (hq : 1 < q)
    (h : SuperDom q (d + 1) u) : ∃ w, Set.InjOn w (Set.Iio d) ∧ CruxRank q d u w := by
  obtain ⟨L, b, ι, hL, hO, hD, hgap, hu⟩ := h
  classical
  let w : ℕ → ℕ := fun τ => #{v ∈ range d | v ≠ τ ∧ Beats q b τ v}
  have hlt : ∀ τ v, τ < d → v < d → v ≠ τ → Beats q b τ v → w v < w τ := by
    intro τ v hτ hv hne hB
    refine card_lt_card ⟨fun v' hv' => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_range] at hv' ⊢
      have hv'τ : v' ≠ τ := fun h => by
        subst h
        exact beats_asymm hq hO (by omega) (by omega) (by omega) hne ⟨hB, hv'.2.2⟩
      exact ⟨hv'.1, hv'τ, beats_trans hq hO hD (by omega) (by omega) (by omega) (by omega)
        (Ne.symm hne) (Ne.symm hv'.2.1) (Ne.symm hv'τ) hB hv'.2.2⟩
    · have := hsub (mem_filter.2 ⟨mem_range.2 hv, hne, hB⟩)
      simp at this
  have key : ∀ τ v, τ < d → v < d → v ≠ τ → w v ≤ w τ → Beats q b τ v := by
    intro τ v hτ hv hne hw
    rcases beats_total hD (D := d + 1) (by omega) (by omega) hne with h | h
    · exact h
    · have := hlt v τ hv hτ (Ne.symm hne) h
      omega
  refine ⟨w, fun τ hτ v hv hw => ?_, ?_⟩
  · by_contra hne
    rw [Set.mem_Iio] at hτ hv
    rcases beats_total hD (D := d + 1) (by omega) (by omega) (Ne.symm hne) with h | h
    · have := hlt τ v hτ hv (Ne.symm hne) h
      omega
    · have := hlt v τ hv hτ hne h
      omega
  intro s τ t hsτ hτt htd hmax i j hi hj hij
  set I : ℕ → Fin L := fun v => ι (i v) with hI
  set J : ℕ → Fin L := fun v => ι (j v) with hJ
  have hfr : ∀ v, fr u v (i v) (j v) = fr b v (I v) (J v) := fun v => by
    simp only [fr, hu, I, J]
  rw [prod_congr rfl fun v _ => hfr v]
  have hτs : τ ∈ Icc s t := mem_Icc.2 ⟨hsτ, hτt⟩
  rw [← mul_prod_erase _ _ hτs]
  set T := (Icc s t).erase τ with hT
  set S' := T.filter (fun v => J v < I v) with hS'
  set g : ℕ → ℝ := fun v => fr b v (J v) (I v) with hg
  have hIJ : I τ < J τ := ι.strictMono hij
  have hgapτ : (I τ : ℕ) + (d + 1) ≤ J τ := hgap _ _ hij
  have hcardS : #S' + 1 ≤ d := by
    have h1 : #S' ≤ #T := card_filter_le _ _
    have h2 : #T + 1 = #(Icc s t) := card_erase_add_one hτs
    rw [Nat.card_Icc] at h2
    omega
  have hstep : ∀ v ∈ S', ∀ p p' : Fin L, I τ ≤ p → (p' : ℕ) = p + 1 → p' ≤ J τ →
      q * g v < fr b τ p p' := by
    intro v hv p p' hp hp' hpB
    obtain ⟨hvT, hvJI⟩ := mem_filter.1 hv
    obtain ⟨hvne, hvst⟩ := mem_erase.1 hvT
    rw [mem_Icc] at hvst
    have hB := key τ v (by omega) (by omega) hvne (hmax v hvst.1 hvst.2)
    have hpp' : p < p' := Fin.lt_def.2 (by omega)
    rcases Nat.lt_or_gt_of_ne hvne with hlt' | hgt
    · have hIv : I v ≤ I τ := ι.monotone (hi ⟨hvst.1, by omega⟩ ⟨hsτ, hτt⟩ hlt'.le)
      have h1 := hB.1 hlt' (J v) p p' (lt_of_lt_of_le hvJI (hIv.trans hp)) hpp'
      have h2 := fr_le_fr_right hq hO (u := v) (D := d + 1) (by omega) (J v) (hIv.trans hp)
      calc q * g v ≤ q * fr b v (J v) p := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ < _ := h1
    · have hJv : J τ ≤ J v := ι.monotone (hj ⟨hsτ, hτt⟩ ⟨by omega, hvst.2⟩ hgt.le)
      have h1 := hB.2 hgt p p' (I v) hpp' (lt_of_le_of_lt (hpB.trans hJv) hvJI)
      have h2 := fr_le_fr_left hq hO (u := v) (D := d + 1) (by omega) (hpB.trans hJv) (I v)
      calc q * g v ≤ q * fr b v p' (I v) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ < _ := h1
  have hg1 : ∀ v ∈ S', 1 ≤ g v := fun v hv => by
    obtain ⟨hvT, hvJI⟩ := mem_filter.1 hv
    have := mem_Icc.1 (mem_of_mem_erase hvT)
    exact one_le_fr hq hO (u := v) (D := d + 1) (by omega) hvJI.le
  have hmain := crux_steps hq hO (τ := τ) (by omega) g S' hg1 (I τ) (J τ) (by omega) hstep
  have hrest : 1 ≤ (∏ v ∈ T, fr b v (I v) (J v)) * ∏ v ∈ S', g v := by
    rw [hS', prod_filter, ← prod_mul_distrib]
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := prod_const_one.symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun v hv => ?_)
    have hvt := mem_Icc.1 (mem_of_mem_erase hv)
    split_ifs with h
    · rw [fr_mul_symm hO (u := v) (D := d + 1) (by omega)]
    · rw [mul_one]
      exact one_le_fr hq hO (u := v) (D := d + 1) (by omega) (not_lt.1 h)
  have hG : 0 < ∏ v ∈ S', g v := prod_pos fun v hv => by linarith [hg1 v hv]
  have hF := fr_pos hO (u := τ) (D := d + 1) (by omega) (I τ) (J τ)
  have h3 := mul_le_mul_of_nonneg_left hrest hF.le
  rw [mul_one] at h3
  have h4 : q * ∏ v ∈ S', g v <
      (fr b τ (I τ) (J τ) * ∏ v ∈ T, fr b v (I v) (J v)) * ∏ v ∈ S', g v := by
    rw [mul_assoc]
    linarith
  exact lt_of_mul_lt_mul_right h4 hG.le

end Por

end TopComb

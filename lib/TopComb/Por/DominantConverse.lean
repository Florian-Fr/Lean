module

public import TopComb.Por.DominantTerm
public import TopComb.Por.StretchedTuples

@[expose] public section

/-!
# Only colorful partitions are Tverberg partitions of a super-dominant sequence

The converse half of Pór's Theorem 1.7 (arXiv:1805.07197, §§8–9) for super-dominant sequences
(`SuperDom`, `Dominance`), without a general position assumption.

* `pos_colorful_of_relation_superDom`: a nonnegative, nonzero Tverberg relation of a proper
  coloring (every class at most `d + 1` points) of `(r - 1)(d + 1) + 1` points of a super-dominant
  sequence, with `q > (r(d + 1))!`, has no zero weight, and the coloring is colorful. By Cramer's
  rule the weights are proportional to the Cramer coordinates, which are nonzero and, for a
  coloring that is not colorful, of opposite signs somewhere (`DominantTerm`).
* Carathéodory's theorem shrinks the classes of a Tverberg partition to at most `d + 1` points
  (`exists_small_subset_of_mem`), and positions after the last one, with weight `0`, fill a
  partition up to `(r - 1)(d + 1) + 1` points (`not_relU_of_card_lt`); a zero weight contradicts
  the core (`card_le_and_colorful_superDom`).
* For points `x` whose lifts `(1, x i)` become super-dominant under a linear map `T`: a Tverberg
  tuple of the first `m` points has at least `(r - 1)(d + 1) + 1` points, with equality only for
  colorful tuples (`card_le_and_isColorfulTuple_superDom`); if `T` is injective and fixes the
  coordinates beyond `d`, colorful tuples are Tverberg tuples
  (`isTverbergTuple_of_isColorfulTuple_ordQ`), so the minimal Tverberg tuples are exactly the
  colorful ones (`isColorfulTuple_iff_minimal_superDom`).
-/

noncomputable section

open Finset Function

namespace TopComb

open OrdQTverberg StretchedTverberg SuperDomTverberg Por

theorem Por.SuperDom.ordQ {n : ℕ} {q : ℝ} {D : ℕ} {u : Fin n → ℕ → ℝ} (h : SuperDom q D u) :
    OrdQ q D u := by
  obtain ⟨L, b, ι, -, hO, -, -, hu⟩ := h
  refine ⟨fun i t ht => ?_, fun i j hij t ht => ?_⟩
  · rw [hu]
    exact hO.1 _ t ht
  · rw [hu, hu]
    exact hO.2 _ _ (ι.strictMono hij) t ht

theorem Por.SuperDom.comp {n M : ℕ} {q : ℝ} {D : ℕ} {u : Fin n → ℕ → ℝ} (h : SuperDom q D u)
    (e : Fin M ↪o Fin n) : SuperDom q D (fun i => u (e i)) := by
  obtain ⟨L, b, ι, hL, hO, hD, hgap, hu⟩ := h
  exact ⟨L, b, e.trans ι, hL, hO, hD, fun i j hij => hgap _ _ (e.strictMono hij),
    fun i => hu (e i)⟩

/-- **Only colorful partitions are Tverberg partitions** (Pór, arXiv:1805.07197, §§8–9, for a
super-dominant sequence). A proper coloring (every class at most `d + 1` points) of
`(r - 1)(d + 1) + 1` points of a super-dominant `q`-ordered sequence, `q > (r(d + 1))!`, with a
nonnegative, nonzero Tverberg relation is colorful, and all its weights are nonzero. -/
theorem pos_colorful_of_relation_superDom {r d : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q) {u : Pt r d → ℕ → ℝ} (hu : SuperDom q (d + 1) u)
    {c : Pt r d → Fin r} (hprop : ∀ m, #{i | c i = m} ≤ d + 1)
    {y : Pt r d → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : ∃ i, y i ≠ 0)
    (hrel : ∀ m m' : Fin r, ∀ t ≤ d,
      ∑ i with c i = m, y i * u i t = ∑ i with c i = m', y i * u i t) :
    (∀ i, y i ≠ 0) ∧ Colorful r d c := by
  have hf : (1 : ℝ) ≤ ((r * (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq1 : 1 < q := by linarith
  have hO := hu.ordQ
  obtain ⟨w, -, hw⟩ := hu.exists_cruxRank hq1
  set m0 := c 0
  set W : ℕ → ℝ := fun t => ∑ i with c i = m0, y i * u i t with hW
  have hW0 : 0 < W 0 := by
    have h1 : ∑ i, y i * u i 0 = r * W 0 := by
      rw [← sum_fiberwise univ c (fun i => y i * u i 0)]
      have : ∀ m : Fin r, ∑ i with c i = m, y i * u i 0 = W 0 := fun m =>
        hrel m m0 0 (Nat.zero_le _)
      rw [sum_congr rfl fun m _ => this m, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : 0 < ∑ i, y i * u i 0 := by
      obtain ⟨i, hi⟩ := hy0
      exact sum_pos' (fun j _ => mul_nonneg (hy j) (hO.1 j 0 (by omega)).le)
        ⟨i, mem_univ _, mul_pos (lt_of_le_of_ne (hy i) (Ne.symm hi)) (hO.1 i 0 (by omega))⟩
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [h1] at h2
    exact pos_of_mul_pos_right h2 hr0.le
  set y' : Pt r d → ℝ := fun i => y i / W 0 with hy'
  obtain ⟨eqv⟩ : Nonempty (Cl r d ≃ Rw r d) := ⟨Fintype.equivOfCardEq (card_eq (by omega))⟩
  have hcr : ∀ l, (tvA c u eqv).cramer bvec (eqv (.inl l)) = (tvA c u eqv).det * y' l := by
    refine cramer_eq_det_mul eqv y' (fun t => W t / W 0) (div_self hW0.ne') (fun m t ht => ?_)
    have := hrel m m0 t ht
    simp only [hy', div_mul_eq_mul_div, ← sum_div]
    congr 1
  have hpos : ∀ i, ∀ t < d + 1, 0 < u i t := hO.1
  have hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t := hO.2
  refine ⟨fun l h => ?_, ?_⟩
  · have := cramer_ne_zero_of_cruxRank hr hq hpos hord hw hprop eqv l
    simp only [hcr, hy', h, zero_div, mul_zero] at this
    exact this rfl
  · by_contra hc
    obtain ⟨a, b, hab⟩ := exists_cramer_mul_neg_of_cruxRank hr hq hpos hord hw hprop hc eqv
    rw [hcr, hcr] at hab
    have ha : 0 ≤ y' a := div_nonneg (hy a) hW0.le
    have hb : 0 ≤ y' b := div_nonneg (hy b) hW0.le
    nlinarith [sq_nonneg (tvA c u eqv).det, mul_nonneg ha hb]

/-! ### Relations on sets of positions -/

namespace SuperDomTverberg

variable {r d L₀ : ℕ}

/-- `u`, extended to `ℕ` by `0`. -/
def uE (u : Fin L₀ → ℕ → ℝ) (i t : ℕ) : ℝ := if h : i < L₀ then u ⟨i, h⟩ t else 0

/-- Nonnegative weights on the positions `Q` of `u`, with total weight `1` on each class of
`col`, whose weighted class sums of the first `d + 1` coordinates agree. -/
def RelU (r d : ℕ) (u : Fin L₀ → ℕ → ℝ) (Q : Finset ℕ) (col : ℕ → Fin r) (y : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ m, ∑ i ∈ Q with col i = m, y i = 1) ∧
    ∀ m m' : Fin r, ∀ t ≤ d, ∑ i ∈ Q with col i = m, y i * uE u i t =
      ∑ i ∈ Q with col i = m', y i * uE u i t

/-- A relation on exactly `(r - 1)(d + 1) + 1` positions of a proper coloring has no zero
weight, and the coloring is colorful. -/
theorem relU_full (hr : 2 ≤ r) {q : ℝ} (hq : ((r * (d + 1)).factorial : ℝ) < q)
    {u : Fin L₀ → ℕ → ℝ} (hu : SuperDom q (d + 1) u) {Q : Finset ℕ} {col : ℕ → Fin r}
    {y : ℕ → ℝ} (hQL : Q ⊆ range L₀) (hQ : #Q = (r - 1) * (d + 1) + 1)
    (hprop : ∀ m, #{i ∈ Q | col i = m} ≤ d + 1) (h : RelU r d u Q col y) :
    (∀ i ∈ Q, y i ≠ 0) ∧ Colorful r d fun k => col (Q.orderEmbOfFin hQ k) := by
  set E := Q.orderEmbOfFin hQ
  have hEL : ∀ k, E k < L₀ := fun k => mem_range.1 (hQL (orderEmbOfFin_mem Q hQ k))
  set eL : Pt r d ↪o Fin L₀ := OrderEmbedding.ofStrictMono (fun k => ⟨E k, hEL k⟩)
    fun _ _ h => Fin.mk_lt_mk.2 (E.strictMono h)
  have huE : ∀ k t, uE u (E k) t = u (eL k) t := fun k t => by
    simp only [uE, hEL k, dite_true]
    rfl
  have hy0 : ∃ k : Pt r d, y (E k) ≠ 0 := by
    have := h.2.1 ⟨0, by omega⟩
    rw [sum_filter_orderEmb hQ] at this
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (by rw [this]; exact one_ne_zero)
    exact ⟨k, hk⟩
  obtain ⟨h1, h2⟩ := pos_colorful_of_relation_superDom hr hq (hu.comp eL)
    (c := fun k => col (E k)) (y := fun k => y (E k))
    (fun m => by rw [card_filter_orderEmb hQ]; exact hprop m) (fun k => h.1 _) hy0
    (fun m m' t ht => by
      have e : ∀ m, ∑ k with col (E k) = m, y (E k) * u (eL k) t =
          ∑ i ∈ Q with col i = m, y i * uE u i t := fun m => by
        rw [sum_filter_orderEmb hQ]
        exact sum_congr rfl fun k _ => by rw [huE]
      rw [e, e]
      exact h.2.2 m m' t ht)
  refine ⟨fun i hi => ?_, h2⟩
  rw [← map_orderEmbOfFin_univ Q hQ, mem_map] at hi
  obtain ⟨k, -, rfl⟩ := hi
  exact h1 k

/-- **Padding.** Fewer than `(r - 1)(d + 1) + 1` positions with classes of at most `d + 1`
elements carry no relation, as long as there is room after them for the missing positions:
adding them with weight `0` would give a relation on `(r - 1)(d + 1) + 1` positions with a zero
weight. -/
theorem not_relU_of_card_lt (hr : 2 ≤ r) {q : ℝ} (hq : ((r * (d + 1)).factorial : ℝ) < q)
    {u : Fin L₀ → ℕ → ℝ} (hu : SuperDom q (d + 1) u) : ∀ (k M : ℕ) (Q : Finset ℕ)
    (col : ℕ → Fin r) (y : ℕ → ℝ), Q ⊆ range M → M + k ≤ L₀ →
      #Q + k = (r - 1) * (d + 1) + 1 → (∀ m, #{i ∈ Q | col i = m} ≤ d + 1) →
        RelU r d u Q col y → (0 < k ∨ ∃ i ∈ Q, y i = 0) → False := by
  intro k
  induction k with
  | zero =>
    intro M Q col y hQM hML hQ hprop h hz
    rcases hz with hz | ⟨i, hi, hz⟩
    · omega
    · exact (relU_full hr hq hu (hQM.trans (range_subset_range.2 (by omega))) (by omega)
        hprop h).1 i hi hz
  | succ k ih =>
    intro M Q col y hQM hML hQ hprop h _
    obtain ⟨m, hm⟩ : ∃ m, #{i ∈ Q | col i = m} ≤ d := by
      by_contra hall
      push Not at hall
      have h1 : #Q = ∑ m, #{i ∈ Q | col i = m} :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      have h2 : ∑ m : Fin r, (d + 1) ≤ ∑ m, #{i ∈ Q | col i = m} :=
        sum_le_sum fun m _ => hall m
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.succ_mul] at hQ h2
      omega
    have hqQ : M ∉ Q := fun h' => by simpa using hQM h'
    set col' := Function.update col M m
    set y' := Function.update y M 0
    have hcol : ∀ i ∈ Q, col' i = col i := fun i hi =>
      Function.update_of_ne (fun h : i = M => hqQ (h ▸ hi)) _ _
    have hy : ∀ i ∈ Q, y' i = y i := fun i hi =>
      Function.update_of_ne (fun h : i = M => hqQ (h ▸ hi)) _ _
    have hyq : y' M = 0 := Function.update_self _ _ _
    have hfilt : ∀ m', {i ∈ insert M Q | col' i = m'} =
        if m = m' then insert M {i ∈ Q | col i = m'} else {i ∈ Q | col i = m'} := by
      intro m'
      rw [filter_insert]
      have hfq : col' M = m := Function.update_self _ _ _
      have : {i ∈ Q | col' i = m'} = {i ∈ Q | col i = m'} :=
        filter_congr fun i hi => by rw [hcol i hi]
      rw [this, hfq]
    have hsum : ∀ m' (g : ℕ → ℝ), ∑ i ∈ insert M Q with col' i = m', y' i * g i =
        ∑ i ∈ Q with col i = m', y i * g i := by
      intro m' g
      rw [hfilt]
      split_ifs
      · rw [sum_insert (by simp [hqQ]), hyq, zero_mul, zero_add]
        exact sum_congr rfl fun i hi => by rw [hy i (mem_filter.1 hi).1]
      · exact sum_congr rfl fun i hi => by rw [hy i (mem_filter.1 hi).1]
    refine ih (M + 1) (insert M Q) col' y' (fun i hi => ?_) (by omega)
      (by rw [card_insert_of_notMem hqQ]; omega) (fun m' => ?_)
      ⟨fun i => ?_, fun m' => ?_, fun m' m'' t ht => ?_⟩ (Or.inr ⟨M, mem_insert_self _ _, ?_⟩)
    · rw [mem_insert] at hi
      rcases hi with rfl | hi
      · simp
      · exact mem_range.2 (by have := mem_range.1 (hQM hi); omega)
    · rw [hfilt]
      split_ifs with h'
      · subst h'
        rw [card_insert_of_notMem (by simp [hqQ])]
        omega
      · exact hprop m'
    · by_cases hi : i = M
      · rw [hi, hyq]
      · simp only [y', Function.update_of_ne hi]
        exact h.1 i
    · have := hsum m' fun _ => 1
      simp only [mul_one] at this
      rw [this]
      exact h.2.1 m'
    · rw [hsum, hsum]
      exact h.2.2 m' m'' t ht
    · exact hyq

/-! ### From common points of convex hulls to relations -/

/-- The lift `(1, y)` of a point, as a sequence (coordinates `≥ d + 1` are `0`). -/
def liftV (y : Fin d → ℝ) : ℕ → ℝ := fun t => if t = 0 then 1 else if h : t - 1 < d then
  y ⟨t - 1, h⟩ else 0

theorem lift_eq_liftV {M : ℕ} (x : Fin M → Fin d → ℝ) (i : Fin M) : lift x i = liftV (x i) :=
  rfl

/-- `liftV` is affine. -/
theorem sum_smul_liftV {ι : Type*} {B : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ B, w i = 1)
    (y : ι → Fin d → ℝ) : ∑ i ∈ B, w i • liftV (y i) = liftV (∑ i ∈ B, w i • y i) := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftV]
  split_ifs with h1 h2
  · simp [hw]
  · simp
  · simp

/-- The points `x`, extended to `ℕ` by `0`. -/
def xN {M : ℕ} (x : Fin M → Fin d → ℝ) (i : ℕ) : Fin d → ℝ :=
  if h : i < M then x ⟨i, h⟩ else 0

/-- **Carathéodory.** A point of the convex hull of finitely many points lies in the convex hull
of at most `d + 1` of them. -/
theorem exists_small_subset_of_mem {ι : Type*} [DecidableEq ι] (x : ι → Fin d → ℝ)
    {P : Finset ι} {p : Fin d → ℝ} (hp : p ∈ convexHull ℝ (x '' ↑P)) :
    ∃ B ⊆ P, #B ≤ d + 1 ∧ p ∈ convexHull ℝ (x '' ↑B) := by
  obtain ⟨i₀, -⟩ : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hp
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨t, ht, hai, hpt⟩ := hp
  have hcard : #t ≤ d + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Fin d → ℝ)))
    rw [Module.finrank_fin_fun] at h2
    rw [Fintype.card_coe] at h1
    omega
  classical
  set sel : (Fin d → ℝ) → ι := fun z =>
    if h : ∃ i ∈ P, x i = z then h.choose else i₀ with hsel
  have hsel_spec : ∀ z ∈ t, sel z ∈ P ∧ x (sel z) = z := fun z hz => by
    have h : ∃ i ∈ P, x i = z := by
      obtain ⟨i, hi, hiz⟩ := ht hz
      exact ⟨i, hi, hiz⟩
    simp only [hsel, dite_eq_left h]
    exact h.choose_spec
  refine ⟨t.image sel, fun i hi => ?_, card_image_le.trans hcard, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hi
    exact (hsel_spec z hz).1
  · have : x '' ↑(t.image sel) = ↑t := by
      ext z
      simp only [coe_image, Set.mem_image, mem_coe]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [(hsel_spec y hy).2]
        exact hy
      · intro hz
        exact ⟨sel z, ⟨z, hz, rfl⟩, (hsel_spec z hz).2⟩
    rw [this]
    exact hpt

/-- **Common points of the hulls** of the classes of a coloring of positions of a sequence whose
lifts become super-dominant under a linear map `T`: there are at least `(r - 1)(d + 1) + 1`
positions, and if there are exactly that many, the coloring is colorful. The positions must
leave room for `(r - 1)(d + 1) + 1` more positions of the sequence. -/
theorem card_le_and_colorful_superDom (hr : 2 ≤ r) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q) {x : Fin L₀ → Fin d → ℝ}
    (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hu : SuperDom q (d + 1) fun i => T (lift x i)) {M : ℕ}
    (hML : M + ((r - 1) * (d + 1) + 1) ≤ L₀) (P : Finset ℕ) (hPM : P ⊆ range M)
    (col : ℕ → Fin r) (p : Fin d → ℝ)
    (hp : ∀ m, p ∈ convexHull ℝ (xN x '' ↑{i ∈ P | col i = m})) :
    (r - 1) * (d + 1) + 1 ≤ #P ∧
      ∀ hP : #P = (r - 1) * (d + 1) + 1, Colorful r d fun k => col (P.orderEmbOfFin hP k) := by
  set u : Fin L₀ → ℕ → ℝ := fun i => T (lift x i) with hudef
  choose B hBP hBcard hBp using fun m => exists_small_subset_of_mem (xN x) (hp m)
  choose w hw0 hw1 hwp using fun m => Kirchberger.exists_weights (xN x) (B m) (hBp m)
  set Q := P.filter fun i => i ∈ B (col i) with hQ
  have hQm : ∀ m, {i ∈ Q | col i = m} = B m := by
    intro m
    ext i
    simp only [hQ, mem_filter]
    constructor
    · rintro ⟨⟨-, hi⟩, rfl⟩
      exact hi
    · intro hi
      have := mem_filter.1 (hBP m hi)
      exact ⟨⟨this.1, this.2 ▸ hi⟩, this.2⟩
  set y : ℕ → ℝ := fun i => w (col i) i with hy
  have hsumB : ∀ m (g : ℕ → ℝ), ∑ i ∈ Q with col i = m, y i * g i = ∑ i ∈ B m, w m i * g i := by
    intro m g
    rw [hQm]
    refine sum_congr rfl fun i hi => ?_
    have := (mem_filter.1 (hBP m hi)).2
    simp only [hy, this]
  have hBL : ∀ m, ∀ i ∈ B m, i < L₀ := fun m i hi => by
    have := mem_range.1 (hPM (mem_filter.1 (hBP m hi)).1)
    omega
  have hcls : ∀ m (t : ℕ), ∑ i ∈ B m, w m i * uE u i t = T (liftV p) t := by
    intro m t
    have e1 : ∀ i ∈ B m, w m i * uE u i t = (w m i • T (liftV (xN x i))) t := fun i hi => by
      simp only [uE, hBL m i hi, dite_true, hudef, lift_eq_liftV, xN, Pi.smul_apply, smul_eq_mul]
    rw [sum_congr rfl e1, ← Finset.sum_apply]
    rw [← hwp m, ← sum_smul_liftV (hw1 m), map_sum]
    exact congrFun (sum_congr rfl fun i _ => (map_smul T _ _).symm) t
  have hrel : RelU r d u Q col y := by
    refine ⟨fun i => hw0 _ i, fun m => ?_, fun m m' t _ => ?_⟩
    · have := hsumB m fun _ => 1
      simp only [mul_one] at this
      rw [this, hw1]
    · rw [hsumB, hsumB, hcls, hcls]
  have hprop : ∀ m, #{i ∈ Q | col i = m} ≤ d + 1 := fun m => by rw [hQm]; exact hBcard m
  have hQP : Q ⊆ P := filter_subset _ _
  have hcardQ : (r - 1) * (d + 1) + 1 ≤ #Q := by
    by_contra h
    exact not_relU_of_card_lt hr hq hu ((r - 1) * (d + 1) + 1 - #Q) M Q col y
      (hQP.trans hPM) (by omega) (by omega) hprop hrel (Or.inl (by omega))
  refine ⟨hcardQ.trans (card_le_card hQP), fun hP => ?_⟩
  have hQeq : Q = P := eq_of_subset_of_card_le hQP (by omega)
  have hQcard : #Q = (r - 1) * (d + 1) + 1 := by rw [hQeq]; exact hP
  have hPL : P ⊆ range L₀ := hPM.trans (range_subset_range.2 (by omega))
  have := (relU_full hr hq hu (hQP.trans hPL) hQcard hprop hrel).2
  have hE : Q.orderEmbOfFin hQcard = P.orderEmbOfFin hP :=
    orderEmbOfFin_unique' hP fun x => hQP (orderEmbOfFin_mem Q hQcard x)
  rwa [hE] at this

/-- The positions of a subsequence carrying a common point of the hulls of the classes. -/
theorem exists_positions {n : ℕ} (hr : 1 ≤ r) (x : Fin L₀ → Fin d → ℝ) (E : Fin n ↪o Fin L₀)
    (c : Fin n → Fin r) (p : Fin d → ℝ)
    (hp : ∀ j, p ∈ convexHull ℝ ((x ∘ E) '' {k | c k = j})) :
    ∃ (P : Finset ℕ) (col : ℕ → Fin r), (∀ i ∈ P, ∃ k, (E k : ℕ) = i) ∧ #P = n ∧
      (∀ j, p ∈ convexHull ℝ (xN x '' ↑{i ∈ P | col i = j})) ∧
      ∀ hP : #P = n, (fun k => col (P.orderEmbOfFin hP k)) = c := by
  set P : Finset ℕ := univ.image fun k => (E k : ℕ) with hPdef
  have hinj : Injective fun k => (E k : ℕ) := fun k k' h => E.injective (Fin.ext h)
  set col : ℕ → Fin r := fun i =>
    if h : ∃ k, (E k : ℕ) = i then c h.choose else ⟨0, by omega⟩ with hcol
  have hcolE : ∀ k, col (E k) = c k := fun k => by
    have h : ∃ k', (E k' : ℕ) = E k := ⟨k, rfl⟩
    simp only [hcol, dite_eq_left h]
    rw [hinj h.choose_spec]
  have hxE : ∀ k, xN x (E k) = x (E k) := fun k => by simp [xN]
  have hPcard : #P = n := by
    rw [hPdef, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  refine ⟨P, col, fun i hi => ?_, hPcard, fun j => ?_, fun hP => ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hi
    exact ⟨k, rfl⟩
  · have : (x ∘ E) '' {k | c k = j} = xN x '' ↑{i ∈ P | col i = j} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, coe_filter, hPdef,
        mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨E k, ⟨⟨k, rfl⟩, by rw [hcolE, hk]⟩, hxE k⟩
      · rintro ⟨_, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
        exact ⟨k, by rw [← hcolE]; exact hk, (hxE k).symm⟩
    rw [← this]
    exact hp j
  · have hE : P.orderEmbOfFin hP = E.trans (Fin.valOrderEmb L₀) :=
      (orderEmbOfFin_unique' hP fun k => by
        simp only [RelEmbedding.coe_trans, Function.comp_apply, hPdef, mem_image, mem_univ,
          true_and]
        exact ⟨k, rfl⟩).symm
    funext k
    rw [hE]
    exact hcolE k

theorem image_eq_of_map {N n : ℕ} {S : Fin r → Finset (Fin N)} {e : Fin n ↪o Fin N}
    {c : Fin n → Fin r} (y : Fin N → Fin d → ℝ)
    (hSj : ∀ j, S j = (univ.filter fun k => c k = j).map e.toEmbedding) (j : Fin r) :
    (y ∘ e) '' {k | c k = j} = y '' ↑(S j) := by
  rw [hSj j, coe_map, coe_filter, Set.image_comp]
  simp

/-- **Tverberg tuples of a super-dominant sequence** (Pór, arXiv:1805.07197, §§8–9): a Tverberg
`r`-tuple of the first `m` points has at least `(r - 1)(d + 1) + 1` points, and if it has
exactly that many, it is a colorful tuple. -/
theorem card_le_and_isColorfulTuple_superDom (hr : 2 ≤ r) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q) {x : Fin L₀ → Fin d → ℝ}
    (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hu : SuperDom q (d + 1) fun i => T (lift x i)) {m : ℕ}
    (hmL : m + ((r - 1) * (d + 1) + 1) ≤ L₀) {S : Fin r → Finset (Fin m)}
    (hS : IsTverbergTuple (fun i => x (Fin.castLE (by omega) i)) S) :
    (r - 1) * (d + 1) + 1 ≤ ∑ j, #(S j) ∧
      (∑ j, #(S j) = (r - 1) * (d + 1) + 1 → IsColorfulTuple r d S) := by
  obtain ⟨n, e, c, hn, hSj⟩ := StretchedTuples.exists_enum (by omega) S hS.1
  obtain ⟨p, hp⟩ := hS.2
  rw [Set.mem_iInter] at hp
  set E : Fin n ↪o Fin L₀ := e.trans (Fin.castLEOrderEmb (by omega)) with hEdef
  have hp' : ∀ j, p ∈ convexHull ℝ ((x ∘ E) '' {k | c k = j}) := fun j => by
    have := image_eq_of_map (fun i => x (Fin.castLE (by omega) i)) hSj j
    rw [show (x ∘ E) = (fun i => x (Fin.castLE (by omega) i)) ∘ e from rfl, this]
    exact hp j
  obtain ⟨P, col, hPE, hP, hPp, hPc⟩ := exists_positions (by omega) x E c p hp'
  have hPm : P ⊆ range m := fun i hi => by
    obtain ⟨k, rfl⟩ := hPE i hi
    exact mem_range.2 (e k).2
  have := card_le_and_colorful_superDom hr hq T hu hmL P hPm col p hPp
  refine ⟨by omega, fun hcard => ?_⟩
  obtain rfl : n = (r - 1) * (d + 1) + 1 := hn.trans hcard
  refine ⟨e, c, ?_, hSj⟩
  have h2 := this.2 hP
  rwa [hPc hP] at h2

/-- **Colorful tuples are Tverberg tuples** of a sequence whose lifts become `q`-ordered under an
injective linear map fixing the coordinates beyond `d` (`tverberg_of_ordQ`, pulled back along the
map). -/
theorem isTverbergTuple_of_isColorfulTuple_ordQ (hr : 2 ≤ r) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q) {N : ℕ} {x : Fin N → Fin d → ℝ}
    (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hT : Injective T) (hTid : ∀ w t, d + 1 ≤ t → T w t = w t)
    (hO : OrdQ q (d + 1) fun i => T (lift x i)) {S : Fin r → Finset (Fin N)}
    (h : IsColorfulTuple r d S) : IsTverbergTuple x S := by
  obtain ⟨e, c, hc, hSj⟩ := h
  have hord : OrdQ q (d + 1) fun k => T (lift x (e k)) :=
    ⟨fun k => hO.1 (e k), fun k k' hkk => hO.2 (e k) (e k') (e.strictMono hkk)⟩
  obtain ⟨y, hy, hsum⟩ := tverberg_of_ordQ hr hq hord hc
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [hSj i, hSj j, disjoint_map]
    exact disjoint_filter.2 fun k _ hi hj => hij (hi.symm.trans hj)
  obtain ⟨W, hW⟩ : ∃ W : Fin r → ℕ → ℝ,
      W = fun m => ∑ i ∈ univ.filter (c · = m), y i • lift x (e i) := ⟨_, rfl⟩
  have hWt : ∀ m t, W m t = ∑ i ∈ univ.filter (c · = m), y i * lift x (e i) t := fun m t => by
    subst hW
    simp [Finset.sum_apply]
  have hWeq : ∀ m m', W m = W m' := by
    intro m m'
    apply hT
    funext t
    by_cases ht : t ≤ d
    · subst hW
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_filter, Finset.sum_filter]
      have := hsum m m' t ht
      rw [Finset.sum_filter, Finset.sum_filter] at this
      exact this
    · rw [hTid _ _ (by omega), hTid _ _ (by omega), hWt, hWt]
      simp [lift, show t ≠ 0 by omega, show ¬ t - 1 < d by omega]
  have hS : ∀ m, 0 < W m 0 := by
    intro m
    rw [hWt]
    obtain ⟨j, hj⟩ := (hc ⟨0, by omega⟩).2 m
    refine Finset.sum_pos (fun i _ => by rw [lift_zero, mul_one]; exact hy i)
      ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  set m₀ : Fin r := ⟨0, by omega⟩
  refine ⟨fun s => W m₀ (s + 1) / W m₀ 0, Set.mem_iInter.2 fun m => ?_⟩
  rw [← image_eq_of_map x hSj m, mem_convexHull_image_iff]
  refine ⟨fun k => if c k = m then y k / W m 0 else 0, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (div_pos (hy k) (hS m)).le
    · exact le_rfl
  · have hk' : c k ≠ m := hk
    simp [hk']
  · rw [← Finset.sum_filter, ← Finset.sum_div, div_eq_one_iff_eq (hS m).ne', hWt]
    simp [lift_zero]
  · funext s
    rw [hWeq m₀ m]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [eq_div_iff (hS m).ne', Finset.sum_mul, hWt m ((s : ℕ) + 1), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = m
    · simp only [h, ↓reduceIte, lift_succ]
      field_simp [(hS m).ne']
    · simp [h]

/-- **The minimal Tverberg tuples are the colorful tuples** among the first `m` points of a
sequence whose lifts become super-dominant under an injective linear map fixing the coordinates
beyond `d` (Pór, arXiv:1805.07197, Theorem 1.7, for this sequence). -/
theorem isColorfulTuple_iff_minimal_superDom (hr : 2 ≤ r) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q) {x : Fin L₀ → Fin d → ℝ}
    (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hT : Injective T) (hTid : ∀ w t, d + 1 ≤ t → T w t = w t)
    (hu : SuperDom q (d + 1) fun i => T (lift x i)) {m : ℕ}
    (hmL : m + ((r - 1) * (d + 1) + 1) ≤ L₀) (S : Fin r → Finset (Fin m)) :
    IsColorfulTuple r d S ↔ IsTverbergTuple (fun i => x (Fin.castLE (by omega) i)) S ∧
      ∀ S' : Fin r → Finset (Fin m), (∀ j, S' j ⊆ S j) → S' ≠ S →
        ¬ IsTverbergTuple (fun i => x (Fin.castLE (by omega) i)) S' := by
  have hO : OrdQ q (d + 1) fun i : Fin m => T (lift (fun i => x (Fin.castLE (by omega) i)) i) :=
    ⟨fun i => hu.ordQ.1 _, fun i j hij => hu.ordQ.2 _ _ ((Fin.castLE_lt_castLE_iff _).2 hij)⟩
  constructor
  · intro h
    have hT' := isTverbergTuple_of_isColorfulTuple_ordQ hr hq T hT hTid hO h
    have hcard : ∑ j, (S j).card = (r - 1) * (d + 1) + 1 := by
      obtain ⟨e, c, -, hSj⟩ := h
      simp only [hSj, card_map]
      exact StretchedTuples.sum_card_filter c
    refine ⟨hT', fun S' hS'S hne hS' => ?_⟩
    have h1 := (card_le_and_isColorfulTuple_superDom hr hq T hu hmL hS').1
    have h2 : ∑ j, (S' j).card < ∑ j, (S j).card := by
      obtain ⟨j, hj⟩ : ∃ j, S' j ≠ S j := by
        by_contra h'
        push Not at h'
        exact hne (funext h')
      exact sum_lt_sum (fun i _ => card_le_card (hS'S i))
        ⟨j, mem_univ _, card_lt_card ((hS'S j).ssubset_of_ne hj)⟩
    omega
  · rintro ⟨hT', hmin⟩
    obtain ⟨S', hS'S, hS', hcard⟩ := exists_isTverbergTuple_card_le _ hT'
    rw [Module.finrank_fin_fun] at hcard
    have h1 := card_le_and_isColorfulTuple_superDom hr hq T hu hmL hS'
    have hc' := h1.2 (by omega)
    by_cases h : S' = S
    · rwa [← h]
    · exact absurd (isTverbergTuple_of_isColorfulTuple_ordQ hr hq T hT hTid hO hc')
        (hmin S' hS'S h)

end SuperDomTverberg

end TopComb

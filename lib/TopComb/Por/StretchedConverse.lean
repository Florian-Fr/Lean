module

public import TopComb.Por.StretchedBridge
public import TopComb.Por.StretchedColorful
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Only colorful partitions are Tverberg partitions of the stretched moment curve

For the stretched moment curve `stretchedSeq d i = (τᵢ, …, τᵢ^d)`, `τᵢ = 2^((d+2)^i)`:

* `colorful_of_occurs_stretchedPts`: if a partition of `(r - 1)(d + 1) + 1` points of a
  subsequence is a Tverberg partition, it is colorful;
* `not_occurs_stretchedPts_of_lt`: fewer than `(r - 1)(d + 1) + 1` points never form a Tverberg
  partition;
* `occurs_stretchedPts_iff`: the Tverberg partitions of `(r - 1)(d + 1) + 1` points are exactly the
  colorful ones. This is the form of Lemma 3.2 of arXiv:1710.09434 (stated there for the
  sequences of Bukh, Loh and Nivasch, arXiv:1611.01078); the proof here is Pór's sign argument
  (arXiv:1805.07197, §§4–8) for this explicit sequence.

The core is `pos_colorful_of_relation`: a nonnegative, nonzero Tverberg relation of a proper
coloring (every class at most `d + 1` points) of `(r - 1)(d + 1) + 1` points has no zero weight
and the coloring is colorful. By Cramer's rule the weights are proportional to the Cramer
coordinates, which are nonzero (`cramer_ne_zero`) and, for a coloring that is not colorful, of
opposite signs somewhere (`exists_cramer_mul_neg`).

For the geometric statements, Carathéodory's theorem shrinks every class to at most `d + 1`
points without losing the common point, and points of the curve beyond the last one, with weight
`0`, fill the coloring up to `(r - 1)(d + 1) + 1` points (`not_rel_of_card_lt`); a zero weight
contradicts the core.
-/

noncomputable section

open Finset Function

namespace TopComb

namespace StretchedTverberg

open OrdQTverberg

variable {r d : ℕ}

/-- **Core.** A proper coloring of `(r - 1)(d + 1) + 1` points of the stretched moment curve with
a nonnegative, nonzero Tverberg relation on the lifted points `2^(t·(d+2)^(e i))` is colorful, and
all its weights are nonzero. -/
theorem pos_colorful_of_relation (hr : 2 ≤ r) {e : Pt r d → ℕ} (he : StrictMono e)
    {c : Pt r d → Fin r} (hprop : ∀ m, #{i | c i = m} ≤ d + 1)
    {y : Pt r d → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : ∃ i, y i ≠ 0)
    (hrel : ∀ m m' : Fin r, ∀ t ≤ d,
      ∑ i with c i = m, y i * (2 : ℝ) ^ (t * (d + 2) ^ e i) =
        ∑ i with c i = m', y i * (2 : ℝ) ^ (t * (d + 2) ^ e i)) :
    (∀ i, y i ≠ 0) ∧ Colorful r d c := by
  set m0 := c 0
  set W : ℕ → ℝ := fun t => ∑ i with c i = m0, y i * su d e i t with hW
  have hsu0 : ∀ i, su d e i 0 = 1 := fun i => by simp [su]
  have hW0 : 0 < W 0 := by
    have h1 : ∑ i, y i = r * W 0 := by
      rw [← sum_fiberwise univ c y]
      have : ∀ m : Fin r, ∑ i with c i = m, y i = W 0 := fun m => by
        have := hrel m m0 0 (Nat.zero_le _)
        simpa [hW, hsu0] using this
      rw [sum_congr rfl fun m _ => this m, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : 0 < ∑ i, y i := by
      obtain ⟨i, hi⟩ := hy0
      exact sum_pos' (fun j _ => hy j) ⟨i, mem_univ _, lt_of_le_of_ne (hy i) (Ne.symm hi)⟩
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [h1] at h2
    exact pos_of_mul_pos_right h2 hr0.le
  set y' : Pt r d → ℝ := fun i => y i / W 0 with hy'
  obtain ⟨eqv⟩ : Nonempty (Cl r d ≃ Rw r d) := ⟨Fintype.equivOfCardEq (card_eq (by omega))⟩
  have hcr : ∀ l, (tvA c (su d e) eqv).cramer bvec (eqv (.inl l)) =
      (tvA c (su d e) eqv).det * y' l := by
    refine cramer_eq_det_mul eqv y' (fun t => W t / W 0) (div_self hW0.ne') (fun m t ht => ?_)
    have := hrel m m0 t ht
    simp only [hy', div_mul_eq_mul_div, ← sum_div]
    congr 1
  refine ⟨fun l h => ?_, ?_⟩
  · have := cramer_ne_zero hr he hprop eqv l
    simp only [hcr, hy', h, zero_div, mul_zero] at this
    exact this rfl
  · by_contra hc
    obtain ⟨a, b, hab⟩ := exists_cramer_mul_neg hr he hprop hc eqv
    rw [hcr, hcr] at hab
    have ha : 0 ≤ y' a := div_nonneg (hy a) hW0.le
    have hb : 0 ≤ y' b := div_nonneg (hy b) hW0.le
    nlinarith [sq_nonneg (tvA c (su d e) eqv).det, mul_nonneg ha hb]

/-- **Only colorful partitions are Tverberg partitions**, in terms of weights: a proper coloring
with a nonnegative, nonzero Tverberg relation on the lifted points of a subsequence of the
stretched moment curve is colorful. -/
theorem colorful_of_relation (hr : 2 ≤ r) {e : Pt r d → ℕ} (he : StrictMono e)
    {c : Pt r d → Fin r} (hprop : ∀ m, #{i | c i = m} ≤ d + 1)
    {y : Pt r d → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : ∃ i, y i ≠ 0)
    (hrel : ∀ m m' : Fin r, ∀ t ≤ d,
      ∑ i with c i = m, y i * (2 : ℝ) ^ (t * (d + 2) ^ e i) =
        ∑ i with c i = m', y i * (2 : ℝ) ^ (t * (d + 2) ^ e i)) :
    Colorful r d c :=
  (pos_colorful_of_relation hr he hprop hy hy0 hrel).2

/-! ### Relations on finite sets of positions -/

/-- Nonnegative weights on the positions `Q` of the curve, with total weight `1` on each class of
`col`, whose weighted class sums of the lifted points agree. -/
def Rel (r d : ℕ) (Q : Finset ℕ) (col : ℕ → Fin r) (y : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ m, ∑ i ∈ Q with col i = m, y i = 1) ∧
    ∀ m m' : Fin r, ∀ t ≤ d, ∑ i ∈ Q with col i = m, y i * (2 : ℝ) ^ (t * (d + 2) ^ i) =
      ∑ i ∈ Q with col i = m', y i * (2 : ℝ) ^ (t * (d + 2) ^ i)

theorem sum_filter_orderEmb {Q : Finset ℕ} {n : ℕ} (hQ : #Q = n) (col : ℕ → Fin r) (m : Fin r)
    (f : ℕ → ℝ) : ∑ i ∈ Q with col i = m, f i =
      ∑ k : Fin n with col (Q.orderEmbOfFin hQ k) = m, f (Q.orderEmbOfFin hQ k) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ Q hQ, filter_map, sum_map]
  rfl

theorem card_filter_orderEmb {Q : Finset ℕ} {n : ℕ} (hQ : #Q = n) (col : ℕ → Fin r)
    (m : Fin r) : #{k : Fin n | col (Q.orderEmbOfFin hQ k) = m} = #{i ∈ Q | col i = m} := by
  conv_rhs => rw [← map_orderEmbOfFin_univ Q hQ, filter_map, card_map]
  rfl

/-- A relation on exactly `(r - 1)(d + 1) + 1` positions of a proper coloring has no zero
weight, and the coloring is colorful. -/
theorem rel_full (hr : 2 ≤ r) {Q : Finset ℕ} {col : ℕ → Fin r} {y : ℕ → ℝ}
    (hQ : #Q = (r - 1) * (d + 1) + 1) (hprop : ∀ m, #{i ∈ Q | col i = m} ≤ d + 1)
    (h : Rel r d Q col y) :
    (∀ i ∈ Q, y i ≠ 0) ∧ Colorful r d fun k => col (Q.orderEmbOfFin hQ k) := by
  set E := Q.orderEmbOfFin hQ
  have he : StrictMono fun k : Pt r d => (E k : ℕ) := E.strictMono
  have hy0 : ∃ k : Pt r d, y (E k) ≠ 0 := by
    have := h.2.1 ⟨0, by omega⟩
    rw [sum_filter_orderEmb hQ] at this
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (by rw [this]; exact one_ne_zero)
    exact ⟨k, hk⟩
  obtain ⟨h1, h2⟩ := pos_colorful_of_relation hr he (c := fun k => col (E k))
    (y := fun k => y (E k))
    (fun m => by rw [card_filter_orderEmb hQ]; exact hprop m) (fun k => h.1 _) hy0
    (fun m m' t ht => by
      have := h.2.2 m m' t ht
      rwa [sum_filter_orderEmb hQ, sum_filter_orderEmb hQ] at this)
  refine ⟨fun i hi => ?_, h2⟩
  rw [← map_orderEmbOfFin_univ Q hQ, mem_map] at hi
  obtain ⟨k, -, rfl⟩ := hi
  exact h1 k

/-- **Padding.** Fewer than `(r - 1)(d + 1) + 1` positions with classes of at most `d + 1`
elements carry no relation: adding positions beyond the last one, with weight `0`, would give a
relation on `(r - 1)(d + 1) + 1` positions with a zero weight. -/
theorem not_rel_of_card_lt (hr : 2 ≤ r) : ∀ (k : ℕ) (Q : Finset ℕ) (col : ℕ → Fin r)
    (y : ℕ → ℝ), #Q + k = (r - 1) * (d + 1) + 1 → (∀ m, #{i ∈ Q | col i = m} ≤ d + 1) →
      Rel r d Q col y → (0 < k ∨ ∃ i ∈ Q, y i = 0) → False := by
  intro k
  induction k with
  | zero =>
    intro Q col y hQ hprop h hz
    rcases hz with hz | ⟨i, hi, hz⟩
    · omega
    · exact (rel_full hr (by omega) hprop h).1 i hi hz
  | succ k ih =>
    intro Q col y hQ hprop h _
    obtain ⟨m, hm⟩ : ∃ m, #{i ∈ Q | col i = m} ≤ d := by
      by_contra hall
      push Not at hall
      have h1 : #Q = ∑ m, #{i ∈ Q | col i = m} :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      have h2 : ∑ m : Fin r, (d + 1) ≤ ∑ m, #{i ∈ Q | col i = m} := sum_le_sum fun m _ => hall m
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.succ_mul] at hQ h2
      omega
    set q := Q.sup id + 1 with hq
    have hqQ : q ∉ Q := fun hq' => by
      have := le_sup (f := id) hq'
      simp only [id] at this
      omega
    set col' := Function.update col q m
    set y' := Function.update y q 0
    have hcol : ∀ i ∈ Q, col' i = col i := fun i hi =>
      Function.update_of_ne (fun h : i = q => hqQ (h ▸ hi)) _ _
    have hy : ∀ i ∈ Q, y' i = y i := fun i hi =>
      Function.update_of_ne (fun h : i = q => hqQ (h ▸ hi)) _ _
    have hyq : y' q = 0 := Function.update_self _ _ _
    have hfilt : ∀ m', {i ∈ insert q Q | col' i = m'} =
        if m = m' then insert q {i ∈ Q | col i = m'} else {i ∈ Q | col i = m'} := by
      intro m'
      rw [filter_insert]
      have hfq : col' q = m := Function.update_self _ _ _
      have : {i ∈ Q | col' i = m'} = {i ∈ Q | col i = m'} :=
        filter_congr fun i hi => by rw [hcol i hi]
      rw [this, hfq]
    have hsum : ∀ m' (g : ℕ → ℝ), ∑ i ∈ insert q Q with col' i = m', y' i * g i =
        ∑ i ∈ Q with col i = m', y i * g i := by
      intro m' g
      rw [hfilt]
      split_ifs
      · rw [sum_insert (by simp [hqQ]), hyq, zero_mul, zero_add]
        exact sum_congr rfl fun i hi => by rw [hy i (mem_filter.1 hi).1]
      · exact sum_congr rfl fun i hi => by rw [hy i (mem_filter.1 hi).1]
    refine ih (insert q Q) col' y' (by rw [card_insert_of_notMem hqQ]; omega) (fun m' => ?_)
      ⟨fun i => ?_, fun m' => ?_, fun m' m'' t ht => ?_⟩ (Or.inr ⟨q, mem_insert_self _ _, ?_⟩)
    · rw [hfilt]
      split_ifs with h'
      · subst h'
        rw [card_insert_of_notMem (by simp [hqQ])]
        omega
      · exact hprop m'
    · by_cases hi : i = q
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

/-- **Carathéodory.** A point of the convex hull of the points `P` of the curve lies in the convex
hull of at most `d + 1` of them. -/
theorem exists_small_subset {P : Finset ℕ} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (stretchedSeq d '' ↑P)) :
    ∃ B ⊆ P, #B ≤ d + 1 ∧ p ∈ convexHull ℝ (stretchedSeq d '' ↑B) := by
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨t, ht, hai, hpt⟩ := hp
  have hcard : #t ≤ d + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Fin d → ℝ)))
    rw [Module.finrank_fin_fun] at h2
    rw [Fintype.card_coe] at h1
    omega
  set sel : (Fin d → ℝ) → ℕ := fun x =>
    if h : ∃ i ∈ P, stretchedSeq d i = x then h.choose else 0 with hsel
  have hsel_spec : ∀ x ∈ t, sel x ∈ P ∧ stretchedSeq d (sel x) = x := fun x hx => by
    have h : ∃ i ∈ P, stretchedSeq d i = x := by
      obtain ⟨i, hi, hix⟩ := ht hx
      exact ⟨i, hi, hix⟩
    simp only [hsel, dite_eq_left h]
    exact h.choose_spec
  refine ⟨t.image sel, fun i hi => ?_, card_image_le.trans hcard, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    exact (hsel_spec x hx).1
  · have : stretchedSeq d '' ↑(t.image sel) = ↑t := by
      ext x
      simp only [coe_image, Set.mem_image, mem_coe]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [(hsel_spec y hy).2]
        exact hy
      · intro hx
        exact ⟨sel x, ⟨x, hx, rfl⟩, (hsel_spec x hx).2⟩
    rw [this]
    exact hpt

/-- Weights for a point of the convex hull of the points `B` of the curve. -/
theorem exists_weights {B : Finset ℕ} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (stretchedSeq d '' ↑B)) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i ∈ B, w i = 1 ∧
      ∀ s, ∑ i ∈ B, w i * stretchedSeq d i s = p s := by
  have himg : (fun i : B => stretchedSeq d i) '' Set.univ = stretchedSeq d '' ↑B := by
    ext x
    simp
  rw [← himg, mem_convexHull_image_iff] at hp
  obtain ⟨W, hW0, -, hW1, hWp⟩ := hp
  refine ⟨fun i => if h : i ∈ B then W ⟨i, h⟩ else 0, fun i => ?_, ?_, fun s => ?_⟩
  · dsimp only
    split_ifs
    · exact hW0 _
    · exact le_rfl
  · rw [← sum_coe_sort B]
    simpa using hW1
  · rw [← sum_coe_sort B]
    have := congrFun hWp s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa using this

theorem stretchedSeq_apply {i t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ d) :
    stretchedSeq d i ⟨t - 1, by omega⟩ = (2 : ℝ) ^ (t * (d + 2) ^ i) := by
  simp only [stretchedSeq]
  congr 2
  omega

/-- **Common points of the hulls.** If the convex hulls of the classes of `col` on the points `P`
of the curve share a point, then `P` has at least `(r - 1)(d + 1) + 1` points, and if it has
exactly that many, the coloring is colorful. -/
theorem card_le_and_colorful (hr : 2 ≤ r) (P : Finset ℕ) (col : ℕ → Fin r) (p : Fin d → ℝ)
    (hp : ∀ m, p ∈ convexHull ℝ (stretchedSeq d '' ↑{i ∈ P | col i = m})) :
    (r - 1) * (d + 1) + 1 ≤ #P ∧
      ∀ hP : #P = (r - 1) * (d + 1) + 1, Colorful r d fun k => col (P.orderEmbOfFin hP k) := by
  choose B hBP hBcard hBp using fun m => exists_small_subset (hp m)
  choose w hw0 hw1 hwp using fun m => exists_weights (hBp m)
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
  have hrel : Rel r d Q col y := by
    refine ⟨fun i => hw0 _ i, fun m => ?_, fun m m' t ht => ?_⟩
    · have := hsumB m fun _ => 1
      simp only [mul_one] at this
      rw [this, hw1]
    · rw [hsumB, hsumB]
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · simp [hw1]
      · have h1 : ∀ m'', ∑ i ∈ B m'', w m'' i * (2 : ℝ) ^ (t * (d + 2) ^ i) =
            p ⟨t - 1, by omega⟩ := fun m'' => by
          rw [← hwp m'' ⟨t - 1, by omega⟩]
          exact sum_congr rfl fun i _ => by rw [stretchedSeq_apply ht1 ht]
        rw [h1, h1]
  have hprop : ∀ m, #{i ∈ Q | col i = m} ≤ d + 1 := fun m => by rw [hQm]; exact hBcard m
  have hQP : Q ⊆ P := filter_subset _ _
  have hcardQ : (r - 1) * (d + 1) + 1 ≤ #Q := by
    by_contra h
    exact not_rel_of_card_lt hr ((r - 1) * (d + 1) + 1 - #Q) Q col y (by omega) hprop hrel
      (Or.inl (by omega))
  refine ⟨hcardQ.trans (card_le_card hQP), fun hP => ?_⟩
  have hQeq : Q = P := eq_of_subset_of_card_le hQP (by omega)
  have hQcard : #Q = (r - 1) * (d + 1) + 1 := by rw [hQeq]; exact hP
  have := (rel_full hr hQcard hprop hrel).2
  have hE : Q.orderEmbOfFin hQcard = P.orderEmbOfFin hP :=
    orderEmbOfFin_unique' hP fun x => hQP (orderEmbOfFin_mem Q hQcard x)
  rwa [hE] at this

end StretchedTverberg

open StretchedTverberg

/-- The positions of a subsequence, and its coloring as a coloring of positions. -/
theorem occurs_iff_positions {r d N n : ℕ} (hr : 1 ≤ r) (c : Fin n → Fin r) :
    Occurs c (stretchedPts d N) → ∃ (P : Finset ℕ) (col : ℕ → Fin r) (p : Fin d → ℝ),
      #P = n ∧ (∀ m, p ∈ convexHull ℝ (stretchedSeq d '' ↑{i ∈ P | col i = m})) ∧
      ∀ hP : #P = n, (fun k => col (P.orderEmbOfFin hP k)) = c := by
  rintro ⟨E, p, hp⟩
  set P : Finset ℕ := univ.image fun k => (E k : ℕ) with hPdef
  have hinj : Injective fun k => (E k : ℕ) := fun k k' h => E.injective (Fin.ext h)
  set col : ℕ → Fin r := fun i =>
    if h : ∃ k, (E k : ℕ) = i then c h.choose else ⟨0, by omega⟩ with hcol
  have hcolE : ∀ k, col (E k) = c k := fun k => by
    have h : ∃ k', (E k' : ℕ) = E k := ⟨k, rfl⟩
    simp only [hcol, dite_eq_left h]
    rw [hinj h.choose_spec]
  have hPcard : #P = n := by rw [hPdef, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  refine ⟨P, col, p, hPcard, fun m => ?_, fun hP => ?_⟩
  · have : (stretchedPts d N ∘ E) '' {k | c k = m} = stretchedSeq d '' ↑{i ∈ P | col i = m} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, coe_filter, hPdef,
        mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨E k, ⟨⟨k, rfl⟩, by rw [hcolE, hk]⟩, rfl⟩
      · rintro ⟨_, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
        exact ⟨k, by rw [← hcolE]; exact hk, rfl⟩
    rw [← this]
    exact hp m
  · have hE : P.orderEmbOfFin hP = E.trans (Fin.valOrderEmb N) :=
      (orderEmbOfFin_unique' hP fun k => by
        simp only [RelEmbedding.coe_trans, Function.comp_apply, hPdef, mem_image, mem_univ,
          true_and]
        exact ⟨k, rfl⟩).symm
    funext k
    rw [hE]
    exact hcolE k

/-- **Fewer points are never a Tverberg partition**: no `r` disjoint classes of fewer than
`(r - 1)(d + 1) + 1` points of the stretched moment curve have intersecting convex hulls (the
lower bound used in the proof of Theorem 5.1 of arXiv:1712.03456 and after Lemma 3.2 of
arXiv:1710.09434). -/
theorem not_occurs_stretchedPts_of_lt {r d N n : ℕ} (hr : 1 ≤ r)
    (hn : n < (r - 1) * (d + 1) + 1) (c : Fin n → Fin r) : ¬ Occurs c (stretchedPts d N) := by
  intro h
  rcases Nat.lt_or_ge r 2 with h1 | h2
  · obtain rfl : r = 1 := by omega
    obtain rfl : n = 0 := by simp at hn; exact hn
    obtain ⟨E, p, hp⟩ := h
    have := hp 0
    rw [Set.eq_empty_of_isEmpty {k : Fin 0 | c k = 0}, Set.image_empty, convexHull_empty] at this
    exact this
  · obtain ⟨P, col, p, hP, hp, -⟩ := occurs_iff_positions hr c h
    have := (card_le_and_colorful h2 P col p hp).1
    omega

/-- **Only colorful partitions are Tverberg partitions** of the stretched moment curve: if the
convex hulls of the classes of `c` on some `(r - 1)(d + 1) + 1` points of `stretchedPts d N`
share a point, `c` is colorful (for this explicit sequence, the half of Theorem 1.6 of
arXiv:1805.07197 that excludes the partitions that are not colorful). -/
theorem colorful_of_occurs_stretchedPts {r d N : ℕ} {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (h : Occurs c (stretchedPts d N)) : Colorful r d c := by
  rcases Nat.lt_or_ge r 2 with h1 | h2
  · rcases Nat.lt_or_ge r 1 with h0 | h0
    · obtain rfl : r = 0 := by omega
      exact (c 0).elim0
    · obtain rfl : r = 1 := by omega
      intro k
      exact ⟨fun j j' _ => Subsingleton.elim j j', fun m => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨P, col, p, hP, hp, hc⟩ := occurs_iff_positions (by omega) c h
    have := (card_le_and_colorful h2 P col p hp).2 hP
    rwa [hc hP] at this

/-- **The Tverberg partitions of the stretched moment curve are exactly the colorful ones**: the
form of Lemma 3.2 of arXiv:1710.09434 (Bukh–Loh–Nivasch, arXiv:1611.01078), here for the
explicit sequence `stretchedSeq` and every `r`. -/
theorem occurs_stretchedPts_iff {r d N : ℕ} (hr : 1 ≤ r) (hN : (r - 1) * (d + 1) + 1 ≤ N)
    (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) :
    Occurs c (stretchedPts d N) ↔ Colorful r d c :=
  ⟨colorful_of_occurs_stretchedPts, occurs_stretchedPts_of_colorful hr hN⟩

end TopComb

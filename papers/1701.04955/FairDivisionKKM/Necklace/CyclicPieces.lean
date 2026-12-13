module

public import FairDivisionKKM.Necklace.Binary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Cyclic splittings of an interval along two polynomials

For Theorem 2.4 of arXiv:1701.04955, two hyperplanes cut the moment curve at the roots of two
polynomials `P 0` and `P 1`. This file cuts an interval `[u, ω]` at these roots, once at a root of
one of the polynomials and twice, with an empty piece in between, at a common root
(`pieceList`). Each nonempty piece goes to the thief `lab P` of the sign pattern of the two
polynomials on it, where the patterns `(+,+), (-,+), (-,-), (+,-)` are the thieves `0, 1, 2, 3`.
Two consecutive nonempty pieces meet at a root of only one polynomial, so their patterns agree
in the other sign and their thieves are not opposite (`isChain_pieceList`). The pieces of a thief
`j` cover, up to finitely many points, the parameters with sign pattern `j`
(`msh_pieceList`).

`list_cutSeq` turns a list of pieces into a cut sequence of `[0, 1]`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial

namespace FairDivisionKKM

open Pieces

/-! ### From a list of pieces to a cut sequence -/

/-- A list of `s + 1` pieces tiling `[0, K]` gives a cut sequence of `[0, 1]` with `s` cuts; a
condition `Q` on the owners of consecutive nonempty pieces carries over. -/
theorem list_cutSeq {r s : ℕ} {K : ℝ} (hK : 0 < K) {L : List (Piece (Fin r))} (hL : Tiles 0 K L)
    (hlen : L.length = s + 1) (Q : Fin r → Fin r → Prop)
    (hch : L.IsChain fun p p' ↦ p.lo < p.hi → p'.lo < p'.hi → Q p.owner p'.owner) :
    ∃ t : Fin (s + 2) → ℝ, TopComb.Necklace.IsCutSeq t ∧ ∃ T : Fin (s + 1) → Fin r,
      (∀ i : Fin s, PieceNonempty t i.castSucc → PieceNonempty t i.succ →
        Q (T i.castSucc) (T i.succ)) ∧
      ∀ (G : ℝ → ℝ) j, TopComb.Necklace.classIncr G t T j = share (fun y ↦ G (y / K)) L j := by
  have hlo : ∀ (p : ℕ) (hp : p < L.length), cutPos K L p = (L[p]'hp).lo := fun p hp ↦ by
    simp [cutPos, hp]
  refine ⟨fun i ↦ cutPos K L i / K, ⟨?_, ?_, ?_⟩, fun p ↦ (L[(p : ℕ)]'(by omega)).owner, ?_, ?_⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right (hL.cutPos_mono (Fin.le_def.mp hij)) hK.le
  · simp [hL.cutPos_zero]
  · simp only [Fin.val_last]
    rw [show s + 1 = L.length by omega, cutPos_length]
    field_simp
  · intro i hne1 hne2
    have hi : (i : ℕ) + 1 < L.length := by omega
    have hc := List.isChain_iff_getElem.mp hch i hi
    simp only [PieceNonempty, Fin.val_castSucc, Fin.val_succ] at hne1 hne2
    rw [div_lt_div_iff_of_pos_right hK] at hne1 hne2
    rw [hlo _ (by omega), ← hL.getElem_hi _ (by omega)] at hne1
    rw [hlo _ hi, ← hL.getElem_hi _ hi] at hne2
    exact hc hne1 hne2
  · intro G j
    unfold TopComb.Necklace.classIncr share
    rw [Finset.sum_filter, list_sum_map_eq L _ hlen]
    refine sum_congr rfl (fun p _ ↦ ?_)
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hp := p.isLt
    rw [hlo p (by omega), ← hL.getElem_hi p (by omega)]

/-! ### Sign patterns of two polynomials -/

/-- The thief of a sign pattern: `(+,+), (-,+), (-,-), (+,-)` are `0, 1, 2, 3`, so that opposite
patterns are opposite thieves. -/
def code : Bool → Bool → Fin 4
  | true, true => 0
  | false, true => 1
  | false, false => 2
  | true, false => 3

theorem code_ne {a b a' b' : Bool} (h : a = a' ∨ b = b') : code a' b' ≠ code a b + 2 := by
  revert h
  cases a <;> cases b <;> cases a' <;> cases b' <;> decide

/-- The thief of the sign pattern of `P 0` and `P 1` at `t`. -/
def lab (P : Fin 2 → ℝ[X]) (t : ℝ) : Fin 4 :=
  code (decide (0 < (P 0).eval t)) (decide (0 < (P 1).eval t))

/-- The parameters with sign pattern `j`, off the roots. -/
def signSet (P : Fin 2 → ℝ[X]) (j : Fin 4) : Set ℝ :=
  {t | (P 0).eval t ≠ 0 ∧ (P 1).eval t ≠ 0 ∧ lab P t = j}

theorem pos_iff_of_no_root (P : ℝ[X]) {s t : ℝ} (hst : s ≤ t)
    (h : ∀ z ∈ Set.Icc s t, P.eval z ≠ 0) : 0 < P.eval s ↔ 0 < P.eval t := by
  have hs := h s ⟨le_rfl, hst⟩
  have ht := h t ⟨hst, le_rfl⟩
  have hc : ContinuousOn (fun z ↦ P.eval z) (Set.Icc s t) := P.continuous.continuousOn
  constructor
  · intro hps
    by_contra hpt
    have hpt' : P.eval t < 0 := lt_of_le_of_ne (not_lt.mp hpt) ht
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hst hc ⟨hpt'.le, hps.le⟩
    exact h z hz hz0
  · intro hpt
    by_contra hps
    have hps' : P.eval s < 0 := lt_of_le_of_ne (not_lt.mp hps) hs
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hst hc ⟨hps'.le, hpt.le⟩
    exact h z hz hz0

theorem decide_eq_of_no_root (P : ℝ[X]) {s t : ℝ}
    (h : ∀ z ∈ Set.Icc (min s t) (max s t), P.eval z ≠ 0) :
    decide (0 < P.eval s) = decide (0 < P.eval t) := by
  rw [decide_eq_decide]
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst, max_eq_right hst] at h
    exact pos_iff_of_no_root P hst h
  · rw [min_eq_right hst, max_eq_left hst] at h
    exact (pos_iff_of_no_root P hst h).symm

/-- On an open interval without roots, the sign pattern is that of the midpoint. -/
theorem lab_eq_of_no_root {P : Fin 2 → ℝ[X]} {u v t : ℝ}
    (h : ∀ i, ∀ z ∈ Set.Ioo u v, (P i).eval z ≠ 0) (ht : t ∈ Set.Ioo u v) :
    lab P t = lab P ((u + v) / 2) := by
  have hm : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hsub : Set.Icc (min t ((u + v) / 2)) (max t ((u + v) / 2)) ⊆ Set.Ioo u v := by
    intro z hz
    exact ⟨lt_of_lt_of_le (lt_min ht.1 hm.1) hz.1, lt_of_le_of_lt hz.2 (max_lt ht.2 hm.2)⟩
  unfold lab
  rw [decide_eq_of_no_root (P 0) fun z hz ↦ h 0 z (hsub hz),
    decide_eq_of_no_root (P 1) fun z hz ↦ h 1 z (hsub hz)]

/-- On an open interval without roots, the parameters of pattern `j` are all or none. -/
theorem inter_signSet_of_no_root {P : Fin 2 → ℝ[X]} {u v : ℝ}
    (h : ∀ i, ∀ z ∈ Set.Ioo u v, (P i).eval z ≠ 0) (j : Fin 4) :
    Set.Ioo u v ∩ signSet P j = if lab P ((u + v) / 2) = j then Set.Ioo u v else ∅ := by
  ext t
  simp only [Set.mem_inter_iff, signSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, -, -, hl⟩
    rw [lab_eq_of_no_root h ht] at hl
    simp [hl, ht]
  · intro hmem
    split_ifs at hmem with hl
    · exact ⟨hmem, h 0 t hmem, h 1 t hmem, (lab_eq_of_no_root h hmem).trans hl⟩
    · exact hmem.elim

/-! ### The pieces -/

/-- A common root of the two polynomials. -/
def Both (P : Fin 2 → ℝ[X]) (r : ℝ) : Prop := (P 0).eval r = 0 ∧ (P 1).eval r = 0

instance (P : Fin 2 → ℝ[X]) (r : ℝ) : Decidable (Both P r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The pieces of `[u, ω]` cut at the points `rs`, with an empty piece at each common root. -/
def pieceList (P : Fin 2 → ℝ[X]) (ω : ℝ) : ℝ → List ℝ → List (Piece (Fin 4))
  | u, [] => [⟨u, ω, lab P ((u + ω) / 2)⟩]
  | u, r :: rs => ⟨u, r, lab P ((u + r) / 2)⟩ ::
      ((if Both P r then [⟨r, r, 0⟩] else []) ++ pieceList P ω r rs)

/-- The cut points `rs` increase from `u`, stay below `ω`, and contain every root in `(u, ω)`. -/
def GoodCuts (P : Fin 2 → ℝ[X]) (ω u : ℝ) (rs : List ℝ) : Prop :=
  (u :: rs).Pairwise (· < ·) ∧ u < ω ∧ (∀ r ∈ rs, r < ω) ∧
    ∀ z, u < z → z < ω → ((P 0).eval z = 0 ∨ (P 1).eval z = 0) → z ∈ rs

theorem GoodCuts.tail {P : Fin 2 → ℝ[X]} {ω u r : ℝ} {rs : List ℝ}
    (h : GoodCuts P ω u (r :: rs)) : GoodCuts P ω r rs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr : u < r := List.rel_of_pairwise_cons h1 (by simp)
  have h1' := (List.pairwise_cons.mp h1).2
  refine ⟨h1', h3 r (by simp), fun x hx ↦ h3 x (by simp [hx]), fun z hz hzω hz0 ↦ ?_⟩
  rcases List.mem_cons.mp (h4 z (hr.trans hz) hzω hz0) with rfl | hmem
  · exact absurd hz (lt_irrefl _)
  · exact hmem

/-- No root lies strictly between `u` and the first cut. -/
theorem GoodCuts.no_root {P : Fin 2 → ℝ[X]} {ω u : ℝ} {rs : List ℝ} (h : GoodCuts P ω u rs) :
    ∀ i, ∀ z ∈ Set.Ioo u (rs.headD ω), (P i).eval z ≠ 0 := by
  obtain ⟨h1, -, h3, h4⟩ := h
  intro i z hz hz0
  have hzω : z < ω := by
    cases rs with
    | nil => exact hz.2
    | cons r rs => exact hz.2.trans (h3 r (by simp))
  have hmem := h4 z hz.1 hzω (by fin_cases i <;> simp_all)
  cases rs with
  | nil => simp at hmem
  | cons r rs =>
    simp only [List.headD_cons] at hz
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact lt_irrefl _ hz.2
    · have := List.rel_of_pairwise_cons (List.pairwise_cons.mp h1).2 hmem
      exact lt_asymm hz.2 this

theorem GoodCuts.lt_headD {P : Fin 2 → ℝ[X]} {ω u : ℝ} {rs : List ℝ} (h : GoodCuts P ω u rs) :
    u < rs.headD ω := by
  cases rs with
  | nil => exact h.2.1
  | cons r rs => exact List.rel_of_pairwise_cons h.1 (by simp)

theorem pieceList_eq_cons (P : Fin 2 → ℝ[X]) (ω u : ℝ) (rs : List ℝ) :
    ∃ tl, pieceList P ω u rs = ⟨u, rs.headD ω, lab P ((u + rs.headD ω) / 2)⟩ :: tl := by
  cases rs with
  | nil => exact ⟨[], rfl⟩
  | cons r rs => exact ⟨_, rfl⟩

theorem tiles_pieceList {P : Fin 2 → ℝ[X]} {ω : ℝ} :
    ∀ {u : ℝ} {rs : List ℝ}, GoodCuts P ω u rs → Tiles u ω (pieceList P ω u rs)
  | u, [], h => by simp [pieceList, Tiles, h.2.1.le]
  | u, r :: rs, h => by
    have hur : u < r := h.lt_headD
    have ih := tiles_pieceList h.tail
    simp only [pieceList, Tiles, true_and]
    refine ⟨hur.le, ?_⟩
    split_ifs
    · simpa [Tiles] using ih
    · simpa using ih

/-- Consecutive nonempty pieces do not go to opposite thieves. -/
def CycOK (p p' : Piece (Fin 4)) : Prop :=
  p.lo < p.hi → p'.lo < p'.hi → p'.owner ≠ p.owner + 2

theorem isChain_pieceList {P : Fin 2 → ℝ[X]} {ω : ℝ} :
    ∀ {u : ℝ} {rs : List ℝ}, GoodCuts P ω u rs → (pieceList P ω u rs).IsChain CycOK
  | u, [], _ => by simp [pieceList]
  | u, r :: rs, h => by
    have ih := isChain_pieceList h.tail
    obtain ⟨tl, htl⟩ := pieceList_eq_cons P ω r rs
    simp only [pieceList]
    split_ifs with hb
    · rw [List.cons_append, List.nil_append, List.isChain_cons_cons]
      refine ⟨fun _ h' ↦ absurd h' (lt_irrefl _), ?_⟩
      rw [htl] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨fun h' ↦ absurd h' (lt_irrefl _), ih⟩
    · rw [List.nil_append]
      rw [htl] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨fun _ _ ↦ ?_, ih⟩
      -- `r` is a root of only one polynomial; the other one keeps its sign on `(u, next)`
      have hur : u < r := h.lt_headD
      have hnext : r < rs.headD ω := h.tail.lt_headD
      have hno1 := h.no_root
      have hno2 := h.tail.no_root
      simp only [List.headD_cons] at hno1
      have hsame : ∀ i, (P i).eval r ≠ 0 →
          decide (0 < (P i).eval ((u + r) / 2)) =
            decide (0 < (P i).eval ((r + rs.headD ω) / 2)) := by
        intro i hri
        apply decide_eq_of_no_root
        intro z hz
        have hz1 : u < z := lt_of_lt_of_le (lt_min (by linarith) (by linarith)) hz.1
        have hz2 : z < rs.headD ω := lt_of_le_of_lt hz.2 (max_lt (by linarith) (by linarith))
        rcases lt_trichotomy z r with hzr | rfl | hzr
        · exact hno1 i z ⟨hz1, hzr⟩
        · exact hri
        · exact hno2 i z ⟨hzr, hz2⟩
      unfold lab
      unfold Both at hb
      by_cases h0 : (P 0).eval r = 0
      · exact code_ne (Or.inr (hsame 1 fun h1 ↦ hb ⟨h0, h1⟩))
      · exact code_ne (Or.inl (hsame 0 h0))

theorem length_pieceList (P : Fin 2 → ℝ[X]) (ω : ℝ) :
    ∀ (u : ℝ) (rs : List ℝ),
      (pieceList P ω u rs).length = rs.length + 1 + rs.countP (fun r ↦ decide (Both P r))
  | u, [] => by simp [pieceList]
  | u, r :: rs => by
    by_cases hb : Both P r <;>
      simp [hb, pieceList, length_pieceList P ω r rs] <;> omega

/-! ### Measures of the pieces of a thief -/

/-- The Lebesgue measure of the part of `A` in the pieces of thief `j`. -/
def msh (A : Set ℝ) (L : List (Piece (Fin 4))) (j : Fin 4) : ENNReal :=
  (L.map fun p ↦ if p.owner = j then volume (A ∩ Set.Icc p.lo p.hi) else 0).sum

theorem msh_nil (A : Set ℝ) (j : Fin 4) : msh A [] j = 0 := rfl

theorem msh_cons (A : Set ℝ) (p : Piece (Fin 4)) (L : List (Piece (Fin 4))) (j : Fin 4) :
    msh A (p :: L) j = (if p.owner = j then volume (A ∩ Set.Icc p.lo p.hi) else 0) + msh A L j := by
  simp [msh]

theorem msh_append (A : Set ℝ) (L₁ L₂ : List (Piece (Fin 4))) (j : Fin 4) :
    msh A (L₁ ++ L₂) j = msh A L₁ j + msh A L₂ j := by
  simp [msh]

theorem msh_point (A : Set ℝ) (r : ℝ) (o j : Fin 4) : msh A [⟨r, r, o⟩] j = 0 := by
  simp only [msh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Set.Icc_self]
  split_ifs
  · exact measure_mono_null Set.inter_subset_right (Real.volume_singleton)
  · rfl

/-- The measure of the pattern-`j` part of `A ∩ [u, v]` for an interval without roots. -/
theorem volume_signSet_piece {P : Fin 2 → ℝ[X]} {u v : ℝ} (A : Set ℝ)
    (h : ∀ i, ∀ z ∈ Set.Ioo u v, (P i).eval z ≠ 0) (j : Fin 4) :
    volume (A ∩ Set.Icc u v ∩ signSet P j) =
      if lab P ((u + v) / 2) = j then volume (A ∩ Set.Icc u v) else 0 := by
  have hae : A ∩ Set.Icc u v ∩ signSet P j =ᵐ[volume] A ∩ (Set.Ioo u v ∩ signSet P j) := by
    rw [← Set.inter_assoc]
    exact ae_eq_set_inter (ae_eq_set_inter (Filter.EventuallyEqSet.rfl) Ioo_ae_eq_Icc.symm)
      Filter.EventuallyEqSet.rfl
  rw [measure_congr hae, inter_signSet_of_no_root h j]
  split_ifs
  · exact measure_congr (ae_eq_set_inter (Filter.EventuallyEqSet.rfl) Ioo_ae_eq_Icc)
  · simp

/-- Splitting at an interior point `r`. -/
theorem volume_split {u r ω : ℝ} (hur : u ≤ r) (hrω : r ≤ ω) (A X : Set ℝ)
    (hX : MeasurableSet (A ∩ Set.Icc u r ∩ X)) :
    volume (A ∩ Set.Icc u ω ∩ X) = volume (A ∩ Set.Icc u r ∩ X) + volume (A ∩ Set.Icc r ω ∩ X) := by
  have hunion : A ∩ Set.Icc u ω ∩ X =
      (A ∩ Set.Icc u r ∩ X) ∪ (A ∩ Set.Ioc r ω ∩ X) := by
    rw [← Set.Icc_union_Ioc_eq_Icc hur hrω]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have hdisj : Disjoint (A ∩ Set.Icc u r ∩ X) (A ∩ Set.Ioc r ω ∩ X) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    exact lt_irrefl _ (lt_of_le_of_lt h1.1.2.2 h2.1.2.1)
  rw [hunion, measure_union' hdisj hX]
  congr 1
  exact measure_congr (ae_eq_set_inter (ae_eq_set_inter (Filter.EventuallyEqSet.rfl) Ioc_ae_eq_Icc)
    Filter.EventuallyEqSet.rfl)

/-- The signs of `P 0` and `P 1` in the pattern of thief `j`. -/
def sgn0 : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The signs of `P 1` in the pattern of thief `j`. -/
def sgn1 : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem signSet_eq (P : Fin 2 → ℝ[X]) (j : Fin 4) :
    signSet P j = {t | 0 < sgn0 j * (P 0).eval t ∧ 0 < sgn1 j * (P 1).eval t} := by
  ext t
  simp only [signSet, Set.mem_ofPred_eq, lab]
  generalize (P 0).eval t = a
  generalize (P 1).eval t = b
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl <;>
    simp_all [code, sgn0, sgn1, ne_of_lt, ne_of_gt, not_lt_of_gt]

theorem measurableSet_signSet (P : Fin 2 → ℝ[X]) (j : Fin 4) : MeasurableSet (signSet P j) := by
  rw [signSet_eq]
  exact (isOpen_lt continuous_const (continuous_const.mul (P 0).continuous)).inter
    (isOpen_lt continuous_const (continuous_const.mul (P 1).continuous)) |>.measurableSet

theorem msh_pieceList {P : Fin 2 → ℝ[X]} {ω : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (j : Fin 4) :
    ∀ {u : ℝ} {rs : List ℝ}, GoodCuts P ω u rs →
      msh A (pieceList P ω u rs) j = volume (A ∩ Set.Icc u ω ∩ signSet P j)
  | u, [], h => by
    simp only [pieceList, msh_cons, msh_nil, add_zero]
    rw [volume_signSet_piece A (fun i z hz ↦ h.no_root i z (by simpa using hz)) j]
  | u, r :: rs, h => by
    have hur : u < r := h.lt_headD
    have hrω : r < ω := h.2.2.1 r (by simp)
    have ih := msh_pieceList hA j h.tail
    have hE : msh A (if Both P r then [⟨r, r, 0⟩] else []) j = 0 := by
      split_ifs
      · exact msh_point A r 0 j
      · rfl
    simp only [pieceList, msh_cons, msh_append, ih, hE, zero_add]
    have hno : ∀ i, ∀ z ∈ Set.Ioo u r, (P i).eval z ≠ 0 := fun i z hz ↦
      h.no_root i z (by simpa using hz)
    rw [volume_split hur.le hrω.le A (signSet P j)
      ((hA.inter measurableSet_Icc).inter (measurableSet_signSet P j)),
      volume_signSet_piece A hno j]

end FairDivisionKKM

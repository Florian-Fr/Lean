import SphericalRips.RipsMWDescent
import TopComb.Homotopy.CofibrationGluing

/-!
# Gap criterion, II: labeled non-merging law spaces and the support filtration

Non-merging law spaces for the gap criterion, in their *labeled* form: no quotient by `S_N` is
needed, because the comparison with `|VR|` only uses finitely many fixed vertices at a time.

For `N` labels, a point of `Amb n N` is a pair `(x, w)` of a tuple of points of `ℝ^{n+1}` and a
weight vector. The *piece* `Piece n N t S` (`S` a set of labels) consists of the unit tuples `x`
whose labels in `S` are pairwise at inner product at least `cos t` (diameter at most `t` on `S`)
and the probability vectors `w` supported in `S`; positions outside `S` are free. Equal positions
are never merged. The labeled law space at level `t` is the union `Lab n N t` of all pieces, i.e.
the pairs whose *support* has diameter at most `t`.

* `ndrBdry`: the zero-weight stratum `Bdry n N t S` of a piece is a cofibration in it, by the
  radial collar of the face `Δ_S` about its barycentre (the `Δ`-collar).
* `isHomotopyEquivOn_piece`: if no `|S|`-label stationary value lies in `[a, t]`, the inclusions
  `Piece a S ⊆ Piece t S` and `Bdry a S ⊆ Bdry t S` are homotopy equivalences, by the descent
  deformation of `RipsMWDescent` acting on the labels of `S` (`exists_descentDeformation`).
* `isHomotopyEquivOn_uPiece`: the gluing induction over a downward closed family of supports, by
  the library gluing lemma for closed pieces (`TopComb.IsHomotopyEquivOn.union`).
* `exists_homotopyEquiv_lab`: `Lab n N a ↪ Lab n N t` is a homotopy equivalence when no
  `k`-label stationary value, `k ≤ N`, lies in `[a, t]`.
-/

noncomputable section

open Real Set TauCeti unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.MWGap

variable {n N : ℕ}

/-- The ambient space of labeled laws: positions and weights. -/
abbrev Amb (n N : ℕ) := (Fin N → Eu (n + 1)) × (Fin N → ℝ)

/-- The labels of `S` are pairwise at inner product at least `c`. -/
def BoundOn (x : Fin N → Eu (n + 1)) (c : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c ≤ ⟪x i, x j⟫

/-- The piece of support `S` at level `t`: unit tuples of diameter at most `t` on `S`, and
probability vectors supported in `S`. -/
def Piece (n N : ℕ) (t : ℝ) (S : Finset (Fin N)) : Set (Amb n N) :=
  {q | IsUnit q.1 ∧ ((∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i = 1) ∧ (∀ i, i ∉ S → q.2 i = 0) ∧
    BoundOn q.1 (cos t) S}

/-- Some label of `S` has weight zero. -/
def ZeroOn (S : Finset (Fin N)) : Set (Amb n N) := {q | ∃ i ∈ S, q.2 i = 0}

/-- The zero-weight stratum of a piece (the part lying over `∂Δ_S`). -/
def Bdry (n N : ℕ) (t : ℝ) (S : Finset (Fin N)) : Set (Amb n N) := Piece n N t S ∩ ZeroOn S

/-- The union of the pieces with supports in a family `F`. -/
def UPiece (n N : ℕ) (t : ℝ) (F : Finset (Finset (Fin N))) : Set (Amb n N) :=
  ⋃ S ∈ F, Piece n N t S

/-- The labeled non-merging law space at level `t`: all pieces. -/
def Lab (n N : ℕ) (t : ℝ) : Set (Amb n N) := UPiece n N t Finset.univ

theorem mem_lab_iff {t : ℝ} {q : Amb n N} :
    q ∈ Lab n N t ↔ ∃ S : Finset (Fin N), q ∈ Piece n N t S := by
  simp [Lab, UPiece]

/-! ## Closedness -/

theorem isClosed_boundOn (c : ℝ) (S : Finset (Fin N)) :
    IsClosed {q : Amb n N | BoundOn q.1 c S} := by
  simp only [BoundOn, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  fun_prop

theorem isClosed_piece (t : ℝ) (S : Finset (Fin N)) : IsClosed (Piece n N t S) := by
  have h1 : IsClosed {q : Amb n N | IsUnit q.1} := by
    simp only [IsUnit, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {q : Amb n N | (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i = 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have h3 : IsClosed {q : Amb n N | ∀ i, i ∉ S → q.2 i = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  have : Piece n N t S = {q : Amb n N | IsUnit q.1} ∩
      ({q | (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i = 1} ∩
        ({q | ∀ i, i ∉ S → q.2 i = 0} ∩ {q | BoundOn q.1 (cos t) S})) := rfl
  rw [this]
  exact h1.inter (h2.inter (h3.inter (isClosed_boundOn _ _)))

theorem isClosed_zeroOn (S : Finset (Fin N)) : IsClosed (ZeroOn (n := n) S) := by
  have : ZeroOn (n := n) S = ⋃ i ∈ S, {q : Amb n N | q.2 i = 0} := by
    ext q; simp [ZeroOn]
  rw [this]
  exact S.finite_toSet.isClosed_biUnion fun i _ => isClosed_eq (by fun_prop) continuous_const

theorem isClosed_uPiece (t : ℝ) (F : Finset (Finset (Fin N))) : IsClosed (UPiece n N t F) :=
  F.finite_toSet.isClosed_biUnion fun S _ => isClosed_piece t S

theorem isClosed_lab (t : ℝ) : IsClosed (Lab n N t) := isClosed_uPiece t _

theorem piece_mono {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ π) (S : Finset (Fin N)) :
    Piece n N a S ⊆ Piece n N t S := fun _ hq =>
  ⟨hq.1, hq.2.1, hq.2.2.1, fun i hi j hj hij =>
    (cos_le_cos_of_nonneg_of_le_pi ha ht hat).trans (hq.2.2.2 i hi j hj hij)⟩

theorem lab_mono {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ π) :
    Lab n N a ⊆ Lab n N t := fun q hq => by
  obtain ⟨S, hS⟩ := mem_lab_iff.1 hq
  exact mem_lab_iff.2 ⟨S, piece_mono ha hat ht S hS⟩

/-- A point of a piece has a label of `S` with positive weight; in particular `S` is nonempty. -/
theorem Piece.card_pos {t : ℝ} {S : Finset (Fin N)} {q : Amb n N} (hq : q ∈ Piece n N t S) :
    0 < S.card := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · have := hq.2.1.2
    rw [Finset.sum_eq_zero fun i _ => hq.2.2.1 i (Finset.notMem_empty i)] at this
    exact absurd this zero_ne_one
  · exact h.card_pos

theorem Piece.sum_eq {t : ℝ} {S : Finset (Fin N)} {q : Amb n N} (hq : q ∈ Piece n N t S) :
    ∑ i ∈ S, q.2 i = 1 := by
  rw [← hq.2.1.2, Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq.2.2.1 i hi]

/-! ## The collar of the zero-weight stratum -/

section Collar

/-- The smallest weight on `S` (capped at `1`). -/
def gmin (S : Finset (Fin N)) (w : Fin N → ℝ) : ℝ := S.fold min 1 fun i => w i

theorem continuous_gmin (S : Finset (Fin N)) : Continuous (gmin S) :=
  continuous_fold_min S 1 (fun i (w : Fin N → ℝ) => w i) fun i => continuous_apply i

theorem gmin_le {S : Finset (Fin N)} (w : Fin N → ℝ) {i : Fin N} (hi : i ∈ S) :
    gmin S w ≤ w i :=
  (Finset.fold_min_le _).2 (Or.inr ⟨i, hi, le_rfl⟩)

theorem gmin_nonneg {S : Finset (Fin N)} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ gmin S w :=
  (Finset.le_fold_min _).2 ⟨zero_le_one, fun i _ => hw i⟩

theorem exists_le_gmin {S : Finset (Fin N)} {w : Fin N → ℝ} (h : gmin S w < 1) :
    ∃ i ∈ S, w i ≤ gmin S w := by
  rcases (Finset.fold_min_le _).1 (le_refl (gmin S w)) with h1 | h1
  · exact absurd h1 (not_le.2 h)
  · exact h1

/-- The barycentre of the face `Δ_S`. -/
def bary (S : Finset (Fin N)) (i : Fin N) : ℝ := if i ∈ S then (S.card : ℝ)⁻¹ else 0

/-- The stretch factor of the radial collar. -/
def lam (S : Finset (Fin N)) (w : Fin N → ℝ) : ℝ :=
  (1 - min ((S.card : ℝ) * gmin S w) (1 / 2))⁻¹

/-- The radial collar of `∂Δ_S` in `Δ_S`: stretch away from the barycentre by the factor
`1 + s (λ - 1)`. -/
def collarW (S : Finset (Fin N)) (s : ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  bary S i + (1 + s * (lam S w - 1)) * (w i - bary S i)

theorem continuous_lam (S : Finset (Fin N)) : Continuous (lam S) := by
  refine Continuous.inv₀ (continuous_const.sub
    ((continuous_const.mul (continuous_gmin S)).min continuous_const)) fun w => ne_of_gt ?_
  show (0 : ℝ) < 1 - min ((S.card : ℝ) * gmin S w) (1 / 2)
  have := min_le_right ((S.card : ℝ) * gmin S w) (1 / 2)
  linarith

theorem continuous_collarW (S : Finset (Fin N)) :
    Continuous fun p : ℝ × (Fin N → ℝ) => collarW S p.1 p.2 := by
  refine continuous_pi fun i => ?_
  unfold collarW
  have := continuous_lam S
  fun_prop

section Facts

variable {S : Finset (Fin N)} {w : Fin N → ℝ}

/-- The numerical facts on a point of `Δ_S`. -/
theorem collar_facts (hw0 : ∀ i, 0 ≤ w i) (hS : ∑ i ∈ S, w i = 1) (hk : 0 < S.card) :
    0 ≤ gmin S w ∧ (S.card : ℝ) * gmin S w ≤ 1 ∧ 1 ≤ lam S w ∧
      lam S w * (1 - (S.card : ℝ) * gmin S w) ≤ 1 := by
  have hg := gmin_nonneg (S := S) hw0
  have hkg : (S.card : ℝ) * gmin S w ≤ 1 := by
    rw [← hS, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => gmin_le w hi
  set m := min ((S.card : ℝ) * gmin S w) (1 / 2) with hm
  have hm0 : 0 ≤ m := le_min (by positivity) (by norm_num)
  have hm1 : m ≤ 1 / 2 := min_le_right _ _
  have hmk : m ≤ (S.card : ℝ) * gmin S w := min_le_left _ _
  have hpos : 0 < 1 - m := by linarith
  refine ⟨hg, hkg, ?_, ?_⟩
  · rw [lam, ← hm, one_le_inv₀ hpos]; linarith
  · rw [lam, ← hm, inv_mul_le_iff₀ hpos]; linarith

theorem sum_bary (hk : 0 < S.card) : ∑ i, bary S i = 1 := by
  simp only [bary]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hk.ne')

theorem collarW_zero (w : Fin N → ℝ) : collarW S 0 w = w := by
  funext i; simp [collarW]

theorem collarW_of_gmin_eq_zero (s : ℝ) (h : gmin S w = 0) : collarW S s w = w := by
  funext i; simp [collarW, lam, h]

/-- The collar stays in `Δ_S`. -/
theorem collarW_mem (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwS : ∀ i, i ∉ S → w i = 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((∀ i, 0 ≤ collarW S s w i) ∧ ∑ i, collarW S s w i = 1) ∧
      ∀ i, i ∉ S → collarW S s w i = 0 := by
  have hSsum : ∑ i ∈ S, w i = 1 := by
    rw [← hw1, Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hwS i hi]
  have hk : 0 < S.card := by
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp at hSsum
    · exact h.card_pos
  obtain ⟨hg, hkg, hl1, hl2⟩ := collar_facts hw0 hSsum hk
  have hkpos : (0 : ℝ) < S.card := by exact_mod_cast hk
  set μ := 1 + s * (lam S w - 1) with hμ
  have hμ1 : 1 ≤ μ := by nlinarith
  have hμl : μ ≤ lam S w := by nlinarith
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [collarW, bary, hi, hwS i hi]⟩
  · by_cases hi : i ∈ S
    · simp only [collarW, bary, hi, ↓reduceIte]
      set κ := (S.card : ℝ)⁻¹ with hκ
      have hκ0 : 0 < κ := inv_pos.2 hkpos
      have hκk : (S.card : ℝ) * κ = 1 := mul_inv_cancel₀ hkpos.ne'
      have hgi := gmin_le w hi
      rcases le_or_gt κ (w i) with h | h
      · nlinarith
      · -- `μ (κ - w i) ≤ λ (κ - g) ≤ κ`
        have h1 : lam S w * (κ - gmin S w) ≤ κ := by
          have := mul_le_mul_of_nonneg_left hl2 hκ0.le
          nlinarith
        nlinarith
    · simp [collarW, bary, hi, hwS i hi]
  · simp only [collarW, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hw1, sum_bary hk]
    ring

/-- At time one, near `∂Δ_S`, the collar lands in `∂Δ_S`. -/
theorem exists_collarW_one_eq_zero (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwS : ∀ i, i ∉ S → w i = 0) (hlt : 2 * (S.card : ℝ) * gmin S w < 1) :
    ∃ i ∈ S, collarW S 1 w i = 0 := by
  have hSsum : ∑ i ∈ S, w i = 1 := by
    rw [← hw1, Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hwS i hi]
  have hk : 0 < S.card := by
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp at hSsum
    · exact h.card_pos
  have hkpos : (0 : ℝ) < S.card := by exact_mod_cast hk
  have hg := gmin_nonneg (S := S) hw0
  have hk1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hk
  have hg1 : gmin S w < 1 := by nlinarith
  obtain ⟨i, hi, hwi⟩ := exists_le_gmin hg1
  have hwi' : w i = gmin S w := le_antisymm hwi (gmin_le w hi)
  refine ⟨i, hi, ?_⟩
  have hm : min ((S.card : ℝ) * gmin S w) (1 / 2) = (S.card : ℝ) * gmin S w :=
    min_eq_left (by linarith)
  have hpos : 0 < 1 - (S.card : ℝ) * gmin S w := by linarith
  simp only [collarW, bary, hi, ↓reduceIte, lam, hm, hwi', one_mul]
  field_simp
  ring

end Facts

theorem collar_mem_piece {t : ℝ} {S : Finset (Fin N)} (s : I) (q : Piece n N t S) :
    (q.1.1, collarW S s q.1.2) ∈ Piece n N t S := by
  obtain ⟨hu, ⟨hw0, hw1⟩, hwS, hb⟩ := q.2
  have hm := collarW_mem hw0 hw1 hwS s.2.1 s.2.2
  exact ⟨hu, hm.1, hm.2, hb⟩

/-- The collar as a continuous map of weights. -/
def collarC (S : Finset (Fin N)) : C(ℝ × (Fin N → ℝ), Fin N → ℝ) :=
  ⟨fun p => collarW S p.1 p.2, continuous_collarW S⟩

/-- The collar deformation of a piece. -/
def collarMap (t : ℝ) (S : Finset (Fin N)) (p : I × Piece n N t S) : Piece n N t S :=
  ⟨(p.2.1.1, collarC S ((p.1 : ℝ), p.2.1.2)), collar_mem_piece p.1 p.2⟩

theorem continuous_collarMap (t : ℝ) (S : Finset (Fin N)) :
    Continuous (collarMap (n := n) t S) := by
  have h1 : Continuous fun p : I × Piece n N t S => p.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have h3 : Continuous fun p : I × Piece n N t S => (((p.1 : I) : ℝ), p.2.1.2) := by fun_prop
  exact (h1.prodMk ((collarC S).continuous.comp h3)).subtype_mk _

variable (n) in
/-- **The `Δ`-collar**: NDR data for the zero-weight stratum of a piece. -/
def ndrBdry (t : ℝ) (S : Finset (Fin N)) :
    NDRPair ((Subtype.val : Piece n N t S → Amb n N) ⁻¹' ZeroOn S) where
  control := ⟨fun q => projIcc 0 1 zero_le_one (2 * (S.card : ℝ) * gmin S q.1.2), by
    have := continuous_gmin S
    fun_prop⟩
  control_eq_zero_iff q := by
    obtain ⟨hu, ⟨hw0, hw1⟩, hwS, -⟩ := q.2
    have hk := Piece.card_pos q.2
    have hkpos : (0 : ℝ) < S.card := by exact_mod_cast hk
    have hg := gmin_nonneg (S := S) hw0
    change projIcc 0 1 zero_le_one _ = 0 ↔ ∃ i ∈ S, q.1.2 i = 0
    rw [← Subtype.coe_inj, coe_projIcc, Icc.coe_zero]
    constructor
    · intro h
      have h0 : gmin S q.1.2 ≤ 0 := by
        by_contra hc
        push Not at hc
        have : 0 < min 1 (2 * (S.card : ℝ) * gmin S q.1.2) := lt_min one_pos (by positivity)
        have := le_max_right (0 : ℝ) (min 1 (2 * (S.card : ℝ) * gmin S q.1.2))
        linarith
      obtain ⟨i, hi, hwi⟩ := exists_le_gmin (S := S) (w := q.1.2) (by linarith)
      exact ⟨i, hi, le_antisymm (hwi.trans h0) (hw0 i)⟩
    · rintro ⟨i, hi, hwi⟩
      have : gmin S q.1.2 = 0 := le_antisymm (hwi ▸ gmin_le q.1.2 hi) hg
      rw [this, mul_zero, min_eq_right zero_le_one, max_self]
  deformation := ⟨collarMap t S, continuous_collarMap t S⟩
  deformation_zero q := by
    apply Subtype.ext
    change (q.1.1, collarW S ((0 : I) : ℝ) q.1.2) = q.1
    rw [Icc.coe_zero, collarW_zero]
  deformation_of_mem s q hq := by
    obtain ⟨i, hi, hwi⟩ := hq
    have : gmin S q.1.2 = 0 :=
      le_antisymm (hwi ▸ gmin_le q.1.2 hi) (gmin_nonneg q.2.2.1.1)
    apply Subtype.ext
    change (q.1.1, collarW S s q.1.2) = q.1
    rw [collarW_of_gmin_eq_zero _ this]
  deformation_one_mem {q} hq := by
    have hlt : 2 * (S.card : ℝ) * gmin S q.1.2 < 1 := by
      by_contra hc
      push Not at hc
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (S.card : ℝ) * gmin S q.1.2) = 1 :=
        projIcc_of_right_le _ hc
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (S.card : ℝ) * gmin S q.1.2) < 1 := hq
      rw [h1] at h2
      exact lt_irrefl _ h2
    change ∃ i ∈ S, collarW S ((1 : I) : ℝ) q.1.2 i = 0
    rw [Icc.coe_one]
    exact exists_collarW_one_eq_zero q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 hlt

end Collar

end SphericalRips.MWGap

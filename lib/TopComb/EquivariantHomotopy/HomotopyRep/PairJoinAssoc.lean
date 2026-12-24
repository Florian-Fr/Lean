module

public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Associativity of the join

The homeomorphism `(X * Y) * Z ≃ X * (Y * Z)` rescales the three weights
`ts`, `t (1 - s)`, `1 - t` and keeps the points of the factors, so it commutes with every group
action. Associativity up to equivariant homotopy equivalence is the hypothesis on joins used in
tom Dieck, *Transformation Groups*, II §10, pp. 169–170.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.PairJoin

variable {G X Y Z : Type*}

/-- The weight of the first factor in `(X * Y) * Z`. -/
def innerWt (p : PairJoin (PairJoin X Y) Z) : I :=
  if h : 0 < p.wt then p.wt * (p.fst h).wt else 0

theorem innerWt_of_pos (p : PairJoin (PairJoin X Y) Z) (h : 0 < p.wt) :
    p.innerWt = p.wt * (p.fst h).wt := dite_eq_left h

theorem innerWt_le (p : PairJoin (PairJoin X Y) Z) : (p.innerWt : ℝ) ≤ p.wt := by
  by_cases h : 0 < p.wt
  · rw [innerWt_of_pos p h]
    exact mul_le_of_le_one_right p.wt.2.1 (p.fst h).wt.2.2
  · rw [innerWt, dite_eq_right h]
    exact p.wt.2.1

theorem pos_of_innerWt {p : PairJoin (PairJoin X Y) Z} (h : 0 < p.innerWt) : 0 < p.wt :=
  lt_of_lt_of_le h (innerWt_le p)

theorem inner_fst_pos {p : PairJoin (PairJoin X Y) Z} (h : 0 < p.innerWt) :
    0 < (p.fst (pos_of_innerWt h)).wt := by
  rw [innerWt_of_pos p (pos_of_innerWt h)] at h
  exact unitInterval.pos_iff_ne_zero.mpr fun h0 => by simp [h0] at h

/-- The weight of the second factor of `Y * Z` in the image. -/
def outerWt (p : PairJoin (PairJoin X Y) Z) (_ : p.innerWt < 1) : I :=
  ⟨((p.wt : ℝ) - p.innerWt) / (1 - p.innerWt), by
    rename_i h
    have h1 : (p.innerWt : ℝ) < 1 := h
    have h2 := innerWt_le p
    have h3 := p.wt.2.2
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩

theorem wt_pos_of_outer {p : PairJoin (PairJoin X Y) Z} {h : p.innerWt < 1}
    (h' : 0 < p.outerWt h) : 0 < p.wt := by
  have h1 : (0 : ℝ) < ((p.wt : ℝ) - p.innerWt) / (1 - p.innerWt) := h'
  have h2 : (p.innerWt : ℝ) < 1 := h
  have h3 := (div_pos_iff_of_pos_right (by linarith)).mp h1
  have h4 := p.innerWt.2.1
  change (0 : ℝ) < p.wt
  linarith

theorem inner_lt_one_of_outer {p : PairJoin (PairJoin X Y) Z} {h : p.innerWt < 1}
    (h' : 0 < p.outerWt h) : (p.fst (wt_pos_of_outer h')).wt < 1 := by
  refine lt_of_le_of_ne unitInterval.le_one' fun he => ?_
  have h1 : (0 : ℝ) < ((p.wt : ℝ) - p.innerWt) / (1 - p.innerWt) := h'
  rw [innerWt_of_pos p (wt_pos_of_outer h'), he, mul_one, sub_self, zero_div] at h1
  exact lt_irrefl _ h1

theorem wt_lt_one_of_outer {p : PairJoin (PairJoin X Y) Z} {h : p.innerWt < 1}
    (h' : p.outerWt h < 1) : p.wt < 1 := by
  have h1 : ((p.wt : ℝ) - p.innerWt) / (1 - p.innerWt) < 1 := h'
  have h2 : (p.innerWt : ℝ) < 1 := h
  rw [div_lt_one (by linarith)] at h1
  change (p.wt : ℝ) < 1
  linarith

/-- The map `(X * Y) * Z → X * (Y * Z)`. -/
def assocFun (p : PairJoin (PairJoin X Y) Z) : PairJoin X (PairJoin Y Z) :=
  ⟨p.innerWt, fun h => (p.fst (pos_of_innerWt h)).fst (inner_fst_pos h), fun h =>
    ⟨p.outerWt h, fun h' => (p.fst (wt_pos_of_outer h')).snd (inner_lt_one_of_outer h'),
      fun h' => p.snd (wt_lt_one_of_outer h')⟩⟩

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_innerWt :
    Continuous (innerWt : PairJoin (PairJoin X Y) Z → I) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : 0 < p.wt
  · have ho : IsOpen {q : PairJoin (PairJoin X Y) Z | 0 < q.wt} :=
      isOpen_lt continuous_const continuous_wt
    have hc : Continuous fun q : {q : PairJoin (PairJoin X Y) Z // 0 < q.wt} => q.1.innerWt := by
      have : Continuous fun q : {q : PairJoin (PairJoin X Y) Z // 0 < q.wt} =>
          q.1.wt * (q.1.fst q.2).wt :=
        (continuous_wt.comp continuous_subtype_val).mul (continuous_wt.comp continuous_fst)
      exact this.congr fun q => (innerWt_of_pos q.1 q.2).symm
    exact ((continuousOn_iff_continuous_domRestrict.mpr hc).continuousAt (ho.mem_nhds h))
  · have h0 : p.wt = 0 := le_antisymm (not_lt.mp h) unitInterval.nonneg'
    have hp : p.innerWt = 0 := dite_eq_right h
    rw [ContinuousAt, hp, tendsto_subtype_rng]
    refine squeeze_zero (fun q => q.innerWt.2.1) innerWt_le ?_
    have : Filter.Tendsto (fun q : PairJoin (PairJoin X Y) Z => (q.wt : ℝ)) (𝓝 p)
        (𝓝 (p.wt : ℝ)) := by
      have hc : Continuous fun q : PairJoin (PairJoin X Y) Z => (q.wt : ℝ) := by fun_prop
      exact hc.continuousAt
    simpa [h0] using this

theorem continuous_assocFun :
    Continuous (assocFun : PairJoin (PairJoin X Y) Z → PairJoin X (PairJoin Y Z)) := by
  refine continuous_of continuous_innerWt ?_ ?_
  · exact fst_comp (fst_comp continuous_subtype_val fun p => pos_of_innerWt p.2)
      fun p => inner_fst_pos p.2
  · refine continuous_of ?_ ?_ ?_
    · refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun p => ?_) _
      · exact (continuous_subtype_val.comp (continuous_wt.comp continuous_subtype_val)).sub
          (continuous_subtype_val.comp (continuous_innerWt.comp continuous_subtype_val))
      · exact continuous_const.sub
          (continuous_subtype_val.comp (continuous_innerWt.comp continuous_subtype_val))
      · have h : (p.1.innerWt : ℝ) < 1 := p.2
        linarith
    · exact snd_comp (fst_comp (continuous_subtype_val.comp continuous_subtype_val)
        fun p => wt_pos_of_outer (h := p.1.2) p.2) fun p => inner_lt_one_of_outer (h := p.1.2) p.2
    · exact snd_comp (continuous_subtype_val.comp continuous_subtype_val)
        fun p => wt_lt_one_of_outer (h := p.1.2) p.2

/-- The reversal `(X * Y) * Z ≃ Z * (Y * X)`. -/
def reverse : PairJoin (PairJoin X Y) Z ≃ₜ PairJoin Z (PairJoin Y X) :=
  (comm _ _).trans (congr (Homeomorph.refl Z) (comm X Y))

/-- The reversal `X * (Y * Z) ≃ (Z * Y) * X`. -/
def reverse' : PairJoin X (PairJoin Y Z) ≃ₜ PairJoin (PairJoin Z Y) X :=
  (comm _ _).trans (congr (comm Y Z) (Homeomorph.refl X))

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem wt_congr {p q : PairJoin X Y} (h : p = q) : p.wt = q.wt := congrArg wt h

theorem reverse_assoc (p : PairJoin (PairJoin X Y) Z) :
    reverse' (assocFun (reverse' (assocFun p))) = p := by
  have hin : ((reverse' (assocFun p)).innerWt : ℝ) = 1 - p.wt := by
    by_cases h : 0 < (reverse' (assocFun p)).wt
    · have h1 : (p.innerWt : ℝ) < 1 := symm_pos h
      rw [innerWt_of_pos _ h]
      change (1 - (p.innerWt : ℝ)) * (1 - ((p.wt : ℝ) - p.innerWt) / (1 - p.innerWt)) = _
      field_simp [show (1 - (p.innerWt : ℝ)) ≠ 0 by linarith]
      ring
    · rw [innerWt, dite_eq_right h]
      have h1 : p.innerWt = 1 := by
        by_contra hn
        refine h (unitInterval.pos_iff_ne_zero.mpr fun h0 => hn ?_)
        have : σ p.innerWt = 0 := h0
        simpa using congrArg σ this
      have h2 := innerWt_le p
      rw [h1] at h2
      have h3 := p.wt.2.2
      simp only [Icc.coe_zero, Icc.coe_one] at h2 ⊢
      linarith
  refine ext ?_ (fun h h' => ?_) fun h h' => rfl
  · apply Subtype.ext
    change 1 - ((reverse' (assocFun p)).innerWt : ℝ) = _
    rw [hin]
    ring
  · refine ext ?_ (fun _ _ => rfl) fun _ _ => rfl
    apply Subtype.ext
    change 1 - ((1 - (p.innerWt : ℝ)) - (reverse' (assocFun p)).innerWt) /
      (1 - (reverse' (assocFun p)).innerWt) = _
    have ht : (0 : ℝ) < p.wt := h'
    rw [hin, innerWt_of_pos p h', Icc.coe_mul, sub_sub_cancel]
    field_simp
    ring

variable (X Y Z) in
/-- The join is associative. -/
def assoc : PairJoin (PairJoin X Y) Z ≃ₜ PairJoin X (PairJoin Y Z) where
  toFun := assocFun
  invFun p := reverse' (assocFun (reverse' p))
  left_inv := reverse_assoc
  right_inv p := by
    have h := reverse_assoc (reverse' p)
    have h' : ∀ q : PairJoin (PairJoin Z Y) X, reverse' (reverse q) = q := fun q => by
      refine ext (unitInterval.symm_symm _) (fun _ _ => ?_) fun _ _ => rfl
      exact ext (unitInterval.symm_symm _) (fun _ _ => rfl) fun _ _ => rfl
    have hi : Function.Injective (reverse' : PairJoin X (PairJoin Y Z) → _) := reverse'.injective
    exact hi h
  continuous_toFun := continuous_assocFun
  continuous_invFun := reverse'.continuous.comp (continuous_assocFun.comp reverse'.continuous)

end Topology

section Action

variable [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]

theorem smul_assocFun (g : G) (p : PairJoin (PairJoin X Y) Z) :
    assocFun (g • p) = g • assocFun p := by
  have hw : (g • p).innerWt = p.innerWt := rfl
  refine ext hw (fun _ _ => rfl) fun _ _ => ?_
  exact ext rfl (fun _ _ => rfl) fun _ _ => rfl

end Action

end TopComb.PairJoin

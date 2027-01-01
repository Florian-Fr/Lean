module

public import TopComb.RipsOperations.Centre
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic

/-!
# Homotopy through short projective arcs

A continuous self-map of real projective space taking every line to
a nonorthogonal line is homotopic to the identity. Project onto the
image line before interpolating on the unit sphere.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace TauCeti Topology
open TauCeti.RealProjectiveSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {n : ℕ}

/-- A set-theoretic lift of a projective point. -/
def rep (y : RealProjectiveSpace n) : Surface n := (mk_surjective n y).choose

theorem mk_rep (y : RealProjectiveSpace n) : RealProjectiveSpace.mk n (rep y) = y :=
  (mk_surjective n y).choose_spec

theorem rep_mk (x : Surface n) : rep (RealProjectiveSpace.mk n x) = x ∨
    rep (RealProjectiveSpace.mk n x) = -x :=
  (mk_eq_mk_iff n _ _).mp (mk_rep _)

theorem neg_val (x : Surface n) : (-x).val = -x.val := rfl

/-- Orthogonal projection onto a line. -/
def onto (x : Surface n) (y : RealProjectiveSpace n) :=
  ⟪x.val, (rep y).val⟫ • (rep y).val

theorem onto_mk (x y : Surface n) :
    onto x (RealProjectiveSpace.mk n y) = ⟪x.val, y.val⟫ • y.val := by
  unfold onto
  rcases rep_mk y with h | h <;> simp [h]

theorem continuous_onto :
    Continuous (fun z : Surface n × RealProjectiveSpace n => onto z.1 z.2) := by
  apply (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk n)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : Surface n × Surface n => onto z.1 (RealProjectiveSpace.mk n z.2))
  simp only [onto_mk]
  fun_prop

/-- The interpolating vector before normalization. -/
def arc (f : C(RealProjectiveSpace n, RealProjectiveSpace n))
    (t : unitInterval) (x : Surface n) :=
  (1 - (t : ℝ)) • x.val + (t : ℝ) • onto x (f (RealProjectiveSpace.mk n x))

variable (f : C(RealProjectiveSpace n, RealProjectiveSpace n))
    (h : ∀ x : Surface n, ⟪x.val, (rep (f (RealProjectiveSpace.mk n x))).val⟫ ≠ 0)

include h in
theorem arc_ne (t : unitInterval) (x : Surface n) : arc f t x ≠ 0 := by
  intro he
  have hh := congrArg (fun y => ⟪x.val,y⟫) he
  simp only [arc, onto, inner_add_right, real_inner_smul_right, unit_self, mul_one,
    inner_zero_right] at hh
  have hp := mul_self_pos.mpr (h x)
  rcases t.2.1.eq_or_lt with ht | ht
  · rw [← ht] at hh
    linarith
  · linarith [mul_pos ht hp, t.2.2]

theorem continuous_arc : Continuous (fun z : unitInterval × Surface n => arc f z.1 z.2) := by
  have hc := continuous_onto.comp
    ((continuous_snd (X := unitInterval)).prodMk
      (f.continuous.comp ((continuous_mk n).comp continuous_snd)))
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul hc)

include h in
theorem nonorthogonal_homotopy :
    (ContinuousMap.id (RealProjectiveSpace n)).Homotopic f := by
  let g (z : unitInterval × Surface n) :=
    RealProjectiveSpace.mk n (radial _ (arc_ne f h z.1 z.2))
  have hc : Continuous g := (continuous_mk n).comp (continuous_radial (continuous_arc f)
    (fun z => arc_ne f h z.1 z.2))
  refine ⟨{ toFun := fun z => g (z.1, rep z.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · apply (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_mk n)).isQuotientMap.continuous_iff.mpr
    apply hc.congr
    rintro ⟨t,x⟩
    change g (t,x) = g (t, rep (RealProjectiveSpace.mk n x))
    rcases rep_mk x with hx | hx
    · rw [hx]
    rw [hx]
    symm
    refine (mk_eq_mk_iff n _ _).mpr (.inr (Subtype.ext ?_))
    change normalize (arc f t (-x)) = -normalize (arc f t x)
    have he : arc f t (-x) = -arc f t x := by
      simp [arc, onto, add_comm]
    rw [he, normalize_neg]
  · intro x
    have he : radial _ (arc_ne f h 0 (rep x)) = rep x := by
      apply Subtype.ext
      change normalize (arc f 0 (rep x)) = _
      simpa [arc] using
        normalize_eq_self_of_norm_eq_one (unit_norm (rep x))
    exact (congrArg (RealProjectiveSpace.mk n) he).trans (mk_rep x)
  · intro x
    change RealProjectiveSpace.mk n _ = f x
    refine Eq.trans ?_ (mk_rep (f x))
    apply (mk_eq_mk_iff n _ _).mpr
    have h' := h (rep x)
    rw [mk_rep] at h'
    rcases lt_or_gt_of_ne h' with hn | hp
    · right
      apply Subtype.ext
      change normalize (arc f 1 (rep x)) = -(rep (f x)).val
      simp [arc, onto, mk_rep, normalize_smul_of_neg hn,
        normalize_eq_self_of_norm_eq_one (unit_norm _)]
    · left
      apply Subtype.ext
      change normalize (arc f 1 (rep x)) = (rep (f x)).val
      simp [arc, onto, mk_rep, normalize_smul_of_pos hp,
        normalize_eq_self_of_norm_eq_one (unit_norm _)]

end TopComb.RipsOperations

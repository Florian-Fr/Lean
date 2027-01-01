module

public import TopComb.RipsCone.Arc

/-! # Rips transitions for the round and projective metrics -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric TauCeti Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {X : Type} [MetricSpace X] {s t : ℝ} {n : ℕ}

theorem Round.pole (S : Round X n) (hn : 1 ≤ n) :
    Pole (S.coord.symm (Pole.axis 0)) := by
  intro x d hd
  let o := Pole.axis (n := n) 0
  obtain ⟨y, hy, ho⟩ := Pole.walk o (S.coord x) (Pole.transverse hn) rfl d hd
  refine ⟨S.coord.symm y, ?_, ?_⟩
  · rw [S.dist_eq, Homeomorph.apply_symm_apply]
    exact hy
  rw [S.dist_eq, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply ho.trans
  exact max_le_max le_rfl (by linarith [arccos_le_pi ⟪o.val, (S.coord x).val⟫])

theorem Projective.pole (P : Projective X n) (hn : 1 ≤ n) :
    Pole (P.coord.symm (RealProjectiveSpace.mk n (Pole.axis 0))) := by
  intro x d hd
  let o := Pole.axis (n := n) 0
  let v := facing o (P.coord x)
  have hv : 0 ≤ ⟪o.val, v.val⟫ := by
    unfold v
    rw [inner_facing]
    exact abs_nonneg _
  have hl := arccos_le_pi_div_two.mpr hv
  obtain ⟨y, hy, ho⟩ := Pole.walk o v (Pole.transverse hn) rfl (d/2) (by linarith)
  have he : P.coord.symm (RealProjectiveSpace.mk n v) = x := by
    rw [show RealProjectiveSpace.mk n v = P.coord x from mk_facing _ _,
      Homeomorph.symm_apply_apply]
  refine ⟨P.coord.symm (RealProjectiveSpace.mk n y), ?_, ?_⟩
  · have h := P.dist_eq v y
    rw [he] at h
    rw [h]
    linarith [arccos_le_arccos (le_abs_self ⟪v.val, y.val⟫)]
  change dist _ (P.coord.symm (RealProjectiveSpace.mk n o)) ≤ _
  rw [P.dist_eq]
  have hb := arccos_le_arccos (le_abs_self ⟪y.val, o.val⟫)
  have := le_max_left (0 : ℝ) (π - d)
  have := le_max_right (0 : ℝ) (π - d)
  rcases le_total 0 (arccos ⟪o.val, v.val⟫ - d/2) with h | h
  · rw [max_eq_right h] at ho; linarith
  · rw [max_eq_left h] at ho; linarith

/-- The round-sphere inclusion is nullhomotopic in the indicated range. -/
theorem Round.cone (S : Round X n) (hn : 1 ≤ n) (hs : 0 < s) (hst : s ≤ t)
    (hc : s < 3*t - 2*π) :
    ∃ x : VR X t, (inc X hst).Homotopic (ContinuousMap.const _ x) :=
  (S.pole hn).cone hs hst hc

/-- The projective-space inclusion is nullhomotopic in the same range. -/
theorem Projective.cone (P : Projective X n) (hn : 1 ≤ n) (hs : 0 < s) (hst : s ≤ t)
    (hc : s < 3*t - 2*π) :
    ∃ x : VR X t, (inc X hst).Homotopic (ContinuousMap.const _ x) :=
  (P.pole hn).cone hs hst hc

end TopComb.RipsOperations

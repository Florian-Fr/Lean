module

public import TopComb.Unknot.LMLHudsonCap
public import TopComb.Unknot.LMLHudsonDirection

@[expose] public section

/-!
# Straightening a line of small slope inside the box

A coordinate shear that is tapered at both ends of the interval fixes its endpoints. Applying
these maps independently preserves the box and takes the line of slope `a` to the vertical
axis. Coordinates with zero slope are fixed, so they may include the tangential coordinates of
an already straightened meridional disk.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

private def shift (d x : ℝ) :=
  max (x - (1 - |x|) / 2) (min (x + d) (x + (1 - |x|) / 2))

private theorem shift_strictMono (d : ℝ) : StrictMono (shift d) := by
  intro x y h
  have hxy := abs_sub_abs_le_abs_sub x y
  have hyx := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)] at hxy
  rw [abs_of_pos (sub_pos.2 h)] at hyx
  exact max_lt_max (by linarith) (min_lt_min (by linarith) (by linarith))

private theorem shift_left (d : ℝ) : shift d (-1) = -1 := by
  simp [shift]

private theorem shift_right (d : ℝ) : shift d 1 = 1 := by
  simp [shift]

private theorem shift_zero (x : ℝ) (hx : |x| ≤ 1) : shift 0 x = x := by
  unfold shift
  rw [add_zero, min_eq_left (by linarith), max_eq_right (by linarith)]

private theorem shift_cancel (u : ℝ) (hu : |u| ≤ 1 / 3) : shift (-u) u = 0 := by
  have ha := abs_le.1 hu
  unfold shift
  rw [add_neg_cancel, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- A PL self-homeomorphism of the box straightens a slanted coordinate line and fixes all
components with zero slope. The last coordinate is preserved everywhere. -/
theorem exists_straighten_slope {m : ℕ} (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 3) :
    ∃ e : PLEquiv (heightBox m (-1) 1) (heightBox m (-1) 1),
      ∀ z, (e.toHomeomorph z).val.2 = z.val.2 ∧
        (∀ j, (e.toHomeomorph z).val.1 j = 0 ↔ z.val.1 j = z.val.2 * a j) ∧
        ∀ j, a j = 0 → (e.toHomeomorph z).val.1 j = z.val.1 j := by
  let B := heightBox m (-1) 1
  let f (z : (Fin m → ℝ) × ℝ) : (Fin m → ℝ) × ℝ :=
    (fun j => shift (-(z.2 * a j)) (z.1 j), z.2)
  have hfst := isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap B
  have hsnd := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap B
  have hf : TauCeti.IsPLOn f B := by
    refine (UKCollar.isPLOn_pi fun j => ?_).prodMk hsnd
    have h := (isPLOn_continuousAffineMap (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin m => ℝ) j).toContinuousAffineMap univ).comp hfst
      (fun _ _ => mem_univ _)
    have habs : TauCeti.IsPLOn (fun z : (Fin m → ℝ) × ℝ => |z.1 j|) B :=
      (isPLOn_max h (isPLOn_neg h)).congr fun _ _ => abs_eq_max_neg
    have hr := isPLOn_const_mul (isPLOn_add (UKCollar.isPLOn_const' 1 B) (isPLOn_neg habs)) (1/2)
    refine (isPLOn_max (isPLOn_add h (isPLOn_neg hr)) (isPLOn_min
      (isPLOn_add h (isPLOn_const_mul hsnd (-a j))) (isPLOn_add h hr))).congr fun z _ => ?_
    change shift (-(z.2 * a j)) (z.1 j) = max (z.1 j + -(1/2 * (1 + -|z.1 j|)))
      (min (z.1 j + -a j * z.2) (z.1 j + 1/2 * (1 + -|z.1 j|)))
    unfold shift
    congr 2 <;> ring
  have inj : InjOn f B := by
    intro x _ y _ he
    have ht := congrArg Prod.snd he
    change x.2 = y.2 at ht
    refine Prod.ext (funext fun j => ?_) ht
    have hj := congrArg (fun z : (Fin m → ℝ) × ℝ => z.1 j) he
    change shift (-(x.2 * a j)) (x.1 j) = shift (-(y.2 * a j)) (y.1 j) at hj
    rw [ht] at hj
    exact (shift_strictMono _).injective hj
  have him : f '' B = B := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨mem_closedBall_iff_abs.2 (fun j => abs_le.2 ?_), hw.2⟩
      have h := abs_le.1 (mem_closedBall_iff_abs.1 hw.1 j)
      exact ⟨(shift_left _).symm.le.trans ((shift_strictMono _).monotone h.1),
        ((shift_strictMono _).monotone h.2).trans (shift_right _).le⟩
    · intro hz
      have each (j : Fin m) : ∃ x ∈ Icc (-1 : ℝ) 1, shift (-(z.2 * a j)) x = z.1 j := by
        have hc : Continuous (shift (-(z.2 * a j))) := by unfold shift; fun_prop
        apply intermediate_value_Icc (show -(1:ℝ) ≤ 1 by norm_num) hc.continuousOn
        rw [shift_left, shift_right]
        exact abs_le.1 (mem_closedBall_iff_abs.1 hz.1 j)
      choose x hx hfx using each
      exact ⟨(x, z.2), ⟨mem_closedBall_iff_abs.2 (fun j => abs_le.2 (hx j)), hz.2⟩,
        Prod.ext (funext hfx) rfl⟩
  have hB := (heightBox_ball m (show -(1:ℝ) < 1 by norm_num)).isCompactPolyhedron'
  let e := PLEquiv.ofInjOn' hB hf inj him
  refine ⟨e, fun z => ?_⟩
  have he : (e.toHomeomorph z).val = f z := PLEquiv.ofInjOn'_apply _ _ _ _ _
  rw [he]
  refine ⟨rfl, fun j => ?_, fun j hj => ?_⟩
  · have ht : |z.val.2| ≤ 1 := abs_le.2 z.2.2
    have hprod : |z.val.2 * a j| ≤ 1/3 := by
      rw [abs_mul]
      calc _ ≤ 1 * |a j| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
           _ ≤ _ := by simpa using ha j
    change shift (-(z.val.2 * a j)) (z.val.1 j) = 0 ↔ _
    rw [← shift_cancel _ hprod]
    exact (shift_strictMono _).injective.eq_iff
  · change shift (-(z.val.2 * a j)) (z.val.1 j) = _
    rw [hj, mul_zero, neg_zero]
    exact shift_zero _ (mem_closedBall_iff_abs.1 z.2.1 j)

end TopComb.MW.LML

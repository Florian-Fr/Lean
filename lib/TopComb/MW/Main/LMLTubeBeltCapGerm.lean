module

public import TopComb.MW.Main.LMLTubeBeltCap
public import TopComb.MW.LML.TubeCapGerm

@[expose] public section

/-! # Restricting a stabilized belt gauge to the marked angular cap -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

private theorem cap_of_window {k s : ℕ} {t : ℝ} (y : beltSphere k s) (w : y.val ∈ beltWindow k s)
    (low : angularHeight k y.val.1.1 ≤ t) : y.val ∈ beltCap k s t :=
  ⟨⟨((beltSphere_iff w).1 y.2).1.1,low⟩,mem_closedBall_zero_iff.2 (max_le
    (by simpa only [Real.norm_eq_abs] using w.1.le) w.2.le)⟩

theorem BeltWallSides.symm {k s : ℕ} {G : PLEquiv (beltSphere k s) (beltSphere k s)} {t : ℝ}
    (sides : BeltWallSides G t) (fix : ∀ x : beltCenter k s,
      (G.toHomeomorph ⟨x.val,beltCenter_subset k s x.2⟩).val=x.val) : BeltWallSides G.symm t := by
  intro x hx he
  let u := beltZero s ⟨x,hx⟩
  have fu : G.toHomeomorph u=u := Subtype.ext (fix ⟨u.val,beltZero_center _⟩)
  have gu : G.toHomeomorph.symm u=u := G.toHomeomorph.symm_apply_eq.2 fu.symm
  have tend : Tendsto G.toHomeomorph.symm (𝓝 u) (𝓝 u) := by
    simpa only [ContinuousAt,gu] using (G.toHomeomorph.symm.continuous.continuousAt (x:=u) : Tendsto _ (𝓝 u) (𝓝 (G.toHomeomorph.symm u)))
  filter_upwards [tend.eventually (sides x hx he)] with y hy
  rw [G.toHomeomorph.apply_symm_apply] at hy
  exact ⟨hy.1.symm,hy.2.symm⟩

namespace BeltCapChart

variable {k p r : ℕ} {t : ℝ}

theorem sphereMap_center (C : BeltCapChart k p r t) (x : Cube k) :
    C.sphereMap (capCenter ((p+1)+r) x) =
      beltZero (p+r) ⟨(C.angular.toHomeomorph x).val,(C.angular.toHomeomorph x).2.1⟩ := by
  apply Subtype.ext
  change (C.chart.toHomeomorph _).val=_
  rw [C.eval]
  simp [capCenter,beltZero]

private theorem eventually_sides (C : BeltCapChart k p r t)
    (G : PLEquiv (beltSphere k (p+r)) (beltSphere k (p+r))) (sign : BeltWallSides G t)
    (fix : ∀ x : beltCenter k (p+r), (G.toHomeomorph ⟨x.val,beltCenter_subset _ _ x.2⟩).val=x.val)
    (x : Cube k) :
    ∀ᶠ z in 𝓝 (capCenter ((p+1)+r) x),
      (G.toHomeomorph (C.sphereMap z)).val ∈ beltCap k (p+r) t ∧
      (angularHeight k (G.toHomeomorph (C.sphereMap z)).val.1.1=t ↔ z.val.1 ∈ CubeBd k) := by
  let a := C.angular.toHomeomorph x
  let u := beltZero (p+r) ⟨a.val,a.2.1⟩
  have fu : G.toHomeomorph u=u := Subtype.ext (fix ⟨u.val,beltZero_center _⟩)
  have tend : Tendsto C.sphereMap (𝓝 (capCenter _ x)) (𝓝 u) := by
    simpa only [ContinuousAt,C.sphereMap_center] using (C.continuous_sphereMap.continuousAt (x:=capCenter _ x) : Tendsto _ (𝓝 (capCenter _ x)) (𝓝 (C.sphereMap (capCenter _ x))))
  have tg : Tendsto G.toHomeomorph (𝓝 u) (𝓝 u) := by
    simpa only [ContinuousAt,fu] using (G.toHomeomorph.continuous.continuousAt (x:=u) : Tendsto _ (𝓝 u) (𝓝 (G.toHomeomorph u)))
  let height (y : beltSphere k (p+r)) := angularHeight k y.val.1.1
  have cont : Continuous height := (continuous_apply (Fin.last k)).comp
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have sides : ∀ᶠ y in 𝓝 u,
      (height y ≤ t ↔ height (G.toHomeomorph y) ≤ t) ∧ (height y < t ↔ height (G.toHomeomorph y) < t) := by
    rcases lt_or_eq_of_le a.2.2 with h | h
    · have low : {y | height y < t} ∈ 𝓝 u := (isOpen_lt cont continuous_const).mem_nhds h
      filter_upwards [low,tg low] with y hy hy'
      exact ⟨iff_of_true hy.le hy'.le,iff_of_true hy hy'⟩
    · exact sign a.val a.2.1 h
  have win : {y : beltSphere k (p+r) | y.val ∈ beltWindow k (p+r)} ∈ 𝓝 u :=
    ((beltWindow_open k (p+r)).preimage continuous_subtype_val).mem_nhds (by simp [u,beltZero,beltWindow])
  filter_upwards [tend sides,tend (tg win)] with z sz gz
  have low : height (C.sphereMap z) ≤ t := (C.chart.toHomeomorph z).2.1.2
  have low' := sz.1.1 low
  refine ⟨cap_of_window _ gz low',Iff.trans ?_ (C.wall z)⟩
  change height (G.toHomeomorph (C.sphereMap z))=t ↔ height (C.sphereMap z)=t
  exact ⟨fun h => low.eq_of_not_lt (fun lt => (sz.2.1 lt).ne h),fun h => low'.eq_of_not_lt (fun lt => (sz.2.2 lt).ne h)⟩

/-- In cap coordinates the global gauge restricts to a compact two-sided germ
of positive uniform width. Its action agrees with the sphere map everywhere
on its source, and it preserves the entire boundary cylinder there. -/
theorem exists_markedCapGerm (C : BeltCapChart k p r t)
    (G : PLEquiv (beltSphere k (p+r)) (beltSphere k (p+r)))
    (fix : ∀ x : beltCenter k (p+r), (G.toHomeomorph ⟨x.val,beltCenter_subset _ _ x.2⟩).val=x.val)
    (sign : BeltWallSides G t) :
    ∃ A : MarkedCapGerm (Cube k) (CubeBd k) ((p+1)+r), ∀ z : A.source,
      (C.chart.toHomeomorph ⟨(A.change.toHomeomorph z).val,A.target_sub (A.change.toHomeomorph z).2⟩).val =
      (G.toHomeomorph (C.sphereMap ⟨z.val,A.source_sub z.2⟩)).val := by
  apply exists_markedCapGerm_of_chart (Wall:={y | angularHeight k y.1.1=t})
    (isCell_cube k).isCompactPolyhedron C.chart (beltCap_subset_sphere _ _ _) G
  · intro x
    change G.toHomeomorph (C.sphereMap (capCenter _ x))=C.sphereMap (capCenter _ x)
    rw [C.sphereMap_center]
    exact Subtype.ext (fix ⟨_,beltZero_center _⟩)
  · exact C.wall
  · exact C.eventually_sides G sign fix
  · have fi (x : beltCenter k (p+r)) :
        (G.symm.toHomeomorph ⟨x.val,beltCenter_subset _ _ x.2⟩).val=x.val := by
      let z : beltSphere k (p+r) := ⟨x.val,beltCenter_subset _ _ x.2⟩
      have h : G.toHomeomorph z=z := Subtype.ext (fix x)
      exact congrArg Subtype.val (G.toHomeomorph.symm_apply_eq.2 h.symm)
    intro x
    exact (C.eventually_sides G.symm (sign.symm fix) fi x).mono fun z hz => hz.1

end BeltCapChart

end TopComb.MW.LinearFrame.LML

module

public import TopComb.MW.LML.FixedAngularModel
public import TopComb.MW.LML.FixedSheet

@[expose] public section

/-!
# The standard fixed-sheet box at an angular cut

The last angular coordinate is a genuine product interval in the box. Cutting
at any interior ribbon height gives two ambient balls, and the wall is exactly
the lower-dimensional standard box with the last coordinate inserted.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Module TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

private theorem heightBox_boundary {m : ℕ} {lo hi : ℝ} (hlt : lo < hi) {z : V m × ℝ} (hz : z ∈ heightBox m lo hi) :
    z ∈ plBoundary (m+1) (heightBox m lo hi) ↔ z.1 ∈ CubeBd m ∨ z.2 = lo ∨ z.2 = hi := by
  have hb := heightBox_ball m hlt
  have hc := hb.isCompactPolyhedron'.isCompact.isClosed
  rw [plBoundary_eq_frontier_of_finrank (by simp) hb hc,hc.frontier_eq,mem_sdiff,and_iff_right hz,
    heightBox,interior_prod_eq,interior_Icc,interior_closedBall _ one_ne_zero]
  simp only [Set.mem_prod, mem_ball_zero_iff, CubeBd, mem_sphere_zero_iff_norm, mem_Ioo]
  have ha := mem_closedBall_zero_iff.1 hz.1
  have hl := hz.2.1
  have hu := hz.2.2
  grind

private theorem heightBoxCut (m : ℕ) {lo t hi : ℝ} (ht : t ∈ Ioo lo hi) :
    LevelCutGeometry m (heightBox m lo hi) Prod.snd t := by
  have loSide : cutSide (heightBox m lo hi) Prod.snd t true = heightBox m lo t := by
    ext z
    change (_ ∧ z.2 ∈ Icc lo hi) ∧ z.2 ≤ t ↔ _ ∧ z.2 ∈ Icc lo t
    have hu := ht.2
    simp only [mem_Icc]
    grind
  have hiSide : cutSide (heightBox m lo hi) Prod.snd t false = heightBox m t hi := by
    ext z
    change (_ ∧ z.2 ∈ Icc lo hi) ∧ t ≤ z.2 ↔ _ ∧ z.2 ∈ Icc t hi
    have hl := ht.1
    simp only [mem_Icc]
    grind
  let P := cutLevel (heightBox m lo hi) Prod.snd t
  let l := (ContinuousAffineMap.id ℝ (V m)).prod (ContinuousAffineMap.const ℝ _ t)
  have im : l '' Cube m = P := by
    ext z
    exact ⟨fun ⟨_,hx,e⟩ => e ▸ ⟨⟨hx,ht.1.le,ht.2.le⟩,rfl⟩,fun hz => ⟨z.1,hz.1.1,Prod.ext rfl hz.2.symm⟩⟩
  let e := PLEquiv.ofInjOn' (isCell_cube _).isCompactPolyhedron (isPLOn_continuousAffineMap l _)
    (show InjOn l (Cube m) from fun _ _ _ _ h => congrArg Prod.fst h) im
  have ev (x : Cube m) : (e.toHomeomorph x : V m × ℝ) = (x.val,t) := PLEquiv.ofInjOn'_apply _ _ _ _ _
  refine ⟨fun s => ?_,(isPLBall_closedBall _).of_plEquiv e, fun s z hz => ?_, fun z hz => ?_⟩
  · cases s
    · exact hiSide ▸ heightBox_ball _ ht.2
    · exact loSide ▸ heightBox_ball _ ht.1
  · rw [heightBox_boundary (ht.1.trans ht.2) hz.1]
    cases s
    · rw [hiSide,heightBox_boundary ht.2 (hiSide.le hz)]
      have ht' : t ≤ z.2 := hz.2
      have hl := ht.1
      grind
    · rw [loSide,heightBox_boundary ht.1 (loSide.le hz)]
      have ht' : z.2 ≤ t := hz.2
      have hu := ht.2
      grind
  · obtain ⟨x,he⟩ := e.toHomeomorph.surjective ⟨z,hz⟩
    have eq : (e.toHomeomorph x : V m × ℝ) = z := congrArg Subtype.val he
    rw [heightBox_boundary (ht.1.trans ht.2) hz.1, ← eq,e.image_plBoundary (isPLBall_closedBall _),
      plBoundary_closedBall,ev]
    simp [ht.1.ne', ht.2.ne, CubeBd]

abbrev boxAngularHeight (k q β : ℕ) (z : QPoint (k+1) q β) := angularHeight (k+1) z.1

/-- Include a lower standard box in a given angular slice of the upper box. -/
def boxAngularInsert (k q β : ℕ) (t : ℝ) (z : QPoint k q β) : QPoint (k+1) q β := (Fin.snoc z.1 t,z.2)

private theorem snoc_radius_two {m : ℕ} {u : V m} {t : ℝ} :
    (Fin.snoc u t : V (m+1)) ∈ closedBall 0 2 ↔ u ∈ closedBall 0 2 ∧ t ∈ Icc (-2) 2 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, Set.mem_Icc, abs_le]

private def boxJoin (k q β : ℕ) : QPoint k q β × ℝ →ᴬ[ℝ] QPoint (k+1) q β :=
  let p := (ContinuousLinearMap.fst ℝ (QPoint k q β) ℝ).toContinuousAffineMap
  let h := (ContinuousLinearMap.snd ℝ (QPoint k q β) ℝ).toContinuousAffineMap
  let x := (ContinuousLinearMap.fst ℝ (V (k+1)) (V q × V β)).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ (V (k+1)) (V q × V β)).toContinuousAffineMap
  ((snocL (k+1)).comp ((x.comp p).prod h)).prod (b.comp p)

private theorem join_value {k q β : ℕ} (z : QPoint k q β × ℝ) :
    boxJoin k q β z = boxAngularInsert k q β z.2 z.1 := rfl

private theorem box_insert_iff {k q β : ℕ} {r t : ℝ} {z : QPoint k q β} :
    boxAngularInsert k q β t z ∈ ribbonBox (k+1) q β r ↔ z ∈ ribbonBox k q β r ∧ t ∈ Icc (-2) 2 := by
  change ((Fin.snoc z.1 t : V ((k+1)+1)) ∈ closedBall 0 2 ∧ _) ↔ (_ ∧ _) ∧ _
  rw [snoc_radius_two]
  tauto

private theorem eq_insert {k q β : ℕ} (w : QPoint (k+1) q β) :
    boxAngularInsert k q β (boxAngularHeight k q β w) (Fin.init w.1,w.2) = w :=
  Prod.ext (Fin.snoc_init_self _) rfl

private theorem join_injective (k q β : ℕ) : Function.Injective (boxJoin k q β) := by
  intro x y h
  have a := congrArg (fun w : QPoint (k+1) q β => Fin.init w.1) h
  have b := congrArg (fun w : QPoint (k+1) q β => w.2) h
  have c := congrArg (boxAngularHeight k q β) h
  simp only [join_value,boxAngularInsert,angularHeight,boxAngularHeight,Fin.init_snoc,Fin.snoc_last] at a b c
  exact Prod.ext (Prod.ext a b) c

private theorem exists_boxJoin (k q β : ℕ) {r : ℝ} :
    ∃ j : PLEquiv (ribbonBox k q β r ×ˢ Icc (-2:ℝ) 2) (ribbonBox (k+1) q β r),
      ∀ z, (j.toHomeomorph z : QPoint (k+1) q β) = boxAngularInsert k q β z.val.2 z.val.1 := by
  let P := ribbonBox k q β r ×ˢ Icc (-2:ℝ) 2
  have cp : IsCompactPolyhedron P := UKCollar.isCompactPolyhedron_prod (isCell_ribbonBox _ _ _ _).isCompactPolyhedron
    (show IsConvexCell (Icc (-2:ℝ) 2) from ⟨isConvexPolyhedron_Icc_real _ _,isCompact_Icc⟩).isCompactPolyhedron
  have im : boxJoin k q β '' P = ribbonBox (k+1) q β r := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact box_insert_iff.2 hw
    · intro hz
      have eq := eq_insert z
      exact ⟨((Fin.init z.1,z.2),boxAngularHeight k q β z),box_insert_iff.1 (eq.symm ▸ hz),eq⟩
  let e := PLEquiv.ofInjOn' cp (isPLOn_continuousAffineMap (boxJoin k q β) _) (join_injective k q β).injOn im
  exact ⟨e,fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z⟩

/-- The model satisfies all four ambient cut assertions, with its intrinsic dimensions. -/
theorem angularBoxCut (k q β : ℕ) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-1) 1) :
    LevelCutGeometry (k+1+(q+β)) (ribbonBox (k+1) q β r) (boxAngularHeight k q β) t := by
  let n := k+1+(q+β)
  let b := (isPLBall_closedBall n).some.symm.trans (isPLBall_ribbonBox k q β hr).some
  obtain ⟨u,hu⟩ := exists_cartesianEquiv b (PLEquiv.refl (Icc (-2:ℝ) 2))
  obtain ⟨j,hj⟩ := exists_boxJoin k q β (r := r)
  have ht' : t ∈ Ioo (-2) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply (heightBoxCut n ht').of_plEquiv (heightBox_ball _ (by norm_num)) (u.trans j)
  intro x
  have h : boxAngularHeight k q β ((u.trans j).toHomeomorph x) = x.val.2 := by
    change boxAngularHeight k q β (j.toHomeomorph (u.toHomeomorph x)) = _
    rw [hj,hu]
    simp [boxAngularHeight,angularHeight,boxAngularInsert,PLEquiv.refl]
  simp only [h, iff_self, and_self]

/-- The lower-box parametrization of the entire wall, including its transverse coordinates. -/
theorem exists_angularBoxWall (k q β : ℕ) {r t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ∃ e : PLEquiv (ribbonBox k q β r) (cutLevel (ribbonBox (k+1) q β r) (boxAngularHeight k q β) t),
      ∀ z, (e.toHomeomorph z : QPoint (k+1) q β) = boxAngularInsert k q β t z := by
  let l := (boxJoin k q β).comp ((ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ t))
  have ht' : t ∈ Icc (-2) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have im : l '' ribbonBox k q β r = cutLevel (ribbonBox (k+1) q β r) (boxAngularHeight k q β) t := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨box_insert_iff.2 ⟨hx,ht'⟩,?_⟩
      change (Fin.snoc x.1 t : V ((k+1)+1)) (Fin.last (k+1)) = t
      simp
    · rintro ⟨hz,he⟩
      have eq := eq_insert z
      rw [he] at eq
      exact ⟨(Fin.init z.1,z.2),(box_insert_iff.1 (eq.symm ▸ hz)).1,eq⟩
  have inj : Function.Injective l := fun _ _ h =>
    congrArg Prod.fst (join_injective k q β (show boxJoin k q β (_,t) = boxJoin k q β (_,t) from h))
  let e := PLEquiv.ofInjOn' (isCell_ribbonBox _ _ _ _).isCompactPolyhedron (isPLOn_continuousAffineMap l _) inj.injOn im
  exact ⟨e,fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z⟩

end TopComb.MW.LinearFrame.LML

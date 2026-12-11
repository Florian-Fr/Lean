module

public import TopComb.MW.LML.Cup
public import TopComb.Unknot.LMLHudsonProductCut

@[expose] public section

/-!
# The angular hemispheres at an interior height of the cube sphere

At a cut value `−1 < t < 1`, the two closed hemispheres are PL disks. Both
parametrizations send a boundary point `x` to the literal point `Fin.snoc x t`.
Rescaling the height of the cup gives this agreement even away from height zero.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti SwapModel UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

abbrev angularHeight (k : ℕ) (x : V (k+1)) : ℝ := x (Fin.last k)

abbrev angularSide (k : ℕ) (t : ℝ) (s : Bool) : Set (V (k+1)) :=
  TopComb.MW.LML.cutSide (CubeBd (k+1)) (angularHeight k) t s

private def poleHeight (s : Bool) : ℝ := if s then -1 else 1

private theorem pole_ne (s : Bool) {t : ℝ} (ht : t ∈ Ioo (-1) 1) : poleHeight s ≠ t := by
  cases s
  · exact ht.2.ne'
  · exact ht.1.ne

private theorem snoc_rim_iff {k : ℕ} {x : V k} {u : ℝ} :
    (Fin.snoc x u : V (k+1)) ∈ CubeBd (k+1) ↔
      ‖x‖ ≤ 1 ∧ u ∈ Icc (-1) 1 ∧ (‖x‖ = 1 ∨ u = -1 ∨ u = 1) := by
  have bd (y : V (k+1)) : y ∈ CubeBd (k+1) ↔ y ∈ Cube (k+1) ∧ y ∉ ball 0 1 := by
    simp only [CubeBd, Cube, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      le_antisymm_iff]
  rw [bd, snoc_mem_cube, snoc_mem_ball]
  simp only [Cube, mem_closedBall_zero_iff, mem_ball_zero_iff, abs_lt, mem_Icc]
  grind

/-- A slice of the cube sphere at an interior height is exactly the lower-rank cube sphere. -/
theorem snoc_angular_rim {k : ℕ} {x : V k} {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    (Fin.snoc x t : V (k+1)) ∈ CubeBd (k+1) ↔ x ∈ CubeBd k := by
  rw [snoc_rim_iff, CubeBd, mem_sphere_zero_iff_norm]
  have lo := ht.1
  have hi := ht.2
  simp only [mem_Icc]
  grind

private theorem segment_iff (s : Bool) {u t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    (if s then u ∈ Icc (-1) t else u ∈ Icc t 1) ↔
      ∃ c ∈ Icc (0:ℝ) 1, u = t + (poleHeight s-t)*c := by
  cases s
  · change u ∈ Icc t 1 ↔ ∃ c ∈ Icc (0:ℝ) 1, u = t+(1-t)*c
    have hp : 0 < 1-t := sub_pos.2 ht.2
    constructor
    · intro h
      exact ⟨(u-t)/(1-t), ⟨div_nonneg (sub_nonneg.2 h.1) hp.le, (div_le_one hp).2 (by linarith [h.2])⟩,
        by field_simp; ring⟩
    · rintro ⟨c, ⟨h₀,h₁⟩,rfl⟩
      exact ⟨by nlinarith, by nlinarith [mul_nonneg hp.le (sub_nonneg.2 h₁)]⟩
  · change u ∈ Icc (-1) t ↔ ∃ c ∈ Icc (0:ℝ) 1, u = t+(-1-t)*c
    have hp : 0 < 1+t := by linarith [ht.1]
    constructor
    · intro h
      exact ⟨(t-u)/(1+t), ⟨div_nonneg (sub_nonneg.2 h.2) hp.le, (div_le_one hp).2 (by linarith [h.1])⟩,
        by field_simp; ring⟩
    · rintro ⟨c, ⟨h₀,h₁⟩,rfl⟩
      exact ⟨by nlinarith [mul_nonneg hp.le (sub_nonneg.2 h₁)], by nlinarith⟩

private theorem snoc_side_iff {k : ℕ} {x : V k} {u t : ℝ} (ht : t ∈ Ioo (-1) 1) (s : Bool) :
    (Fin.snoc x u : V (k+1)) ∈ angularSide k t s ↔
      (‖x‖ ≤ 1 ∧ u = poleHeight s) ∨ (‖x‖ = 1 ∧ ∃ c ∈ Icc (0:ℝ) 1, u = t+(poleHeight s-t)*c) := by
  rw [← segment_iff s ht]
  change ((Fin.snoc x u : V (k+1)) ∈ CubeBd (k+1) ∧
    (if s then angularHeight k (Fin.snoc x u) ≤ t else t ≤ angularHeight k (Fin.snoc x u))) ↔ _
  rw [snoc_rim_iff]
  have hl := ht.1
  have hu := ht.2
  cases s <;> simp only [angularHeight, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, poleHeight, mem_Icc] <;> grind

private theorem ordinaryCup_iff {k : ℕ} {x : V k} {u : ℝ} :
    (x,u) ∈ cupSet 2 1 (3/2) ↔ (‖x‖ ≤ 1 ∧ u=2) ∨ (‖x‖=1 ∧ u ∈ Icc (1/2) 2) := by
  change (_ ∨ ‖x‖=1 ∧ ∃ c ∈ Icc (0:ℝ) (3/2), u=2-1*c) ↔ _
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,⟨h₀,h₁⟩,rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨2-u, ⟨by linarith, by linarith⟩, by ring⟩

private def capHeight (s : Bool) (t h : ℝ) := t+(poleHeight s-t)*((2*h-1)/3)

private def angularDisk (k : ℕ) (s : Bool) (t : ℝ) (x : V k) : V (k+1) :=
  Fin.snoc (cupDisk x).1 (capHeight s t (cupDisk x).2)

private theorem capHeight_inj (s : Bool) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    Function.Injective (capHeight s t) := by
  intro a b h
  have e := mul_left_cancel₀ (sub_ne_zero.2 (pole_ne s ht)) (add_left_cancel h)
  linarith

private theorem angularDisk_pl (k : ℕ) (s : Bool) (t : ℝ) : TauCeti.IsPLOn (angularDisk k s t) univ := by
  obtain ⟨hx,hh⟩ := isPLOn_prod_iff.1 (isPLOn_cupDisk (n := k))
  have h := isPLOn_add (isPLOn_const' t univ) (isPLOn_const_mul
    (isPLOn_add (isPLOn_const_mul hh 2) (isPLOn_const' (-1) univ)) ((poleHeight s-t)/3))
  exact ((isPLOn_continuousAffineMap (snocL k) univ).comp (hx.prodMk h) (mapsTo_univ _ _)).congr
    (fun x _ => by
      change (Fin.snoc (cupDisk x).1 (capHeight s t (cupDisk x).2) : V (k+1)) =
        Fin.snoc (cupDisk x).1 (t+(poleHeight s-t)/3*(2*(cupDisk x).2 + -1))
      apply congrArg (fun u : ℝ => (Fin.snoc (cupDisk x).1 u : V (k+1)))
      unfold capHeight
      ring)

private theorem angularDisk_image (k : ℕ) (s : Bool) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    angularDisk k s t '' Cube k = angularSide k t s := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (snoc_side_iff ht s).2
    rcases (ordinaryCup_iff (x := (cupDisk x).1) (u := (cupDisk x).2)).1
      (image_cupDisk ▸ mem_image_of_mem cupDisk hx) with h | h
    · exact Or.inl ⟨h.1, by rw [h.2]; unfold capHeight; ring⟩
    · exact Or.inr ⟨h.1, _, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩, rfl⟩
  · intro hw
    have h := (snoc_side_iff (x := Fin.init w) (u := w (Fin.last k)) ht s).1 ((Fin.snoc_init_self w).symm ▸ hw)
    have pre (u : ℝ) (hz : (Fin.init w,u) ∈ cupSet 2 1 (3/2)) (he : capHeight s t u = w (Fin.last k)) :
        w ∈ angularDisk k s t '' Cube k := by
      obtain ⟨x,hx,eq⟩ := (image_cupDisk (n := k)).ge hz
      exact ⟨x,hx,by rw [angularDisk,eq]; exact (congrArg (Fin.snoc (Fin.init w)) he).trans (Fin.snoc_init_self w)⟩
    rcases h with h | ⟨hx,c,⟨h₀,h₁⟩,he⟩
    · exact pre 2 (ordinaryCup_iff.2 (Or.inl ⟨h.1,rfl⟩)) (by rw [h.2]; unfold capHeight; ring)
    · exact pre ((3*c+1)/2) (ordinaryCup_iff.2 (Or.inr ⟨hx,by constructor <;> linarith⟩))
        (by rw [he]; unfold capHeight; ring)

/-- The actual hemisphere parametrizations have exactly the prescribed common equator. -/
theorem exists_angularDisk (k : ℕ) (s : Bool) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ∃ e : PLEquiv (Cube k) (angularSide k t s),
      (∀ x (hx : x ∈ CubeBd k), (e.toHomeomorph ⟨x,sphere_subset_closedBall hx⟩ : V (k+1)) = Fin.snoc x t) ∧
      ∀ x, angularHeight k (e.toHomeomorph x) = t ↔ x.val ∈ CubeBd k := by
  have inj : InjOn (angularDisk k s t) (Cube k) := by
    intro x hx y hy h
    apply cupDisk_inj hx hy
    apply Prod.ext
    · simpa only [angularDisk, Fin.init_snoc] using congrArg Fin.init h
    · apply capHeight_inj s ht
      simpa only [angularDisk, Fin.snoc_last] using congrFun h (Fin.last k)
  let e := PLEquiv.ofInjOn' (isCell_cube k).isCompactPolyhedron ((angularDisk_pl k s t).mono (subset_univ _))
    inj (angularDisk_image k s ht)
  have eq (x : Cube k) : (e.toHomeomorph x : V (k+1)) = angularDisk k s t x := PLEquiv.ofInjOn'_apply _ _ _ _ x
  refine ⟨e, fun x hx => ?_, fun x => ?_⟩
  · rw [eq, angularDisk, cupDisk_apply_rim hx]
    simp [capHeight]
  · rw [eq, angularDisk, angularHeight, Fin.snoc_last, ← cupDisk_height_eq_half x.2]
    have half : capHeight s t (1/2) = t := by simp [capHeight]
    exact ⟨fun h => capHeight_inj s ht (h.trans half.symm), fun h => h ▸ half⟩

end TopComb.MW.LinearFrame.LML

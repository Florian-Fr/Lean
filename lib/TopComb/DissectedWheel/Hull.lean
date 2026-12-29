module

public import TopComb.DissectedWheel.Regions
public import TopComb.WheelPartitions.Rays

/-!
# The triangles and rays of a diagonally dissected wheel

Conversion of the half-plane formulas to convex hulls and cones.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopComb.NestedPartitions

namespace TopComb.DissectedWheel

variable {t d w a h s : ℝ}

/-- Midpoint of the diagonal. -/
def hub (t : ℝ) : Plane := !₂[0,t]

/-- Right or left endpoint of the diagonal. -/
def base (t w s : ℝ) : Plane := !₂[s*w,t]

/-- Vertex opposite the diagonal in one of the half-planes. -/
def tip (t d a h : ℝ) : Plane := !₂[a*h,t+d*h]

/-- The three vertices of one triangle. -/
def vertices (t d w a h : ℝ) : Set Plane := {base t w 1, base t w (-1), tip t d a h}

theorem y_mix (p r : Plane) {u v : ℝ} (he : u + v = 1) :
    y t d (u • p + v • r) = u * y t d p + v * y t d r := by
  simp [y]
  linear_combination d*t * he

theorem q_mix (p r : Plane) {u v : ℝ} (he : u + v = 1) :
    q t d a (u • p + v • r) = u * q t d a p + v * q t d a r := by
  simp [q, y_mix _ _ he]
  ring

theorem wall_mix (p r : Plane) {u v : ℝ} (he : u + v = 1) :
    wall t d w a h s (u • p + v • r) =
      u * wall t d w a h s p + v * wall t d w a h s r := by
  rw [wall, y_mix _ _ he, q_mix _ _ he]
  unfold wall
  linear_combination w*h * he

theorem convex_wall (t d w a h s : ℝ) : Convex ℝ {p | wall t d w a h s p ≤ 0} := by
  intro p hp r hr u v hu hv he
  exact (wall_mix p r he).trans_le
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hp) (mul_nonpos_of_nonneg_of_nonpos hv hr))

theorem convex_core (t d w a h : ℝ) : Convex ℝ (core t d w a h) := by
  have cy : Convex ℝ (half t d) := by
    intro p hp r hr u v hu hv he
    exact (y_mix p r he).ge.trans' (add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hr))
  exact cy.inter ((convex_wall ..).inter (convex_wall ..))

theorem convex_outer (t d w a h s : ℝ) : Convex ℝ (outer t d w a h s) := by
  rintro p ⟨hp, hq, hw⟩ r ⟨hp',hq',hw'⟩ u v hu hv he
  simp only [outer, mem_ofPred_eq, y_mix _ _ he, q_mix _ _ he, wall_mix _ _ he]
  refine ⟨add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hp'),?_,
    add_nonneg (mul_nonneg hu hw) (mul_nonneg hv hw')⟩
  linarith only [mul_nonneg hu hq, mul_nonneg hv hq']

theorem y_tip (hd : d*d = 1) : y t d (tip t d a h) = h := by
  simp [y,tip,← mul_assoc,hd]

theorem vertices_subset (hd : d*d = 1) (hw : 0 < w) (hh : 0 < h) :
    vertices t d w a h ⊆ core t d w a h := by
  simp only [vertices, insert_subset_iff, singleton_subset_iff, core, mem_ofPred_eq, wall, q,
    y_tip hd]
  simp [y,base,tip]
  repeat' first | constructor | nlinarith [mul_pos hw hh]

theorem coordinates (hw : 0 < w) (hh : 0 < h) (p : Plane) :
    wall t d w a h s p = w*h * (s * q t d a p / w + y t d p / h - 1) := by
  unfold wall
  field_simp
  ring

theorem core_hull (hd : d*d = 1) (hw : 0 < w) (hh : 0 < h) :
    core t d w a h = convexHull ℝ (vertices t d w a h) := by
  refine Subset.antisymm ?_ (convexHull_min (vertices_subset hd hw hh) (convex_core ..))
  rintro p ⟨hy,hr,hl⟩
  rw [coordinates hw hh] at hr hl
  have hx := nonpos_of_mul_nonpos_right hr (mul_pos hw hh)
  have hx' := nonpos_of_mul_nonpos_right hl (mul_pos hw hh)
  let r := q t d a p / w
  let b := y t d p / h
  have h1 : r + b ≤ 1 := by simpa [r,b,sub_nonpos] using hx
  have h2 : -r + b ≤ 1 := by simpa only [r,b,neg_one_mul,neg_div,sub_nonpos] using hx'
  let c : Fin 3 → ℝ := ![(1-b+r)/2,(1-b-r)/2,b]
  let V : Fin 3 → Plane := ![base t w 1,base t w (-1),tip t d a h]
  have e : p = ∑ i, c i • V i := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, V, base, tip, c, r, b, q, y] <;> field_simp
    · ring
    · ring_nf; rw [pow_two d, hd]; ring
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro i _
    have hb : 0 ≤ b := div_nonneg hy hh.le
    fin_cases i <;> simp [c] <;> linarith
  · simp [Fin.sum_univ_three,c]
    ring
  · intro i _
    apply subset_convexHull
    fin_cases i <;> simp [V,vertices]

theorem outer_exterior (hd : d*d = 1) (hw : 0 < w) (hh : 0 < h) (hs : s*s = 1) :
    outer t d w a h s = WheelPartitions.exterior (hub t) (base t w s) (tip t d a h) := by
  ext p
  constructor
  · rintro ⟨hy,hq,he⟩
    rw [coordinates hw hh] at he
    refine ⟨_,_,div_nonneg hq hw.le,div_nonneg hy hh.le,
      sub_nonneg.mp (nonneg_of_mul_nonneg_right he (mul_pos hw hh)),?_⟩
    ext i
    fin_cases i <;> simp [hub,base,tip,q,y] <;> field_simp <;> ring_nf
    · rw [pow_two s,hs]
      ring
    · rw [pow_two d,hd]
      ring
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    let x := hub t + u • (base t w s - hub t) + v • (tip t d a h - hub t)
    have hy : y t d x = v*h := by
      simp [x,y,hub,base,tip]
      linear_combination v*h*hd
    have hq : s * q t d a x = u*w := by
      rw [q,hy]
      simp [x,hub,base,tip]
      linear_combination u*w*hs
    change 0 ≤ y t d x ∧ 0 ≤ s * q t d a x ∧ 0 ≤ wall t d w a h s x
    rw [coordinates hw hh,hy,hq,mul_div_cancel_right₀ _ hw.ne',mul_div_cancel_right₀ _ hh.ne']
    exact ⟨mul_nonneg hv hh.le, mul_nonneg hu hw.le,
      mul_nonneg (mul_pos hw hh).le (sub_nonneg.mpr he)⟩

end TopComb.DissectedWheel

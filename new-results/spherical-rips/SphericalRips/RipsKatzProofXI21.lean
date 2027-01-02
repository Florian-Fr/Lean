import SphericalRips.RipsKatzProofDet
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Euclid XI.21: the face angles of a convex polyhedral angle sum to at most `2π`

Used in the proof of Katz's tiling lemma (Katz, *Diameter-extremal subsets of spheres*, Discrete
Comput. Geom. **4** (1989), Lemma 3.2: "a convex simple closed curve on `S²` has length at most
`2π`"). A convex polygon is given by a finite set `V ⊂ ℝ³` and a successor map `σ` (a
permutation of `V`), and *strict convexity* is the condition `0 < det3 v (σ v) w` for every
`w ∈ V` other than `v, σ v`.

* `polygon_angle_sum`: for a strictly convex polygon in an affine plane `⟪ν, ·⟫ = 1`, the
  interior angles sum to `(n - 2) π`; by removing one vertex at a time.
* `sum_angle_le_two_pi` (**Euclid XI.21**): if `0 < ⟪ν, z v⟫` for all `v` and the rays `z v`
  are strictly convex in the same sense, then `∑ ∠(z v, z (σ v)) ≤ 2π`. The proof sums the
  trihedral inequality `∠ P⁻ P P⁺ ≤ ∠ P⁻ P O + ∠ O P P⁺` over the vertices of the section by
  `⟪ν, ·⟫ = 1` and uses the angle sums of the triangles `O P P⁺`.
-/

noncomputable section

open Finset Real EuclideanGeometry
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Points of an affine plane -/

section Plane

variable {ν : Eu 3}

/-- Barycentric identity for four points of a plane `⟪ν, ·⟫ = 1`. -/
theorem det3_plane {a b c w : Eu 3} (ha : ⟪ν, a⟫ = 1) (hb : ⟪ν, b⟫ = 1) (hc : ⟪ν, c⟫ = 1)
    (hw : ⟪ν, w⟫ = 1) (h : det3 a b c ≠ 0) :
    det3 b c w + det3 c a w + det3 a b w = det3 a b c := by
  have e := eq_cramer h w
  set α := det3 w b c / det3 a b c
  set β := det3 a w c / det3 a b c
  set γ := det3 a b w / det3 a b c
  have hs : α + β + γ = 1 := by
    have := congrArg (fun z => ⟪ν, z⟫) e
    simp only [inner_add_right, inner_smul_right, ha, hb, hc, hw, mul_one] at this
    linarith
  have h1 : det3 b c w = α * det3 a b c := by
    simp only [α]; rw [div_mul_cancel₀ _ h, det3_cycle]
  have h2 : det3 c a w = β * det3 a b c := by
    simp only [β]; rw [div_mul_cancel₀ _ h]; exact (det3_cycle c a w).symm
  have h3 : det3 a b w = γ * det3 a b c := by
    simp only [γ]; rw [div_mul_cancel₀ _ h]
  rw [h1, h2, h3, ← add_mul, ← add_mul, hs, one_mul]

/-- Barycentric coordinates in a plane `⟪ν, ·⟫ = 1`. -/
theorem eq_bary {a b c w : Eu 3} (h : det3 a b c ≠ 0) :
    w = (det3 b c w / det3 a b c) • a + (det3 c a w / det3 a b c) • b +
      (det3 a b w / det3 a b c) • c := by
  have e := eq_cramer h w
  rwa [← det3_cycle w b c, det3_cycle c a w] at e

end Plane

/-! ## Strictly convex polygons -/

theorem exists_mem_ne2 {ι : Type*} [DecidableEq ι] {V : Finset ι} (hV : 3 ≤ V.card) (a b : ι) :
    ∃ w ∈ V, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push Not at hc
  have : V ⊆ {a, b} := fun w hw => by
    by_cases h : w = a
    · simp [h]
    · simp [hc w hw h]
  have := (card_le_card this).trans card_le_two
  omega

theorem exists_mem_ne3 {ι : Type*} [DecidableEq ι] {V : Finset ι} (hV : 4 ≤ V.card) (a b c : ι) :
    ∃ w ∈ V, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
  by_contra hc
  push Not at hc
  have : V ⊆ {a, b, c} := fun w hw => by
    by_cases h : w = a
    · simp [h]
    by_cases h' : w = b
    · simp [h']
    · simp [hc w hw h h']
  have := (card_le_card this).trans card_le_three
  omega

/-- A strictly convex polygon: `σ` permutes the finite index set `V`, and every other vertex
`P w` lies strictly to the left of each edge `P v → P (σ v)`. -/
structure IsConvexPolygon {ι : Type*} (V : Finset ι) (σ : ι → ι) (P : ι → Eu 3) : Prop where
  maps : ∀ v ∈ V, σ v ∈ V
  inj : Set.InjOn σ V
  left : ∀ v ∈ V, ∀ w ∈ V, w ≠ v → w ≠ σ v → 0 < det3 (P v) (P (σ v)) (P w)

namespace IsConvexPolygon

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {σ : ι → ι} {P : ι → Eu 3}
  (hP : IsConvexPolygon V σ P)
include hP

theorem det_nonneg {v w : ι} (hv : v ∈ V) (hw : w ∈ V) : 0 ≤ det3 (P v) (P (σ v)) (P w) := by
  by_cases h1 : w = v
  · rw [h1, det3_self13]
  by_cases h2 : w = σ v
  · rw [h2, det3_self23]
  exact (hP.left v hv w hw h1 h2).le

theorem image_eq : V.image σ = V := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact hP.maps v hv
  · rw [card_image_of_injOn hP.inj]

theorem sum_comp {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ v ∈ V, f (σ v) = ∑ v ∈ V, f v := by
  conv_rhs => rw [← hP.image_eq]
  rw [sum_image hP.inj]

theorem exists_pred {w : ι} (hw : w ∈ V) : ∃ t ∈ V, σ t = w := by
  rw [← hP.image_eq] at hw
  obtain ⟨t, ht, e⟩ := mem_image.1 hw
  exact ⟨t, ht, e⟩

theorem ne_self (hV : 3 ≤ V.card) {v : ι} (hv : v ∈ V) : σ v ≠ v := by
  intro h
  obtain ⟨w, hw, hwv, -⟩ := exists_mem_ne2 hV v v
  have := hP.left v hv w hw hwv (by rw [h]; exact hwv)
  rw [h, det3_self12] at this
  exact lt_irrefl _ this

theorem ne_two (hV : 3 ≤ V.card) {v : ι} (hv : v ∈ V) : σ (σ v) ≠ v := by
  intro h
  obtain ⟨w, hw, h1, h2⟩ := exists_mem_ne2 hV v (σ v)
  have a1 := hP.left v hv w hw h1 h2
  have a2 := hP.left (σ v) (hP.maps v hv) w hw h2 (by rw [h]; exact h1)
  rw [h, det3_swap12] at a2
  linarith

theorem point_ne (hV : 3 ≤ V.card) {v w : ι} (hv : v ∈ V) (hw : w ∈ V) (h : w ≠ v) :
    P w ≠ P v := by
  intro e
  by_cases h2 : w = σ v
  · obtain ⟨x, hx, h1, h3⟩ := exists_mem_ne2 hV v (σ v)
    have := hP.left v hv x hx h1 h3
    rw [← h2, e, det3_self12] at this
    exact lt_irrefl _ this
  · have := hP.left v hv w hw h h2
    rw [e, det3_self13] at this
    exact lt_irrefl _ this

/-- No vertex lies in the triangle spanned by three vertices (with two positive weights). -/
theorem not_mem_triangle {a b c w : ι} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hw : w ∈ V)
    (hwa : w ≠ a) (hwc : w ≠ c) (hac : a ≠ c) {la lb lc : ℝ} (hla : 0 < la)
    (hlb : 0 ≤ lb) (hlc : 0 < lc) (e : P w = la • P a + lb • P b + lc • P c) : False := by
  have h0 : det3 (P w) (P (σ w)) (la • P a + lb • P b + lc • P c) = 0 := by
    rw [← e]; exact det3_self13 _ _
  rw [det3_add3, det3_add3, det3_smul3, det3_smul3, det3_smul3] at h0
  have da := hP.det_nonneg hw ha
  have db := hP.det_nonneg hw hb
  have dc := hP.det_nonneg hw hc
  by_cases hsa : a = σ w
  · have : 0 < det3 (P w) (P (σ w)) (P c) :=
      hP.left w hw c hc (Ne.symm hwc) (fun h => hac (hsa.trans h.symm))
    nlinarith [mul_nonneg hla.le da, mul_nonneg hlb db]
  · have : 0 < det3 (P w) (P (σ w)) (P a) := hP.left w hw a ha (Ne.symm hwa) hsa
    nlinarith [mul_nonneg hlc.le dc, mul_nonneg hlb db]

theorem ne_three (hV : 4 ≤ V.card) {v : ι} (hv : v ∈ V) : σ (σ (σ v)) ≠ v := by
  intro h3
  have hV3 : 3 ≤ V.card := by omega
  set u := σ v
  set u' := σ u
  have hu := hP.maps v hv
  have hu' := hP.maps u hu
  have huv : u ≠ v := hP.ne_self hV3 hv
  have hu'u : u' ≠ u := hP.ne_self hV3 hu
  have hu'v : u' ≠ v := hP.ne_two hV3 hv
  obtain ⟨w, hw, hwv, hwu, hwu'⟩ := exists_mem_ne3 hV v u u'
  have d1 := hP.left v hv w hw hwv hwu
  have d2 := hP.left u hu w hw hwu hwu'
  have d3 := hP.left u' hu' w hw hwu' (by rw [h3]; exact hwv)
  rw [h3] at d3
  have hD := hP.left v hv u' hu' hu'v hu'u
  have e := eq_bary (w := P w) hD.ne'
  exact hP.not_mem_triangle hv hu hu' hw hwv hwu' hu'v.symm (div_pos d2 hD)
    (div_pos d3 hD).le (div_pos d1 hD) e

end IsConvexPolygon

/-! ## Angle additivity inside a convex angle -/

/-- If `x - p = λ (a - p) + μ (c - p)` with `λ, μ > 0`, then `∠ a p x + ∠ x p c = ∠ a p c`. -/
theorem angle_add_of_mem_cone {a c p x : Eu 3} (hac : a ≠ c) (hxp : x ≠ p) {l m : ℝ} (hl : 0 < l)
    (hm : 0 < m) (e : x - p = l • (a - p) + m • (c - p)) : ∠ a p x + ∠ x p c = ∠ a p c := by
  set y : Eu 3 := AffineMap.lineMap a c (m / (l + m))
  have hlm : 0 < l + m := by linarith
  have hy : y - p = (l + m)⁻¹ • (x - p) := by
    simp only [y, AffineMap.lineMap_apply_module, e, smul_add, smul_smul]
    rw [show (1 - m / (l + m)) = l / (l + m) by field_simp; ring]
    rw [show (l + m)⁻¹ * l = l / (l + m) by ring, show (l + m)⁻¹ * m = m / (l + m) by ring]
    have hp : p = (l / (l + m) + m / (l + m)) • p := by
      rw [show l / (l + m) + m / (l + m) = 1 by field_simp, one_smul]
    conv_lhs => rw [hp]
    simp only [smul_sub, add_smul]
    abel
  have hsb : Sbtw ℝ a y c := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨m / (l + m), ⟨by positivity, ?_⟩, rfl⟩, hac⟩
    rw [div_lt_one hlm]; linarith
  exact angle_add_angle_eq_of_sbtw_of_sameRay hsb
    (by
      rw [vsub_eq_sub, vsub_eq_sub, hy]
      exact SameRay.sameRay_pos_smul_left _ (inv_pos.2 hlm))
    hxp

/-! ## The angle sum of a convex polygon -/

/-- Coordinates of a point of the plane `⟪ν, ·⟫ = 1` in the cone at `p` spanned by `a, c`. -/
theorem sub_eq_cone {ν a p c x : Eu 3} (ha : ⟪ν, a⟫ = 1) (hp : ⟪ν, p⟫ = 1) (hc : ⟪ν, c⟫ = 1)
    (hx : ⟪ν, x⟫ = 1) (hD : det3 a p c ≠ 0) :
    x - p = (det3 p c x / det3 a p c) • (a - p) + (det3 a p x / det3 a p c) • (c - p) := by
  have hs := det3_plane ha hp hc hx hD
  have e : x = (det3 p c x / det3 a p c) • a + (det3 c a x / det3 a p c) • p +
      (det3 a p x / det3 a p c) • c := eq_bary hD
  set α := det3 p c x / det3 a p c
  set β := det3 c a x / det3 a p c
  set γ := det3 a p x / det3 a p c
  have hs' : α + β + γ = 1 := by
    simp only [α, β, γ]
    rw [← add_div, ← add_div, hs, div_self hD]
  have hβ : β = 1 - α - γ := by linarith
  rw [e, hβ]
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- **The interior angles of a strictly convex `n`-gon sum to `(n - 2) π`.** -/
theorem polygon_angle_sum {ι : Type*} [DecidableEq ι] {ν : Eu 3} (n : ℕ) (hn : 3 ≤ n) :
    ∀ (V : Finset ι) (σ : ι → ι) (P : ι → Eu 3), V.card = n → (∀ v ∈ V, ⟪ν, P v⟫ = 1) →
      IsConvexPolygon V σ P → ∑ v ∈ V, ∠ (P v) (P (σ v)) (P (σ (σ v))) = ((n : ℝ) - 2) * π := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro V σ P hc hpl hP
    have hV : 3 ≤ V.card := hc.ge
    obtain ⟨a, ha⟩ : V.Nonempty := card_pos.1 (by omega)
    set b := σ a
    set c := σ b
    have hb := hP.maps a ha
    have hc' := hP.maps b hb
    have hba : b ≠ a := hP.ne_self hV ha
    have hcb : c ≠ b := hP.ne_self hV hb
    have hca : c ≠ a := hP.ne_two hV ha
    have hVe : V = {a, b, c} := by
      symm
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hc, card_insert_of_notMem (by simp [hba.symm, hca.symm]),
          card_insert_of_notMem (by simp [hcb.symm]), card_singleton]
    have hσc : σ c = a := by
      have h1 := hP.maps c hc'
      rw [hVe] at h1
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h | h | h
      · exact h
      · exact absurd (hP.inj hc' ha h) hca
      · exact absurd h (hP.ne_self hV hc')
    rw [hVe, sum_insert (by simp [hba.symm, hca.symm]), sum_insert (by simp [hcb.symm]),
      sum_singleton]
    change ∠ (P a) (P b) (P c) + (∠ (P b) (P c) (P (σ c)) + ∠ (P c) (P (σ c)) (P (σ (σ c)))) = _
    rw [hσc, show σ a = b from rfl]
    have hPab : P b ≠ P a := hP.point_ne hV ha hb hba
    have := angle_add_angle_add_angle_eq_pi (P c) hPab
    push_cast
    linarith
  | succ n hn ih =>
    intro V σ P hc hpl hP
    have hV4 : 4 ≤ V.card := by omega
    have hV : 3 ≤ V.card := by omega
    obtain ⟨v₀, hv₀⟩ : V.Nonempty := card_pos.1 (by omega)
    set u := σ v₀ with hu_def
    set u' := σ u with hu'_def
    have hu := hP.maps v₀ hv₀
    have hu' := hP.maps u hu
    obtain ⟨t, ht, htv⟩ := hP.exists_pred hv₀
    set s := σ u' with hs_def
    have hs := hP.maps u' hu'
    have huv : u ≠ v₀ := hP.ne_self hV hv₀
    have hu'u : u' ≠ u := hP.ne_self hV hu
    have hu'v : u' ≠ v₀ := hP.ne_two hV hv₀
    have hsu' : s ≠ u' := hP.ne_self hV hu'
    have hsu : s ≠ u := hP.ne_two hV hu
    have hsv : s ≠ v₀ := hP.ne_three hV4 hv₀
    have htv₀ : t ≠ v₀ := fun h => hP.ne_self hV ht (htv.trans h.symm)
    have htu : t ≠ u := fun h => hu'v (by rw [hu'_def, ← h, htv])
    have htu' : t ≠ u' := fun h => hsv (by rw [hs_def, ← h, htv])
    -- the polygon with `u` removed
    set V' := V.erase u
    let σ' := Function.update σ v₀ u'
    have hσ'v₀ : σ' v₀ = u' := Function.update_self _ _ _
    have hσ'ne {v : ι} (h : v ≠ v₀) : σ' v = σ v := Function.update_of_ne h _ _
    have hP' : IsConvexPolygon V' σ' P := by
      refine ⟨fun v hv => ?_, fun x hx y hy e => ?_, fun v hv w hw hwv hws => ?_⟩
      · have hvV := mem_of_mem_erase hv
        by_cases h : v = v₀
        · rw [h, hσ'v₀]; exact mem_erase.2 ⟨hu'u, hu'⟩
        · rw [hσ'ne h]
          refine mem_erase.2 ⟨fun e => h (hP.inj hvV hv₀ e), hP.maps v hvV⟩
      · have hxV := mem_of_mem_erase hx
        have hyV := mem_of_mem_erase hy
        have hxu := ne_of_mem_erase hx
        have hyu := ne_of_mem_erase hy
        by_cases h1 : x = v₀ <;> by_cases h2 : y = v₀
        · rw [h1, h2]
        · rw [h1, hσ'v₀, hσ'ne h2] at e
          exact absurd (hP.inj hu hyV e).symm hyu
        · rw [h2, hσ'v₀, hσ'ne h1] at e
          exact absurd (hP.inj hxV hu e) hxu
        · rw [hσ'ne h1, hσ'ne h2] at e
          exact hP.inj hxV hyV e
      · have hvV := mem_of_mem_erase hv
        have hwV := mem_of_mem_erase hw
        have hwu := ne_of_mem_erase hw
        by_cases h : v = v₀
        · subst h
          rw [hσ'v₀] at hws ⊢
          by_contra hneg
          push Not at hneg
          have hD := hP.left v hvV u' hu' hu'v hu'u
          have d1 := hP.left v hvV w hwV hwv hwu
          have d2 := hP.left u hu w hwV hwu hws
          have e := eq_bary (w := P w) hD.ne'
          refine hP.not_mem_triangle hvV hu hu' hwV hwv hws hu'v.symm (div_pos d2 hD)
            (div_nonneg ?_ hD.le) (div_pos d1 hD) e
          have := det3_cycle (P u') (P v) (P w)
          have := det3_swap23 (P v) (P u') (P w)
          linarith
        · rw [hσ'ne h] at hws ⊢
          exact hP.left v hvV w hwV hwv hws
    have hc' : V'.card = n := by rw [card_erase_of_mem hu, hc]; rfl
    have ih' := ih V' σ' P hc' (fun v hv => hpl v (mem_of_mem_erase hv)) hP'
    -- compare the two sums
    set f : ι → ℝ := fun v => ∠ (P v) (P (σ v)) (P (σ (σ v)))
    set f' : ι → ℝ := fun v => ∠ (P v) (P (σ' v)) (P (σ' (σ' v)))
    have hv₀' : v₀ ∈ V' := mem_erase.2 ⟨huv.symm, hv₀⟩
    have ht' : t ∈ V'.erase v₀ := mem_erase.2 ⟨htv₀, mem_erase.2 ⟨htu, ht⟩⟩
    have e1 : ∑ v ∈ V, f v = f u + (f v₀ + (f t + ∑ v ∈ (V'.erase v₀).erase t, f v)) := by
      rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hv₀', ← add_sum_erase _ _ ht']
    have e2 : ∑ v ∈ V', f' v = f' v₀ + (f' t + ∑ v ∈ (V'.erase v₀).erase t, f' v) := by
      rw [← add_sum_erase _ _ hv₀', ← add_sum_erase _ _ ht']
    have e3 : ∑ v ∈ (V'.erase v₀).erase t, f' v = ∑ v ∈ (V'.erase v₀).erase t, f v := by
      refine sum_congr rfl fun v hv => ?_
      have hvt := ne_of_mem_erase hv
      have hvv := ne_of_mem_erase (mem_of_mem_erase hv)
      have hvV := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv))
      have hσv : σ v ≠ v₀ := fun e => hvt (hP.inj hvV ht (e.trans htv.symm))
      simp only [f, f', hσ'ne hvv, hσ'ne hσv]
    have ft : f t = ∠ (P t) (P v₀) (P u) := by simp only [f, htv]; rfl
    have ft' : f' t = ∠ (P t) (P v₀) (P u') := by simp only [f', hσ'ne htv₀, htv, hσ'v₀]
    have fv : f v₀ = ∠ (P v₀) (P u) (P u') := rfl
    have fv' : f' v₀ = ∠ (P v₀) (P u') (P s) := by simp only [f', hσ'v₀, hσ'ne hu'v]; rfl
    have fu : f u = ∠ (P u) (P u') (P s) := rfl
    -- angle additivity at `v₀` and at `u'`, and the triangle `v₀ u u'`
    have pl (v : ι) (hv : v ∈ V) := hpl v hv
    have hDA : 0 < det3 (P t) (P v₀) (P u) := by
      have := hP.left t ht u hu htu.symm (by rw [htv]; exact huv); rwa [htv] at this
    have hA := sub_eq_cone (pl t ht) (pl v₀ hv₀) (pl u hu) (pl u' hu') hDA.ne'
    have hm : 0 < det3 (P t) (P v₀) (P u') := by
      have := hP.left t ht u' hu' htu'.symm (by rw [htv]; exact hu'v); rwa [htv] at this
    have A : ∠ (P t) (P v₀) (P u') + ∠ (P u') (P v₀) (P u) = ∠ (P t) (P v₀) (P u) :=
      angle_add_of_mem_cone (hP.point_ne hV hu ht htu) (hP.point_ne hV hv₀ hu' hu'v)
        (div_pos (hP.left v₀ hv₀ u' hu' hu'v hu'u) hDA) (div_pos hm hDA) hA
    have hDB : 0 < det3 (P u) (P u') (P s) := hP.left u hu s hs hsu hsu'
    have hB := sub_eq_cone (pl u hu) (pl u' hu') (pl s hs) (pl v₀ hv₀) hDB.ne'
    have B : ∠ (P u) (P u') (P v₀) + ∠ (P v₀) (P u') (P s) = ∠ (P u) (P u') (P s) :=
      angle_add_of_mem_cone (hP.point_ne hV hs hu hsu.symm) (hP.point_ne hV hu' hv₀ hu'v.symm)
        (div_pos (hP.left u' hu' v₀ hv₀ hu'v.symm hsv.symm) hDB)
        (div_pos (hP.left u hu v₀ hv₀ huv.symm hu'v.symm) hDB) hB
    have C := angle_add_angle_add_angle_eq_pi (P u') (hP.point_ne hV hv₀ hu huv)
    rw [e1, fu, fv, ft]
    rw [e3, fv', ft'] at e2
    rw [e2] at ih'
    push_cast
    linarith

/-- **Euclid XI.21**: the face angles of a convex polyhedral angle sum to at most `2π`. The rays
`z v` lie in the open half-space `⟪ν, ·⟫ > 0` and form a strictly convex polygon. -/
theorem sum_angle_le_two_pi {ι : Type*} [DecidableEq ι] {ν : Eu 3} {V : Finset ι}
    {σ : ι → ι} {z : ι → Eu 3} (hV : 3 ≤ V.card) (hz : ∀ v ∈ V, 0 < ⟪ν, z v⟫)
    (hP : IsConvexPolygon V σ z) :
    ∑ v ∈ V, InnerProductGeometry.angle (z v) (z (σ v)) ≤ 2 * π := by
  set P : ι → Eu 3 := fun v => (⟪ν, z v⟫)⁻¹ • z v
  have hpl (v : ι) (hv : v ∈ V) : ⟪ν, P v⟫ = 1 := by
    simp only [P, inner_smul_right]; exact inv_mul_cancel₀ (hz v hv).ne'
  have hQ : IsConvexPolygon V σ P := by
    refine ⟨hP.maps, hP.inj, fun v hv w hw h1 h2 => ?_⟩
    simp only [P, det3_smul1, det3_smul2, det3_smul3]
    have := hP.left v hv w hw h1 h2
    have := hz v hv
    have := hz w hw
    have := hz (σ v) (hP.maps v hv)
    positivity
  have hsum := polygon_angle_sum V.card hV V σ P rfl hpl hQ
  have hangle (v : ι) (hv : v ∈ V) : InnerProductGeometry.angle (z v) (z (σ v)) =
      ∠ (P v) 0 (P (σ v)) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero]
    simp only [P]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.2 (hz v hv)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.2 (hz _ (hP.maps v hv)))]
  have hP0 (v : ι) (hv : v ∈ V) : P v ≠ 0 := by
    intro h
    have := hpl v hv
    rw [h, inner_zero_right] at this
    exact zero_ne_one this
  -- the trihedral inequality at each vertex, and the triangle sums
  have htri (v : ι) (hv : v ∈ V) : ∠ (P v) (P (σ v)) (P (σ (σ v))) ≤
      ∠ (P v) (P (σ v)) 0 + ∠ 0 (P (σ v)) (P (σ (σ v))) :=
    EuclideanGeometry.angle_le_angle_add_angle _ _ _ _
  have hpi (v : ι) (hv : v ∈ V) : ∠ (P v) 0 (P (σ v)) =
      π - (∠ (P v) (P (σ v)) 0 + ∠ 0 (P v) (P (σ v))) := by
    have := angle_add_angle_add_angle_eq_pi (P (σ v)) (hP0 v hv).symm
    linarith [angle_comm (0 : Eu 3) (P (σ v)) (P v), angle_comm (P (σ v)) (P v) 0]
  have h1 := sum_le_sum htri
  rw [hsum, sum_add_distrib] at h1
  have h2 : ∑ v ∈ V, ∠ (0 : Eu 3) (P (σ v)) (P (σ (σ v))) = ∑ v ∈ V, ∠ 0 (P v) (P (σ v)) :=
    hQ.sum_comp (fun v => ∠ (0 : Eu 3) (P v) (P (σ v)))
  rw [h2] at h1
  rw [sum_congr rfl hangle, sum_congr rfl hpi, sum_sub_distrib, sum_const, nsmul_eq_mul,
    sum_add_distrib]
  linarith

end SphericalRips

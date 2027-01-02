import SphericalRips.RipsKatzProofGap

/-!
# The flower and Katz's tiling lemma

Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom. **4** (1989), Lemma 3.2.
Given the boundary structure `GapBoundary S a D V succ yf` of a maximal convex gap region `D`,
attach to each boundary edge `[p, succ p]` the triangle cone `T p` over `p`, `succ p` and the
centre `c p = -a y p` of the face `F_{y p}` across the edge. Then:

* `cosector_at`: at each vertex `p` the directions `c p`, `succ p`, `pred p`, `c (pred p)` are in
  convex position within an angle smaller than `π` (Katz's cosectors);
* `flower_convex`: the flower `R = D ∪ ⋃ T p` is convex (by merging the triangles one at a time),
  and lies in the cosector half-spaces at every vertex;
* the `2 |V|` rays `p`, `c p` form a strictly convex polygon (`flower_polygon`), so by Euclid XI.21
  (`sum_angle_le_two_pi`) its face angles, each equal to `arccos a`, sum to at most `2π`;
* since `|V| ≥ 3` and `arccos a > π/3` (`a < 1/2`), this is impossible (`not_gapBoundary`).

Hence every face of `conv S` with at least three vertices is some `F_y`, and the cones over the
`F_y` cover `ℝ³`: **`katzTiling`**, the named proposition `KatzTiling` of `RipsKatzCount`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

theorem det3_neg2 (x y z : Eu 3) : det3 x (-y) z = -det3 x y z := by simp [det3]; ring

/-- The centre of the face across the edge at `p`. -/
def ctr (a : ℝ) (yf : Eu 3 → Eu 3) (p : Eu 3) : Eu 3 := (-a) • yf p

/-- The hypotheses of the flower construction. -/
structure FlowerCtx (S : Finset (Eu 3)) (a : ℝ) (D : Set (Eu 3)) (V : Finset (Eu 3))
    (succ yf pred : Eu 3 → Eu 3) : Prop where
  hS : IsStressedSet S a
  ha : a < 1 / 2
  hB : GapBoundary S a D V succ yf
  hpred : ∀ p ∈ V, pred p ∈ V ∧ succ (pred p) = p

namespace FlowerCtx

variable {D : Set (Eu 3)} {V : Finset (Eu 3)} {succ yf pred : Eu 3 → Eu 3}

/-- The triangle cone across the edge at `p`. -/
def T (a : ℝ) (yf succ : Eu 3 → Eu 3) (p : Eu 3) : Set (Eu 3) := simp3 p (ctr a yf p) (succ p)

/-- The cosector half-spaces at `p`. -/
def Cos (a : ℝ) (yf pred : Eu 3 → Eu 3) (p z : Eu 3) : Prop :=
  0 ≤ det3 p (ctr a yf p) z ∧ 0 ≤ det3 p z (ctr a yf (pred p))

variable (hF : FlowerCtx S a D V succ yf pred)
include hF

theorem pred_eq {p r : Eu 3} (hp : p ∈ V) (hr : r ∈ V) (h : succ r = p) : r = pred p :=
  hF.hB.poly.inj hr (hF.hpred p hp).1 (h.trans (hF.hpred p hp).2.symm)

theorem det_pos_of_ne {p w : Eu 3} (hp : p ∈ V) (hw : w ∈ V) (h1 : w ≠ p) (h2 : w ≠ succ p) :
    0 < det3 p (succ p) w := by
  have := hF.hB.poly.left p hp w hw h1 h2; simpa using this

theorem pred_ne {p : Eu 3} (hp : p ∈ V) : pred p ≠ p ∧ pred p ≠ succ p := by
  obtain ⟨hr, hrp⟩ := hF.hpred p hp
  refine ⟨fun h => hF.hB.poly.ne_self hF.hB.card hr (by rw [h] at hrp ⊢; exact hrp), fun h => ?_⟩
  have := hF.hB.poly.ne_two hF.hB.card hr
  rw [hrp, ← h] at this
  exact this rfl

theorem T_subset_coneOf {p' : Eu 3} (hp' : p' ∈ V) :
    T a yf succ p' ⊆ coneOf (tightFace S a (yf p')) := by
  have hK := isCone3_coneOf (convex_convexHull ℝ ((tightNbrs S a (yf p') : Set (Eu 3))))
  have h1 : p' ∈ coneOf (tightFace S a (yf p')) :=
    subset_coneOf _ (subset_convexHull ℝ _ (by exact_mod_cast hF.hB.tight₁ p' hp'))
  have h2 : succ p' ∈ coneOf (tightFace S a (yf p')) :=
    subset_coneOf _ (subset_convexHull ℝ _ (by exact_mod_cast hF.hB.tight₂ p' hp'))
  have h3 : ctr a yf p' ∈ coneOf (tightFace S a (yf p')) :=
    subset_coneOf _ (hF.hS.neg_smul_mem_tightFace (hF.hB.yS p' hp'))
  rintro z ⟨α, β, γ, hα, hβ, hγ, rfl⟩
  exact hK.add_mem (hK.comb_mem h1 h3 hα hβ) (hK.2 _ h2 γ hγ)

/-- **Cosectors** at a vertex of the gap region. -/
theorem cosector_at {p : Eu 3} (hp : p ∈ V) :
    0 < det3 p (ctr a yf p) (succ p) ∧ 0 < det3 p (succ p) (pred p) ∧
      0 < det3 p (pred p) (ctr a yf (pred p)) ∧ 0 < det3 p (ctr a yf p) (pred p) ∧
      0 < det3 p (succ p) (ctr a yf (pred p)) ∧ 0 < det3 p (ctr a yf p) (ctr a yf (pred p)) := by
  have hS := hF.hS
  have hB := hF.hB
  have ha0 := hS.alpha_pos
  obtain ⟨hr, hrp⟩ := hF.hpred p hp
  have hpS := hB.sub hp
  have h1 : 0 < det3 p (ctr a yf p) (succ p) := by
    have := hB.neg p hp; rw [det3_swap23]; simp only [ctr]; linarith
  have h2 : 0 < det3 p (succ p) (pred p) :=
    hF.det_pos_of_ne hp hr (hF.pred_ne hp).1 (hF.pred_ne hp).2
  have h3 : 0 < det3 p (pred p) (ctr a yf (pred p)) := by
    have := hB.neg (pred p) hr
    rw [hrp] at this
    have e1 := det3_cycle (pred p) p (ctr a yf (pred p))
    have e2 := det3_swap23 p (ctr a yf (pred p)) (pred p)
    simp only [ctr] at *
    linarith
  have hDc := hB.cone
  obtain ⟨C1, C2, C3⟩ := cosector hS hF.ha (yp := yf p) (ym := yf (pred p)) hpS h1 h2 h3
    (fun y hy κ l m hl hm e => by
      have hK := isCone3_coneOf (convex_convexHull ℝ ((tightNbrs S a (yf p) : Set (Eu 3))))
      have hpK : p ∈ coneOf (tightFace S a (yf p)) :=
        subset_coneOf _ (subset_convexHull ℝ _ (by exact_mod_cast hB.tight₁ p hp))
      have hk : l • ctr a yf p + m • succ p ∈ coneOf (tightFace S a (yf p)) :=
        hF.T_subset_coneOf hp ⟨0, l, m, le_rfl, hl, hm, by rw [zero_smul, zero_add]⟩
      obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hK hpK hk ha0 (by rw [e, add_assoc]; rfl)
      exact (eq_of_mem_coneOf_tightFace hS hpS hy (hB.yS p hp) hM hmem).symm)
    (fun y hy κ l m hl hm e => by
      obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hDc (hB.memD p hp)
        (hDc.comb_mem (hB.memD _ (hB.poly.maps p hp)) (hB.memD _ hr) hl hm) ha0
        (by rw [e, add_assoc])
      exact hB.avoids p hpS y hy M hM hmem)
    (fun y hy κ l m hl hm e => by
      have hK := isCone3_coneOf
        (convex_convexHull ℝ ((tightNbrs S a (yf (pred p)) : Set (Eu 3))))
      have hpK : p ∈ coneOf (tightFace S a (yf (pred p))) :=
        subset_coneOf _ (subset_convexHull ℝ _ (by
          have := hB.tight₂ (pred p) hr; rw [hrp] at this; exact_mod_cast this))
      have hk : l • pred p + m • ctr a yf (pred p) ∈ coneOf (tightFace S a (yf (pred p))) :=
        hF.T_subset_coneOf hr ⟨l, m, 0, hl, hm, le_rfl, by rw [zero_smul, add_zero]⟩
      obtain ⟨M, hM, hmem⟩ := lift_mem_avoid hK hpK hk ha0 (by rw [e, add_assoc]; rfl)
      exact (eq_of_mem_coneOf_tightFace hS hpS hy (hB.yS _ hr) hM hmem).symm)
  exact ⟨h1, h2, h3, C1, C2, C3⟩

/-- `D` lies in the cosector at each vertex. -/
theorem cos_of_mem_D {p z : Eu 3} (hp : p ∈ V) (hz : z ∈ D) : Cos a yf pred p z := by
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp
  obtain ⟨hr, hrp⟩ := hF.hpred p hp
  have hz1 := hF.hB.half p hp z hz
  have hz2 := hF.hB.half (pred p) hr z hz
  rw [hrp] at hz2
  have e := eq_cramer h2.ne' z
  have hl0 : 0 ≤ det3 p z (pred p) := by
    have := det3_cycle (pred p) p z
    linarith
  obtain ⟨κ, l, m, hl, hm, e'⟩ : ∃ κ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      z = κ • p + l • succ p + m • pred p :=
    ⟨_, _, _, div_nonneg hl0 h2.le, div_nonneg hz1 h2.le, e⟩
  constructor
  · rw [e']
    simp only [det3_add3, det3_smul3, det3_self13]
    nlinarith
  · rw [e']
    simp only [det3_add2, det3_smul2, det3_self12]
    nlinarith

theorem cos_of_mem_T_self {p z : Eu 3} (hp : p ∈ V) (hz : z ∈ T a yf succ p) :
    Cos a yf pred p z := by
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp
  obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := hz
  constructor
  · simp only [det3_add3, det3_smul3, det3_self13, det3_self23]
    nlinarith
  · simp only [det3_add2, det3_smul2, det3_self12]
    nlinarith

theorem cos_of_mem_T_pred {p z : Eu 3} (hp : p ∈ V) (hz : z ∈ T a yf succ (pred p)) :
    Cos a yf pred p z := by
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp
  obtain ⟨hr, hrp⟩ := hF.hpred p hp
  obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := hz
  rw [hrp]
  constructor
  · simp only [det3_add3, det3_smul3, det3_self13]
    nlinarith
  · simp only [det3_add2, det3_smul2, det3_self12, det3_self23]
    nlinarith

/-- A vertex lies in a triangle cone only at the ends of its edge. -/
theorem eq_of_mem_T {p p' : Eu 3} (hp : p ∈ V) (hp' : p' ∈ V) (h : p ∈ T a yf succ p') :
    p' = p ∨ succ p' = p := by
  have hS := hF.hS
  have hB := hF.hB
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  have hpS := hB.sub hp
  have hy'S := hB.yS p' hp'
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := h
  have hyy := inner_self_eq_one_of_mem hunit hy'S
  have t1 := (mem_tightNbrs.1 (hB.tight₁ p' hp')).2.2
  have t2 := (mem_tightNbrs.1 (hB.tight₂ p' hp')).2.2
  have hσ : ⟪yf p', p⟫ = -a * (α + β + γ) := by
    rw [e]; simp only [ctr, inner_add_right, inner_smul_right, t1, t2, hyy]; ring
  have hσ1 : α + β + γ ≤ 1 := by
    by_cases hpy : yf p' = p
    · rw [hpy, inner_self_eq_one_of_mem hunit hpS] at hσ; nlinarith
    · have := hS.2.2.1 (yf p') hy'S p hpS hpy; nlinarith
  have hnorm : ‖p‖ ≤ α + β * a + γ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [norm_smul, Real.norm_of_nonneg hα, hunit _ (hB.sub hp'), mul_one]
    · rw [norm_smul, Real.norm_of_nonneg hβ, ctr, norm_smul, norm_neg, Real.norm_of_nonneg
        ha0.le, hunit _ hy'S, mul_one, mul_comm]
    · rw [norm_smul, Real.norm_of_nonneg hγ, hunit _ (hB.sub (hB.poly.maps p' hp')), mul_one]
  rw [hunit p hpS] at hnorm
  have hβ0 : β = 0 := by
    have h1 : β * (1 - a) ≤ 0 := by linarith
    by_contra hne
    have : 0 < β * (1 - a) := mul_pos (lt_of_le_of_ne hβ (Ne.symm hne)) (by linarith [hF.ha])
    linarith
  have hs : α + γ = 1 := by nlinarith
  rw [hβ0, zero_smul, add_zero] at e
  have hpp' : p' ≠ succ p' := (hB.poly.ne_self hB.card hp').symm
  have hq : ⟪p', succ p'⟫ < 1 := by
    have h1 := inner_self_eq_one_of_mem hunit (hB.sub hp')
    have h2 := inner_self_eq_one_of_mem hunit (hB.sub (hB.poly.maps p' hp'))
    have : 0 < ‖p' - succ p'‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hpp'); positivity
    rw [← real_inner_self_eq_norm_sq] at this
    simp only [inner_sub_left, inner_sub_right, h1, h2, real_inner_comm p' (succ p')] at this
    linarith
  have hpp := inner_self_eq_one_of_mem hunit hpS
  rw [e] at hpp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self_eq_one_of_mem hunit (hB.sub hp'),
    inner_self_eq_one_of_mem hunit (hB.sub (hB.poly.maps p' hp')), RCLike.conj_to_real,
    real_inner_comm p' (succ p')] at hpp
  have hprod : α * γ = 0 := by
    have : α * γ * (1 - ⟪p', succ p'⟫) = 0 := by
      have hγ' : γ = 1 - α := by linarith
      subst hγ'; nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rcases mul_eq_zero.1 hprod with h | h
  · right; rw [e, h, show γ = 1 by linarith, zero_smul, zero_add, one_smul]
  · left; rw [e, h, show α = 1 by linarith, zero_smul, add_zero, one_smul]

/-! ## The flower is convex -/

/-- The flower built from the edges in `J`. -/
def R (D : Set (Eu 3)) (a : ℝ) (yf succ : Eu 3 → Eu 3) (J : Finset (Eu 3)) : Set (Eu 3) :=
  D ∪ ⋃ p' ∈ J, T a yf succ p'

theorem isCone3_R {J : Finset (Eu 3)} (hc : Convex ℝ (R D a yf succ J)) :
    IsCone3 (R D a yf succ J) := by
  refine ⟨hc, fun k hk t ht => ?_⟩
  rcases hk with hk | hk
  · exact Or.inl (hF.hB.cone.2 k hk t ht)
  · obtain ⟨p', hp', hk⟩ := Set.mem_iUnion₂.1 hk
    exact Or.inr (Set.mem_iUnion₂.2 ⟨p', hp', (isCone3_simp3 _ _ _).2 k hk t ht⟩)

theorem T_det_pos {p' : Eu 3} (hp' : p' ∈ V) : 0 < det3 p' (ctr a yf p') (succ p') :=
  (hF.cosector_at hp').1

/-- The cosector half-spaces at every vertex contain a convex flower. -/
theorem cos_of_convex {J : Finset (Eu 3)} (hJ : J ⊆ V) (hc : Convex ℝ (R D a yf succ J))
    {p z : Eu 3} (hp : p ∈ V) (hz : z ∈ R D a yf succ J) : Cos a yf pred p z := by
  classical
  have hK := hF.isCone3_R hc
  have hpR : p ∈ R D a yf succ J := Or.inl (hF.hB.memD p hp)
  let X : Option (Eu 3) → Set (Eu 3) := fun i => match i with
    | none => D
    | some p' => T a yf succ p'
  have hcov : R D a yf succ J ⊆ ⋃ i ∈ insertNone J, X i := by
    rintro x (hx | hx)
    · exact Set.mem_iUnion₂.2 ⟨none, by simp, hx⟩
    · obtain ⟨p', hp', hx⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨some p', by simp [hp'], hx⟩
  have hpiece : ∀ i ∈ insertNone J, p ∈ X i → ∀ x ∈ X i, Cos a yf pred p x := by
    intro i hi hpi x hx
    cases i with
    | none => exact hF.cos_of_mem_D hp hx
    | some p' =>
      have hp'J : p' ∈ J := by simpa using hi
      rcases hF.eq_of_mem_T hp (hJ hp'J) hpi with h | h
      · rw [h] at hx; exact hF.cos_of_mem_T_self hp hx
      · rw [hF.pred_eq hp (hJ hp'J) h] at hx; exact hF.cos_of_mem_T_pred hp hx
  have hfar : ∀ i ∈ insertNone J, p ∉ X i → ∀ z, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε, 0 < ε → ε < ε₀ → p + ε • z ∉ X i := by
    intro i hi hpi z
    cases i with
    | none => exact absurd (hF.hB.memD p hp) hpi
    | some p' =>
      have hp'J : p' ∈ J := by simpa using hi
      exact simp3_far (hF.T_det_pos (hJ hp'J)) hpi z
  constructor
  · exact subset_of_local hK hpR (insertNone J) X hcov (fun i hi hpi x hx =>
      (hpiece i hi hpi x hx).1) hfar hz
  · have := subset_of_local (w := -ctr a yf (pred p)) hK hpR (insertNone J) X hcov
      (fun i hi hpi x hx => by
        rw [det3_neg2, ← det3_swap23]; exact (hpiece i hi hpi x hx).2) hfar hz
    rw [det3_neg2, ← det3_swap23] at this
    exact this

/-- **Merging a triangle into the flower.** -/
theorem convex_R_insert {J : Finset (Eu 3)} (hJ : J ⊆ V) (hc : Convex ℝ (R D a yf succ J))
    {p₀ : Eu 3} (hp₀ : p₀ ∈ V) (hp₀J : p₀ ∉ J) : Convex ℝ (R D a yf succ (insert p₀ J)) := by
  have hS := hF.hS
  have hB := hF.hB
  have hK := hF.isCone3_R hc
  have hq₀ := hB.poly.maps p₀ hp₀
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp₀
  obtain ⟨h1', h2', h3', C1', C2', C3'⟩ := hF.cosector_at hq₀
  have hpq := hF.pred_eq hq₀ hp₀ rfl
  rw [← hpq] at h3' C1' C2' C3'
  obtain ⟨hr, hrp⟩ := hF.hpred p₀ hp₀
  have heq : R D a yf succ (insert p₀ J) = R D a yf succ J ∪ T a yf succ p₀ := by
    ext x
    simp only [R, Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
    constructor
    · rintro (h | ⟨p', hp', hx⟩)
      · exact Or.inl (Or.inl h)
      · rcases hp' with rfl | hp'
        · exact Or.inr hx
        · exact Or.inl (Or.inr ⟨p', hp', hx⟩)
    · rintro ((h | ⟨p', hp', hx⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨p', Or.inr hp', hx⟩
      · exact Or.inr ⟨p₀, Or.inl rfl, h⟩
  rw [heq]
  have hpD := hB.memD p₀ hp₀
  have hqD := hB.memD (succ p₀) hq₀
  -- the flower so far lies on the inner side of the edge `[p₀, (succ p₀)]`
  have hAs : ∀ x ∈ R D a yf succ J, 0 ≤ det3 p₀ (succ p₀) x := by
    classical
    intro x hx
    let X : Option (Eu 3) → Set (Eu 3) := fun i => match i with
      | none => D
      | some p' => T a yf succ p'
    refine subset_of_local hK (Or.inl hpD) (insertNone J) X ?_ ?_ ?_ hx
    · rintro x (hx | hx)
      · exact Set.mem_iUnion₂.2 ⟨none, by simp, hx⟩
      · obtain ⟨p', hp', hx⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨some p', by simp [hp'], hx⟩
    · intro i hi hpi x hx
      cases i with
      | none => exact hB.half p₀ hp₀ x hx
      | some p' =>
        have hp'J : p' ∈ J := by simpa using hi
        rcases hF.eq_of_mem_T hp₀ (hJ hp'J) hpi with h | h
        · exact absurd (h ▸ hp'J) hp₀J
        · rw [hF.pred_eq hp₀ (hJ hp'J) h] at hx
          obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := hx
          rw [hrp]
          simp only [det3_add3, det3_smul3, det3_self13]
          nlinarith
    · intro i hi hpi z
      cases i with
      | none => exact absurd hpD hpi
      | some p' =>
        have hp'J : p' ∈ J := by simpa using hi
        exact simp3_far (hF.T_det_pos (hJ hp'J)) hpi z
  have hBs : ∀ x ∈ T a yf succ p₀, det3 p₀ (succ p₀) x ≤ 0 := by
    rintro x ⟨α, β, γ, hα, hβ, hγ, rfl⟩
    simp only [det3_add3, det3_smul3, det3_self13, det3_self23]
    rw [det3_swap23] at h1
    nlinarith
  refine convex_union_gen hK (isCone3_simp3 _ _ _) (hS.cross3_ne_zero hF.ha (hB.sub hp₀)
    (hB.sub hq₀) (hB.poly.ne_self hB.card hp₀).symm) (Or.inl hpD) (Or.inl hqD)
    ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by simp⟩ ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one,
      by simp⟩ hAs hBs (kA := pred p₀) (kB := ctr a yf p₀) (Or.inl (hB.memD _ hr))
    ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by simp⟩
    h2 (by rw [det3_swap23] at h1; linarith) ?_ ?_
  · -- beyond `p₀`
    rintro a₀ ha₀ b₀ ⟨α', β', γ', hα', hβ', hγ', rfl⟩ α β _ hβ e
    have hcos := (hF.cos_of_convex hJ hc hp₀ ha₀).2
    have ea : a₀ = (α - α') • p₀ - β' • ctr a yf p₀ + (β - γ') • (succ p₀) := by
      rw [show a₀ = α • p₀ + β • (succ p₀) - (α' • p₀ + β' • ctr a yf p₀ + γ' • (succ p₀)) by
        rw [← e]; abel]
      module
    rw [ea] at hcos
    simp only [det3_add2, det3_sub2, det3_smul2, det3_self12] at hcos
    nlinarith
  · -- beyond `(succ p₀)`
    rintro b₀ ⟨α', β', γ', hα', hβ', hγ', rfl⟩ a₀ ha₀ α β _ hβ e
    have hcos := (hF.cos_of_convex hJ hc hq₀ ha₀).1
    have ea : a₀ = (β - α') • p₀ - β' • ctr a yf p₀ + (α - γ') • (succ p₀) := by
      rw [show a₀ = α • (succ p₀) + β • p₀ - (α' • p₀ + β' • ctr a yf p₀ + γ' • (succ p₀)) by
        rw [← e]; abel]
      module
    rw [ea] at hcos
    simp only [det3_add3, det3_sub3, det3_smul3, det3_self13] at hcos
    nlinarith

/-- **The flower is convex** and lies in the cosector half-spaces at every vertex. -/
theorem flower_convex : Convex ℝ (R D a yf succ V) ∧
    ∀ p ∈ V, ∀ z ∈ R D a yf succ V, Cos a yf pred p z := by
  classical
  have key : ∀ J : Finset (Eu 3), J ⊆ V → Convex ℝ (R D a yf succ J) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      have : R D a yf succ ∅ = D := by simp [R]
      rw [this]; exact hF.hB.cone.1
    | insert p₀ J hp₀ ih =>
      intro hJ
      exact hF.convex_R_insert (fun x hx => hJ (mem_insert_of_mem hx))
        (ih fun x hx => hJ (mem_insert_of_mem hx)) (hJ (mem_insert_self p₀ J)) hp₀
  have hc := key V subset_rfl
  exact ⟨hc, fun p hp z hz => hF.cos_of_convex subset_rfl hc hp hz⟩

/-! ## The flower polygon -/

theorem coords_D {p z : Eu 3} (hp : p ∈ V) (hz : z ∈ D) : ∃ κ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
    z = κ • p + l • succ p + m • pred p := by
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp
  obtain ⟨hr, hrp⟩ := hF.hpred p hp
  have hz1 := hF.hB.half p hp z hz
  have hz2 := hF.hB.half (pred p) hr z hz
  rw [hrp] at hz2
  have hl0 : 0 ≤ det3 p z (pred p) := by
    have := det3_cycle (pred p) p z
    linarith
  exact ⟨_, _, _, div_nonneg hl0 h2.le, div_nonneg hz1 h2.le, eq_cramer h2.ne' z⟩

/-- The vertices of `D` other than `p` lie strictly inside the face plane `span {p, c p}`. -/
theorem strictA {p q : Eu 3} (hp : p ∈ V) (hq : q ∈ V) (hqp : q ≠ p) :
    0 < det3 p (ctr a yf p) q := by
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp
  obtain ⟨κ, l, m, hl, hm, e⟩ := hF.coords_D hp (hF.hB.memD q hq)
  have hd : det3 p (ctr a yf p) q = l * det3 p (ctr a yf p) (succ p) +
      m * det3 p (ctr a yf p) (pred p) := by
    rw [e]; simp only [det3_add3, det3_smul3, det3_self13]; ring
  by_contra hneg
  push Not at hneg
  have hl0 : l = 0 := by nlinarith
  have hm0 : m = 0 := by nlinarith
  rw [hl0, hm0, zero_smul, zero_smul, add_zero, add_zero] at e
  apply hF.hS.cross3_ne_zero hF.ha (hF.hB.sub hp) (hF.hB.sub hq) (Ne.symm hqp)
  have hp0 : p ≠ 0 := fun h => by
    have := hF.hS.2.1 p (hF.hB.sub hp); rw [h, norm_zero] at this; simp at this
  exact (cross3_eq_zero_iff_parallel hp0).2 ⟨κ, e⟩

omit hF in
theorem ctr_mem_R {q : Eu 3} (hq : q ∈ V) : ctr a yf q ∈ R D a yf succ V :=
  Or.inr (Set.mem_iUnion₂.2 ⟨q, hq, ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by simp⟩⟩)

theorem ctr_coneOf {p : Eu 3} (hp : p ∈ V) {κ l : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) :
    κ • p + l • ctr a yf p ∈ coneOf (tightFace S a (yf p)) :=
  hF.T_subset_coneOf hp ⟨κ, l, 0, hκ, hl, le_rfl, by simp⟩

theorem ctr_coneOf' {p : Eu 3} (hp : p ∈ V) {κ l : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) :
    κ • succ p + l • ctr a yf p ∈ coneOf (tightFace S a (yf p)) :=
  hF.T_subset_coneOf hp ⟨0, l, κ, le_rfl, hl, hκ, by rw [zero_smul, zero_add, add_comm]⟩

theorem strictB {p q : Eu 3} (hp : p ∈ V) (hq : q ∈ V) (hqp : q ≠ p) :
    0 < det3 p (ctr a yf p) (ctr a yf q) := by
  have hS := hF.hS
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hp
  have hflow := hF.flower_convex.2
  obtain ⟨hc1, hc2⟩ := hflow p hp _ (ctr_mem_R hq)
  rcases lt_or_eq_of_le hc1 with h | h
  · exact h
  exfalso
  have e := eq_cramer C3.ne' (ctr a yf q)
  rw [← h, zero_div, zero_smul, add_zero] at e
  set κ := det3 (ctr a yf q) (ctr a yf p) (ctr a yf (pred p)) /
    det3 p (ctr a yf p) (ctr a yf (pred p))
  set l := det3 p (ctr a yf q) (ctr a yf (pred p)) / det3 p (ctr a yf p) (ctr a yf (pred p))
  clear_value κ l
  have hl : 0 ≤ l := by
    have : l * det3 p (ctr a yf p) (ctr a yf (pred p)) = det3 p (ctr a yf q)
        (ctr a yf (pred p)) := by
      rw [e]; simp only [det3_add2, det3_smul2, det3_self12]; ring
    nlinarith
  rcases le_or_gt 0 κ with hκ | hκ
  · have hmem := hF.ctr_coneOf hp hκ hl
    rw [← e] at hmem
    have := eq_of_neg_smul_mem_coneOf hS (hF.hB.yS q hq) (hF.hB.yS p hp) hmem
    exact hqp (hF.hB.inj hq hp this.symm)
  · have hq₀ := hF.hB.poly.maps p hp
    have hc := (hflow (succ p) hq₀ _ (ctr_mem_R hq)).2
    rw [hF.pred_eq hq₀ hp rfl |>.symm, e] at hc
    simp only [det3_add2, det3_smul2, det3_self23] at hc
    have hn := hF.hB.neg p hp
    have : det3 (succ p) p (ctr a yf p) = -det3 p (succ p) (ctr a yf p) := det3_swap12 _ _ _
    simp only [ctr] at *
    nlinarith

theorem strictC {p r : Eu 3} (hp : p ∈ V) (hr : r ∈ V) (hrq : r ≠ succ p) :
    0 < det3 (ctr a yf p) (succ p) r := by
  have hq := hF.hB.poly.maps p hp
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hq
  rw [← hF.pred_eq hq hp rfl] at h3 C2
  obtain ⟨κ, l, m, hl, hm, e⟩ := hF.coords_D hq (hF.hB.memD r hr)
  rw [← hF.pred_eq hq hp rfl] at e
  rw [← det3_cycle]
  have hd : det3 (succ p) r (ctr a yf p) = l * det3 (succ p) (succ (succ p)) (ctr a yf p) +
      m * det3 (succ p) p (ctr a yf p) := by
    rw [e]; simp only [det3_add2, det3_smul2, det3_self12]; ring
  by_contra hneg
  push Not at hneg
  have hl0 : l = 0 := by nlinarith
  have hm0 : m = 0 := by nlinarith
  rw [hl0, hm0, zero_smul, zero_smul, add_zero, add_zero] at e
  apply hF.hS.cross3_ne_zero hF.ha (hF.hB.sub hq) (hF.hB.sub hr) (Ne.symm hrq)
  have hq0 : succ p ≠ 0 := fun h => by
    have := hF.hS.2.1 _ (hF.hB.sub hq); rw [h, norm_zero] at this; simp at this
  exact (cross3_eq_zero_iff_parallel hq0).2 ⟨κ, e⟩

theorem strictD {p r : Eu 3} (hp : p ∈ V) (hr : r ∈ V) (hrp : r ≠ p) :
    0 < det3 (ctr a yf p) (succ p) (ctr a yf r) := by
  have hS := hF.hS
  have hq := hF.hB.poly.maps p hp
  obtain ⟨h1, h2, h3, C1, C2, C3⟩ := hF.cosector_at hq
  have hpq := hF.pred_eq hq hp rfl
  rw [← hpq] at C3
  have hflow := hF.flower_convex.2
  obtain ⟨hc1, hc2⟩ := hflow (succ p) hq _ (ctr_mem_R hr)
  rw [← hpq] at hc2
  rw [← det3_cycle]
  rcases lt_or_eq_of_le hc2 with h | h
  · exact h
  exfalso
  have e := eq_cramer C3.ne' (ctr a yf r)
  rw [← h, zero_div, zero_smul, add_zero] at e
  set κ := det3 (ctr a yf r) (ctr a yf (succ p)) (ctr a yf p) /
    det3 (succ p) (ctr a yf (succ p)) (ctr a yf p)
  set m := det3 (succ p) (ctr a yf (succ p)) (ctr a yf r) /
    det3 (succ p) (ctr a yf (succ p)) (ctr a yf p)
  clear_value κ m
  have hm : 0 ≤ m := by
    have : m * det3 (succ p) (ctr a yf (succ p)) (ctr a yf p) =
        det3 (succ p) (ctr a yf (succ p)) (ctr a yf r) := by
      rw [e]; simp only [det3_add3, det3_smul3, det3_self13]; ring
    nlinarith
  rcases le_or_gt 0 κ with hκ | hκ
  · have hmem := hF.ctr_coneOf' hp hκ hm
    rw [← e] at hmem
    have := eq_of_neg_smul_mem_coneOf hS (hF.hB.yS r hr) (hF.hB.yS p hp) hmem
    exact hrp (hF.hB.inj hr hp this.symm)
  · have hc := (hflow p hp _ (ctr_mem_R hr)).1
    rw [e] at hc
    simp only [det3_add3, det3_smul3, det3_self23] at hc
    obtain ⟨g1, -⟩ := hF.cosector_at hp
    nlinarith

end FlowerCtx

/-- The vertices of the flower polygon: the vertices `p` of `D` and the centres `c p`. -/
def flowerPt (a : ℝ) (yf : Eu 3 → Eu 3) : Eu 3 ⊕ Eu 3 → Eu 3 := Sum.elim id (ctr a yf)

/-- The successor along the flower polygon: `p ↦ c p ↦ succ p`. -/
def flowerSucc (succ : Eu 3 → Eu 3) : Eu 3 ⊕ Eu 3 → Eu 3 ⊕ Eu 3 :=
  Sum.elim Sum.inr (fun p => Sum.inl (succ p))

namespace FlowerCtx

variable {D : Set (Eu 3)} {V : Finset (Eu 3)} {succ yf pred : Eu 3 → Eu 3}
  (hF : FlowerCtx S a D V succ yf pred)
include hF

/-- **The flower is a strictly convex polygon.** -/
theorem flower_polygon :
    IsConvexPolygon (V.disjSum V) (flowerSucc succ) (flowerPt a yf) := by
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun i hi j hj h1 h2 => ?_⟩
  · rcases i with p | p
    · simpa [flowerSucc] using hi
    · simpa [flowerSucc] using hF.hB.poly.maps p (by simpa using hi)
  · rcases i with p | p <;> rcases j with q | q
    · simpa [flowerSucc] using e
    · simp [flowerSucc] at e
    · simp [flowerSucc] at e
    · simp only [flowerSucc, Sum.elim_inr, Sum.inl.injEq] at e
      rw [hF.hB.poly.inj (by simpa using hi) (by simpa using hj) e]
  · rcases i with p | p <;> rcases j with q | q
    · simp only [flowerPt, flowerSucc, Sum.elim_inl, Sum.elim_inr, id]
      exact hF.strictA (by simpa using hi) (by simpa using hj) (by simpa using h1)
    · simp only [flowerPt, flowerSucc, Sum.elim_inl, Sum.elim_inr, id]
      exact hF.strictB (by simpa using hi) (by simpa using hj)
        (fun h => h2 (by simp [flowerSucc, h]))
    · simp only [flowerPt, flowerSucc, Sum.elim_inl, Sum.elim_inr, id]
      exact hF.strictC (by simpa using hi) (by simpa using hj)
        (fun h => h2 (by simp [flowerSucc, h]))
    · simp only [flowerPt, flowerSucc, Sum.elim_inl, Sum.elim_inr, id]
      exact hF.strictD (by simpa using hi) (by simpa using hj) (fun h => h1 (by simp [h]))

theorem angle_flower {i : Eu 3 ⊕ Eu 3} (hi : i ∈ V.disjSum V) :
    InnerProductGeometry.angle (flowerPt a yf i) (flowerPt a yf (flowerSucc succ i)) =
      Real.arccos a := by
  have hS := hF.hS
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  rcases i with p | p
  · have hp : p ∈ V := by simpa using hi
    simp only [flowerPt, flowerSucc, Sum.elim_inl, Sum.elim_inr, id, ctr,
      InnerProductGeometry.angle]
    have hyp := (mem_tightNbrs.1 (hF.hB.tight₁ p hp)).2.2
    rw [inner_smul_right, real_inner_comm, hyp, norm_smul, norm_neg, Real.norm_of_nonneg ha0.le,
      hunit _ (hF.hB.sub hp), hunit _ (hF.hB.yS p hp)]
    congr 1; field_simp
  · have hp : p ∈ V := by simpa using hi
    simp only [flowerPt, flowerSucc, Sum.elim_inl, Sum.elim_inr, id, ctr,
      InnerProductGeometry.angle]
    have hyq := (mem_tightNbrs.1 (hF.hB.tight₂ p hp)).2.2
    rw [inner_smul_left, hyq, norm_smul, norm_neg, Real.norm_of_nonneg ha0.le,
      hunit _ (hF.hB.sub (hF.hB.poly.maps p hp)), hunit _ (hF.hB.yS p hp)]
    simp only [RCLike.conj_to_real]
    congr 1; field_simp

/-- **The contradiction**: the flower has `2 |V| ≥ 6` face angles `arccos a > π/3`. -/
theorem false : False := by
  have hS := hF.hS
  have ha0 := hS.alpha_pos
  have hP := hF.flower_polygon
  set W := V.disjSum V
  have hW : W.card = 2 * V.card := by simp [W, card_disjSum]; ring
  have hW3 : 3 ≤ W.card := by have := hF.hB.card; omega
  set z := flowerPt a yf
  set σ := flowerSucc succ
  set ν := ∑ i ∈ W, cross3 (z i) (z (σ i))
  have hν : ∀ j ∈ W, 0 < ⟪ν, z j⟫ := by
    intro j hj
    have e : ⟪ν, z j⟫ = ∑ i ∈ W, det3 (z i) (z (σ i)) (z j) := by
      simp only [ν, sum_inner, inner_cross3]
    rw [e]
    have hσj := hP.maps j hj
    refine sum_pos' (fun i hi => hP.det_nonneg hi hj) ⟨σ j, hσj, hP.left _ hσj j hj
      (hP.ne_self hW3 hj).symm (hP.ne_two hW3 hj).symm⟩
  have hsum := sum_angle_le_two_pi hW3 hν hP
  rw [sum_congr rfl fun i hi => hF.angle_flower hi, sum_const, nsmul_eq_mul, hW] at hsum
  have harc : π / 3 < Real.arccos a := by
    have h := Real.arccos_lt_arccos (by linarith) hF.ha (by norm_num)
    rwa [show (1 : ℝ) / 2 = Real.cos (π / 3) from Real.cos_pi_div_three.symm,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h
  have h3 : (3 : ℝ) ≤ V.card := by exact_mod_cast hF.hB.card
  push_cast at hsum
  nlinarith [Real.pi_pos]

end FlowerCtx

/-- **No maximal convex gap region exists.** -/
theorem not_gapBoundary (hS : IsStressedSet S a) (ha : a < 1 / 2) {D : Set (Eu 3)}
    {V : Finset (Eu 3)} {succ yf : Eu 3 → Eu 3} (hB : GapBoundary S a D V succ yf) : False := by
  classical
  have h := fun p (hp : p ∈ V) => hB.poly.exists_pred hp
  let pred : Eu 3 → Eu 3 := fun p => if hp : p ∈ V then Classical.choose (h p hp) else p
  have hpred : ∀ p ∈ V, pred p ∈ V ∧ succ (pred p) = p := fun p hp => by
    simp only [pred, hp, dite_true]; exact Classical.choose_spec (h p hp)
  exact (FlowerCtx.mk hS ha hB hpred).false

/-- **Every face of `conv S` with at least three vertices is some `F_y`** (the facet statement of
Katz's Theorem 1). -/
theorem IsStressedSet.exists_eq_of_mem_normals (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {m : Eu 3} (hm : m ∈ normals S) : ∃ y ∈ S, m = (-a)⁻¹ • y := by
  by_contra h
  push Not at h
  obtain ⟨D, V, succ, yf, hB⟩ := hS.exists_gapBoundary ha hm h
  exact not_gapBoundary hS ha hB

/-- **Katz's tiling lemma** (Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom.
**4** (1989), Lemma 3.2): for a positively stressed set `S ⊂ S²` at pair bound `-a`, `a < 1/2`,
the cones over the faces `F_x = conv T(x)` cover `ℝ³`. This discharges the named proposition
`KatzTiling` of `RipsKatzCount`. -/
theorem katzTiling : KatzTiling := by
  intro S a ha hS c
  by_cases hc : c = 0
  · obtain ⟨x, hx⟩ := hS.1
    exact ⟨x, hx, 0, le_rfl, _, hS.neg_smul_mem_tightFace hx, by rw [hc, zero_smul]⟩
  obtain ⟨m, hm, t, ht, f, hf, rfl⟩ := hS.exists_mem_coneOf_faceOf ha hc
  obtain ⟨y, hy, rfl⟩ := hS.exists_eq_of_mem_normals ha hm
  refine ⟨y, hy, t, ht, f, ?_, rfl⟩
  have ha0 := hS.alpha_pos
  rw [hS.tightFace_eq' hy]
  obtain ⟨hfP, hmf⟩ := hf
  refine ⟨hfP, ?_⟩
  rw [inner_smul_left] at hmf
  simp only [RCLike.conj_to_real] at hmf
  field_simp at hmf
  linarith


end SphericalRips

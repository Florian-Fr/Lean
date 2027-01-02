import SphericalRips.RipsSpecPolar
import SphericalRips.RipsSepBound

/-!
# The tight faces `F_x` of a positively stressed set on `S²` (Katz's count, elementary part)

Manuscript, §`sec:s2stat` ("An area bound"), and Katz, *Diameter-extremal subsets of spheres*,
Discrete Comput. Geom. **4** (1989), §3. For a positively stressed set `S ⊂ S²` at pair bound
`-a` (diameter `arccos (-a)`), the tight neighbours `T(x)` of `x ∈ S` span the face
`F_x = conv T(x)` of `conv S` cut out by `⟪x, ·⟫ = -a`. This module proves the elementary facts
about these faces; none of them uses Katz's theorem.

* `tightFace S a x = conv T(x)` and `polarBody S a = {w | ∀ x ∈ S, -a ≤ ⟪x, w⟫}`.
* `convexHull_subset_polarBody`: `conv S ⊆ polarBody S a`.
* `convexHull_inter_plane`: a face of the convex hull of a finite set cut out by a supporting
  plane is the convex hull of the points on that plane; `tightFace_eq`:
  `F_x = conv S ∩ {⟪x, ·⟫ = -a}`.
* `mem_tightFace_neg_smul`: the equilibrium equation puts `-a x` into `F_x` (Katz's "`x` is held").
* `IsStressedSet.three_le_card_tightNbrs`: every point has at least three tight neighbours
  (the manuscript's reduction (2) of Appendix A; `a < 1/2`).
* `card_inter_tightNbrs_le_two`: **two distinct points have at most two common tight neighbours**
  (reduction (3) of Appendix A). This holds for all unit vectors and `a ≠ 0`, without Katz's
  theorem: the common neighbours lie on a line, which meets the sphere in at most two points.
* `inner_le_of_mem_tightFace`: **`P_x ⊆ FV(x)`**: `x` is a farthest point of `S` from every
  point of `F_x`, hence from every point of the polar polygon `P_x` (its radial projection).
* `extremePoints_convexHull`: the vertices of `conv S` are exactly the points of `S`.
* `IsStressedSet.sum_smul_eq_zero`: the stressed degrees give a positive dependence.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-- The **tight face** `F_x = conv T(x)` of `x` (manuscript, §`sec:s2stat`): the convex hull of
the tight neighbours of `x` in `S` at pair bound `-a`. -/
def tightFace (S : Finset (Eu 3)) (a : ℝ) (x : Eu 3) : Set (Eu 3) :=
  convexHull ℝ (tightNbrs S a x : Set (Eu 3))

/-- The **polar body** `{w | ∀ x ∈ S, -a ≤ ⟪x, w⟫}`, i.e. `-a (conv S)°`. -/
def polarBody (S : Finset (Eu 3)) (a : ℝ) : Set (Eu 3) := {w | ∀ x ∈ S, -a ≤ ⟪x, w⟫}

/-! ## Linear functionals on convex hulls of finite sets -/

section Hull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lower bound of `⟪n, ·⟫` on a finite set holds on its convex hull. -/
theorem le_inner_of_mem_convexHull {T : Finset E} {n : E} {c : ℝ} (hT : ∀ u ∈ T, c ≤ ⟪n, u⟫)
    {w : E} (hw : w ∈ convexHull ℝ (T : Set E)) : c ≤ ⟪n, w⟫ := by
  have hconv : Convex ℝ {v : E | c ≤ ⟪n, v⟫} := by
    have : {v : E | c ≤ ⟪n, v⟫} = (fun v => ⟪n, v⟫) ⁻¹' Set.Ici c := rfl
    rw [this]
    exact (convex_Ici c).linear_preimage (innerₛₗ ℝ n)
  exact convexHull_min (fun u hu => hT u hu) hconv hw

/-- An upper bound of `⟪n, ·⟫` on a finite set holds on its convex hull. -/
theorem inner_le_of_mem_convexHull {T : Finset E} {n : E} {c : ℝ} (hT : ∀ u ∈ T, ⟪n, u⟫ ≤ c)
    {w : E} (hw : w ∈ convexHull ℝ (T : Set E)) : ⟪n, w⟫ ≤ c := by
  have h := le_inner_of_mem_convexHull (n := -n) (c := -c)
    (fun u hu => by rw [inner_neg_left]; linarith [hT u hu]) hw
  rw [inner_neg_left] at h
  linarith

/-- **Faces of the convex hull of a finite set cut out by a supporting plane**: if `c ≤ ⟪n, u⟫`
on `T`, the points of `conv T` with `⟪n, w⟫ = c` form the convex hull of the points of `T` on
the plane. -/
theorem convexHull_inter_plane {T : Finset E} {n : E} {c : ℝ} (hT : ∀ u ∈ T, c ≤ ⟪n, u⟫) :
    {w | w ∈ convexHull ℝ (T : Set E) ∧ ⟪n, w⟫ = c} =
      convexHull ℝ ((T.filter fun u => ⟪n, u⟫ = c : Finset E) : Set E) := by
  classical
  ext w
  constructor
  · rintro ⟨hw, hwc⟩
    obtain ⟨μ, hμ0, hμ1, hμw⟩ := (Finset.mem_convexHull (R := ℝ)).1 hw
    have hcm : T.centerMass μ id = ∑ u ∈ T, μ u • u := by
      rw [Finset.centerMass, hμ1, inv_one, one_smul]; rfl
    have hsum : ∑ u ∈ T, μ u * (⟪n, u⟫ - c) = 0 := by
      have e1 : ⟪n, w⟫ = ∑ u ∈ T, μ u * ⟪n, u⟫ := by
        rw [← hμw, hcm, inner_sum]
        exact sum_congr rfl fun u _ => by rw [inner_smul_right]
      have e2 : ∑ u ∈ T, μ u * (⟪n, u⟫ - c) = ∑ u ∈ T, μ u * ⟪n, u⟫ - c * ∑ u ∈ T, μ u := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by ring
      rw [e2, ← e1, hμ1, hwc]; ring
    have hzero : ∀ u ∈ T, μ u * (⟪n, u⟫ - c) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun u hu => mul_nonneg (hμ0 u hu) (by linarith [hT u hu])).1
        hsum
    have hsupp : ∀ u ∈ T, u ∉ T.filter (fun u => ⟪n, u⟫ = c) → μ u = 0 := by
      intro u hu hnot
      have h1 := hzero u hu
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd (mem_filter.2 ⟨hu, by linarith⟩) hnot
    refine (Finset.mem_convexHull (R := ℝ)).2 ⟨μ, fun u hu => hμ0 u (mem_filter.1 hu).1, ?_, ?_⟩
    · rw [← hμ1]
      exact sum_subset (filter_subset _ _) hsupp
    · rw [← hμw, Finset.centerMass, Finset.centerMass]
      congr 1
      · rw [sum_subset (filter_subset _ _) hsupp]
      · refine sum_subset (filter_subset _ _) fun u hu hnot => ?_
        rw [hsupp u hu hnot, zero_smul]
  · intro hw
    refine ⟨convexHull_mono (Finset.coe_subset.2 (filter_subset _ _)) hw, le_antisymm ?_ ?_⟩
    · exact inner_le_of_mem_convexHull (fun u hu => (mem_filter.1 hu).2.le) hw
    · exact le_inner_of_mem_convexHull (fun u hu => (mem_filter.1 hu).2.ge) hw

end Hull

/-! ## The polar body and the tight faces -/

variable {S : Finset (Eu 3)} {a : ℝ}

theorem inner_self_eq_one_of_mem {S : Finset (Eu 3)} (hunit : ∀ v ∈ S, ‖v‖ = 1) {v : Eu 3}
    (hv : v ∈ S) : ⟪v, v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hunit v hv, one_pow]

/-- `conv S` lies in the polar body (pair bound, `a ≥ -1`). -/
theorem convexHull_subset_polarBody (hunit : ∀ v ∈ S, ‖v‖ = 1)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -a ≤ ⟪v, u⟫) (ha : -1 ≤ a) :
    convexHull ℝ (S : Set (Eu 3)) ⊆ polarBody S a := by
  intro w hw x hx
  refine le_inner_of_mem_convexHull (fun u hu => ?_) hw
  by_cases h : x = u
  · subst h; rw [inner_self_eq_one_of_mem hunit hx]; linarith
  · exact hpair x hx u hu h

theorem tightNbrs_eq_filter (hunit : ∀ v ∈ S, ‖v‖ = 1) (ha : a ≠ -1) {x : Eu 3} (hx : x ∈ S) :
    tightNbrs S a x = S.filter fun u => ⟪x, u⟫ = -a := by
  ext u
  rw [mem_tightNbrs, mem_filter]
  constructor
  · rintro ⟨hu, -, h⟩; exact ⟨hu, h⟩
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun e => ?_, h⟩
    subst e
    rw [inner_self_eq_one_of_mem hunit hx] at h
    exact ha (by linarith)

/-- **`F_x` is cut out by `⟪x, ·⟫ = -a`**: `F_x = conv S ∩ {⟪x, ·⟫ = -a}`. -/
theorem tightFace_eq (hunit : ∀ v ∈ S, ‖v‖ = 1)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -a ≤ ⟪v, u⟫) (ha : -1 < a) {x : Eu 3} (hx : x ∈ S) :
    tightFace S a x = {w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪x, w⟫ = -a} := by
  rw [tightFace, tightNbrs_eq_filter hunit ha.ne' hx, convexHull_inter_plane]
  intro u hu
  by_cases h : x = u
  · subst h; rw [inner_self_eq_one_of_mem hunit hx]; linarith
  · exact hpair x hx u hu h

theorem inner_eq_of_mem_tightFace {x w : Eu 3} (hw : w ∈ tightFace S a x) : ⟪x, w⟫ = -a := by
  refine le_antisymm (inner_le_of_mem_convexHull (fun _ hu => ?_) hw)
    (le_inner_of_mem_convexHull (fun _ hu => ?_) hw)
  · exact (mem_tightNbrs.1 hu).2.2.le
  · exact (mem_tightNbrs.1 hu).2.2.ge

theorem tightFace_subset_convexHull {x : Eu 3} :
    tightFace S a x ⊆ convexHull ℝ (S : Set (Eu 3)) :=
  convexHull_mono fun _ hu => (mem_tightNbrs.1 hu).1

/-- **`P_x ⊆ FV(x)`**: `x` is a farthest point of `S` from every point `c` of `F_x`, and hence
(the inequality being invariant under `c ↦ t c`, `t > 0`) from every point of the polar polygon
`P_x`, the radial projection of `F_x` (Katz, Remark 3.1 and the proof of Lemma 3.2). -/
theorem inner_le_of_mem_tightFace (hunit : ∀ v ∈ S, ‖v‖ = 1)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -a ≤ ⟪v, u⟫) (ha : -1 ≤ a) {x c : Eu 3}
    (hc : c ∈ tightFace S a x) {v : Eu 3} (hv : v ∈ S) : ⟪c, x⟫ ≤ ⟪c, v⟫ := by
  rw [real_inner_comm, inner_eq_of_mem_tightFace hc, real_inner_comm]
  exact convexHull_subset_polarBody hunit hpair ha (tightFace_subset_convexHull hc) v hv

/-! ## The stress -/

/-- **The stressed degrees give a positive dependence**: `∑ h_v v = 0`. -/
theorem IsStressedSet.exists_pos_dependence {S : Finset (Eu 3)} (hS : IsStressedSet S a)
    (ha : a ≠ -1) : ∃ h : Eu 3 → ℝ, (∀ v ∈ S, 0 < h v) ∧ ∑ v ∈ S, h v • v = 0 := by
  obtain ⟨-, -, -, W, -, hWt, hWeq, hWdeg, hWsym⟩ := hS
  refine ⟨fun v => ∑ u ∈ S, W v u, hWdeg, ?_⟩
  have h1 : ∑ v ∈ S, ∑ u ∈ S, W v u • u = ∑ v ∈ S, (∑ u ∈ S, W v u) • v := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_smul]
    exact sum_congr rfl fun v _ => by rw [hWsym]
  have h2 : ∑ v ∈ S, ∑ u ∈ S, W v u • u = (-a) • ∑ v ∈ S, (∑ u ∈ S, W v u) • v := by
    rw [smul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [hWeq v hv, smul_smul]
  rw [h1] at h2
  have h3 : (1 + a) • ∑ v ∈ S, (∑ u ∈ S, W v u) • v = 0 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [h2]
    rw [← add_smul, neg_add_cancel, zero_smul]
  rcases smul_eq_zero.1 h3 with h | h
  · exact absurd (by linarith : a = -1) ha
  · exact h

/-- `0 ∈ conv S`. -/
theorem IsStressedSet.zero_mem_convexHull {S : Finset (Eu 3)} (hS : IsStressedSet S a)
    (ha : a ≠ -1) : (0 : Eu 3) ∈ convexHull ℝ (S : Set (Eu 3)) := by
  obtain ⟨h, hpos, hsum⟩ := hS.exists_pos_dependence ha
  obtain ⟨y, hy⟩ := hS.1
  have hpos' : 0 < ∑ v ∈ S, h v := sum_pos (fun v hv => hpos v hv) ⟨y, hy⟩
  have := Finset.centerMass_mem_convexHull (R := ℝ) S (fun v hv => (hpos v hv).le) hpos'
    (fun v hv => hv) (z := id)
  rwa [Finset.centerMass, show ∑ v ∈ S, h v • id v = 0 from hsum, smul_zero] at this

/-- **Katz's "`x` is held by `S`"**: the equilibrium equation puts `-a x` into `F_x`. -/
theorem IsStressedSet.neg_smul_mem_tightFace {S : Finset (Eu 3)} (hS : IsStressedSet S a)
    {x : Eu 3} (hx : x ∈ S) : (-a) • x ∈ tightFace S a x := by
  classical
  obtain ⟨-, -, -, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  set T := tightNbrs S a x
  have hWT : ∀ u ∈ S, u ∉ T → W x u = 0 := by
    intro u hu hnot
    by_contra h
    obtain ⟨-, hne, htight⟩ := hWt x u h
    exact hnot (mem_tightNbrs.2 ⟨hu, Ne.symm hne, htight⟩)
  have hTS : T ⊆ S := filter_subset _ _
  have hsumT : ∑ u ∈ T, W x u = ∑ u ∈ S, W x u := sum_subset hTS hWT
  have hvecT : ∑ u ∈ T, W x u • u = ∑ u ∈ S, W x u • u :=
    sum_subset hTS fun u hu hnot => by rw [hWT u hu hnot, zero_smul]
  have hpos : 0 < ∑ u ∈ T, W x u := hsumT ▸ hWdeg x hx
  have hmem := Finset.centerMass_mem_convexHull (R := ℝ) T (fun u _ => hW0 x u) hpos
    (fun u hu => hu) (z := id)
  have hcm : T.centerMass (fun u => W x u) id = (-a) • x := by
    rw [Finset.centerMass]
    simp only [id]
    have hs : (∑ u ∈ S, W x u) ≠ 0 := (hsumT ▸ hpos).ne'
    rw [hvecT, hWeq x hx, smul_smul, hsumT]
    congr 1
    field_simp
  rw [hcm] at hmem
  exact hmem

/-! ## Three unit vectors are never collinear -/

/-- If `w₃ - w₁` is a multiple of `w₂ - w₁` for unit vectors `w₁ ≠ w₂`, then `w₃ ∈ {w₁, w₂}`. -/
theorem eq_or_eq_of_sub_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₁ w₂ w₃ : E} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) (h₃ : ‖w₃‖ = 1) (h12 : w₁ ≠ w₂) {t : ℝ}
    (ht : w₃ - w₁ = t • (w₂ - w₁)) : w₃ = w₁ ∨ w₃ = w₂ := by
  have hd : ⟪w₂ - w₁, w₂ - w₁⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h12)))
  have e3 : w₃ = w₁ + t • (w₂ - w₁) := by rw [← ht]; abel
  have n1 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have n2 : ⟪w₂, w₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have n3 : ⟪w₃, w₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₃, one_pow]
  have key : t * (t - 1) * ⟪w₂ - w₁, w₂ - w₁⟫ = 0 := by
    rw [e3] at n3
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, RCLike.conj_to_real] at n3 ⊢
    rw [real_inner_comm w₁ w₂] at n3 ⊢
    rw [n1, n2] at n3 ⊢
    linear_combination n3
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; rw [e3, h, zero_smul, add_zero]
    · right; rw [e3, show t = 1 by linarith, one_smul]; abel
  · exact absurd h hd

/-! ## Common tight neighbours -/

/-- **Two distinct points have at most two common tight neighbours** (the manuscript's reduction
(3) of Appendix A). The common neighbours lie on the line `{⟪y, ·⟫ = ⟪z, ·⟫ = -a}`, which meets
the unit sphere in at most two points; no stress and no diameter bound beyond `a ≠ 0` is used. -/
theorem card_inter_tightNbrs_le_two (hunit : ∀ v ∈ S, ‖v‖ = 1) (ha : a ≠ 0) {y z : Eu 3}
    (hyz : y ≠ z) :
    (tightNbrs S a y ∩ tightNbrs S a z).card ≤ 2 := by
  classical
  by_contra hcard
  have hcard := not_le.1 hcard
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.1 hcard
  have hmem {w : Eu 3} (hw : w ∈ tightNbrs S a y ∩ tightNbrs S a z) :
      ‖w‖ = 1 ∧ ⟪y, w⟫ = -a ∧ ⟪z, w⟫ = -a := by
    obtain ⟨h1, h2⟩ := mem_inter.1 hw
    obtain ⟨hwS, -, hyw⟩ := mem_tightNbrs.1 h1
    exact ⟨hunit w hwS, hyw, (mem_tightNbrs.1 h2).2.2⟩
  obtain ⟨n1, y1, z1⟩ := hmem hw₁
  obtain ⟨n2, y2, z2⟩ := hmem hw₂
  obtain ⟨n3, y3, z3⟩ := hmem hw₃
  -- `y` and `z` are linearly independent
  have hind : LinearIndependent ℝ ![y, z] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 : s * ⟪y, w₁⟫ + t * ⟪z, w₁⟫ = 0 := by
      have := congrArg (fun v => ⟪v, w₁⟫) hst
      simpa [inner_add_left, inner_smul_left] using this
    rw [y1, z1] at e1
    have hst0 : s + t = 0 := by
      have : (s + t) * a = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h ha
    have ht : t = -s := by linarith
    subst ht
    have h2 : s • (y - z) = 0 := by
      rw [smul_sub, sub_eq_add_neg, ← neg_smul]; exact hst
    rcases smul_eq_zero.1 h2 with h | h
    · exact ⟨h, by rw [h, neg_zero]⟩
    · exact absurd (sub_eq_zero.1 h) hyz
  set K : Submodule ℝ (Eu 3) := Submodule.span ℝ (Set.range ![y, z])
  have hK : Module.finrank ℝ K = 2 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hKo : Module.finrank ℝ Kᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [hK, finrank_euclideanSpace_fin] at this
    omega
  have hmemo {w w' : Eu 3} (hy' : ⟪y, w⟫ = -a) (hz' : ⟪z, w⟫ = -a) (hy'' : ⟪y, w'⟫ = -a)
      (hz'' : ⟪z, w'⟫ = -a) : w' - w ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun v hv => ?_) (by simp) (fun v₁ v₂ _ _ h₁ h₂ => ?_)
      (fun r v _ h => ?_) hu
    · obtain ⟨i, rfl⟩ := hv
      fin_cases i
      · simp [inner_sub_right, hy', hy'']
      · simp [inner_sub_right, hz', hz'']
    · rw [inner_add_left, h₁, h₂, add_zero]
    · rw [inner_smul_left, h, mul_zero]
  have hd2 := hmemo y1 z1 y2 z2
  have hd3 := hmemo y1 z1 y3 z3
  have hne : (⟨w₂ - w₁, hd2⟩ : Kᗮ) ≠ 0 := fun h =>
    h12 (sub_eq_zero.1 (congrArg Subtype.val h)).symm
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hKo ⟨w₃ - w₁, hd3⟩
  have ht' : w₃ - w₁ = t • (w₂ - w₁) := (congrArg Subtype.val ht).symm
  rcases eq_or_eq_of_sub_eq_smul n1 n2 n3 h12 ht' with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/-! ## Vertex degrees -/

/-- **Every point of a positively stressed set at `a < 1/2` has at least three tight neighbours**
(the manuscript's reduction (2) of Appendix A): `-a x ∈ F_x` is not a point of norm `1` nor on a
segment between two points at pair bound `-a`. -/
theorem IsStressedSet.three_le_card_tightNbrs {S : Finset (Eu 3)} (hS : IsStressedSet S a)
    (ha : a < 1 / 2) {x : Eu 3} (hx : x ∈ S) : 3 ≤ (tightNbrs S a x).card := by
  classical
  have ha0 := hS.alpha_pos
  have hmem := hS.neg_smul_mem_tightFace hx
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  have hxx : ⟪x, x⟫ = 1 := inner_self_eq_one_of_mem hunit hx
  have hnorm : ⟪(-a) • x, (-a) • x⟫ = a ^ 2 := by
    rw [inner_smul_left, inner_smul_right, hxx]; simp; ring
  by_contra hlt
  have hlt := not_le.1 hlt
  rw [tightFace] at hmem
  interval_cases h : (tightNbrs S a x).card
  · rw [Finset.card_eq_zero.1 h, coe_empty, convexHull_empty] at hmem
    exact hmem
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
    rw [hy, coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem
    have hyS : y ∈ S := (mem_tightNbrs.1 (hy ▸ mem_singleton_self y)).1
    have := inner_self_eq_one_of_mem hunit hyS
    rw [← hmem, hnorm] at this
    nlinarith
  · obtain ⟨y, z, hyz, hT⟩ := Finset.card_eq_two.1 h
    rw [hT, coe_insert, coe_singleton, convexHull_pair] at hmem
    obtain ⟨p, q, hp, hq, hpq, hpqx⟩ := hmem
    have hyS := mem_tightNbrs.1 (hT ▸ (mem_insert_self y {z}))
    have hzS := mem_tightNbrs.1 (hT ▸ (mem_insert_of_mem (mem_singleton_self z)))
    have hyy := inner_self_eq_one_of_mem hunit hyS.1
    have hzz := inner_self_eq_one_of_mem hunit hzS.1
    have hyz' := hpair y hyS.1 z hzS.1 hyz
    have e : ⟪p • y + q • z, p • y + q • z⟫ = p ^ 2 + q ^ 2 + 2 * p * q * ⟪y, z⟫ := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hyy, hzz, real_inner_comm z y]
      ring
    rw [hpqx, hnorm] at e
    have hq' : q = 1 - p := by linarith
    subst hq'
    nlinarith [mul_nonneg (mul_nonneg hp hq) (show 0 ≤ ⟪y, z⟫ + a by linarith),
      sq_nonneg (2 * p - 1), mul_nonneg (show (0 : ℝ) ≤ 1 + a by linarith) (sq_nonneg (2 * p - 1))]

/-! ## Vertices of `conv S` -/

/-- **The vertices of `conv S` are the points of `S`** (distinct unit vectors). -/
theorem extremePoints_convexHull (hunit : ∀ v ∈ S, ‖v‖ = 1) :
    (convexHull ℝ (S : Set (Eu 3))).extremePoints ℝ = S := by
  refine Set.Subset.antisymm (extremePoints_convexHull_subset) fun v hv => ?_
  refine ⟨subset_convexHull ℝ _ hv, fun p hp q hq hpq => ?_⟩
  have hle : ∀ w ∈ convexHull ℝ (S : Set (Eu 3)), ⟪v, w⟫ ≤ 1 := fun w hw =>
    inner_le_of_mem_convexHull (fun u hu => by
      have := real_inner_le_norm v u
      rw [hunit v hv, hunit u hu] at this; linarith) hw
  have hset := convexHull_inter_plane (T := S) (n := -v) (c := -1) fun u hu => by
    rw [inner_neg_left]
    have := real_inner_le_norm v u
    rw [hunit v hv, hunit u hu] at this; linarith
  have hfilt : (S.filter fun u => ⟪-v, u⟫ = -1) = {v} := by
    ext u
    simp only [mem_filter, mem_singleton, inner_neg_left, neg_inj]
    constructor
    · rintro ⟨hu, h⟩
      have h1 : ‖u - v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_self_eq_one_of_mem hunit hu, inner_self_eq_one_of_mem hunit hv,
          real_inner_comm, h]
        ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    · rintro rfl; exact ⟨hv, inner_self_eq_one_of_mem hunit hv⟩
  rw [hfilt, coe_singleton, convexHull_singleton] at hset
  obtain ⟨s, t, hs, ht, hst, hv'⟩ := hpq
  have hvv := inner_self_eq_one_of_mem hunit hv
  have hp1 := hle p hp
  have hq1 := hle q hq
  have e : ⟪v, s • p + t • q⟫ = 1 := by rw [hv', hvv]
  rw [inner_add_right, inner_smul_right, inner_smul_right] at e
  have hpv : ⟪v, p⟫ = 1 := by nlinarith
  have hmem (w : Eu 3) (hw : w ∈ convexHull ℝ (S : Set (Eu 3))) (h : ⟪v, w⟫ = 1) : w = v := by
    have : w ∈ ({w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪-v, w⟫ = -1} : Set (Eu 3)) :=
      ⟨hw, by rw [inner_neg_left, h]⟩
    rw [hset] at this
    exact this
  exact hmem p hp hpv

end SphericalRips

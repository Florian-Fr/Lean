module

public import TopComb.MetricThickening.Circle.Determinant
public import TopComb.MetricThickening.Circle.CubicMax
public import TopComb.Riemannian.Jung.Euclidean
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

/-!
# Faces of convex hulls, and the Barvinok–Novik orbitope as a convex body

Section 2 of arXiv:1907.06276 defines a *face* of a convex set `Y ⊆ ℝⁿ` as a convex set
`F ⊆ Y` such that whenever `x ∈ F` is `λy + (1 − λ)z` with `0 < λ < 1` and `y, z ∈ Y`, then
`y, z ∈ F`. This is a convex extreme subset in the sense of Mathlib (`IsExtreme`). A *proper face*
is a nonempty face other than `Y` (`IsProperFace`).

General facts on faces of convex hulls:
* `subset_convexHull_inter_of_isExtreme`: a face `F` of `conv(s)` lies in `conv(s ∩ F)`;
* `isExtreme_convexHull_of_le`: if a linear functional `ℓ` is at most `M` on `s`, then the convex
  hull of the points of `s` where `ℓ = M` is a face of `conv(s)` (an exposed face);
* `subset_of_isExtreme_of_mem_interior`: a face that meets the interior is everything;
* `exists_support_of_notMem_interior`: a supporting functional at a point that is not interior.

For the orbitope `B_{2k} = orbitope k`: it is compact (`isCompact_orbitope`), symmetric, and has
the origin in its interior (`zero_mem_interior_orbitope`; the moment vectors span `ℝ^{2k}` by the
determinant of Lemma 16). Every proper face `F` is the convex hull of the moment points it contains
(`IsProperFace.eq_convexHull_orbitope`), and finitely many of its moment points are maxima of one
raked polynomial with positive maximum (`IsProperFace.exists_rakedPoly_max`).
-/

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb.Circle

section ConvexFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A proper face of a convex set `C` (arXiv:1907.06276, Section 2): a nonempty convex extreme
subset `F` of `C` with `F ≠ C`. -/
def IsProperFace (C F : Set E) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ C F ∧ F ≠ C

/-- Every point of a face `F` of `conv(s)` is a convex combination of points of `s ∩ F`. -/
theorem subset_convexHull_inter_of_isExtreme {s F : Set E}
    (hF : IsExtreme ℝ (convexHull ℝ s) F) : F ⊆ convexHull ℝ (s ∩ F) := by
  intro x hx
  have hxs : x ∈ convexHull ℝ s := hF.subset hx
  have hconv : Convex ℝ (convexHull ℝ s \ F) := hF.convex_sdiff (convex_convexHull ℝ s)
  have hsub : convexHull ℝ (s \ F) ⊆ convexHull ℝ s \ F :=
    convexHull_min (fun y hy => ⟨subset_convexHull ℝ s hy.1, hy.2⟩) hconv
  rcases (s ∩ F).eq_empty_or_nonempty with h1 | h1
  · have : s \ F = s := by
      rw [sdiff_eq_left]
      exact disjoint_iff_inter_eq_empty.2 h1
    rw [← this] at hxs
    exact absurd hx (hsub hxs).2
  rcases (s \ F).eq_empty_or_nonempty with h2 | h2
  · have : s ∩ F = s := inter_eq_left.2 (sdiff_eq_empty.1 h2)
    rwa [this]
  rw [← inter_union_sdiff s F, convexHull_union h1 h2] at hxs
  obtain ⟨y, hy, w, hw, hxyw⟩ := mem_convexJoin.1 hxs
  have hw' := hsub hw
  by_cases hxy : y = x
  · exact hxy ▸ hy
  by_cases hxw : w = x
  · exact absurd (hxw ▸ hx) hw'.2
  have hyS : y ∈ convexHull ℝ s := convexHull_mono inter_subset_left hy
  exact absurd (hF.right_mem_of_mem_openSegment hyS hw'.1 hx
    (mem_openSegment_of_ne_left_right hxy hxw hxyw)) hw'.2

/-- A convex face `F` of `conv(s)` is the convex hull of `s ∩ F`. -/
theorem eq_convexHull_inter_of_isExtreme {s F : Set E} (hF : IsExtreme ℝ (convexHull ℝ s) F)
    (hFc : Convex ℝ F) : F = convexHull ℝ (s ∩ F) :=
  (subset_convexHull_inter_of_isExtreme hF).antisymm (convexHull_min inter_subset_right hFc)

/-- The exposed face of `conv(s)` cut out by a linear functional `ℓ ≤ M` on `s` is the convex hull
of the points of `s` where `ℓ = M`. -/
theorem convexHull_sep_eq_of_le (ℓ : E →ₗ[ℝ] ℝ) {s : Set E} {M : ℝ} (h : ∀ x ∈ s, ℓ x ≤ M) :
    convexHull ℝ {x ∈ s | ℓ x = M} = {x ∈ convexHull ℝ s | ℓ x = M} ∧
      IsExtreme ℝ (convexHull ℝ s) {x ∈ convexHull ℝ s | ℓ x = M} := by
  have hle : ∀ x ∈ convexHull ℝ s, ℓ x ≤ M := fun x hx =>
    convexHull_min (fun y hy => h y hy) (convex_halfSpace_le ℓ.isLinear M) hx
  have hext : IsExtreme ℝ (convexHull ℝ s) {x ∈ convexHull ℝ s | ℓ x = M} := by
    refine ⟨fun x hx => hx.1, fun x hx y hy z hz hzxy => ⟨hx, ?_⟩⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzxy
    have h1 := hle x hx
    have h2 := hle y hy
    have h3 := hz.2
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
    refine le_antisymm h1 (le_of_mul_le_mul_left ?_ ha)
    have : a * M = M - b * M := by linear_combination M * hab
    nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]
  refine ⟨le_antisymm ?_ ?_, hext⟩
  · exact convexHull_min (fun x hx => ⟨subset_convexHull ℝ s hx.1, hx.2⟩)
      ((convex_convexHull ℝ s).inter (convex_hyperplane ℓ.isLinear M))
  · refine (subset_convexHull_inter_of_isExtreme hext).trans (convexHull_mono ?_)
    exact fun x hx => ⟨hx.1, hx.2.2⟩

/-- The convex hull of the points of `s` where a linear functional `ℓ ≤ M` (on `s`) equals `M`
is a face of `conv(s)`. -/
theorem isExtreme_convexHull_of_le (ℓ : E →ₗ[ℝ] ℝ) {s : Set E} {M : ℝ}
    (h : ∀ x ∈ s, ℓ x ≤ M) :
    IsExtreme ℝ (convexHull ℝ s) (convexHull ℝ {x ∈ s | ℓ x = M}) := by
  rw [(convexHull_sep_eq_of_le ℓ h).1]
  exact (convexHull_sep_eq_of_le ℓ h).2

end ConvexFaces

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A face that contains an interior point is the whole set. -/
theorem subset_of_isExtreme_of_mem_interior {C F : Set E} (hF : IsExtreme ℝ C F) {x : E}
    (hxF : x ∈ F) (hxi : x ∈ interior C) : C ⊆ F := by
  intro y hy
  by_cases hyx : y = x
  · exact hyx ▸ hxF
  have hT : Filter.Tendsto (fun ε : ℝ => x + ε • (x - y)) (nhds 0) (nhds x) := by
    have : Continuous fun ε : ℝ => x + ε • (x - y) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), x + ε • (x - y) ∈ C :=
    (hT.mono_left nhdsWithin_le_nhds).eventually
      (mem_interior_iff_mem_nhds.1 hxi)
  obtain ⟨ε, hεC, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  have h1 : (1 + ε) ≠ 0 := by positivity
  refine hF.left_mem_of_mem_openSegment hy hεC hxF ⟨ε / (1 + ε), 1 / (1 + ε), by positivity,
    by positivity, by field_simp; ring, ?_⟩
  have e : x + ε • (x - y) = (1 + ε) • x - ε • y := by module
  rw [e, smul_sub, smul_smul, smul_smul, one_div, inv_mul_cancel₀ h1, one_smul,
    div_eq_inv_mul]
  abel

/-- A supporting functional: if `C` is convex with `0` in its interior and `x` is not an
interior point of `C`, then some continuous linear functional `f` has `f x > 0` and `f ≤ f x`
on `C`. -/
theorem exists_support_of_notMem_interior {C : Set E} (hC : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) {x : E} (hx : x ∉ interior C) :
    ∃ f : StrongDual ℝ E, 0 < f x ∧ ∀ y ∈ C, f y ≤ f x := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hx
  have hfx : 0 < f x := by simpa using hf 0 h0
  refine ⟨f, hfx, fun y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  have hfy : 0 < f y := hfx.trans hlt
  set ε := (f y - f x) / f y
  have hε : 0 < ε := div_pos (by linarith) hfy
  have hε1 : 0 ≤ 1 - ε := by
    rw [sub_nonneg, div_le_one hfy]
    linarith
  have hmem := hC.combo_interior_self_mem_interior h0 hy hε hε1 (by ring)
  have := hf _ hmem
  rw [smul_zero, zero_add, map_smul, smul_eq_mul] at this
  have e : (1 - ε) * f y = f x := by
    simp only [ε]
    field_simp
    ring
  linarith

end Normed

section Orbitope

open scoped Pointwise

variable {k : ℕ}

/-- The raked polynomial with coefficient vector `z`, coordinatewise. -/
theorem rakedPoly_eq_sum (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k))) (t : ℝ) :
    rakedPoly k z t = ∑ i, z i * symTrigMoment k t i := by
  simp [rakedPoly, PiLp.inner_apply, mul_comm]

/-- For `k = 2`, `rakedPoly 2 z t = z₀ cos t + z₁ sin t + z₂ cos 3t + z₃ sin 3t`. -/
theorem rakedPoly_two_eq (z : EuclideanSpace ℝ (Fin (2 * 2))) (t : ℝ) :
    rakedPoly 2 z t = cubicTrig (z 0) (z 1) (z 2) (z 3) t := by
  simp [rakedPoly, symTrigMoment, PiLp.inner_apply, Fin.sum_univ_succ, cubicTrig]
  norm_num
  ring

/-- For `k = 1`, `rakedPoly 1 z t = z₀ cos t + z₁ sin t`. -/
theorem rakedPoly_one_eq (z : EuclideanSpace ℝ (Fin (2 * 1))) (t : ℝ) :
    rakedPoly 1 z t = cubicTrig (z 0) (z 1) 0 0 t := by
  simp [rakedPoly, symTrigMoment, PiLp.inner_apply, Fin.sum_univ_succ, cubicTrig]
  ring

/-- `sm_{2k}(t)` only depends on the point `t` of the circle. -/
theorem symTrigMoment_congr {s t : ℝ} (h : (s : Real.Angle) = t) :
    symTrigMoment k s = symTrigMoment k t := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hs : s = t + n * (2 * π) := by linarith
  ext i
  have e : ∀ m : ℕ, (m : ℝ) * s = m * t + ((m * n : ℤ) : ℝ) * (2 * π) := fun m => by
    rw [hs]; push_cast; ring
  simp only [symTrigMoment, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem continuous_symTrigMoment (k : ℕ) : Continuous (symTrigMoment k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

theorem convex_orbitope (k : ℕ) : Convex ℝ (orbitope k) := convex_convexHull ℝ _

theorem symTrigMoment_mem_orbitope (k : ℕ) (t : ℝ) : symTrigMoment k t ∈ orbitope k :=
  subset_convexHull ℝ _ (mem_range_self t)

/-- `B_{2k}` is compact. -/
theorem isCompact_orbitope (k : ℕ) : IsCompact (orbitope k) := by
  have hr : range (symTrigMoment k) = symTrigMoment k '' Icc 0 (2 * π) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    refine ⟨toIcoMod two_pi_pos 0 t,
      Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico two_pi_pos 0 t),
      symTrigMoment_congr (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2
        ⟨-toIcoDiv two_pi_pos 0 t, ?_⟩)⟩
    rw [toIcoMod_sub_self, zsmul_eq_mul]
    push_cast
    ring
  rw [orbitope, hr]
  exact TopComb.Jung.isCompact_convexHull_of_isCompact
    (isCompact_Icc.image (continuous_symTrigMoment k))

theorem isClosed_orbitope (k : ℕ) : IsClosed (orbitope k) := (isCompact_orbitope k).isClosed

/-- The boundary of `B_{2k}` is the set of its points that are not interior points. -/
theorem frontier_orbitope (k : ℕ) : frontier (orbitope k) = orbitope k \ interior (orbitope k) :=
  (isClosed_orbitope k).frontier_eq

/-- `B_{2k}` is centrally symmetric. -/
theorem neg_mem_orbitope {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ orbitope k) :
    -x ∈ orbitope k := by
  have h : -range (symTrigMoment k) = range (symTrigMoment k) := by
    ext y
    simp only [mem_neg, mem_range]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t + π, by rw [symTrigMoment_add_pi, ht, neg_neg]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t + π, symTrigMoment_add_pi k t⟩
  rw [orbitope, ← h, convexHull_neg]
  exact neg_mem_neg.2 hx

theorem zero_mem_orbitope (k : ℕ) : (0 : EuclideanSpace ℝ (Fin (2 * k))) ∈ orbitope k := by
  have h := convex_orbitope k (symTrigMoment_mem_orbitope k 0)
    (neg_mem_orbitope (symTrigMoment_mem_orbitope k 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [smul_neg, add_neg_cancel] at h

/-- A raked polynomial that vanishes identically has coefficient vector `0`: the moment vectors
`sm_{2k}(t)` span `ℝ^{2k}` (Lemma 16 of arXiv:1907.06276). -/
theorem eq_zero_of_forall_rakedPoly_eq_zero {z : EuclideanSpace ℝ (Fin (2 * k))}
    (h : ∀ t, rakedPoly k z t = 0) : z = 0 := by
  obtain ⟨κ, hκ, -, hdet⟩ := det_momentMatrix_eq k
  set t0 : Fin (2 * k) → ℝ := fun j => (j : ℕ) * (π / (2 * k + 1))
  have hd : (momentMatrix k t0).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hκ (prod_sin_ne_zero k)
  have hv := Matrix.eq_zero_of_vecMul_eq_zero hd (v := fun i => z i) (by
    funext j
    have := h (t0 j)
    rw [rakedPoly_eq_sum] at this
    simpa [Matrix.vecMul, dotProduct, momentMatrix] using this)
  ext i
  simpa using congrFun hv i

/-- The origin is an interior point of `B_{2k}`. -/
theorem zero_mem_interior_orbitope (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∈ interior (orbitope k) := by
  set E := EuclideanSpace ℝ (Fin (2 * k))
  set K := vectorSpan ℝ (range (symTrigMoment k))
  have hmem : ∀ t, symTrigMoment k t ∈ K := by
    intro t
    have h := vsub_mem_vectorSpan ℝ (mem_range_self (f := symTrigMoment k) t)
      (mem_range_self (t + π))
    rw [vsub_eq_sub, symTrigMoment_add_pi, sub_neg_eq_add, ← two_smul ℝ] at h
    simpa using K.smul_mem (1 / 2 : ℝ) h
  have hK : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro z hz
    refine eq_zero_of_forall_rakedPoly_eq_zero fun t => ?_
    exact (Submodule.mem_orthogonal' K z).1 hz _ (hmem t)
  have haff : affineSpan ℝ (range (symTrigMoment k)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E
      (range_nonempty _)).2 hK
  obtain ⟨a, ha⟩ := (interior_convexHull_nonempty_iff_affineSpan_eq_top).2 haff
  have h := (convex_orbitope k).combo_interior_self_mem_interior ha
    (neg_mem_orbitope (interior_subset ha)) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [smul_neg, add_neg_cancel] at h

/-- A supporting raked polynomial at a point of `B_{2k}` that is not an interior point: some
`z` has `⟪z, x⟫ > 0` and `⟪z, y⟫ ≤ ⟪z, x⟫` on `B_{2k}`. -/
theorem exists_support_orbitope {x : EuclideanSpace ℝ (Fin (2 * k))}
    (hx : x ∉ interior (orbitope k)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * k)), 0 < inner ℝ z x ∧
      ∀ y ∈ orbitope k, inner ℝ z y ≤ inner ℝ z x := by
  obtain ⟨f, hf0, hf⟩ :=
    exists_support_of_notMem_interior (convex_orbitope k) (zero_mem_interior_orbitope k) hx
  refine ⟨(InnerProductSpace.toDual ℝ _).symm f, ?_, fun y hy => ?_⟩ <;>
    simp only [InnerProductSpace.toDual_symm_apply]
  · exact hf0
  · exact hf y hy

/-- A proper face of `B_{2k}` contains no interior point. -/
theorem IsProperFace.notMem_interior {F : Set (EuclideanSpace ℝ (Fin (2 * k)))}
    (hF : IsProperFace (orbitope k) F) {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ F) :
    x ∉ interior (orbitope k) := fun hi =>
  hF.2.2.2 (hF.2.2.1.subset.antisymm (subset_of_isExtreme_of_mem_interior hF.2.2.1 hx hi))

/-- A proper face of `B_{2k}` is the convex hull of the moment points it contains. -/
theorem IsProperFace.eq_convexHull_orbitope {F : Set (EuclideanSpace ℝ (Fin (2 * k)))}
    (hF : IsProperFace (orbitope k) F) :
    F = convexHull ℝ (symTrigMoment k '' {t | symTrigMoment k t ∈ F}) := by
  have h := eq_convexHull_inter_of_isExtreme hF.2.2.1 hF.2.1
  have e : range (symTrigMoment k) ∩ F = symTrigMoment k '' {t | symTrigMoment k t ∈ F} := by
    ext y
    simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, rfl⟩, hy⟩
      exact ⟨t, hy, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, ht⟩
  rwa [e] at h

/-- Three moment points of a proper face of `B_{2k}` are maxima of one raked polynomial with
positive maximum. -/
theorem IsProperFace.exists_rakedPoly_max {F : Set (EuclideanSpace ℝ (Fin (2 * k)))}
    (hF : IsProperFace (orbitope k) F) {t₁ t₂ t₃ : ℝ} (h₁ : symTrigMoment k t₁ ∈ F)
    (h₂ : symTrigMoment k t₂ ∈ F) (h₃ : symTrigMoment k t₃ ∈ F) :
    ∃ z M, 0 < M ∧ (∀ t, rakedPoly k z t ≤ M) ∧ rakedPoly k z t₁ = M ∧ rakedPoly k z t₂ = M ∧
      rakedPoly k z t₃ = M := by
  have h12 := hF.2.1 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hx := hF.2.1 h12 h₃ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  obtain ⟨z, hz0, hz⟩ := exists_support_orbitope (hF.notMem_interior hx)
  set x := (2 / 3 : ℝ) • ((1 / 2 : ℝ) • symTrigMoment k t₁ + (1 / 2 : ℝ) • symTrigMoment k t₂) +
    (1 / 3 : ℝ) • symTrigMoment k t₃
  have hp : ∀ t, rakedPoly k z t ≤ inner ℝ z x := fun t => hz _ (symTrigMoment_mem_orbitope k t)
  have e : inner ℝ z x = (2 / 3) * ((1 / 2) * rakedPoly k z t₁ + (1 / 2) * rakedPoly k z t₂) +
      (1 / 3) * rakedPoly k z t₃ := by
    simp only [x, rakedPoly, inner_add_right, inner_smul_right]
  have := hp t₁
  have := hp t₂
  have := hp t₃
  refine ⟨z, inner ℝ z x, hz0, hp, ?_, ?_, ?_⟩ <;> linarith

end Orbitope

end TopComb.CircleThickening

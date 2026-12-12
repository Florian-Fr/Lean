module

public import ReayThrackles.ThreeRays.Symmetry
public import ReayThrackles.ThreeRays.Face

@[expose] public section

/-!
# Separation on three simplex rays

These separation lemmas give the planar specialization of Theorem 1.0.3 of
arXiv:0710.4668, and hence the planar lower bound cited in Theorem 2.1(i) of
arXiv:1608.04279. A segment joining two rays can meet the convex hull of a disjoint
set of configuration points only if that set contains at least two points on those rays.
-/

noncomputable section

namespace ReayThrackles

open TopComb

private def simplexRayExpose (c : Fin 3) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  let f₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let f₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  ![f₀, f₁, -f₀ - f₁] c

private theorem simplexRayExpose_pos (c : Fin 3) {t : ℝ} (ht : 0 < t) :
    0 < simplexRayExpose c (simplexRayPoint c t) := by
  fin_cases c <;> simp [simplexRayExpose, simplexRayPoint] <;> linarith

private theorem simplexRayExpose_nonpos (c d : Fin 3) (hcd : c ≠ d)
    {t : ℝ} (ht : 0 < t) : simplexRayExpose c (simplexRayPoint d t) ≤ 0 := by
  fin_cases c <;> fin_cases d <;> simp_all [simplexRayExpose, simplexRayPoint] <;> linarith

/-- Convex hulls supported on a single simplex ray and on the other two rays are disjoint.
This is the one-ray separation in the planar case of Theorem 1.0.3 of arXiv:0710.4668. -/
theorem disjoint_ray_hulls_of_mono_missing {ι : Type*} [DecidableEq ι]
    (col : ι → Fin 3) (p : ι → Fin 2 → ℝ) (height : ι → ℝ)
    (hpoint : ∀ i, p i = simplexRayPoint (col i) (height i))
    (hheight : ∀ i, 0 < height i) (S T : Finset ι) (c : Fin 3)
    (hmono : ∀ i ∈ S, col i = c) (hmiss : ∀ i ∈ T, col i ≠ c) :
    Disjoint (convexHull ℝ (p '' (S : Set ι)))
      (convexHull ℝ (p '' (T : Set ι))) := by
  rw [Set.disjoint_left]
  intro x hxS hxT
  let f := simplexRayExpose c
  have hpos : 0 < f x := by
    apply convexHull_min (t := {y | 0 < f y}) _ (convex_halfSpace_gt f.isLinear 0) hxS
    rintro _ ⟨i, hi, rfl⟩
    rw [hpoint i, hmono i hi]
    exact simplexRayExpose_pos c (hheight i)
  have hneg : 0 ≤ (-f) x := by
    apply linearMap_nonneg_of_mem_convexHull (-f) _ hxT
    rintro _ ⟨i, hi, rfl⟩
    simp only [LinearMap.neg_apply]
    rw [hpoint i]
    exact neg_nonneg.mpr (simplexRayExpose_nonpos c (col i) (hmiss i hi).symm (hheight i))
  simp only [LinearMap.neg_apply] at hneg
  linarith

private theorem zero_coordinate_filter_subset {ι : Type*} [DecidableEq ι]
    (col : ι → Fin 3) (p : ι → Fin 2 → ℝ) (height : ι → ℝ)
    (hpoint : ∀ i, p i = simplexRayPoint (col i) (height i))
    (hheight : ∀ i, 0 < height i) (S : Finset ι) (coord : Fin 2) :
    S.filter (fun i => (-LinearMap.proj coord : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (p i) = 0) ⊆
      S.filter (fun i => col i = 0 ∨ col i = 1) := by
  intro i hi
  obtain ⟨hi, hz⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  rw [hpoint i] at hz
  generalize hc : col i = c at hz ⊢
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have ht := hheight i
    fin_cases coord <;> simp [simplexRayPoint] at hz <;> linarith

private theorem two_le_card_zero_one_of_segment_inter {ι : Type*} [DecidableEq ι]
    (col : ι → Fin 3) (p : ι → Fin 2 → ℝ) (height : ι → ℝ)
    (hpoint : ∀ i, p i = simplexRayPoint (col i) (height i))
    (hheight : ∀ i, 0 < height i) (hinj : Function.Injective p)
    (S : Finset ι) {a b : ι} (ha0 : col a = 0) (hb1 : col b = 1)
    (haS : a ∉ S) (hbS : b ∉ S)
    (hmeet : (segment ℝ (p a) (p b) ∩ convexHull ℝ (p '' (S : Set ι))).Nonempty) :
    2 ≤ (S.filter (fun i => col i = 0 ∨ col i = 1)).card := by
  classical
  by_contra hn
  have hcard : (S.filter (fun i => col i = 0 ∨ col i = 1)).card ≤ 1 := by omega
  obtain ⟨q, hqseg, hqS⟩ := hmeet
  obtain ⟨s, t, hs, ht, hst, he⟩ := hqseg
  have hq0 : q 0 = s * height a := by
    have hh := congrFun he 0
    simpa [hpoint a, hpoint b, ha0, hb1, simplexRayPoint] using hh.symm
  have hq1 : q 1 = t * height b := by
    have hh := congrFun he 1
    simpa [hpoint a, hpoint b, ha0, hb1, simplexRayPoint] using hh.symm
  by_cases hmiss1 : ∀ i ∈ S, col i ≠ 1
  · let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := -LinearMap.proj 1
    have hnonneg : ∀ i ∈ S, 0 ≤ f (p i) := by
      intro i hi
      have hc1 := hmiss1 i hi
      have hi0 := hheight i
      rw [hpoint i]
      generalize hc : col i = c at hc1 ⊢
      fin_cases c <;> simp_all [f, simplexRayPoint]
      exact (hheight i).le
    have hqnonneg := linearMap_nonneg_of_mem_convexHull f
      (s := p '' (S : Set ι))
      (fun _ ⟨i, hi, hh⟩ => hh ▸ hnonneg i hi) hqS
    have ht0 : t = 0 := by
      change 0 ≤ -q 1 at hqnonneg
      rw [hq1] at hqnonneg
      nlinarith [hheight b]
    have hs1 : s = 1 := by linarith
    have hqa : q = p a := by simpa [ht0, hs1] using he.symm
    have hzero : f (p a) = 0 := by simp [f, hpoint a, ha0, simplexRayPoint]
    have hfilter : (S.filter (fun i => f (p i) = 0)).card ≤ 1 :=
      (Finset.card_le_card (zero_coordinate_filter_subset col p height hpoint hheight S 1)).trans
        hcard
    exact not_mem_convexHull_of_unique_zero f p hinj S a haS hzero hnonneg hfilter (hqa ▸ hqS)
  · simp only [not_forall, not_not] at hmiss1
    obtain ⟨u, hu, huc⟩ := hmiss1
    have hmiss0 : ∀ i ∈ S, col i ≠ 0 := by
      intro i hi hci
      have heq := Finset.card_le_one.mp hcard u
        (Finset.mem_filter.mpr ⟨hu, Or.inr huc⟩) i (Finset.mem_filter.mpr ⟨hi, Or.inl hci⟩)
      have hh : (1 : Fin 3) = 0 := huc.symm.trans ((congrArg col heq).trans hci)
      exact Fin.zero_ne_one hh.symm
    let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := -LinearMap.proj 0
    have hnonneg : ∀ i ∈ S, 0 ≤ f (p i) := by
      intro i hi
      have hc0 := hmiss0 i hi
      have hi0 := hheight i
      rw [hpoint i]
      generalize hc : col i = c at hc0 ⊢
      fin_cases c <;> simp_all [f, simplexRayPoint]
      exact (hheight i).le
    have hqnonneg := linearMap_nonneg_of_mem_convexHull f
      (s := p '' (S : Set ι))
      (fun _ ⟨i, hi, hh⟩ => hh ▸ hnonneg i hi) hqS
    have hs0 : s = 0 := by
      change 0 ≤ -q 0 at hqnonneg
      rw [hq0] at hqnonneg
      nlinarith [hheight a]
    have ht1 : t = 1 := by linarith
    have hqb : q = p b := by simpa [hs0, ht1] using he.symm
    have hzero : f (p b) = 0 := by simp [f, hpoint b, hb1, simplexRayPoint]
    have hfilter : (S.filter (fun i => f (p i) = 0)).card ≤ 1 :=
      (Finset.card_le_card (zero_coordinate_filter_subset col p height hpoint hheight S 0)).trans
        hcard
    exact not_mem_convexHull_of_unique_zero f p hinj S b hbS hzero hnonneg hfilter (hqb ▸ hqS)

/-- A hull meeting a segment on two simplex rays uses at least two points on those rays,
provided its vertices avoid the segment endpoints. This is the two-ray separation in
the planar case of Theorem 1.0.3 of arXiv:0710.4668. -/
theorem two_le_card_two_colors_of_segment_inter {ι : Type*} [DecidableEq ι]
    (col : ι → Fin 3) (p : ι → Fin 2 → ℝ) (height : ι → ℝ)
    (hpoint : ∀ i, p i = simplexRayPoint (col i) (height i))
    (hheight : ∀ i, 0 < height i) (hinj : Function.Injective p)
    (S : Finset ι) {a b : ι} (hab : col a ≠ col b) (haS : a ∉ S) (hbS : b ∉ S)
    (hmeet : (segment ℝ (p a) (p b) ∩ convexHull ℝ (p '' (S : Set ι))).Nonempty) :
    2 ≤ (S.filter (fun i => col i = col a ∨ col i = col b)).card := by
  classical
  obtain ⟨σ, hσa, hσb⟩ := exists_simplexRay_color_permutation hab
  let L := simplexRayPermute σ
  let col' := σ ∘ col
  let p' := L ∘ p
  have hpoint' : ∀ i, p' i = simplexRayPoint (col' i) (height i) := by
    intro i
    simp [p', col', L, hpoint i]
  have hinj' : Function.Injective p' := L.injective.comp hinj
  have hmeet' : (segment ℝ (p' a) (p' b) ∩ convexHull ℝ (p' '' (S : Set ι))).Nonempty := by
    obtain ⟨q, hqseg, hqhull⟩ := hmeet
    refine ⟨L q, ?_, ?_⟩
    · change L.toLinearMap.toAffineMap q ∈ segment ℝ
        (L.toLinearMap.toAffineMap (p a)) (L.toLinearMap.toAffineMap (p b))
      rw [← image_segment ℝ L.toLinearMap.toAffineMap]
      exact ⟨q, hqseg, rfl⟩
    · have hh : L.toLinearMap q ∈ L.toLinearMap '' convexHull ℝ (p '' (S : Set ι)) :=
        ⟨q, hqhull, rfl⟩
      rw [L.toLinearMap.image_convexHull] at hh
      simpa only [p', Set.image_image, Function.comp_def, LinearEquiv.coe_coe] using hh
  have hbound := two_le_card_zero_one_of_segment_inter col' p' height hpoint' hheight hinj'
    S hσa hσb haS hbS hmeet'
  have hfilter : S.filter (fun i => col' i = 0 ∨ col' i = 1) =
      S.filter (fun i => col i = col a ∨ col i = col b) := by
    ext i
    simp only [Finset.mem_filter, col', Function.comp_apply, ← hσa, ← hσb, σ.injective.eq_iff]
  rwa [hfilter] at hbound

end ReayThrackles

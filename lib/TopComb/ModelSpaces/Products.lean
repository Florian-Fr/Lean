module

public import TopComb.ModelSpaces.ProductComparison
public import TopComb.MetricCones.EuclideanProducts
public import TopComb.AlexandrovSpaces.Basic

/-!
# Curvature bounds of Euclidean products

The Euclidean product of two spaces is the type `WithLp 2 (X × Y)`, with the distance
`√(dist x x' ^ 2 + dist y y' ^ 2)`.

* `IsCATOn.prod`, `isCATSpace_prod`, `curvatureLE_prod`: the product of two spaces of curvature at
  most `κ ≥ 0` has curvature at most `κ`, on products of subsets, in the large, and locally.
* `IsCBBOn.prod`, `isCBBSpace_prod`, `curvatureGE_prod`: the product of two spaces of curvature at
  least `κ ≤ 0` has curvature at least `κ`.
* `isCATSpace_prod_max`, `curvatureLE_prod_max`: with different bounds `κ₁`, `κ₂` for the factors
  the product has curvature at most `max (max κ₁ κ₂) 0`.
* `curvatureGE_prod_min`: the product has curvature at least `min (min κ₁ κ₂) 0`.
* `isAlexandrov_prod`: products of Alexandrov spaces of curvature at least `κ ≤ 0`.

The case `κ = 0` in the large is in `TopComb.LengthSpaces.Products`. The bound `0` in the maximum
and in the minimum is necessary, see `TopComb.ModelSpaces.ProductRigidity`.
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.SplittingTheorem
  TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.ModelSpaces

variable {κ κ₁ κ₂ : ℝ}

section Sets

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {U : Set X} {V : Set Y}

/-- The product of two subsets in the Euclidean product. -/
def prodSet (U : Set X) (V : Set Y) : Set (WithLp 2 (X × Y)) := {p | p.fst ∈ U ∧ p.snd ∈ V}

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
theorem mem_prodSet {p : WithLp 2 (X × Y)} : p ∈ prodSet U V ↔ p.fst ∈ U ∧ p.snd ∈ V := Iff.rfl

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
@[simp] theorem prodSet_univ : prodSet (univ : Set X) (univ : Set Y) = univ :=
  eq_univ_of_forall fun _ => ⟨mem_univ _, mem_univ _⟩

theorem prodSet_mem_nhds {p : WithLp 2 (X × Y)} (hU : U ∈ 𝓝 p.fst) (hV : V ∈ 𝓝 p.snd) :
    prodSet U V ∈ 𝓝 p :=
  Filter.inter_mem ((WithLp.prod_continuous_ofLp 2 X Y).fst.continuousAt.preimage_mem_nhds hU)
    ((WithLp.prod_continuous_ofLp 2 X Y).snd.continuousAt.preimage_mem_nhds hV)

theorem dist_prod_eq (x y : WithLp 2 (X × Y)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [← prod_dist_sq, sqrt_sq dist_nonneg]

private theorem dist_fst_le (x y : WithLp 2 (X × Y)) : dist x.fst y.fst ≤ dist x y := by
  rw [dist_prod_eq]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist x.snd y.snd)])

private theorem dist_snd_le (x y : WithLp 2 (X × Y)) : dist x.snd y.snd ≤ dist x y := by
  rw [dist_prod_eq]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist x.fst y.fst)])

/-- Geodesic segments in the factors give a geodesic segment in the product. -/
private theorem exists_segment_prod {x y : WithLp 2 (X × Y)}
    (h₁ : ∃ γ : ℝ → X, IsGeodesicSegment γ x.fst y.fst)
    (h₂ : ∃ γ : ℝ → Y, IsGeodesicSegment γ x.snd y.snd) :
    ∃ γ : ℝ → WithLp 2 (X × Y), IsGeodesicSegment γ x y := by
  obtain ⟨γ₁, h₁⟩ := h₁
  obtain ⟨γ₂, h₂⟩ := h₂
  exact ⟨fun t => WithLp.toLp 2 (γ₁ t, γ₂ t), isGeodesicSegment_prod_iff.2 ⟨h₁, h₂⟩⟩

private theorem sqrt_mul_lt {r t c : ℝ} (hrt : r ≤ t) (h : √κ * t < c) : √κ * r < c :=
  (mul_le_mul_of_nonneg_left hrt (sqrt_nonneg κ)).trans_lt h

/-- The point `m` divides `[x, y]` and its two components in the same ratio. -/
private theorem exists_ratio {x y m : WithLp 2 (X × Y)} (hm : dist x m + dist m y = dist x y) :
    ∃ c ∈ Icc (0 : ℝ) 1, (dist x m = c * dist x y ∧ dist m y = (1 - c) * dist x y) ∧
      (dist x.fst m.fst = c * dist x.fst y.fst ∧
        dist m.fst y.fst = (1 - c) * dist x.fst y.fst) ∧
      dist x.snd m.snd = c * dist x.snd y.snd ∧
        dist m.snd y.snd = (1 - c) * dist x.snd y.snd := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := components_of_between hm
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have e1 := dist_fst_le x y
    have e2 := dist_snd_le x y
    rw [← h0] at e1 e2
    have a1 := dist_nonneg (x := x) (y := m)
    have a2 := dist_nonneg (x := m) (y := y)
    have a3 := dist_nonneg (x := x.fst) (y := m.fst)
    have a4 := dist_nonneg (x := m.fst) (y := y.fst)
    have a5 := dist_nonneg (x := x.snd) (y := m.snd)
    have a6 := dist_nonneg (x := m.snd) (y := y.snd)
    exact ⟨0, left_mem_Icc.2 zero_le_one, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have e1 : dist x.fst m.fst = dist x m / dist x y * dist x.fst y.fst := by
      field_simp; linarith
    have e2 : dist x.snd m.snd = dist x m / dist x y * dist x.snd y.snd := by
      field_simp; linarith
    have e3 : dist x m = dist x m / dist x y * dist x y := by field_simp
    refine ⟨dist x m / dist x y, ⟨by positivity, (div_le_one h0).2 ?_⟩, ⟨e3, by linarith⟩,
      ⟨e1, by linarith⟩, e2, by linarith⟩
    linarith [dist_nonneg (x := m) (y := y)]

/-- The sides of the components of a triangle. -/
private theorem isModelTriangle_components {x y z : WithLp 2 (X × Y)}
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    IsModelTriangle κ (dist z.fst x.fst) (dist x.fst y.fst) (dist z.fst y.fst) ∧
      IsModelTriangle κ (dist z.snd x.snd) (dist x.snd y.snd) (dist z.snd y.snd) :=
  ⟨isModelTriangle_dist (sqrt_mul_lt (by gcongr <;> exact dist_fst_le _ _) hp),
    isModelTriangle_dist (sqrt_mul_lt (by gcongr <;> exact dist_snd_le _ _) hp)⟩

/-- **The Euclidean product of two sets of curvature at most `κ ≥ 0`** has curvature at most
`κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.prod (hκ : 0 ≤ κ) (hU : IsCATOn κ U)
    (hV : IsCATOn κ V) : IsCATOn κ (prodSet U V) := by
  refine ⟨fun {x y} hx hy h => exists_segment_prod
    (hU.exists_isGeodesicSegment hx.1 hy.1 (sqrt_mul_lt (dist_fst_le x y) h))
    (hV.exists_isGeodesicSegment hx.2 hy.2 (sqrt_mul_lt (dist_snd_le x y) h)),
    fun {x y z m} hx hy hz hm hp => ?_⟩
  obtain ⟨h₁, h₂⟩ := isModelTriangle_components hp
  obtain ⟨c, hc, ⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := exists_ratio hm
  have e₁ := hU.dist_le hx.1 hy.1 hz.1 (components_of_between hm).1.1
    (sqrt_mul_lt (by gcongr <;> exact dist_fst_le _ _) hp)
  have e₂ := hV.dist_le hx.2 hy.2 hz.2 (components_of_between hm).1.2
    (sqrt_mul_lt (by gcongr <;> exact dist_snd_le _ _) hp)
  rw [c3, c4] at e₁
  rw [c5, c6] at e₂
  have hp' : √κ * (dist z x + dist x y + dist z y) < 2 * π := by
    convert hp using 2
    rw [dist_comm z y]; ring
  rw [c1, c2, dist_prod_eq z m, dist_prod_eq z x, dist_prod_eq z y, dist_prod_eq x y]
  rw [dist_prod_eq z x, dist_prod_eq z y, dist_prod_eq x y] at hp'
  refine le_trans ?_ (sqrt_sq_add_sq_le_cevianDist hκ h₁ h₂ hp' hc)
  gcongr

/-- **The Euclidean product of two sets of curvature at least `κ ≤ 0`** has curvature at least
`κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.prod (hκ : κ ≤ 0) (hU : IsCBBOn κ U)
    (hV : IsCBBOn κ V) : IsCBBOn κ (prodSet U V) := by
  refine ⟨fun {x y} hx hy h => exists_segment_prod
    (hU.exists_isGeodesicSegment hx.1 hy.1 (sqrt_mul_lt (dist_fst_le x y) h))
    (hV.exists_isGeodesicSegment hx.2 hy.2 (sqrt_mul_lt (dist_snd_le x y) h)),
    fun {x y z m} hx hy hz hm hp => ?_⟩
  obtain ⟨h₁, h₂⟩ := isModelTriangle_components hp
  obtain ⟨c, hc, ⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := exists_ratio hm
  have e₁ := hU.le_dist hx.1 hy.1 hz.1 (components_of_between hm).1.1
    (sqrt_mul_lt (by gcongr <;> exact dist_fst_le _ _) hp)
  have e₂ := hV.le_dist hx.2 hy.2 hz.2 (components_of_between hm).1.2
    (sqrt_mul_lt (by gcongr <;> exact dist_snd_le _ _) hp)
  rw [c3, c4] at e₁
  rw [c5, c6] at e₂
  rw [c1, c2, dist_prod_eq z m, dist_prod_eq z x, dist_prod_eq z y, dist_prod_eq x y]
  refine (cevianDist_le_sqrt_sq_add_sq hκ h₁ h₂ hc).trans ?_
  have := cevianDist_nonneg κ
  gcongr <;> apply this

end Sets

section Spaces

variable (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **The Euclidean product of two CAT(κ) spaces is a CAT(κ) space**, for `κ ≥ 0`. -/
theorem isCATSpace_prod (hκ : 0 ≤ κ) [IsCATSpace κ X] [IsCATSpace κ Y] :
    IsCATSpace κ (WithLp 2 (X × Y)) :=
  ⟨prodSet_univ ▸ (IsCATSpace.isCATOn (κ := κ) (univ : Set X)).prod hκ
    (IsCATSpace.isCATOn (univ : Set Y))⟩

/-- **The Euclidean product of two CBB(κ) spaces is a CBB(κ) space**, for `κ ≤ 0`. -/
theorem isCBBSpace_prod (hκ : κ ≤ 0) [IsCBBSpace κ X] [IsCBBSpace κ Y] :
    IsCBBSpace κ (WithLp 2 (X × Y)) :=
  ⟨prodSet_univ ▸ (IsCBBSpace.isCBBOn (κ := κ) (univ : Set X)).prod hκ
    (IsCBBSpace.isCBBOn (univ : Set Y))⟩

/-- **The Euclidean product of two spaces of curvature at most `κ`**, for `κ ≥ 0`, has curvature at
most `κ`. -/
theorem curvatureLE_prod (hκ : 0 ≤ κ) [CurvatureLE κ X] [CurvatureLE κ Y] :
    CurvatureLE κ (WithLp 2 (X × Y)) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨U, hU, h₁⟩ := CurvatureLE.exists_isCATOn (κ := κ) p.fst
  obtain ⟨V, hV, h₂⟩ := CurvatureLE.exists_isCATOn (κ := κ) p.snd
  exact ⟨prodSet U V, prodSet_mem_nhds hU hV, h₁.prod hκ h₂⟩

/-- **The Euclidean product of two spaces of curvature at least `κ`**, for `κ ≤ 0`, has curvature at
least `κ`. -/
theorem curvatureGE_prod (hκ : κ ≤ 0) [CurvatureGE κ X] [CurvatureGE κ Y] :
    CurvatureGE κ (WithLp 2 (X × Y)) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨U, hU, h₁⟩ := CurvatureGE.exists_isCBBOn (κ := κ) p.fst
  obtain ⟨V, hV, h₂⟩ := CurvatureGE.exists_isCBBOn (κ := κ) p.snd
  exact ⟨prodSet U V, prodSet_mem_nhds hU hV, h₁.prod hκ h₂⟩

/-- Upper bounds `κ₁`, `κ₂` in the large for the factors give the bound `max (max κ₁ κ₂) 0` for the
Euclidean product. -/
theorem isCATSpace_prod_max (κ₁ κ₂ : ℝ) [IsCATSpace κ₁ X] [IsCATSpace κ₂ Y] :
    IsCATSpace (max (max κ₁ κ₂) 0) (WithLp 2 (X × Y)) := by
  have : IsCATSpace (max (max κ₁ κ₂) 0) X :=
    IsCATSpace.mono_curvature (κ := κ₁) ((le_max_left _ _).trans (le_max_left _ _))
  have : IsCATSpace (max (max κ₁ κ₂) 0) Y :=
    IsCATSpace.mono_curvature (κ := κ₂) ((le_max_right _ _).trans (le_max_left _ _))
  exact isCATSpace_prod X Y (le_max_right _ _)

/-- **Upper curvature bounds `κ₁`, `κ₂` of the factors** give the bound `max (max κ₁ κ₂) 0` for the
Euclidean product. -/
theorem curvatureLE_prod_max (κ₁ κ₂ : ℝ) [CurvatureLE κ₁ X] [CurvatureLE κ₂ Y] :
    CurvatureLE (max (max κ₁ κ₂) 0) (WithLp 2 (X × Y)) := by
  have : CurvatureLE (max (max κ₁ κ₂) 0) X :=
    CurvatureLE.mono_curvature (κ := κ₁) ((le_max_left _ _).trans (le_max_left _ _))
  have : CurvatureLE (max (max κ₁ κ₂) 0) Y :=
    CurvatureLE.mono_curvature (κ := κ₂) ((le_max_right _ _).trans (le_max_left _ _))
  exact curvatureLE_prod X Y (le_max_right _ _)

/-- **Lower curvature bounds `κ₁`, `κ₂` of the factors** give the bound `min (min κ₁ κ₂) 0` for the
Euclidean product. -/
theorem curvatureGE_prod_min (κ₁ κ₂ : ℝ) [CurvatureGE κ₁ X] [CurvatureGE κ₂ Y] :
    CurvatureGE (min (min κ₁ κ₂) 0) (WithLp 2 (X × Y)) := by
  have : CurvatureGE (min (min κ₁ κ₂) 0) X :=
    CurvatureGE.anti_curvature (κ := κ₁) ((min_le_left _ _).trans (min_le_left _ _))
  have : CurvatureGE (min (min κ₁ κ₂) 0) Y :=
    CurvatureGE.anti_curvature (κ := κ₂) ((min_le_left _ _).trans (min_le_right _ _))
  exact curvatureGE_prod X Y (min_le_right _ _)

end Spaces

/-- **The Euclidean product of two Alexandrov spaces of curvature at least `κ ≤ 0`** is an
Alexandrov space of curvature at least `κ`. -/
theorem isAlexandrov_prod (X Y : Type*) [MetricSpace X] [MetricSpace Y] (hκ : κ ≤ 0)
    [h₁ : IsAlexandrov κ X] [h₂ : IsAlexandrov κ Y] : IsAlexandrov κ (WithLp 2 (X × Y)) := by
  have := h₁.completeSpace
  have := h₂.completeSpace
  have := h₁.isGeodesicSpace
  have := h₂.isGeodesicSpace
  exact { isCBBSpace_prod X Y hκ with
    completeSpace := inferInstance
    isGeodesicSpace := isGeodesicSpace_prod
    sqrt_mul_dist_le x y := by
      rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos.le }

end TopComb.ModelSpaces

module

public import TopComb.PLMfd.Cone
public import TopComb.PLMfd.Geometric
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# Uniqueness of cone neighbourhoods (pseudo-radial projection)

The reference is RS 2.19–2.20. This file is the core of polyhedral link invariance.

## Main definitions

* `TopComb.IsConeNbhd X p L`: `coneSet p L` is a cone neighbourhood of `p` in `X` with compact
  polyhedral, cone-injective base `L ∌ p`.

## Main results

* `TopComb.IsConeNbhd.nonempty_plEquiv`: **two cone neighbourhoods of the same point have PL
  homeomorphic bases.**

## Route (pseudo-radial projection)

1. Shrink `L₂` radially (a homothety at `p`) until it lies in the cone on `L₁`.
2. Triangulate the cone on `L₁` so that the shrunken `L₂` is a subcomplex `T₂` and every cone cell
   `p * σ` (`σ` a simplex of `L₁`) is a union of simplices. Every simplex of `T₂` then lies in a
   cone cell.
3. Send each vertex `v` of `T₂` to its radial projection `r v ∈ L₁` and extend linearly over the
   simplices of `T₂`. Write `v = p + s v • (r v - p)` with `0 < s v ≤ 1`.
4. The core identity (`pseudoRadial_core`): reweighting barycentric coordinates by `zᵥ ↦ zᵥ / s v`
   (normalized) turns the linear extension into the true radial projection. The radial
   projection is a bijection `L₂ → L₁`, so the linear extension is one too.
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb PreAbstractSimplicialComplex

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Radial projection -/

/-- `y ∈ L` is the radial projection of `x` from `p`: `x` lies on the segment from `p` to `y`, not
at `p`. -/
def IsRadial (p : E) (L : Set E) (x y : E) : Prop :=
  y ∈ L ∧ ∃ c ∈ Ioc (0 : ℝ) 1, x = c • y + (1 - c) • p

/-- The radial projection is unique. -/
theorem IsConeInjective.radial_unique {p : E} {L : Set E} (h : IsConeInjective p L) {x y y' : E}
    (hy : IsRadial p L x y) (hy' : IsRadial p L x y') : y = y' := by
  obtain ⟨hyL, c, ⟨hc0, hc1⟩, rfl⟩ := hy
  obtain ⟨hyL', c', ⟨hc0', hc1'⟩, hEq⟩ := hy'
  rcases h y hyL y' hyL' c ⟨hc0.le, hc1⟩ c' ⟨hc0'.le, hc1'⟩ hEq with ⟨h0, -⟩ | ⟨-, hyy⟩
  · exact absurd h0 hc0.ne'
  · exact hyy

/-- A point of the cone on `L` on the ray from `p` through `y ∈ L` lies between `p` and `y`. -/
theorem IsConeInjective.le_one {p : E} {L : Set E} (h : IsConeInjective p L) {x y : E} {c : ℝ}
    (hx : x ∈ coneSet p L) (hy : y ∈ L) (hc : 0 < c) (hxe : x = c • y + (1 - c) • p) : c ≤ 1 := by
  obtain ⟨y', hy', t, ⟨ht0, ht1⟩, rfl⟩ := hx
  by_contra hc1
  push Not at hc1
  have hyeq : (1 : ℝ) • y + ((1 : ℝ) - 1) • p = (t / c) • y' + (1 - t / c) • p := by
    have : y = (1 / c) • (t • y' + (1 - t) • p - (1 - c) • p) := by
      rw [hxe]
      module_nf
      field_simp
      module
    rw [this]
    field_simp
    module
  rcases h y hy y' hy' 1 ⟨zero_le_one, le_rfl⟩ (t / c)
    ⟨div_nonneg ht0 hc.le, (div_le_one hc).2 (ht1.trans hc1.le)⟩ hyeq with ⟨h10, -⟩ | ⟨h1, -⟩
  · exact one_ne_zero h10
  · rw [eq_div_iff hc.ne', one_mul] at h1
    linarith

/-- A point of the cone other than the apex has a radial projection. -/
theorem exists_isRadial {p : E} {L : Set E} {x : E} (hx : x ∈ coneSet p L) (hxp : x ≠ p) :
    ∃ y, IsRadial p L x y := by
  obtain ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩ := hx
  rcases ht0.eq_or_lt with rfl | ht
  · exact absurd (by simp) hxp
  · exact ⟨y, hy, t, ⟨ht, ht1⟩, rfl⟩

/-- Two points of a cone-injective `L₂` with the same radial projection agree. -/
theorem IsConeInjective.radial_inj {p : E} {L₁ L₂ : Set E} (h₂ : IsConeInjective p L₂)
    {x x' y : E} (hx : x ∈ L₂) (hx' : x' ∈ L₂) (h : IsRadial p L₁ x y) (h' : IsRadial p L₁ x' y) :
    x = x' := by
  obtain ⟨-, c, ⟨hc0, -⟩, rfl⟩ := h
  obtain ⟨-, c', ⟨hc0', -⟩, rfl⟩ := h'
  -- the point with the smaller parameter lies on the segment to the other one
  have key : ∀ {a a' : ℝ}, 0 < a → 0 < a' → a ≤ a' → a • y + (1 - a) • p ∈ L₂ →
      a' • y + (1 - a') • p ∈ L₂ → a • y + (1 - a) • p = a' • y + (1 - a') • p := by
    intro a a' ha ha' haa hxa hxa'
    have heq : (1 : ℝ) • (a • y + (1 - a) • p) + ((1 : ℝ) - 1) • p =
        (a / a') • (a' • y + (1 - a') • p) + (1 - a / a') • p := by
      match_scalars <;> field_simp
      ring
    rcases h₂ _ hxa _ hxa' 1 ⟨zero_le_one, le_rfl⟩ (a / a')
      ⟨div_nonneg ha.le ha'.le, (div_le_one ha').2 haa⟩ heq with ⟨h10, -⟩ | ⟨-, hxx⟩
    · exact absurd h10 one_ne_zero
    · exact hxx
  rcases le_total c c' with hcc | hcc
  · exact key hc0 hc0' hcc hx hx'
  · exact (key hc0' hc0 hcc hx' hx).symm

/-- A point of the coordinate realization lies in the open simplex of its support. -/
theorem baryMap_mem_intrinsicInterior {K : SimplicialComplex ℝ E} [Fintype K.vertices]
    [DecidableEq K.vertices] {z : K.vertices → ℝ} (hz : z ∈ realizedCoords (vertexComplex K)) :
    baryMap K z ∈ intrinsicInterior ℝ (convexHull ℝ ((suppFace z : Finset E) : Set E)) := by
  rw [RegNbhd.mem_intrinsicInterior_iff_simplexCoord (K.indep (suppFace_mem hz))]
  refine ⟨convexHull_subset_affineSpan _ (baryMap_mem_convexHull hz), fun j => ?_⟩
  rw [simplexCoord_baryMap hz j]
  obtain ⟨v, hv, hvj⟩ := Finset.mem_map.1 j.2
  rw [← hvj, Function.Embedding.subtype_apply, extWeights_coe]
  exact ((mem_realizedCoords_iff.1 hz).1 v).lt_of_ne' (Finset.mem_filter.1 hv).2

/-! ### The core of pseudo-radial projection -/

section Core

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The core of pseudo-radial projection.** Let `β` identify the coordinate realization of `A`
with `L₂`, sending the vertex `i` to `s i • r i + (1 - s i) • p` with `0 < s i ≤ 1` and `r i ∈ L₁`.
Suppose the linear extension `z ↦ ∑ zᵢ • r i` maps the realization into `L₁`, and every point of
`L₁` is the radial projection of a point of `L₂`. Then `L₂` and `L₁` are PL homeomorphic. -/
theorem pseudoRadial_core {A : PreAbstractSimplicialComplex ι} {p : E} {L₁ L₂ : Set E}
    (β : (ι → ℝ) →L[ℝ] E) (hβinj : InjOn β (realizedCoords A))
    (hβim : β '' realizedCoords A = L₂) (r : ι → E) (s : ι → ℝ) (hs : ∀ i, 0 < s i ∧ s i ≤ 1)
    (hx : ∀ i, β (Pi.single i 1) = s i • r i + (1 - s i) • p)
    (hΛ : ∀ z ∈ realizedCoords A, ∑ i, z i • r i ∈ L₁)
    (h₁ : IsConeInjective p L₁) (h₂ : IsConeInjective p L₂)
    (hsurj : ∀ y ∈ L₁, ∃ x ∈ L₂, IsRadial p L₁ x y) :
    ∃ e : PLEquiv L₂ L₁, ∀ x : L₂, ∃ z ∈ realizedCoords A, ∃ z' ∈ realizedCoords A,
      (x : E) = β z ∧ (∀ i, z' i ≠ 0 ↔ z i ≠ 0) ∧ IsRadial p L₁ (β z') (e.toHomeomorph x) ∧
      (e.toHomeomorph x : E) = ∑ i, z i • r i := by
  classical
  -- the linear extension of the vertex map
  let Λ : (ι → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (r i)
  have hΛapp : ∀ z, Λ z = ∑ i, z i • r i := fun z => by simp [Λ]
  have hβapp : ∀ z, β z = ∑ i, z i • (s i • r i + (1 - s i) • p) := fun z => by
    conv_lhs => rw [show z = ∑ i, z i • Pi.single i (1 : ℝ) from by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, hx]
  -- the reweighting of barycentric coordinates
  let D : (ι → ℝ) → ℝ := fun z => ∑ i, z i / s i
  let ρ : (ι → ℝ) → (ι → ℝ) := fun z i => z i / s i / D z
  have hD : ∀ z ∈ realizedCoords A, 1 ≤ D z := fun z hz => by
    obtain ⟨hz0, hz1, -⟩ := mem_realizedCoords_iff.1 hz
    calc (1 : ℝ) = ∑ i, z i := hz1.symm
      _ ≤ D z := Finset.sum_le_sum fun i _ =>
        le_div_self (hz0 i) (hs i).1 (hs i).2
  have hρ : ∀ z ∈ realizedCoords A, ρ z ∈ realizedCoords A := fun z hz => by
    obtain ⟨hz0, hz1, hzA⟩ := mem_realizedCoords_iff.1 hz
    have hDpos : 0 < D z := zero_lt_one.trans_le (hD z hz)
    refine mem_realizedCoords_iff.2 ⟨fun i => div_nonneg (div_nonneg (hz0 i) (hs i).1.le)
      hDpos.le, ?_, ?_⟩
    · simp only [ρ, ← Finset.sum_div]
      exact div_self hDpos.ne'
    · convert hzA using 2
      rename_i i _
      simp [ρ, (hs i).1.ne', hDpos.ne']
  -- the key identity: the reweighted point projects radially to the linear extension
  have hkey : ∀ z ∈ realizedCoords A, IsRadial p L₁ (β (ρ z)) (Λ z) := fun z hz => by
    obtain ⟨-, hz1, -⟩ := mem_realizedCoords_iff.1 hz
    have hDpos : 0 < D z := zero_lt_one.trans_le (hD z hz)
    refine ⟨(hΛapp z).symm ▸ hΛ z hz, (D z)⁻¹, ⟨inv_pos.2 hDpos, inv_le_one_of_one_le₀ (hD z hz)⟩,
      ?_⟩
    rw [hβapp, hΛapp]
    have hρs : ∀ i, ρ z i * s i = z i / D z := fun i => by
      simp only [ρ]
      field_simp [(hs i).1.ne']
    calc ∑ i, ρ z i • (s i • r i + (1 - s i) • p)
        = ∑ i, (ρ z i * s i) • r i + (∑ i, ρ z i - ∑ i, ρ z i * s i) • p := by
          simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
            ← Finset.sum_sub_distrib, mul_sub, mul_one]
      _ = (D z)⁻¹ • ∑ i, z i • r i + (1 - (D z)⁻¹) • p := by
          have h1 : ∑ i, ρ z i = 1 := (mem_realizedCoords_iff.1 (hρ z hz)).2.1
          have h2 : ∑ i, ρ z i * s i = (D z)⁻¹ := by
            simp only [hρs, ← Finset.sum_div, hz1, one_div]
          rw [h1, h2]
          simp only [hρs, div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
  -- `ρ` is injective on the realization and onto it
  let ρ' : (ι → ℝ) → (ι → ℝ) := fun w i => w i * s i / ∑ j, w j * s j
  have hρρ' : ∀ w ∈ realizedCoords A, ρ' w ∈ realizedCoords A ∧ ρ (ρ' w) = w := fun w hw => by
    obtain ⟨hw0, hw1, hwA⟩ := mem_realizedCoords_iff.1 hw
    have hSpos : 0 < ∑ j, w j * s j := by
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hne
        push Not at hne
        simp [hne] at hw1
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hw0 j) (hs j).1.le)
        ⟨i, Finset.mem_univ i, mul_pos ((hw0 i).lt_of_ne' hi) (hs i).1⟩
    have hmem : ρ' w ∈ realizedCoords A := by
      refine mem_realizedCoords_iff.2 ⟨fun i => div_nonneg (mul_nonneg (hw0 i) (hs i).1.le)
        hSpos.le, ?_, ?_⟩
      · simp only [ρ', ← Finset.sum_div]
        exact div_self hSpos.ne'
      · convert hwA using 2
        rename_i i _
        simp [ρ', (hs i).1.ne', hSpos.ne']
    refine ⟨hmem, funext fun i => ?_⟩
    have hDρ' : D (ρ' w) = 1 / ∑ j, w j * s j := by
      simp only [D, ρ']
      rw [Finset.sum_congr rfl fun j _ => show w j * s j / (∑ k, w k * s k) / s j =
        w j / ∑ k, w k * s k from by field_simp [(hs j).1.ne']]
      rw [← Finset.sum_div, hw1]
    simp only [ρ, hDρ', ρ']
    field_simp [(hs i).1.ne', hSpos.ne']
  have hρinj : InjOn ρ (realizedCoords A) := fun z hz z' hz' hzz => by
    obtain ⟨hz0, hz1, -⟩ := mem_realizedCoords_iff.1 hz
    obtain ⟨hz0', hz1', -⟩ := mem_realizedCoords_iff.1 hz'
    have hD0 : 0 < D z := zero_lt_one.trans_le (hD z hz)
    have hD0' : 0 < D z' := zero_lt_one.trans_le (hD z' hz')
    -- `z i = ρ z i * s i * D z`, and `D z = D z'` from the sums
    have hzi : ∀ i, z i = ρ z i * s i * D z := fun i => by
      simp only [ρ]; field_simp [(hs i).1.ne', hD0.ne']
    have hzi' : ∀ i, z' i = ρ z' i * s i * D z' := fun i => by
      simp only [ρ]; field_simp [(hs i).1.ne', hD0'.ne']
    have hDD : D z = D z' := by
      have e1 : (1 : ℝ) = (∑ i, ρ z i * s i) * D z := by
        rw [← hz1, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => hzi i
      have e2 : (1 : ℝ) = (∑ i, ρ z i * s i) * D z' := by
        rw [← hz1', Finset.sum_mul, hzz]; exact Finset.sum_congr rfl fun i _ => hzi' i
      have hS : (∑ i, ρ z i * s i) ≠ 0 := fun h0 => by rw [h0, zero_mul] at e1; norm_num at e1
      exact mul_left_cancel₀ hS (e1.symm.trans e2)
    funext i
    rw [hzi i, hzi' i, hzz, hDD]
  -- the PL inverse of `β`
  obtain ⟨g, -, hg, -, hge, -⟩ :=
    (PLEquiv.ofInjOn' (isCompactPolyhedron_realizedCoords A)
      (isPLOn_continuousAffineMap β.toContinuousAffineMap _) hβinj hβim).symm.exists_maps
  have hgmem : ∀ y ∈ L₂, g y ∈ realizedCoords A := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact Subtype.coe_prop _
  have hβg : ∀ y ∈ L₂, β (g y) = y := fun y hy => by
    have := PLEquiv.ofInjOn'_apply (isCompactPolyhedron_realizedCoords A)
      (isPLOn_continuousAffineMap β.toContinuousAffineMap _) hβinj hβim
      (⟨g y, hgmem y hy⟩ : realizedCoords A)
    simp only [ContinuousLinearMap.coe_toContinuousAffineMap] at this
    rw [← this]
    have hgy : (⟨g y, hgmem y hy⟩ : realizedCoords A) =
        (PLEquiv.ofInjOn' (isCompactPolyhedron_realizedCoords A)
          (isPLOn_continuousAffineMap β.toContinuousAffineMap _) hβinj hβim).toHomeomorph.symm
          ⟨y, hy⟩ := Subtype.ext (hge ⟨y, hy⟩)
    rw [hgy]
    simp
  have hgβ : ∀ z ∈ realizedCoords A, g (β z) = z := fun z hz =>
    hβinj (hgmem _ (hβim ▸ mem_image_of_mem β hz)) hz (hβg _ (hβim ▸ mem_image_of_mem β hz))
  -- the pseudo-radial map
  let f : E → E := fun y => Λ (g y)
  have hfPL : TauCeti.IsPLOn f L₂ :=
    (isPLOn_continuousAffineMap Λ.toContinuousAffineMap univ).comp hg (fun _ _ => mem_univ _)
  have hβρ : ∀ z ∈ realizedCoords A, β (ρ z) ∈ L₂ := fun z hz =>
    hβim ▸ mem_image_of_mem β (hρ z hz)
  have hinj : InjOn f L₂ := fun y hy y' hy' hyy => by
    have k := hkey _ (hgmem y hy)
    have k' := hkey _ (hgmem y' hy')
    have hfy : Λ (g y) = Λ (g y') := hyy
    rw [hfy] at k
    have h1 := h₂.radial_inj (hβρ _ (hgmem y hy)) (hβρ _ (hgmem y' hy')) k k'
    have h2 := hβinj (hρ _ (hgmem y hy)) (hρ _ (hgmem y' hy')) h1
    have h3 := hρinj (hgmem y hy) (hgmem y' hy') h2
    rw [← hβg y hy, ← hβg y' hy', h3]
  have himage : f '' L₂ = L₁ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      show Λ (g x) ∈ L₁
      rw [hΛapp]
      exact hΛ _ (hgmem x hx)
    · obtain ⟨x, hx, hxy⟩ := hsurj y hy
      obtain ⟨hz, hρz⟩ := hρρ' (g x) (hgmem x hx)
      have k := hkey _ hz
      rw [hρz, hβg x hx] at k
      refine ⟨β (ρ' (g x)), hβim ▸ mem_image_of_mem β hz, ?_⟩
      simp only [f, hgβ _ hz]
      exact h₁.radial_unique k hxy
  have hL₂ : IsCompactPolyhedron L₂ := by
    rw [← hβim]
    exact (isCompactPolyhedron_realizedCoords A).image
      (isPLOn_continuousAffineMap β.toContinuousAffineMap _)
  refine ⟨PLEquiv.ofInjOn' hL₂ hfPL hinj himage, fun x => ⟨g x, hgmem x x.2, ρ (g x),
    hρ _ (hgmem x x.2), (hβg x x.2).symm, fun i => ?_, ?_⟩⟩
  · have hD0 : 0 < D (g x) := zero_lt_one.trans_le (hD _ (hgmem x x.2))
    simp [ρ, (hs i).1.ne', hD0.ne']
  · refine ⟨?_, ?_⟩
    · rw [PLEquiv.ofInjOn'_apply]
      exact hkey _ (hgmem x x.2)
    · rw [PLEquiv.ofInjOn'_apply]
      exact hΛapp _

end Core

/-! ### Cone neighbourhoods -/

/-- `coneSet p L` is a **cone neighbourhood** of `p` in `X`: a neighbourhood of `p` in `X`,
contained in `X`, on a compact polyhedral cone-injective base `L ∌ p`. -/
def IsConeNbhd (X : Set E) (p : E) (L : Set E) : Prop :=
  IsCompactPolyhedron L ∧ p ∉ L ∧ IsConeInjective p L ∧ coneSet p L ⊆ X ∧ coneSet p L ∈ 𝓝[X] p

open Classical in
/-- A point of a segment from `p` to `w`, other than `p`, has radial projection `w`. -/
private theorem isRadial_of_mem_convexHull_insert {p : E} {L : Set E} {σ : Finset E}
    (hσ : σ.Nonempty) (hσL : convexHull ℝ (σ : Set E) ⊆ L) {v : E}
    (hv : v ∈ convexHull ℝ ((insert p σ : Finset E) : Set E)) (hvp : v ≠ p) :
    ∃ w ∈ convexHull ℝ (σ : Set E), IsRadial p L v w := by
  rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hσ)] at hv
  obtain ⟨a, rfl, w, hw, hvs⟩ := mem_convexJoin.1 hv
  obtain ⟨θ, μ, hθ, hμ, hθμ, rfl⟩ := hvs
  refine ⟨w, hw, hσL hw, μ, ⟨?_, by linarith⟩, ?_⟩
  · rcases hμ.eq_or_lt with rfl | hμ
    · exfalso
      apply hvp
      rw [zero_smul, add_zero, show θ = 1 by linarith, one_smul]
    · exact hμ
  · rw [show θ = 1 - μ by linarith]
    module

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A cone-compatible `Y` contains a point of the cone exactly when it contains its radial
projection. -/
theorem IsConeInjective.mem_iff_of_isRadial {p : E} {L Y : Set E} (hi : IsConeInjective p L)
    (hp : p ∉ L) (hY : coneSet p L ∩ Y = coneSet p (L ∩ Y)) {x y : E} (hx : x ∈ coneSet p L)
    (hr : IsRadial p L x y) : x ∈ Y ↔ y ∈ Y := by
  constructor
  · intro hxY
    have : x ∈ coneSet p (L ∩ Y) := hY ▸ ⟨hx, hxY⟩
    obtain ⟨w, ⟨hwL, hwY⟩, t, ⟨ht0, ht1⟩, rfl⟩ := this
    rcases ht0.eq_or_lt with rfl | ht
    · exfalso
      obtain ⟨hyL, c, ⟨hc0, -⟩, hc⟩ := hr
      have h0 : c • (y - p) = 0 := by
        have : c • y + (1 - c) • p = p := by rw [← hc]; module
        rw [← sub_eq_zero] at this
        rw [← this]
        module
      exact hp (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hc0.ne') ▸ hyL)
    · exact hi.radial_unique hr ⟨hwL, t, ⟨ht, ht1⟩, rfl⟩ ▸ hwY
  · intro hyY
    obtain ⟨hyL, c, ⟨hc0, hc1⟩, rfl⟩ := hr
    have : c • y + (1 - c) • p ∈ coneSet p (L ∩ Y) := ⟨y, ⟨hyL, hyY⟩, c, ⟨hc0.le, hc1⟩, rfl⟩
    rw [← hY] at this
    exact this.2

/-- **Uniqueness of cone neighbourhoods, relative to a cone-compatible subset** (RS 2.19–2.20,
pair form). Two cone neighbourhoods of the same point have PL homeomorphic bases, by a
homeomorphism carrying `L₂ ∩ Y` onto `L₁ ∩ Y` whenever `Y` is a cone near the point. -/
theorem IsConeNbhd.exists_plEquiv_rel {X : Set E} {p : E} {L₁ L₂ : Set E}
    (h₁ : IsConeNbhd X p L₁) (h₂ : IsConeNbhd X p L₂) {Y : Set E}
    (hY₁ : coneSet p L₁ ∩ Y = coneSet p (L₁ ∩ Y)) (hY₂ : coneSet p L₂ ∩ Y = coneSet p (L₂ ∩ Y))
    (hY₂poly : IsCompactPolyhedron (L₂ ∩ Y)) :
    ∃ e : PLEquiv L₂ L₁, ∀ x : L₂, (e.toHomeomorph x : E) ∈ Y ↔ (x : E) ∈ Y := by
  classical
  obtain ⟨hP₁, hp₁, hi₁, hX₁, hN₁⟩ := h₁
  obtain ⟨hP₂, hp₂, hi₂, hX₂, hN₂⟩ := h₂
  /- Step 1: shrink `L₂` into the cone on `L₁`. -/
  obtain ⟨δ, hδ, hδX⟩ := Metric.mem_nhdsWithin_iff.1 hN₁
  obtain ⟨R, hR⟩ := hP₂.isCompact.isBounded.subset_closedBall p
  set lam : ℝ := min 1 (δ / (2 * (|R| + 1))) with hlam
  have hlam0 : 0 < lam := lt_min one_pos (div_pos hδ (by positivity))
  have hlam1 : lam ≤ 1 := min_le_left _ _
  let H : E →ᴬ[ℝ] E := lam • (ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E ((1 - lam) • p)
  have hH : ∀ y, H y = lam • y + (1 - lam) • p := fun y => by simp [H]
  set L₂' := H '' L₂
  have hHinj : Function.Injective H := fun y y' h => by
    rw [hH, hH] at h
    exact smul_right_injective E hlam0.ne' (add_right_cancel h)
  let e₁ : PLEquiv L₂ L₂' := PLEquiv.ofInjOn' hP₂ (isPLOn_continuousAffineMap H _)
    hHinj.injOn rfl
  -- the homothety preserves `Y`
  have hHY : ∀ y ∈ L₂, H y ∈ Y ↔ y ∈ Y := fun y hy =>
    hi₂.mem_iff_of_isRadial hp₂ hY₂ ⟨y, hy, lam, ⟨hlam0.le, hlam1⟩, hH y⟩
      ⟨hy, lam, ⟨hlam0, hlam1⟩, hH y⟩
  have hP₂' : IsCompactPolyhedron L₂' := e₁.isCompactPolyhedron hP₂
  have hsub : L₂' ⊆ coneSet p L₁ := by
    rintro _ ⟨y, hy, rfl⟩
    refine hδX ⟨?_, hX₂ ⟨y, hy, lam, ⟨hlam0.le, hlam1⟩, hH y⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, hH,
      show lam • y + (1 - lam) • p - p = lam • (y - p) by module, norm_smul,
      Real.norm_of_nonneg hlam0.le]
    have hy' : ‖y - p‖ ≤ |R| := (mem_closedBall_iff_norm.1 (hR hy)).trans (le_abs_self R)
    calc lam * ‖y - p‖ ≤ (δ / (2 * (|R| + 1))) * (|R| + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ < δ := by field_simp; linarith
  have hp₂' : p ∉ L₂' := by
    rintro ⟨y, hy, hyp⟩
    rw [hH] at hyp
    have h0 : lam • (y - p) = 0 := by
      rw [← sub_eq_zero] at hyp
      rw [← hyp]
      module
    have : y = p := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hlam0.ne')
    exact hp₂ (this ▸ hy)
  have hi₂' : IsConeInjective p L₂' := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ⟨ht0, ht1⟩ t' ⟨ht0', ht1'⟩ hEq
    rw [hH, hH] at hEq
    have hEq' : (t * lam) • y + (1 - t * lam) • p = (t' * lam) • y' + (1 - t' * lam) • p := by
      rw [← sub_eq_zero] at hEq ⊢
      rw [← hEq]
      module
    have hl : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u * lam ∈ Icc (0 : ℝ) 1 := fun hu0 hu1 =>
      ⟨mul_nonneg hu0 hlam0.le, by nlinarith⟩
    rcases hi₂ y hy y' hy' _ (hl ht0 ht1) _ (hl ht0' ht1') hEq' with ⟨h0, h0'⟩ | ⟨htt, rfl⟩
    · exact .inl ⟨(mul_eq_zero.1 h0).resolve_right hlam0.ne',
        (mul_eq_zero.1 h0').resolve_right hlam0.ne'⟩
    · exact .inr ⟨mul_right_cancel₀ hlam0.ne' htt, rfl⟩
  -- every point of `L₁` is the radial projection of a point of `L₂'`
  have hsurj : ∀ y ∈ L₁, ∃ x ∈ L₂', IsRadial p L₁ x y := by
    intro y hy
    obtain ⟨δ₂, hδ₂, hδ₂X⟩ := Metric.mem_nhdsWithin_iff.1 hN₂
    have hyp : y ≠ p := fun h => hp₁ (h ▸ hy)
    set u : ℝ := min 1 (δ₂ / (2 * (‖y - p‖ + 1)))
    have hu0 : 0 < u := lt_min one_pos (div_pos hδ₂ (by positivity))
    have hu1 : u ≤ 1 := min_le_left _ _
    have hz : u • y + (1 - u) • p ∈ coneSet p L₂ := by
      refine hδ₂X ⟨?_, hX₁ ⟨y, hy, u, ⟨hu0.le, hu1⟩, rfl⟩⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show u • y + (1 - u) • p - p = u • (y - p) by module, norm_smul,
        Real.norm_of_nonneg hu0.le]
      calc u * ‖y - p‖ ≤ (δ₂ / (2 * (‖y - p‖ + 1))) * (‖y - p‖ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
        _ < δ₂ := by field_simp; linarith
    obtain ⟨w, hw, t, ⟨ht0, ht1⟩, hwt⟩ := hz
    have ht : 0 < t := by
      rcases ht0.eq_or_lt with rfl | ht
      · exfalso
        apply hyp
        have : u • (y - p) = 0 := by
          rw [← sub_eq_zero] at hwt
          rw [← hwt]
          module
        exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hu0.ne')
      · exact ht
    have hx : H w = (lam * u / t) • y + (1 - lam * u / t) • p := by
      have key : t • H w = t • ((lam * u / t) • y + (1 - lam * u / t) • p) := by
        have hct : t * (lam * u / t) = lam * u := by field_simp
        rw [hH, show t • ((lam * u / t) • y + (1 - lam * u / t) • p) =
          (t * (lam * u / t)) • y + (t - t * (lam * u / t)) • p by module, hct]
        linear_combination (norm := module) (-lam) • hwt
      exact smul_right_injective E ht.ne' key
    have hc : 0 < lam * u / t := div_pos (mul_pos hlam0 hu0) ht
    exact ⟨H w, ⟨w, hw, rfl⟩, hy, lam * u / t,
      ⟨hc, hi₁.le_one (hsub ⟨w, hw, rfl⟩) hy hc hx⟩, hx⟩
  /- Step 2: triangulate the cone on `L₁` with `L₂'` and the cone cells as subcomplexes. -/
  obtain ⟨K₁, hK₁f, hK₁⟩ := hP₁
  have : Finite K₁.faces := hK₁f.to_subtype
  let C : K₁.faces → Set E := fun σ => convexHull ℝ ((insert p (σ : Finset E) : Finset E) : Set E)
  have hσL : ∀ σ : K₁.faces, convexHull ℝ ((σ : Finset E) : Set E) ⊆ L₁ := fun σ =>
    hK₁ ▸ K₁.convexHull_subset_space σ.2
  set X₀ := ⋃ σ, C σ
  have hX₀ : IsCompactPolyhedron X₀ :=
    IsCompactPolyhedron.iUnion fun σ => isCompactPolyhedron_convexHull_finset _
  have hL₂Y : L₂' ∩ Y = H '' (L₂ ∩ Y) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxY⟩
      exact ⟨y, ⟨hy, (hHY y hy).1 hxY⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyY⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (hHY y hy).2 hyY⟩
  have hP₂Y : IsCompactPolyhedron (L₂' ∩ Y) := by
    rw [hL₂Y]
    exact (PLEquiv.ofInjOn' hY₂poly (isPLOn_continuousAffineMap H _) hHinj.injOn
      rfl).isCompactPolyhedron hY₂poly
  let Yf : Option (Option K₁.faces) → Set E := fun j => match j with
    | none => L₂' ∩ Y
    | some none => L₂'
    | some (some σ) => C σ
  have hY : ∀ j, IsCompactPolyhedron (Yf j) := by
    rintro (_ | _ | σ)
    exacts [hP₂Y, hP₂', isCompactPolyhedron_convexHull_finset _]
  have hL₂'X : L₂' ⊆ X₀ := by
    intro x hx
    obtain ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩ := hsub hx
    rw [← hK₁] at hy
    obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact mem_iUnion.2 ⟨⟨σ, hσ⟩, convex_convexHull ℝ _
      (convexHull_mono (by simp [Set.subset_insert]) hyσ)
      (subset_convexHull ℝ _ (by simp)) ht0 (sub_nonneg.2 ht1) (by ring)⟩
  have hYX : ∀ j, Yf j ⊆ X₀ := by
    rintro (_ | _ | σ)
    · exact inter_subset_left.trans hL₂'X
    · exact hL₂'X
    · exact subset_iUnion C σ
  obtain ⟨K, -, hKY, -⟩ := hX₀.exists_triangulation hY hYX (M := Empty) (F := E)
    (f := fun m => m.elim) (fun m => m.elim)
  set T := subcomplexIn K L₂'
  have hT : Triangulates T L₂' := hKY (some none)
  -- every simplex of `T` lies in a cone cell
  have hcell : ∀ τ ∈ T.faces, ∃ σ : K₁.faces, convexHull ℝ (τ : Set E) ⊆ C σ := by
    intro τ hτ
    obtain ⟨hτK, hτL⟩ := mem_subcomplexIn_faces.1 hτ
    obtain ⟨x, hx⟩ := nonempty_intrinsicInterior_of_mem_faces hτK
    have hxX : x ∈ X₀ := hYX (some none) (hτL (intrinsicInterior_subset hx))
    obtain ⟨σ, hxσ⟩ := mem_iUnion.1 hxX
    have hxσ' : x ∈ (subcomplexIn K (Yf (some (some σ)))).space := by
      rw [(hKY (some (some σ))).2]
      exact hxσ
    obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hxσ'
    obtain ⟨hρK, hρC⟩ := mem_subcomplexIn_faces.1 hρ
    obtain ⟨ρ', hρ', hρ'ρ, hxρ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρK hxρ
    have hτρ' := SimplicialComplex.eq_of_mem_intrinsicInterior hτK hρ' hx hxρ'
    subst hτρ'
    exact ⟨σ, (convexHull_mono (by exact_mod_cast hρ'ρ)).trans hρC⟩
  /- Step 3: radial data at the vertices of `T`. -/
  let : Fintype T.vertices := (finite_vertices hT.1).fintype
  have hvL : ∀ v : T.vertices, (v : E) ∈ L₂' := fun v => hT.2 ▸ T.vertices_subset_space v.2
  have hvp : ∀ v : T.vertices, (v : E) ≠ p := fun v h => hp₂' (h ▸ hvL v)
  choose r hr using fun v : T.vertices => exists_isRadial (hsub (hvL v)) (hvp v)
  choose s hs hvs using fun v => (hr v).2
  have hΛ : ∀ z ∈ realizedCoords (vertexComplex T), ∑ v, z v • r v ∈ L₁ := by
    intro z hz
    obtain ⟨hz0, hz1, -⟩ := mem_realizedCoords_iff.1 hz
    obtain ⟨σ, hσ⟩ := hcell _ (suppFace_mem hz)
    have hrσ : ∀ v : T.vertices, z v ≠ 0 → r v ∈ convexHull ℝ ((σ : Finset E) : Set E) := by
      intro v hv
      have hvF : (v : E) ∈ suppFace z :=
        Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
      obtain ⟨w, hw, hvw⟩ := isRadial_of_mem_convexHull_insert
        (K₁.nonempty_of_mem_faces σ.2) (hσL σ) (hσ (subset_convexHull ℝ _ hvF)) (hvp v)
      exact hi₁.radial_unique (hr v) hvw ▸ hw
    have hsum : ∑ v, z v • r v = ∑ v ∈ Finset.univ.filter (fun v => z v ≠ 0), z v • r v :=
      (Finset.sum_filter_of_ne (p := fun v => z v ≠ 0) fun v _ hv h0 =>
        hv (by rw [h0, zero_smul])).symm
    have hsum1 : ∑ v ∈ Finset.univ.filter (fun v => z v ≠ 0), z v = 1 := by
      rw [← hz1]
      exact Finset.sum_filter_of_ne fun v _ hv => hv
    rw [hsum]
    refine hσL σ ((convex_convexHull ℝ _).sum_mem (fun v _ => hz0 v) hsum1 fun v hv => ?_)
    exact hrσ v (Finset.mem_filter.1 hv).2
  have hbary : ∀ v : T.vertices, baryMap T (Pi.single v 1) = s v • r v + (1 - s v) • p := by
    intro v
    rw [baryMap_apply, ← hvs v]
    simp [Pi.single_apply]
  obtain ⟨e₂, he₂⟩ := pseudoRadial_core (A := vertexComplex T) (baryMap T) injOn_baryMap
    (by rw [image_baryMap, hT.2]) r s hs hbary hΛ hi₁ hi₂' hsurj
  /- Step 4: `Y` is preserved. -/
  have hbaryL : ∀ z ∈ realizedCoords (vertexComplex T), baryMap T z ∈ L₂' := fun z hz =>
    hT.2 ▸ image_baryMap (K := T) ▸ mem_image_of_mem _ hz
  have hB : ∀ z ∈ realizedCoords (vertexComplex T),
      baryMap T z ∈ L₂' ∩ Y ↔ convexHull ℝ ((suppFace z : Finset E) : Set E) ⊆ L₂' ∩ Y := by
    intro z hz
    refine ⟨fun hx => ?_, fun h => h (baryMap_mem_convexHull hz)⟩
    have hx' : baryMap T z ∈ (subcomplexIn K (Yf none)).space := by rw [(hKY none).2]; exact hx
    obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx'
    obtain ⟨hρK, hρY⟩ := mem_subcomplexIn_faces.1 hρ
    obtain ⟨ρ', hρ', hρ'ρ, hxρ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρK hxρ
    have hsK : suppFace z ∈ K.faces := (mem_subcomplexIn_faces.1 (suppFace_mem hz)).1
    have := SimplicialComplex.eq_of_mem_intrinsicInterior hsK hρ'
      (baryMap_mem_intrinsicInterior hz) hxρ'
    rw [this]
    exact (convexHull_mono (by exact_mod_cast hρ'ρ)).trans hρY
  refine ⟨e₁.trans e₂, fun x => ?_⟩
  set x' := e₁.toHomeomorph x
  have hx' : (x' : E) = H x := PLEquiv.ofInjOn'_apply _ _ _ _ x
  obtain ⟨z, hz, z', hz', hxz, hsupp, hrad, -⟩ := he₂ x'
  have hsf : suppFace z' = suppFace z := by
    unfold suppFace
    congr 1
    exact Finset.filter_congr fun i _ => hsupp i
  change (e₂.toHomeomorph x' : E) ∈ Y ↔ _
  rw [← hi₁.mem_iff_of_isRadial hp₁ hY₁ (hsub (hbaryL z' hz')) hrad, ← hHY x x.2, ← hx', hxz]
  have h1 : baryMap T z' ∈ Y ↔ baryMap T z' ∈ L₂' ∩ Y :=
    ⟨fun h => ⟨hbaryL z' hz', h⟩, fun h => h.2⟩
  have h2 : baryMap T z ∈ Y ↔ baryMap T z ∈ L₂' ∩ Y :=
    ⟨fun h => ⟨hbaryL z hz, h⟩, fun h => h.2⟩
  rw [h1, h2, hB z' hz', hB z hz, hsf]

/-- **Uniqueness of cone neighbourhoods** (RS 2.19–2.20): two cone neighbourhoods of the same
point have PL homeomorphic bases. -/
theorem IsConeNbhd.nonempty_plEquiv {X : Set E} {p : E} {L₁ L₂ : Set E}
    (h₁ : IsConeNbhd X p L₁) (h₂ : IsConeNbhd X p L₂) : Nonempty (PLEquiv L₂ L₁) := by
  have hempty : ∀ L : Set E, coneSet p L ∩ ∅ = coneSet p (L ∩ ∅) := fun L => by
    simp [coneSet]
  obtain ⟨e, -⟩ := h₁.exists_plEquiv_rel h₂ (hempty L₁) (hempty L₂)
    (by rw [inter_empty]; exact isCompactPolyhedron_empty)
  exact ⟨e⟩

/-- **Pseudo-radial map between two sections, fixing their common part.** Let `L₂` lie in the cone
on `L₁` from `p`, with every point of `L₁` the radial projection of a point of `L₂`. There is a PL
homeomorphism `L₂ ≅ L₁` fixing `L₁ ∩ L₂` pointwise, carrying `L₂ ∩ Y` onto `L₁ ∩ Y` for every
cone-compatible `Y`. -/
theorem exists_plEquiv_section_fix {p : E} {L₁ L₂ : Set E} (hP₁ : IsCompactPolyhedron L₁)
    (hP₂ : IsCompactPolyhedron L₂) (hp₁ : p ∉ L₁) (hp₂ : p ∉ L₂) (hi₁ : IsConeInjective p L₁)
    (hi₂ : IsConeInjective p L₂) (hsub : L₂ ⊆ coneSet p L₁)
    (hsurj : ∀ y ∈ L₁, ∃ x ∈ L₂, IsRadial p L₁ x y) (hZ : IsCompactPolyhedron (L₁ ∩ L₂))
    {Y : Set E} (hY₁ : coneSet p L₁ ∩ Y = coneSet p (L₁ ∩ Y))
    (hY₂poly : IsCompactPolyhedron (L₂ ∩ Y)) :
    ∃ e : PLEquiv L₂ L₁, (∀ x : L₂, (x : E) ∈ L₁ → (e.toHomeomorph x : E) = x) ∧
      ∀ x : L₂, (e.toHomeomorph x : E) ∈ Y ↔ (x : E) ∈ Y := by
  classical
  obtain ⟨K₁, hK₁f, hK₁⟩ := hP₁
  have : Finite K₁.faces := hK₁f.to_subtype
  let C : K₁.faces → Set E := fun σ => convexHull ℝ ((insert p (σ : Finset E) : Finset E) : Set E)
  have hσL : ∀ σ : K₁.faces, convexHull ℝ ((σ : Finset E) : Set E) ⊆ L₁ := fun σ =>
    hK₁ ▸ K₁.convexHull_subset_space σ.2
  set X₀ := ⋃ σ, C σ
  have hX₀ : IsCompactPolyhedron X₀ :=
    IsCompactPolyhedron.iUnion fun σ => isCompactPolyhedron_convexHull_finset _
  let Yf : Option (Option (Option K₁.faces)) → Set E := fun j => match j with
    | none => L₂ ∩ Y
    | some none => L₂
    | some (some none) => L₁ ∩ L₂
    | some (some (some σ)) => C σ
  have hY : ∀ j, IsCompactPolyhedron (Yf j) := by
    rintro (_ | _ | _ | σ)
    exacts [hY₂poly, hP₂, hZ, isCompactPolyhedron_convexHull_finset _]
  have hL₂X : L₂ ⊆ X₀ := by
    intro x hx
    obtain ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩ := hsub hx
    rw [← hK₁] at hy
    obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact mem_iUnion.2 ⟨⟨σ, hσ⟩, convex_convexHull ℝ _
      (convexHull_mono (by simp [Set.subset_insert]) hyσ)
      (subset_convexHull ℝ _ (by simp)) ht0 (sub_nonneg.2 ht1) (by ring)⟩
  have hYX : ∀ j, Yf j ⊆ X₀ := by
    rintro (_ | _ | _ | σ)
    · exact inter_subset_left.trans hL₂X
    · exact hL₂X
    · exact inter_subset_right.trans hL₂X
    · exact subset_iUnion C σ
  obtain ⟨K, -, hKY, -⟩ := hX₀.exists_triangulation hY hYX (M := Empty) (F := E)
    (f := fun m => m.elim) (fun m => m.elim)
  set T := subcomplexIn K L₂
  have hT : Triangulates T L₂ := hKY (some none)
  have hcell : ∀ τ ∈ T.faces, ∃ σ : K₁.faces, convexHull ℝ (τ : Set E) ⊆ C σ := by
    intro τ hτ
    obtain ⟨hτK, hτL⟩ := mem_subcomplexIn_faces.1 hτ
    obtain ⟨x, hx⟩ := nonempty_intrinsicInterior_of_mem_faces hτK
    have hxX : x ∈ X₀ := hYX (some none) (hτL (intrinsicInterior_subset hx))
    obtain ⟨σ, hxσ⟩ := mem_iUnion.1 hxX
    have hxσ' : x ∈ (subcomplexIn K (Yf (some (some (some σ))))).space := by
      rw [(hKY (some (some (some σ)))).2]
      exact hxσ
    obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hxσ'
    obtain ⟨hρK, hρC⟩ := mem_subcomplexIn_faces.1 hρ
    obtain ⟨ρ', hρ', hρ'ρ, hxρ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρK hxρ
    have hτρ' := SimplicialComplex.eq_of_mem_intrinsicInterior hτK hρ' hx hxρ'
    subst hτρ'
    exact ⟨σ, (convexHull_mono (by exact_mod_cast hρ'ρ)).trans hρC⟩
  let : Fintype T.vertices := (finite_vertices hT.1).fintype
  have hvL : ∀ v : T.vertices, (v : E) ∈ L₂ := fun v => hT.2 ▸ T.vertices_subset_space v.2
  have hvp : ∀ v : T.vertices, (v : E) ≠ p := fun v h => hp₂ (h ▸ hvL v)
  choose r hr using fun v : T.vertices => exists_isRadial (hsub (hvL v)) (hvp v)
  choose s hs hvs using fun v => (hr v).2
  have hΛ : ∀ z ∈ realizedCoords (vertexComplex T), ∑ v, z v • r v ∈ L₁ := by
    intro z hz
    obtain ⟨hz0, hz1, -⟩ := mem_realizedCoords_iff.1 hz
    obtain ⟨σ, hσ⟩ := hcell _ (suppFace_mem hz)
    have hrσ : ∀ v : T.vertices, z v ≠ 0 → r v ∈ convexHull ℝ ((σ : Finset E) : Set E) := by
      intro v hv
      have hvF : (v : E) ∈ suppFace z :=
        Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
      obtain ⟨w, hw, hvw⟩ := isRadial_of_mem_convexHull_insert
        (K₁.nonempty_of_mem_faces σ.2) (hσL σ) (hσ (subset_convexHull ℝ _ hvF)) (hvp v)
      exact hi₁.radial_unique (hr v) hvw ▸ hw
    have hsum : ∑ v, z v • r v = ∑ v ∈ Finset.univ.filter (fun v => z v ≠ 0), z v • r v :=
      (Finset.sum_filter_of_ne (p := fun v => z v ≠ 0) fun v _ hv h0 =>
        hv (by rw [h0, zero_smul])).symm
    have hsum1 : ∑ v ∈ Finset.univ.filter (fun v => z v ≠ 0), z v = 1 := by
      rw [← hz1]
      exact Finset.sum_filter_of_ne fun v _ hv => hv
    rw [hsum]
    refine hσL σ ((convex_convexHull ℝ _).sum_mem (fun v _ => hz0 v) hsum1 fun v hv => ?_)
    exact hrσ v (Finset.mem_filter.1 hv).2
  have hbary : ∀ v : T.vertices, baryMap T (Pi.single v 1) = s v • r v + (1 - s v) • p := by
    intro v
    rw [baryMap_apply, ← hvs v]
    simp [Pi.single_apply]
  obtain ⟨e, he⟩ := pseudoRadial_core (A := vertexComplex T) (baryMap T) injOn_baryMap
    (by rw [image_baryMap, hT.2]) r s hs hbary hΛ hi₁ hi₂ hsurj
  have hbaryL : ∀ z ∈ realizedCoords (vertexComplex T), baryMap T z ∈ L₂ := fun z hz =>
    hT.2 ▸ image_baryMap (K := T) ▸ mem_image_of_mem _ hz
  -- a point of a subcomplex has its carrier in the subcomplex
  have hB : ∀ j, ∀ z ∈ realizedCoords (vertexComplex T),
      baryMap T z ∈ Yf j ↔ convexHull ℝ ((suppFace z : Finset E) : Set E) ⊆ Yf j := by
    intro j z hz
    refine ⟨fun hx => ?_, fun h => h (baryMap_mem_convexHull hz)⟩
    have hx' : baryMap T z ∈ (subcomplexIn K (Yf j)).space := by rw [(hKY j).2]; exact hx
    obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx'
    obtain ⟨hρK, hρY⟩ := mem_subcomplexIn_faces.1 hρ
    obtain ⟨ρ', hρ', hρ'ρ, hxρ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρK hxρ
    have hsK : suppFace z ∈ K.faces := (mem_subcomplexIn_faces.1 (suppFace_mem hz)).1
    have := SimplicialComplex.eq_of_mem_intrinsicInterior hsK hρ'
      (baryMap_mem_intrinsicInterior hz) hxρ'
    rw [this]
    exact (convexHull_mono (by exact_mod_cast hρ'ρ)).trans hρY
  refine ⟨e, fun x hx1 => ?_, fun x => ?_⟩
  · obtain ⟨z, hz, -, -, hxz, -, -, hform⟩ := he x
    have hc : convexHull ℝ ((suppFace z : Finset E) : Set E) ⊆ L₁ ∩ L₂ :=
      (hB (some (some none)) z hz).1 (hxz ▸ ⟨hx1, x.2⟩)
    rw [hform, hxz, baryMap_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : z v = 0
    · rw [hv, zero_smul, zero_smul]
    · have hvF : (v : E) ∈ suppFace z :=
        Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
      have hv1 : (v : E) ∈ L₁ := (hc (subset_convexHull ℝ _ hvF)).1
      have hself : IsRadial p L₁ v v := ⟨hv1, 1, ⟨one_pos, le_rfl⟩, by simp⟩
      rw [hi₁.radial_unique (hr v) hself]
  · obtain ⟨z, hz, z', hz', hxz, hsupp, hrad, -⟩ := he x
    have hsf : suppFace z' = suppFace z := by
      unfold suppFace
      congr 1
      exact Finset.filter_congr fun i _ => hsupp i
    rw [← hi₁.mem_iff_of_isRadial hp₁ hY₁ (hsub (hbaryL z' hz')) hrad, hxz]
    have h1 : baryMap T z' ∈ Y ↔ baryMap T z' ∈ L₂ ∩ Y :=
      ⟨fun h => ⟨hbaryL z' hz', h⟩, fun h => h.2⟩
    have h2 : baryMap T z ∈ Y ↔ baryMap T z ∈ L₂ ∩ Y :=
      ⟨fun h => ⟨hbaryL z hz, h⟩, fun h => h.2⟩
    rw [h1, h2, hB none z' hz', hB none z hz, hsf]

end TopComb

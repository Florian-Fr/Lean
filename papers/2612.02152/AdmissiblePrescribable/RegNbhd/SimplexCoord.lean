module

public import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases
public import TauCeti.Analysis.Convex.OpenSimplex
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Barycentric coordinates on a simplex (C3(b))

For an affinely independent finset `s` of a real normed space we fix continuous barycentric
coordinates `simplexCoord hs v : E →ᴬ[ℝ] ℝ` (`v ∈ s`), and read off from them membership in the
affine span, the simplex and the open simplex of `s`. The radial structure of a simplex about a
point `b` of its open simplex follows: every other point of the simplex is `lineMap b y t` for a
unique `t ∈ (0, 1]` and a unique `y` on a proper face (`exists_radial`, `radial_unique`).
-/

noncomputable section

open Set Finset

namespace AdmissiblePrescribable.RegNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset E}

/-- Continuous barycentric coordinates of an affinely independent finset. -/
def simplexCoord (hs : AffineIndependent ℝ ((↑) : s → E)) : s → E →ᴬ[ℝ] ℝ :=
  hs.exists_continuousAffineMap_apply_affineCombination.choose

variable (hs : AffineIndependent ℝ ((↑) : s → E))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem range_coe_finset {E : Type*} (s : Finset E) : Set.range ((↑) : s → E) = (s : Set E) := by
  ext x
  simp

theorem simplexCoord_affineCombination (w : s → ℝ) (hw : ∑ j, w j = 1) (i : s) :
    simplexCoord hs i (Finset.univ.affineCombination ℝ ((↑) : s → E) w) = w i :=
  hs.exists_continuousAffineMap_apply_affineCombination.choose_spec.1 w hw i

theorem simplexCoord_self (i : s) : simplexCoord hs i i = 1 :=
  hs.exists_continuousAffineMap_apply_affineCombination.choose_spec.2.1 i

theorem simplexCoord_ne {i j : s} (hij : i ≠ j) : simplexCoord hs i j = 0 :=
  hs.exists_continuousAffineMap_apply_affineCombination.choose_spec.2.2 i j hij

/-- A point of the affine span is the affine combination of its coordinates. -/
theorem eq_affineCombination_simplexCoord {z : E} (hz : z ∈ affineSpan ℝ (s : Set E)) :
    ∑ j, simplexCoord hs j z = 1 ∧
      z = Finset.univ.affineCombination ℝ ((↑) : s → E) (fun j => simplexCoord hs j z) := by
  rw [← range_coe_finset s] at hz
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz
  have h : ∀ j, simplexCoord hs j (Finset.univ.affineCombination ℝ ((↑) : s → E) w) = w j :=
    fun j => simplexCoord_affineCombination hs w hw j
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => h j]
    exact hw
  · congr 1
    exact (funext h).symm

theorem convexHull_subset_affineSpan' : convexHull ℝ (s : Set E) ⊆ affineSpan ℝ (s : Set E) :=
  convexHull_subset_affineSpan _

/-- Coordinates are nonnegative on the simplex. -/
theorem simplexCoord_nonneg {z : E} (hz : z ∈ convexHull ℝ (s : Set E)) (i : s) :
    0 ≤ simplexCoord hs i z := by
  have : convexHull ℝ (s : Set E) ⊆ {y | 0 ≤ simplexCoord hs i y} := by
    refine convexHull_min (fun y hy => ?_)
      ((convex_Ici 0).affine_preimage (simplexCoord hs i).toAffineMap)
    rcases eq_or_ne i ⟨y, hy⟩ with h | h
    · simp only [mem_ofPred_eq]
      have := simplexCoord_self hs i
      rw [h] at this ⊢
      rw [this]
      exact zero_le_one
    · simp only [mem_ofPred_eq]
      rw [simplexCoord_ne hs h]
  exact this hz

/-- The simplex is the part of the affine span with nonnegative coordinates. -/
theorem mem_convexHull_iff_simplexCoord {z : E} :
    z ∈ convexHull ℝ (s : Set E) ↔
      z ∈ affineSpan ℝ (s : Set E) ∧ ∀ i, 0 ≤ simplexCoord hs i z := by
  refine ⟨fun hz => ⟨convexHull_subset_affineSpan _ hz, simplexCoord_nonneg hs hz⟩,
    fun ⟨hz, hnn⟩ => ?_⟩
  obtain ⟨h1, heq⟩ := eq_affineCombination_simplexCoord hs hz
  rw [heq]
  have := affineCombination_mem_convexHull (s := Finset.univ) (v := ((↑) : s → E))
    (w := fun j => simplexCoord hs j z) (fun i _ => hnn i) h1
  rwa [range_coe_finset s] at this

/-- The open simplex is the part of the affine span with positive coordinates. -/
theorem mem_intrinsicInterior_iff_simplexCoord {z : E} :
    z ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ↔
      z ∈ affineSpan ℝ (s : Set E) ∧ ∀ i, 0 < simplexCoord hs i z := by
  have key := hs.mem_intrinsicInterior_convexHull_iff (x := z)
  rw [range_coe_finset s] at key
  rw [key]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · have := affineCombination_mem_affineSpan (s := Finset.univ) hw1 ((↑) : s → E)
      rwa [range_coe_finset s] at this
    · rw [simplexCoord_affineCombination hs w hw1]
      exact hw0 i
  · rintro ⟨hz, hpos⟩
    obtain ⟨h1, heq⟩ := eq_affineCombination_simplexCoord hs hz
    exact ⟨_, hpos, h1, heq.symm⟩

/-- On the simplex of a subset `t ⊆ s`, the coordinates of the vertices outside `t` vanish. -/
theorem simplexCoord_eq_zero_of_mem_affineSpan {t : Finset E} (hts : t ⊆ s) {z : E}
    (hz : z ∈ affineSpan ℝ (t : Set E)) {i : s} (hi : (i : E) ∉ t) : simplexCoord hs i z = 0 := by
  have : affineSpan ℝ (t : Set E) ≤ AffineSubspace.comap (simplexCoord hs i).toAffineMap
      (AffineSubspace.mk' 0 ⊥) := by
    rw [affineSpan_le]
    intro y hy
    simp only [AffineSubspace.coe_comap, Set.mem_preimage, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_bot]
    have hne : i ≠ ⟨y, hts hy⟩ := fun h => hi (h ▸ hy)
    exact simplexCoord_ne hs hne
  have := this hz
  simpa [AffineSubspace.mem_mk'] using this

/-- A point of the simplex whose coordinate at `v` vanishes lies on the facet opposite `v`. -/
theorem mem_convexHull_erase_of_simplexCoord_eq_zero [DecidableEq E] {z : E} (hz : z ∈ convexHull ℝ (s : Set E))
    {v : s} (hv : simplexCoord hs v z = 0) : z ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
  obtain ⟨h1, heq⟩ := eq_affineCombination_simplexCoord hs (convexHull_subset_affineSpan _ hz)
  rw [heq, Finset.affineCombination_eq_linear_combination _ _ _ h1]
  have hsum : ∑ j ∈ Finset.univ.erase v, simplexCoord hs j z = 1 := by
    rw [← h1, ← Finset.sum_erase_add _ _ (Finset.mem_univ v), hv, add_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), hv, zero_smul, add_zero]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => simplexCoord_nonneg hs hz j) hsum
    fun j hj => subset_convexHull ℝ _ ?_
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.coe_mem,
    Set.mem_singleton_iff, true_and]
  exact fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h)

/-- The coordinates of the point `lineMap y z t`. -/
theorem simplexCoord_lineMap (i : s) (y z : E) (t : ℝ) :
    simplexCoord hs i (AffineMap.lineMap y z t) =
      simplexCoord hs i y + t * (simplexCoord hs i z - simplexCoord hs i y) := by
  rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
  ring

/-- Two points of the affine span with the same coordinates are equal. -/
theorem eq_of_simplexCoord_eq {y z : E} (hy : y ∈ affineSpan ℝ (s : Set E))
    (hz : z ∈ affineSpan ℝ (s : Set E)) (h : ∀ i, simplexCoord hs i y = simplexCoord hs i z) :
    y = z := by
  rw [(eq_affineCombination_simplexCoord hs hy).2, (eq_affineCombination_simplexCoord hs hz).2]
  simp only [h]

omit hs in
theorem nonempty_of_mem_intrinsicInterior {b : E}
    (hb : b ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) : s.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  simp at hb

include hs in
/-- **Radial structure of a simplex.** A point `x ≠ b` of the simplex is `lineMap b y t` for some
`t ∈ (0, 1]` and some `y` on a facet. -/
theorem exists_radial [DecidableEq E] {b x : E}
    (hb : b ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxb : x ≠ b) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ v : s, ∃ y ∈ convexHull ℝ ((s.erase v : Finset E) : Set E),
      x = AffineMap.lineMap b y t := by
  have hbpos := (mem_intrinsicInterior_iff_simplexCoord hs).1 hb
  have hbA := hbpos.1
  have hxA : x ∈ affineSpan ℝ (s : Set E) := convexHull_subset_affineSpan _ hx
  have hne : (Finset.univ : Finset s).Nonempty := by
    obtain ⟨v, hv⟩ := nonempty_of_mem_intrinsicInterior hb
    exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
  obtain ⟨v, -, hvmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => simplexCoord hs i x / simplexCoord hs i b) hne
  set r := simplexCoord hs v x / simplexCoord hs v b with hr
  have hb0 : ∀ i, 0 < simplexCoord hs i b := hbpos.2
  have hx0 : ∀ i, 0 ≤ simplexCoord hs i x := simplexCoord_nonneg hs hx
  have hrx : ∀ i, r * simplexCoord hs i b ≤ simplexCoord hs i x := fun i => by
    have := hvmin i (Finset.mem_univ _)
    rwa [le_div_iff₀ (hb0 i)] at this
  have hr0 : 0 ≤ r := div_nonneg (hx0 v) (hb0 v).le
  have hr1 : r < 1 := by
    by_contra hge
    rw [not_lt] at hge
    apply hxb
    refine eq_of_simplexCoord_eq hs hxA hbA fun i => ?_
    have hsx := (eq_affineCombination_simplexCoord hs hxA).1
    have hsb := (eq_affineCombination_simplexCoord hs hbA).1
    have hle : ∀ i ∈ (Finset.univ : Finset s), simplexCoord hs i b ≤ simplexCoord hs i x :=
      fun i _ => le_trans (le_mul_of_one_le_left (hb0 i).le hge) (hrx i)
    exact ((Finset.sum_eq_sum_iff_of_le hle).1 (hsb.trans hsx.symm) i
      (Finset.mem_univ _)).symm
  set t := 1 - r with ht
  have ht0 : 0 < t := by linarith
  refine ⟨t, ⟨ht0, by linarith⟩, v, AffineMap.lineMap b x (1 / t), ?_, ?_⟩
  · apply mem_convexHull_erase_of_simplexCoord_eq_zero hs
    · rw [mem_convexHull_iff_simplexCoord hs]
      refine ⟨AffineMap.lineMap_mem _ hbA hxA, fun i => ?_⟩
      rw [simplexCoord_lineMap]
      have := hrx i
      rw [show simplexCoord hs i b + 1 / t * (simplexCoord hs i x - simplexCoord hs i b) =
        (simplexCoord hs i x - r * simplexCoord hs i b) / t by field_simp; ring]
      exact div_nonneg (by linarith) ht0.le
    · rw [simplexCoord_lineMap]
      have hv : simplexCoord hs v x = r * simplexCoord hs v b := by
        rw [hr, div_mul_cancel₀ _ (hb0 v).ne']
      rw [hv]
      field_simp
      ring
  · rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    rw [add_sub_cancel_right, smul_smul, mul_one_div_cancel ht0.ne', one_smul, sub_add_cancel]

/-- **Uniqueness of the radial parameter.** If `lineMap b y t = lineMap b y' t'` with `y`, `y'`
on facets of the simplex and `b` in its open simplex, then `t = t'`. -/
theorem radial_unique {b y y' : E} {t t' : ℝ}
    (hb : b ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hy : y ∈ convexHull ℝ (s : Set E)) {v : s} (hyv : simplexCoord hs v y = 0)
    (hy' : y' ∈ convexHull ℝ (s : Set E)) {v' : s} (hyv' : simplexCoord hs v' y' = 0)
    (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : AffineMap.lineMap b y t = AffineMap.lineMap b y' t') : t = t' := by
  have hb0 : ∀ i, 0 < simplexCoord hs i b := ((mem_intrinsicInterior_iff_simplexCoord hs).1 hb).2
  have hc := fun i => congrArg (simplexCoord hs i) h
  simp only [simplexCoord_lineMap] at hc
  have h1 := hc v
  have h2 := hc v'
  rw [hyv] at h1
  rw [hyv'] at h2
  have hy0 := simplexCoord_nonneg hs hy v'
  have hy0' := simplexCoord_nonneg hs hy' v
  have hbv := hb0 v
  have hbv' := hb0 v'
  -- `t'·(b_v - y'_v) = t·b_v` with `y'_v ≥ 0` gives `t ≤ t'`; symmetrically `t' ≤ t`
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg ht' hy0', mul_pos (sub_pos.2 hlt) hbv]
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg ht hy0, mul_pos (sub_pos.2 hlt) hbv']

theorem lineMap_injective_right {b y y' : E} {t : ℝ} (ht : t ≠ 0)
    (h : AffineMap.lineMap b y t = AffineMap.lineMap b y' t) : y = y' := by
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', add_left_inj] at h
  have := congrArg (fun z => t⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
  exact sub_left_injective this

end AdmissiblePrescribable.RegNbhd

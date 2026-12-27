module

public import TopComb.Dimension.Sphere
public import TopComb.Homotopy.LineRetract
public import TopComb.MultiNecklace.DivisionFaces
public import Mathlib.Analysis.Convex.Contractible

/-!
# The homotopy type of a union of facets of a product of simplices

Let `F i` be a nonempty set of vertices of the simplex `Δ_{m i}`, for every `i`, and let
`facetUnion F` be the union of the facets `t i a = 0`, for `a ∈ F i`, of `∏ i, Δ_{m i}`.

* `contractibleSpace_facetUnion`: if some `F i` does not contain all vertices, then `facetUnion F`
  is contractible.
* `boundaryHomeomorphSphere`: if every `F i` contains all vertices, then `facetUnion F` is the
  boundary of the product, which is homeomorphic to the unit sphere of the space `directions m` of
  dimension `∑ i, m i` (`finrank_directions`).
* `isConnBelow_facetUnion`: in both cases `facetUnion F` is `(∑ i, m i - 2)`-connected.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Metric Module

namespace TopComb.MultiNecklace

variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {F : ∀ i, Finset (Fin (m i + 1))}

/-- If the vertex `a₀` in direction `i₀` does not belong to `F`, then the union of the facets
belonging to `F` is contractible: the coordinate `i₀` is moved to the vertex `a₀`. -/
theorem contractibleSpace_facetUnion {i₀ : ι} {a₀ : Fin (m i₀ + 1)} (ha₀ : a₀ ∉ F i₀)
    (hF : (F i₀).Nonempty) : ContractibleSpace (facetUnion F) := by
  classical
  let v : Fin (m i₀ + 1) → ℝ := Pi.single a₀ 1
  have hv : (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1 :=
    ⟨fun a => by by_cases h : a = a₀ <;> simp [v, h], by simp [v]⟩
  have hvF : ∀ a ∈ F i₀, v a = 0 := fun a ha =>
    Pi.single_eq_of_ne (fun h => ha₀ (by rwa [← h])) _
  obtain ⟨b, hb⟩ := hF
  let P : Set (∀ i, Fin (m i + 1) → ℝ) := {t | t ∈ divisions m ∧ t i₀ = v}
  have hPQ : P ⊆ facetUnion F := fun t ht => ⟨ht.1, i₀, b, hb, by rw [ht.2, hvF b hb]⟩
  have hr : ∀ t ∈ divisions m, Function.update t i₀ v ∈ P := fun t ht =>
    ⟨fun i => by
      by_cases h : i = i₀
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact ht i, Function.update_self ..⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_lineRetract hPQ (fun t => Function.update t i₀ v)
    (Continuous.continuousOn (by fun_prop)) (fun t ht => hr t ht.1)
    (fun t ht => by rw [← ht.2, Function.update_eq_self]) (fun t ht s hs0 hs1 => by
      refine ⟨convex_divisions m ht.1 (hr t ht.1).1 (by linarith) hs0 (by ring), ?_⟩
      obtain ⟨-, i, a, ha, h0⟩ := ht
      refine ⟨i, a, ha, ?_⟩
      change (1 - s) * t i a + s * Function.update t i₀ v i a = 0
      have h1 : Function.update t i₀ v i a = 0 := by
        by_cases h : i = i₀
        · subst h
          rw [Function.update_self, hvF a ha]
        · rw [Function.update_of_ne h, h0]
      rw [h0, h1]
      ring)
  have hPc : Convex ℝ P := by
    intro t ht s hs a b ha hb hab
    refine ⟨convex_divisions m ht.1 hs.1 ha hb hab, ?_⟩
    change a • t i₀ + b • s i₀ = v
    rw [ht.2, hs.2, ← add_smul, hab, one_smul]
  let c : ∀ i, Fin (m i + 1) → ℝ := fun _ => Pi.single 0 1
  have hc : c ∈ divisions m := fun i =>
    ⟨fun a => by by_cases h : a = 0 <;> simp [c, h], by simp [c]⟩
  have := hPc.contractibleSpace ⟨_, hr c hc⟩
  exact e.contractibleSpace

/-! ### The boundary -/

/-- The boundary of the product of simplices `∏ i, Δ_{m i}`: the divisions with an interval of
length `0`. -/
abbrev boundary (m : ι → ℕ) : Set (∀ i, Fin (m i + 1) → ℝ) :=
  facetUnion fun _ => Finset.univ

omit [Fintype ι] in
theorem mem_boundary {t : ∀ i, Fin (m i + 1) → ℝ} :
    t ∈ boundary m ↔ t ∈ divisions m ∧ ∃ i a, t i a = 0 := by
  simp [boundary, facetUnion]

/-- The sums of the coordinates in each direction. -/
def directionSums (m : ι → ℕ) : (∀ i, Fin (m i + 1) → ℝ) →ₗ[ℝ] ι → ℝ :=
  LinearMap.pi fun i => (∑ a, LinearMap.proj a) ∘ₗ LinearMap.proj i

omit [Fintype ι] in
theorem directionSums_apply (t : ∀ i, Fin (m i + 1) → ℝ) (i : ι) :
    directionSums m t i = ∑ a, t i a := by
  simp [directionSums]

/-- The linear space parallel to the product of simplices: the vectors whose coordinates have sum
`0` in each direction. -/
def directions (m : ι → ℕ) : Submodule ℝ (∀ i, Fin (m i + 1) → ℝ) :=
  LinearMap.ker (directionSums m)

omit [Fintype ι] in
theorem mem_directions {u : ∀ i, Fin (m i + 1) → ℝ} :
    u ∈ directions m ↔ ∀ i, ∑ a, u i a = 0 := by
  simp only [directions, LinearMap.mem_ker, funext_iff, directionSums_apply, Pi.zero_apply]

/-- The product of simplices has dimension `∑ i, m i`. -/
theorem finrank_directions (m : ι → ℕ) : finrank ℝ (directions m) = ∑ i, m i := by
  classical
  have hsurj : LinearMap.range (directionSums m) = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨fun i => Pi.single 0 (y i), funext fun i => by simp [directionSums_apply]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (directionSums m)
  rw [hsurj, finrank_top, finrank_fintype_fun_eq_card, finrank_pi_fintype] at h
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  have h' : finrank ℝ (directions m) = finrank ℝ (LinearMap.ker (directionSums m)) := rfl
  omega

section Sphere

variable [Nonempty ι]

/-- The gauge of the product of simplices as a cone over its boundary. -/
def boundaryGauge (u : ∀ i, Fin (m i + 1) → ℝ) : ℝ :=
  facetGauge (fun _ => Finset.univ) (sigma_nonempty fun _ => Finset.univ_nonempty) u

theorem boundaryGauge_pos {u : directions m} (hu : u ≠ 0) :
    0 < boundaryGauge (u : ∀ i, Fin (m i + 1) → ℝ) := by
  have hs := mem_directions.1 u.2
  refine lt_of_le_of_ne (facetGauge_nonneg_of_sum_le (i := Classical.arbitrary ι)
    (fun _ => Finset.univ_nonempty) (hs _).le) fun h0 => hu (Subtype.ext ?_)
  exact funext fun i => funext fun a =>
    apply_eq_zero_of_facetGauge_eq_zero (hs i).le h0.symm (Finset.mem_univ a)

/-- The boundary of the product of simplices `∏ i, Δ_{m i}` is homeomorphic to the unit sphere of a
space of dimension `∑ i, m i`, by radial projection from the barycenter. -/
def boundaryHomeomorphSphere (m : ι → ℕ) : boundary m ≃ₜ sphere (0 : directions m) 1 :=
  let c := facetCenter fun i : ι => (Finset.univ : Finset (Fin (m i + 1)))
  have hF : ∀ i : ι, (Finset.univ : Finset (Fin (m i + 1))).Nonempty := fun _ =>
    Finset.univ_nonempty
  have hd (t : boundary m) : t.1 - c ∈ directions m := mem_directions.2 fun i =>
    sum_eq_zero_of_mem hF (by rw [add_sub_cancel]; exact t.2.1) i
  have hg (t : boundary m) : boundaryGauge (t.1 - c) = 1 := by
    have h1 : c + (t.1 - c) = t.1 := add_sub_cancel _ _
    exact (facetGauge_eq_one_iff (h1.symm ▸ t.2.1)).2 (h1.symm ▸ t.2)
  have hne (t : boundary m) : (⟨t.1 - c, hd t⟩ : directions m) ≠ 0 := fun h0 => by
    have h1 : t.1 - c = (0 : ℝ) • (0 : ∀ i, Fin (m i + 1) → ℝ) := by
      rw [smul_zero]
      exact congrArg Subtype.val h0
    have h2 := hg t
    rw [h1, boundaryGauge, facetGauge_smul le_rfl, zero_mul] at h2
    exact zero_ne_one h2
  have hv (v : sphere (0 : directions m) 1) : 0 < boundaryGauge (v.1 : ∀ i, Fin (m i + 1) → ℝ) :=
    boundaryGauge_pos (ne_zero_of_mem_unit_sphere v)
  have hmem (v : sphere (0 : directions m) 1) :
      c + (boundaryGauge (v.1 : ∀ i, Fin (m i + 1) → ℝ))⁻¹ • (v.1 : ∀ i, Fin (m i + 1) → ℝ) ∈
        boundary m := by
    have h1 : boundaryGauge ((boundaryGauge (v.1 : ∀ i, Fin (m i + 1) → ℝ))⁻¹ •
        (v.1 : ∀ i, Fin (m i + 1) → ℝ)) = 1 := by
      rw [boundaryGauge, facetGauge_smul (inv_nonneg.2 (hv v).le)]
      exact inv_mul_cancel₀ (hv v).ne'
    exact (facetGauge_eq_one_iff (facetCenter_add_mem hF
      (mem_directions.1 ((directions m).smul_mem _ v.1.2))
      (fun i a ha => absurd (Finset.mem_univ a) ha) h1.le)).1 h1
  { toFun := fun t => ⟨‖(⟨t.1 - c, hd t⟩ : directions m)‖⁻¹ • ⟨t.1 - c, hd t⟩, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne t))]⟩
    invFun := fun v => ⟨c + (boundaryGauge (v.1 : ∀ i, Fin (m i + 1) → ℝ))⁻¹ •
      (v.1 : ∀ i, Fin (m i + 1) → ℝ), hmem v⟩
    left_inv := fun t => by
      refine Subtype.ext ?_
      set r := ‖(⟨t.1 - c, hd t⟩ : directions m)‖ with hr
      have hr0 : r ≠ 0 := norm_ne_zero_iff.2 (hne t)
      change c + (boundaryGauge (r⁻¹ • (t.1 - c)))⁻¹ • r⁻¹ • (t.1 - c) = t.1
      have h1 : boundaryGauge (r⁻¹ • (t.1 - c)) = r⁻¹ := by
        rw [boundaryGauge, facetGauge_smul (inv_nonneg.2 (norm_nonneg _))]
        exact (congrArg _ (hg t)).trans (mul_one _)
      rw [h1, smul_smul, inv_inv, mul_inv_cancel₀ hr0, one_smul, add_sub_cancel]
    right_inv := fun v => by
      refine Subtype.ext ?_
      set g := boundaryGauge (v.1 : ∀ i, Fin (m i + 1) → ℝ) with hgv
      have hg0 : 0 < g := hv v
      have h1 (w : directions m) (hw : w = g⁻¹ • v.1) : ‖w‖⁻¹ • w = v.1 := by
        rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg hg0.le, mem_sphere_zero_iff_norm.1 v.2,
          mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hg0.ne', one_smul]
      exact h1 _ (Subtype.ext (add_sub_cancel_left _ _))
    continuous_toFun := by
      have h1 : Continuous fun t : boundary m => (⟨t.1 - c, hd t⟩ : directions m) := by fun_prop
      exact ((h1.norm.inv₀ fun t => norm_ne_zero_iff.2 (hne t)).smul h1).subtype_mk _
    continuous_invFun := by
      have h1 : Continuous fun v : sphere (0 : directions m) 1 =>
        (v.1 : ∀ i, Fin (m i + 1) → ℝ) := by fun_prop
      exact (continuous_const.add ((((continuous_facetGauge _).comp h1).inv₀
        fun v => (hv v).ne').smul h1)).subtype_mk _ }

/-- The union of the facets belonging to nonempty sets `F i` of vertices is
`(∑ i, m i - 2)`-connected: it is contractible or the boundary sphere of the product. -/
theorem isConnBelow_facetUnion (hF : ∀ i, (F i).Nonempty) {n : ℕ} (hn : ∑ i, m i = n + 1) :
    IsConnBelow n (facetUnion F) := by
  by_cases h : ∃ i, ∃ a, a ∉ F i
  · obtain ⟨i, a, ha⟩ := h
    have := contractibleSpace_facetUnion ha (hF i)
    exact IsConnBelow.of_contractibleSpace n
  · push Not at h
    obtain rfl : F = fun _ => Finset.univ := funext fun i => Finset.eq_univ_of_forall (h i)
    exact (IsConnBelow.homeomorph_iff (boundaryHomeomorphSphere m) n).2
      (isConnBelow_sphere_of_finrank (by rw [finrank_directions, hn]; omega))

end Sphere

end TopComb.MultiNecklace

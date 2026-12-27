module

public import TopComb.SegmentDivision.PushMapDegree

/-!
# Self-maps of the sphere from push maps

Let `Ψ` be a continuous self-map of a real inner product space `V` of finite dimension, without
zeros on the sphere of radius `2`. Then `x ↦ Ψ (2 x) / ‖Ψ (2 x)‖` is a self-map of the unit sphere.

* `normalizedMap`, `sphereDegree_normalizedMap`: its degree is the degree of `Ψ` on the ball of
  radius `2` over the origin;
* `PushData.IsAdmissible.sphereMap`: this map for the push map of admissible data,
  `PushData.IsAdmissible.sphereDegree_sphereMap`: its degree is `1 + ∑ i, m i`;
* `PushData.IsAdmissible.nullhomotopic_sphereMap`: it is null-homotopic if `1 + ∑ i, m i = 0`, by
  the theorem of Hopf.
-/

@[expose] public section

noncomputable section

open Finset Metric TauCeti

namespace TopComb

section Normalize

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ψ : V → V}

/-- The map `x ↦ Ψ (2 x) / ‖Ψ (2 x)‖`. -/
def normalizedMap (Ψ : V → V) (x : V) : V := ‖Ψ ((2 : ℝ) • x)‖⁻¹ • Ψ ((2 : ℝ) • x)

theorem mapsTo_normalizedMap (h₀ : ∀ x, ‖x‖ = 2 → Ψ x ≠ 0) :
    Set.MapsTo (normalizedMap Ψ) (sphere (0 : V) 1) (sphere (0 : V) 1) := by
  intro x hx
  rw [mem_sphere_zero_iff_norm] at hx
  have h₁ : Ψ ((2 : ℝ) • x) ≠ 0 := h₀ _ (by rw [norm_smul, hx]; norm_num)
  rw [mem_sphere_zero_iff_norm, normalizedMap, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h₁)]

theorem continuousOn_normalizedMap (hc : Continuous Ψ) (h₀ : ∀ x, ‖x‖ = 2 → Ψ x ≠ 0) :
    ContinuousOn (normalizedMap Ψ) (sphere (0 : V) 1) := by
  have hc' : Continuous fun x : V => Ψ ((2 : ℝ) • x) := hc.comp (continuous_const_smul _)
  refine (hc'.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (h₀ _ ?_)).smul hc'.continuousOn
  rw [mem_sphere_zero_iff_norm] at hx
  rw [norm_smul, hx]; norm_num

/-- The radial extension of the normalized map is continuous. -/
theorem continuous_radial_normalizedMap (hc : Continuous Ψ) (h₀ : ∀ x, ‖x‖ = 2 → Ψ x ≠ 0) :
    Continuous fun x : V => ‖x‖ • normalizedMap Ψ (‖x‖⁻¹ • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, norm_zero, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun z : V => ‖z‖) (fun _ => norm_nonneg _) (fun z => ?_) ?_
    · by_cases hz : z = 0
      · simp [hz]
      · have hm := mapsTo_normalizedMap h₀ (x := ‖z‖⁻¹ • z) (by
          rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hz)
        rw [mem_sphere_zero_iff_norm] at hm
        rw [norm_smul, hm, norm_norm, mul_one]
    · simpa using (continuous_norm (E := V)).tendsto 0
  · have hn : ContinuousAt (fun z : V => ‖z‖⁻¹ • z) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
    refine continuous_norm.continuousAt.smul ?_
    have hu : ‖(2 : ℝ) • ‖x‖⁻¹ • x‖ = 2 := by
      rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      norm_num
    have hc' : Continuous fun x : V => Ψ ((2 : ℝ) • x) := hc.comp (continuous_const_smul _)
    have hφ : ContinuousAt (normalizedMap Ψ) (‖x‖⁻¹ • x) := by
      unfold normalizedMap
      exact (hc'.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (h₀ _ hu))).smul hc'.continuousAt
    exact ContinuousAt.comp (g := normalizedMap Ψ) (f := fun z : V => ‖z‖⁻¹ • z) hφ hn

/-- The degree of the normalized map is the degree of `Ψ` on the ball of radius `2`. -/
theorem sphereDegree_normalizedMap [FiniteDimensional ℝ V] [Nontrivial V] (hc : Continuous Ψ)
    (h₀ : ∀ x, ‖x‖ = 2 → Ψ x ≠ 0) :
    (BrouwerDegree.sphereMapOfMapsTo (normalizedMap Ψ) (continuousOn_normalizedMap hc h₀)
      (mapsTo_normalizedMap h₀)).sphereDegree = brouwerDegree Ψ (ball 0 2) 0 := by
  rw [← BrouwerDegree.brouwerDegree_radial_eq_sphereDegree _ (continuousOn_normalizedMap hc h₀)
    (mapsTo_normalizedMap h₀) (by norm_num : (0 : ℝ) < 2)]
  symm
  refine brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball hc.continuousOn
    (continuous_radial_normalizedMap hc h₀).continuousOn ?_
  intro t ht x hx
  rw [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hx
  have hψ := h₀ x hx
  have h2 : ∀ y : V, (2 : ℝ) • ((2 : ℝ)⁻¹ • y) = y := fun y => by rw [smul_smul]; norm_num
  simp only [normalizedMap, hx, h2]
  rw [smul_smul, smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) hψ
  have hpos : 0 < ‖Ψ x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hψ)
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; norm_num
  · have : 0 < t * 2 * ‖Ψ x‖⁻¹ := by positivity
    linarith [ht.2]

end Normalize

namespace PushData.IsAdmissible

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {D : PushData V ι}

/-- The self-map of the unit sphere given by the push map of admissible data. -/
def sphereMap (h : D.IsAdmissible) : C(sphere (0 : V) 1, sphere (0 : V) 1) :=
  BrouwerDegree.sphereMapOfMapsTo (normalizedMap D.pushMap)
    (continuousOn_normalizedMap D.continuous_pushMap fun _ => h.pushMap_ne_zero_of_norm_eq_two)
    (mapsTo_normalizedMap fun _ => h.pushMap_ne_zero_of_norm_eq_two)

theorem coe_sphereMap (h : D.IsAdmissible) (x : sphere (0 : V) 1) :
    (h.sphereMap x : V) = normalizedMap D.pushMap x := rfl

/-- **The degree of the self-map of the sphere** given by the push map is `1 + ∑ i, m i`. -/
theorem sphereDegree_sphereMap [Nontrivial V] (h : D.IsAdmissible)
    (hodd : ∀ i, D.mult i ≠ 0 → Odd (Module.finrank ℝ (D.space i))) :
    h.sphereMap.sphereDegree = 1 + ∑ i, D.mult i :=
  (sphereDegree_normalizedMap D.continuous_pushMap
    fun _ => h.pushMap_ne_zero_of_norm_eq_two).trans (h.brouwerDegree_pushMap hodd)

/-- If `1 + ∑ i, m i = 0`, then the self-map of the sphere is null-homotopic. -/
theorem nullhomotopic_sphereMap {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : 2 ≤ Module.finrank ℝ V) {D : PushData V ι}
    (h : D.IsAdmissible) (hodd : ∀ i, D.mult i ≠ 0 → Odd (Module.finrank ℝ (D.space i)))
    (hsum : 1 + ∑ i, D.mult i = 0) : h.sphereMap.Nullhomotopic := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le two_pos hV)
  rw [ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero hV, h.sphereDegree_sphereMap hodd, hsum]

end PushData.IsAdmissible

end TopComb

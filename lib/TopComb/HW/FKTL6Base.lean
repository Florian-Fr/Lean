module

public import TopComb.HW.FKTL6JoinBd
public import TopComb.PLMfd.Sphere

@[expose] public section

/-!
# The base `∂Δ_λ` of Weber's neighbourhood is a PL sphere

In Weber's neighbourhood `N` of the image of the common face `γ` ([We67, §6]; `HW/FKTW12.lean`),
`∂N` is the join of the shrunken boundary `∂Δ_λ = Φ.base λ` of the simplex `f(γ)` and the cube
sphere `Φ.link δ`. For Lemma 6 `∂Δ_λ` has to be a PL `(r − 1)`-sphere when `γ`
has `r + 1` vertices, and empty when `γ` is a vertex.

* `TubeFrame.baseMap`: the affine map `w ↦ (1 − λ) c + λ ∑ wᵢ aᵢ` from weights to the plane of
  the simplex (`c` the barycentre).
* `TubeFrame.isPLSphere_base`: **`∂Δ_λ` is a PL `k`-sphere** if the simplex has `k + 2` vertices:
  the image of the boundary of the standard simplex under `baseMap`.
* `TubeFrame.base_eq_empty`, `joinSet_empty_left`: for a vertex `∂Δ_λ = ∅`, and `∅ * B = B`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset PreAbstractSimplicialComplex

namespace TopComb.HW

/-- The join with the empty set. -/
theorem joinSet_empty_left {V : Type*} [AddCommGroup V] [Module ℝ V] (B : Set V) :
    joinSet ∅ B = B := by
  simp [joinSet]

namespace TubeFrame

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ}
  (Φ : TubeFrame a m)

omit [Nonempty ι] in
/-- The weights map `w ↦ λ ∑ wᵢ aᵢ + (1 − λ) c` onto the plane of the simplex. -/
def baseMap (a : ι → Fin d → ℝ) (lam : ℝ) : (ι → ℝ) →ᴬ[ℝ] (Fin d → ℝ) :=
  (∑ i, lam • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
    (a i)).toContinuousAffineMap +
  ContinuousAffineMap.const ℝ (ι → ℝ) ((1 - lam) • vcentre a)

omit [Nonempty ι] in
theorem baseMap_apply (lam : ℝ) (w : ι → ℝ) :
    baseMap a lam w = ∑ i, (lam * w i) • a i + (1 - lam) • vcentre a := by
  simp [baseMap, smul_smul]

omit [Nonempty ι] in
/-- On weights of sum `1`, `baseMap` is the affine combination with the weights
`λ wᵢ + (1 − λ)/#ι`. -/
theorem baseMap_eq (lam : ℝ) {w : ι → ℝ} :
    baseMap a lam w =
      ∑ i, (lam * w i + (1 - lam) * (Fintype.card ι : ℝ)⁻¹) • a i := by
  rw [baseMap_apply, vcentre, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, add_smul]

theorem sum_baseWeights (lam : ℝ) {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    ∑ i, (lam * w i + (1 - lam) * (Fintype.card ι : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, sum_inv_card]
  ring

theorem μ_baseMap (lam : ℝ) {w : ι → ℝ} (hw : ∑ i, w i = 1) (i : ι) :
    Φ.μ i (baseMap a lam w) = lam * w i + (1 - lam) * (Fintype.card ι : ℝ)⁻¹ := by
  rw [baseMap_eq, Φ.μ_sum_smul _ (sum_baseWeights lam hw)]

theorem ω_baseMap (lam : ℝ) {w : ι → ℝ} (hw : ∑ i, w i = 1) : Φ.ω (baseMap a lam w) = 0 := by
  rw [baseMap_eq, Φ.ω_sum_smul _ (sum_baseWeights lam hw)]

/-- A point of the plane `ω = 0` is `baseMap` of its rescaled barycentric coordinates. -/
theorem baseMap_coords {lam : ℝ} (hlam : lam ≠ 0) {y : Fin d → ℝ} (hy : Φ.ω y = 0) :
    (∑ i, (Φ.μ i y - (1 - lam) * (Fintype.card ι : ℝ)⁻¹) / lam = 1) ∧
      baseMap a lam (fun i => (Φ.μ i y - (1 - lam) * (Fintype.card ι : ℝ)⁻¹) / lam) = y := by
  have hs : ∑ i, (Φ.μ i y - (1 - lam) * (Fintype.card ι : ℝ)⁻¹) / lam = 1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Φ.sum_μ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hn := (card_ne_zero (ι := ι))
    field_simp
    ring
  refine ⟨hs, Φ.eq_of_coords _ _ (fun i => ?_) (by rw [Φ.ω_baseMap lam hs, hy])⟩
  rw [Φ.μ_baseMap lam hs]
  field_simp
  ring

/-- **The base `∂Δ_λ` is a PL sphere**: for a simplex with `k + 2` vertices and `λ > 0`,
`Φ.base λ` is a PL `k`-sphere (the image of the boundary of the standard simplex under the
injective affine map `baseMap`). -/
theorem isPLSphere_base {k : ℕ} (hk : Fintype.card ι = k + 2) {lam : ℝ} (hlam : 0 < lam) :
    IsPLSphere k (Φ.base lam) := by
  classical
  have hV : (Finset.univ : Finset ι).card = k + 2 := by rw [Finset.card_univ, hk]
  obtain ⟨e⟩ := isPLSphere_realizedCoords_simplexBoundary hV
  have hX : IsCompactPolyhedron
      (realizedCoords (simplexBoundary (Finset.univ : Finset ι))) :=
    e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  have hmem : ∀ w, w ∈ realizedCoords
      (simplexBoundary (Finset.univ : Finset ι)) ↔
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∃ i, w i = 0 := by
    intro w
    rw [mem_realizedCoords_iff]
    refine and_congr_right fun hnn => and_congr_right fun hs => ?_
    simp only [mem_simplexBoundary]
    constructor
    · rintro ⟨-, hss⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset hss
      exact ⟨i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨?_, Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ?_⟩⟩
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => by simpa using hne (mem_univ i)
        rw [hs] at h0
        exact one_ne_zero h0
      · have : i ∈ Finset.univ.filter fun i => w i ≠ 0 := by rw [h]; exact Finset.mem_univ i
        exact (Finset.mem_filter.1 this).2 hi
  have hn := (card_ne_zero (ι := ι))
  have hnpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hinj : InjOn (baseMap a lam) (realizedCoords
      (simplexBoundary (Finset.univ : Finset ι))) := by
    intro w hw w' hw' h
    have hw1 := ((hmem w).1 hw).2.1
    have hw'1 := ((hmem w').1 hw').2.1
    funext i
    have h1 := Φ.μ_baseMap lam hw1 i
    rw [h, Φ.μ_baseMap lam hw'1 i] at h1
    have : lam * w' i = lam * w i := by linarith
    exact (mul_left_cancel₀ hlam.ne' this).symm
  have himage : baseMap a lam '' realizedCoords
      (simplexBoundary (Finset.univ : Finset ι)) =
      Φ.base lam := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hnn, hs, i, hi⟩ := (hmem w).1 hw
      refine ⟨Φ.ω_baseMap lam hs, le_antisymm ?_ ?_⟩
      · rw [Φ.gaugeP_le_iff hlam]
        intro j
        rw [Φ.μ_baseMap lam hs j]
        have : (Fintype.card ι : ℝ) * ((1 - lam) * (Fintype.card ι : ℝ)⁻¹) = 1 - lam := by
          field_simp
        nlinarith [hnn j, mul_nonneg hnpos.le (mul_nonneg hlam.le (hnn j))]
      · refine le_trans ?_ (Φ.le_gaugeP hlam _ i)
        rw [Φ.μ_baseMap lam hs i, hi, le_div_iff₀ hlam]
        field_simp
        linarith
    · rintro ⟨hω, hP⟩
      obtain ⟨hs, hy⟩ := Φ.baseMap_coords hlam.ne' hω
      refine ⟨_, (hmem _).2 ⟨fun i => ?_, hs, ?_⟩, hy⟩
      · have := (Φ.gaugeP_le_iff hlam y 1).1 hP.le i
        rw [mul_one] at this
        apply div_nonneg _ hlam.le
        have h2 : (1 - lam) * (Fintype.card ι : ℝ)⁻¹ ≤ Φ.μ i y := by
          rw [← div_eq_mul_inv, div_le_iff₀ hnpos]
          linarith
        linarith
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          fun i => 1 - (Fintype.card ι : ℝ) * Φ.μ i y
        refine ⟨i, ?_⟩
        have h1 : (1 - (Fintype.card ι : ℝ) * Φ.μ i y) / lam = 1 := by
          rw [← hi]; exact hP
        rw [div_eq_iff hlam.ne', one_mul] at h1
        rw [div_eq_zero_iff]
        left
        field_simp
        linarith
  exact ⟨e.trans (PLEquiv.ofInjOn' hX (TauCeti.isPLOn_continuousAffineMap _ _) hinj himage)⟩

/-- **For a vertex the base is empty**: if the simplex has one vertex, `∂Δ_λ = ∅`. -/
theorem base_eq_empty (hk : Fintype.card ι = 1) (lam : ℝ) : Φ.base lam = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  have h0 : Φ.gaugeP lam y = 0 := Φ.gaugeP_eq_zero_of_μ fun i => by
    have h := Φ.sum_μ y
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hk.le
    rw [Fintype.sum_subsingleton _ i] at h
    rw [h, hk, Nat.cast_one, inv_one]
  rw [hy.2] at h0
  exact one_ne_zero h0

end TubeFrame

end TopComb.HW

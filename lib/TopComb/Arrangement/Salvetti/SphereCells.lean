module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.Salvetti.Sphere

/-!
# The closed cells of the sphere of a central arrangement

Let `l i : V →ₗ[ℝ] ℝ` be a finite family of linear forms on a real normed space `V` whose only
common zero is the origin. The closed cells of the decomposition of the unit sphere by the faces are
balls, so the decomposition is regular.

## Main results

* `AffineArrangement.exists_homeomorph_closedCell`: **the closed cells are balls**: for a face `σ`
  of dimension `n + 1` there is a homeomorphism from the closed unit ball of dimension `n` to the
  closed cell of `σ`, the intersection of the closure of `σ` with the unit sphere, and it maps the
  boundary sphere onto the complement of the open cell in the closed cell, which is the union of
  the smaller cells.

The proof intersects the closure of the face with a hyperplane on which the sum of the forms, with
the signs of the face, is constant and positive. The intersection is a compact convex set, and the
radial projection maps it onto the closed cell.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

open Module Set Metric
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

section Order

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {l : ι → V →ₗ[K] K} {σ : Face (centralForms l)} {x : V}

/-- A point lies in a face if and only if the forms with the sign zero vanish and the other forms,
multiplied by their signs, are positive. -/
theorem faceOf_eq_iff : faceOf (centralForms l) x = σ ↔ (∀ i, σ.signs i = 0 → l i x = 0) ∧
    ∀ i, σ.signs i ≠ 0 → 0 < (σ.signs i : K) * l i x := by
  constructor
  · intro h
    have hs : ∀ i, SignType.sign (l i x) = σ.signs i := fun i =>
      congrFun (congrArg Face.signs h) i
    exact ⟨fun i hi => sign_eq_zero_iff.1 ((hs i).trans hi), fun i hi =>
      (sign_eq_iff_pos_mul hi).1 (hs i)⟩
  · rintro ⟨h, h'⟩
    refine Face.ext (funext fun i => ?_)
    change SignType.sign (l i x) = _
    by_cases hi : σ.signs i = 0
    · rw [h i hi, sign_zero, hi]
    · exact (sign_eq_iff_pos_mul hi).2 (h' i hi)

/-- A point lies in a face below `σ` if and only if the forms with the sign zero in `σ` vanish and
the other forms, multiplied by their signs, are nonnegative. -/
theorem faceOf_le_iff : faceOf (centralForms l) x ≤ σ ↔ (∀ i, σ.signs i = 0 → l i x = 0) ∧
    ∀ i, σ.signs i ≠ 0 → 0 ≤ (σ.signs i : K) * l i x := by
  constructor
  · intro h
    have hs : ∀ i, l i x ≠ 0 → SignType.sign (l i x) = σ.signs i := fun i hi =>
      h i fun h => hi (sign_eq_zero_iff.1 h)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_contra h1
      exact h1 (sign_eq_zero_iff.1 ((hs i h1).trans hi))
    · by_cases h1 : l i x = 0
      · rw [h1, mul_zero]
      · exact ((sign_eq_iff_pos_mul hi).1 (hs i h1)).le
  · rintro ⟨h, h'⟩ i hi
    have h1 : l i x ≠ 0 := fun h => hi (sign_eq_zero_iff.2 h)
    have h2 : σ.signs i ≠ 0 := fun h2 => h1 (h i h2)
    refine (sign_eq_iff_pos_mul h2).2 ((h' i h2).lt_of_ne' (mul_ne_zero ?_ h1))
    rcases SignType.trichotomy (σ.signs i) with h3 | h3 | h3
    · simp [h3]
    · exact absurd h3 h2
    · simp [h3]

end Order

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {l : ι → V →ₗ[ℝ] ℝ}

/-- **The closed cells of the sphere of an essential central arrangement are balls.** For a face `σ`
of dimension `n + 1` the closed cell is homeomorphic to the closed unit ball of dimension `n`, and
the boundary of the ball corresponds to the complement of the open cell. -/
theorem exists_homeomorph_closedCell (h0 : ∀ x, (∀ i, l i x = 0) → x = 0)
    (σ : Face (centralForms l)) {n : ℕ} (hn : faceDim (centralForms l) σ.signs = n + 1) :
    ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
        ↥(closure (faceSet (centralForms l) σ.signs) ∩ sphere (0 : V) 1),
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ (e x : V) ∉ faceSet (centralForms l) σ.signs := by
  classical
  have hcl : ∀ x, x ∈ closure (faceSet (centralForms l) σ.signs) ↔
      (∀ i, σ.signs i = 0 → l i x = 0) ∧ ∀ i, σ.signs i ≠ 0 → 0 ≤ (σ.signs i : ℝ) * l i x :=
    fun x => by rw [closure_faceSet, mem_ofPred_eq, faceOf_le_iff]
  have hop : ∀ x, x ∈ faceSet (centralForms l) σ.signs ↔ (∀ i, σ.signs i = 0 → l i x = 0) ∧
      ∀ i, σ.signs i ≠ 0 → 0 < (σ.signs i : ℝ) * l i x := fun x => by
    rw [← faceOf_eq_iff]
    exact ⟨fun h => Face.ext h, fun h => congrArg Face.signs h⟩
  obtain ⟨p, hp⟩ := σ.mem
  have hp' : p ∈ faceSet (centralForms l) σ.signs := hp
  obtain ⟨hpz, hpp⟩ := (hop p).1 hp'
  -- The sum of the forms with the signs of the face.
  let h : V →ₗ[ℝ] ℝ := ∑ i, (σ.signs i : ℝ) • l i
  have hval : ∀ x, h x = ∑ i, (σ.signs i : ℝ) * l i x := fun x => by simp [h]
  have hle : ∀ x ∈ closure (faceSet (centralForms l) σ.signs), ∀ i,
      0 ≤ (σ.signs i : ℝ) * l i x := fun x hx i => by
    by_cases hi : σ.signs i = 0
    · simp [hi]
    · exact ((hcl x).1 hx).2 i hi
  have hhpos : ∀ x ∈ closure (faceSet (centralForms l) σ.signs), x ≠ 0 → 0 < h x := by
    intro x hx hx0
    rw [hval]
    refine (Finset.sum_nonneg fun i _ => hle x hx i).lt_of_ne' fun h1 => hx0 (h0 x fun i => ?_)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hle x hx i).1 h1 i (Finset.mem_univ i)
    rcases SignType.trichotomy (σ.signs i) with h3 | h3 | h3
    · simpa [h3] using h2
    · exact ((hcl x).1 hx).1 i h3
    · simpa [h3] using h2
  have hdir : ∀ v, v ∈ (faceSpan (centralForms l) σ.signs).direction ↔
      ∀ i, σ.signs i = 0 → l i v = 0 := fun v => by
    rw [faceSpan, mem_direction_flat (faceSet_subset_faceSpan hp')]
    simp
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h1 : (faceSpan (centralForms l) σ.signs).direction = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      refine (Submodule.mem_bot ℝ).2 (h0 v fun i => (hdir v).1 hv i ?_)
      by_contra hi
      exact absurd (hpp i hi) (by simp)
    rw [faceDim, h1, finrank_bot] at hn
    omega
  have hhp : 0 < h p := hhpos p (subset_closure hp') hp0
  -- The linear hyperplane in the span of the face, with coordinates.
  let U : Submodule ℝ V := (faceSpan (centralForms l) σ.signs).direction ⊓ LinearMap.ker h
  have hU : finrank ℝ U = n := by
    have h1 := finrank_add_one_of_linear (W := (faceSpan (centralForms l) σ.signs).direction)
      (W' := U) h (fun _ => Iff.rfl) ⟨p, (hdir p).2 hpz, hhp.ne'⟩
    rw [← faceDim, hn] at h1
    omega
  let φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] U :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hU])
  have hφ0 : ∀ x i, σ.signs i = 0 → l i (φ x) = 0 := fun x => (hdir _).1 (φ x).2.1
  have hφh : ∀ x, h (p + φ x) = h p := fun x => by
    rw [map_add, show h (φ x) = 0 from (φ x).2.2, add_zero]
  have hφc : Continuous fun x => p + (φ x : V) :=
    continuous_const.add (continuous_subtype_val.comp φ.continuous)
  have hlc : ∀ i, Continuous fun x => (σ.signs i : ℝ) * l i (p + φ x) := fun i =>
    continuous_const.mul ((l i).continuous_of_finiteDimensional.comp hφc)
  -- The slice.
  let s : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i, σ.signs i ≠ 0 → 0 ≤ (σ.signs i : ℝ) * l i (p + φ x)}
  let s' : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i, σ.signs i ≠ 0 → 0 < (σ.signs i : ℝ) * l i (p + φ x)}
  have hzero : ∀ x i, σ.signs i = 0 → l i (p + φ x) = 0 := fun x i hi => by
    rw [map_add, hpz i hi, hφ0 x i hi, add_zero]
  have hs : ∀ x, x ∈ s ↔ p + (φ x : V) ∈ closure (faceSet (centralForms l) σ.signs) := fun x => by
    rw [hcl]
    exact (and_iff_right (hzero x)).symm
  have hs' : ∀ x, x ∈ s' ↔ p + (φ x : V) ∈ faceSet (centralForms l) σ.signs := fun x => by
    rw [hop]
    exact (and_iff_right (hzero x)).symm
  have hsconv : Convex ℝ s := by
    intro x hx y hy a b ha hb hab i hi
    have h1 : l i (p + φ (a • x + b • y)) = a * l i (p + φ x) + b * l i (p + φ y) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [h1, mul_add, mul_left_comm, mul_left_comm _ b]
    exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))
  have hsclosed : IsClosed s := by
    have h1 : s = ⋂ i, ⋂ _ : σ.signs i ≠ 0, {x | 0 ≤ (σ.signs i : ℝ) * l i (p + φ x)} := by
      ext x
      simp [s]
    rw [h1]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (hlc i)
  have hs'open : IsOpen s' := by
    have h1 : s' = ⋂ i, ⋂ _ : σ.signs i ≠ 0, {x | 0 < (σ.signs i : ℝ) * l i (p + φ x)} := by
      ext x
      simp [s']
    rw [h1]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (hlc i)
  have hint : interior s = s' := by
    refine Subset.antisymm (fun x hx i hi => ?_) (interior_maximal (fun x hx i hi =>
      (hx i hi).le) hs'open)
    refine (interior_subset hx i hi).lt_of_ne' fun h1 => ?_
    have h2 : Filter.Tendsto (fun t : ℝ => (1 + t) • x) (nhds 0) (nhds x) := by
      have h3 : Continuous fun t : ℝ => (1 + t) • x := by fun_prop
      simpa using h3.tendsto 0
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1
      (h2.eventually (mem_interior_iff_mem_nhds.1 hx))
    have h4 := h3 (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε) i hi
    have h5 : l i (p + φ ((1 + ε / 2) • x)) =
        (1 + ε / 2) * l i (p + φ x) - ε / 2 * l i p := by
      rw [map_smul, Submodule.coe_smul, map_add, map_add, map_smul, smul_eq_mul]
      ring
    rw [h5, mul_sub, mul_left_comm, h1, mul_zero, zero_sub, mul_left_comm] at h4
    have h6 := mul_pos (half_pos hε) (hpp i hi)
    linarith
  have hsb : Bornology.IsBounded s := by
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (ι → ℝ) :=
      LinearMap.pi fun i => (l i).comp (U.subtype.comp (φ : _ →ₗ[ℝ] U))
    have hL : ∀ x i, L x i = l i (φ x) := fun _ _ => rfl
    have hker : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have h1 : (φ x : V) = 0 := h0 _ fun i => (hL x i).symm.trans (congrFun hx i)
      exact (map_eq_zero_iff φ φ.injective).1 (Subtype.ext h1)
    obtain ⟨C, -, hC⟩ := L.exists_antilipschitzWith hker
    refine (hC.isBounded_preimage (s := closedBall 0 (h p + ∑ i, |l i p|))
      isBounded_closedBall).subset fun x hx => ?_
    have hsum0 : 0 ≤ ∑ i, |l i p| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (add_nonneg hhp.le hsum0)]
    intro i
    rw [hL, Real.norm_eq_abs]
    have h1 : |l i (p + φ x)| ≤ h p := by
      by_cases hi : σ.signs i = 0
      · rw [hzero x i hi, abs_zero]
        exact hhp.le
      · have h2 : |l i (p + φ x)| = (σ.signs i : ℝ) * l i (p + φ x) := by
          have h3 := hx i hi
          rcases SignType.trichotomy (σ.signs i) with h4 | h4 | h4
          · rw [h4] at h3 ⊢
            simp only [SignType.coe_neg_one, neg_one_mul, Left.nonneg_neg_iff] at h3 ⊢
            exact abs_of_nonpos h3
          · exact absurd h4 hi
          · rw [h4] at h3 ⊢
            simp only [SignType.coe_one, one_mul] at h3 ⊢
            exact abs_of_nonneg h3
        rw [h2, ← hφh x, hval]
        exact Finset.single_le_sum (f := fun i => (σ.signs i : ℝ) * l i (p + φ x))
          (fun j _ => hle _ ((hs x).1 hx) j) (Finset.mem_univ i)
    have h2 : |l i p| ≤ ∑ i, |l i p| :=
      Finset.single_le_sum (f := fun i => |l i p|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : l i (φ x) = l i (p + φ x) - l i p := by rw [map_add, add_sub_cancel_left]
    rw [h3]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨H, hH1, hH2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hsconv
    (by
      rw [hint]
      exact ⟨0, (hs' 0).2 (by simpa using hp')⟩) hsb
  rw [hint] at hH1
  rw [hsclosed.closure_eq] at hH2
  have hHs : ∀ x, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ H.symm x ∈ s := fun x => by
    rw [← hH2, H.image_eq_preimage_symm, mem_preimage]
  have hHs' : ∀ x, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ H.symm x ∈ s' := fun x => by
    rw [← hH1, H.image_eq_preimage_symm, mem_preimage]
  -- The radial projection of the slice.
  let q : EuclideanSpace ℝ (Fin n) → V := fun x => p + φ (H.symm x)
  have hq0 : ∀ x, q x ≠ 0 := fun x h1 => by
    have h2 := hφh (H.symm x)
    rw [show p + (φ (H.symm x) : V) = 0 from h1, map_zero] at h2
    exact hhp.ne h2
  have hqc : Continuous q := hφc.comp H.symm.continuous
  have hsmul : ∀ {r : ℝ} (_ : 0 < r) (x : V),
      (r • x ∈ closure (faceSet (centralForms l) σ.signs) ↔
        x ∈ closure (faceSet (centralForms l) σ.signs)) ∧
      (r • x ∈ faceSet (centralForms l) σ.signs ↔ x ∈ faceSet (centralForms l) σ.signs) := by
    intro r hr x
    have h1 := faceOf_smul (l := l) hr x
    rw [closure_faceSet, mem_ofPred_eq, mem_ofPred_eq, h1]
    exact ⟨Iff.rfl, Eq.congr_left (congrArg Face.signs h1)⟩
  have hqn : ∀ x, 0 < ‖q x‖⁻¹ := fun x => inv_pos.2 (norm_pos_iff.2 (hq0 x))
  let Ψ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ↥(closure (faceSet (centralForms l) σ.signs) ∩ sphere (0 : V) 1) := fun x =>
    ⟨‖q x‖⁻¹ • q x, (hsmul (hqn x) _).1.2 ((hs _).1 ((hHs x).1 x.2)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hq0 x))]⟩
  have hΨ : Continuous Ψ := by
    refine Continuous.subtype_mk ?_ _
    have h1 := hqc.comp (continuous_subtype_val (p := (· ∈ closedBall
      (0 : EuclideanSpace ℝ (Fin n)) 1)))
    exact (h1.norm.inv₀ fun x => norm_ne_zero_iff.2 (hq0 x)).smul h1
  have hinj : Function.Injective Ψ := by
    intro x y hxy
    have h1 : ‖q x‖⁻¹ • q x = ‖q y‖⁻¹ • q y := congrArg Subtype.val hxy
    have h2 := congrArg h h1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφh, hφh] at h2
    rw [mul_right_cancel₀ hhp.ne' h2] at h1
    have h3 := smul_right_injective V (hqn y).ne' h1
    exact Subtype.ext (H.symm.injective (φ.injective (Subtype.ext (add_left_cancel h3))))
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨v, hv, hv1⟩
    rw [mem_sphere_zero_iff_norm] at hv1
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hv1
      exact zero_ne_one hv1
    have hhv := hhpos v hv hv0
    set r := h p / h v
    have hr : 0 < r := div_pos hhp hhv
    have hu : r • v - p ∈ U := by
      refine ⟨(hdir _).2 fun i hi => ?_, ?_⟩
      · rw [map_sub, map_smul, ((hcl v).1 hv).1 i hi, hpz i hi, smul_zero, sub_zero]
      · change h (r • v - p) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hhv.ne', sub_self]
    let y := φ.symm ⟨r • v - p, hu⟩
    have hy : p + (φ y : V) = r • v := by
      rw [show φ y = ⟨r • v - p, hu⟩ from φ.apply_symm_apply _]
      exact add_sub_cancel _ _
    have hqy : q (H y) = r • v := by
      change p + (φ (H.symm (H y)) : V) = _
      rw [H.symm_apply_apply, hy]
    refine ⟨⟨H y, (hHs _).2 ((hs _).2 ?_)⟩, Subtype.ext ?_⟩
    · change q (H y) ∈ _
      rw [hqy]
      exact (hsmul hr v).1.2 hv
    · change ‖q (H y)‖⁻¹ • q (H y) = v
      rw [hqy, norm_smul, hv1, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
  let e := hΨ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)
  refine ⟨e, fun x => ?_⟩
  have h1 : (e x : V) ∈ faceSet (centralForms l) σ.signs ↔
      (x : EuclideanSpace ℝ (Fin n)) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [hHs', hs']
    exact (hsmul (hqn x) _).2
  rw [h1, mem_ball_zero_iff, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (mem_closedBall_zero_iff.1 x.2) h⟩

end TopComb.AffineArrangement

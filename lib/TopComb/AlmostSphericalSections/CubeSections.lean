module

public import TopComb.AlmostSphericalSections.FewFacets
import TopComb.AlmostSphericalSections.Nets
import TopComb.Polytope.HalfspaceDescription
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Almost spherical sections of the cube

The section of the cube `[-1, 1]ⁿ` by a linear subspace is a symmetric polytope with at most `2 n`
facets, and every symmetric polytope with at most `2 n` facets is a linear image of such a section.
Since almost spherical polytopes have exponentially many facets, a `t`-almost spherical section of
the cube has dimension at most `2 t² log (2 n)`. In the other direction, let `a₁, …, aₙ` be a net on
the unit sphere such that every point of the sphere has distance at most `1` from the net. Then the
map `x ↦ (⟪aᵢ, x⟫)ᵢ` satisfies `‖x‖ / 2 ≤ max ∣⟪aᵢ, x⟫∣ ≤ ‖x‖`. It gives a `2`-almost ellipsoidal
section of dimension `k` for `3ᵏ ≤ n`, and this section has a `2`-almost spherical section of half
the dimension.

## Main results

* `TopComb.ncard_polytopeFacets_cube_section_le`: the number of facets of a section.
* `TopComb.finrank_le_of_isAlmostEllipsoidal_cube_section`: the upper bound for the dimension.
* `TopComb.exists_linearMap_image_eq_cube_section`: symmetric polytopes are sections of cubes.
* `TopComb.exists_isAlmostSpherical_cube_section`: sections of logarithmic dimension.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4, pp. 343–344
-/

public section

open Module Set Metric
open scoped RealInnerProductSpace

namespace TopComb

/-! ### Symmetric slabs -/

section Slabs

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem slabs_eq [DecidableEq E] (a : ι → E) : {x : E | ∀ i, |⟪a i, x⟫| ≤ 1} =
    {x | ∀ y ∈ Finset.univ.image a ∪ Finset.univ.image (-a), ⟪y, x⟫ ≤ 1} := by
  ext x
  simp only [mem_ofPred_eq, abs_le', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff, Pi.neg_apply, inner_neg_left]

/-- An intersection of `n` slabs `∣⟪aᵢ, x⟫∣ ≤ 1` has at most `2 n` facets. -/
theorem ncard_polytopeFacets_slabs_le (a : ι → E) :
    (polytopeFacets {x : E | ∀ i, |⟪a i, x⟫| ≤ 1}).ncard ≤ 2 * Fintype.card ι := by
  classical
  refine (polytopeFacets_ncard_le (slabs_eq a)).2.trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (Finset.univ.image a).card ≤ Fintype.card ι := Finset.card_image_le
  have h2 : (Finset.univ.image (-a)).card ≤ Fintype.card ι := Finset.card_image_le
  omega

/-- A bounded intersection of finitely many slabs is a polytope. -/
theorem isPolytope_slabs [FiniteDimensional ℝ E] (a : ι → E)
    (h : Bornology.IsBounded {x : E | ∀ i, |⟪a i, x⟫| ≤ 1}) :
    Convex.IsPolytope {x : E | ∀ i, |⟪a i, x⟫| ≤ 1} := by
  classical
  refine Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.2 ⟨h, ?_⟩
  set F := Finset.univ.image a ∪ Finset.univ.image (-a)
  refine ⟨F.card, fun i ↦ innerSL ℝ (F.equivFin.symm i : E), fun _ ↦ 1, ?_⟩
  rw [slabs_eq]
  ext x
  simp only [mem_ofPred_eq, innerSL_apply_apply]
  exact ⟨fun hx i ↦ hx _ (F.equivFin.symm i).2, fun hx y hy ↦ by
    simpa using hx (F.equivFin ⟨y, hy⟩)⟩

end Slabs

/-! ### The cube -/

section Cube

variable {ι : Type*} [Fintype ι]

/-- The cube `[-1, 1]ⁿ` is a symmetric convex body. -/
theorem isSymmetricBody_cube (ι : Type*) [Fintype ι] :
    IsSymmetricBody {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} where
  convex := by
    intro x hx y hy a b ha hb hab i
    have h1 : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [h1]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx i; exact hy i]
      _ = 1 := by linarith
  isCompact := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ ι) √(Fintype.card ι)).of_isClosed_subset
      ?_ fun x hx ↦ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
    · rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, x i ^ 2 ≤ ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff_abs_le_one _).2 (hx i)
        _ = Fintype.card ι := by simp
  neg_mem x hx i := by simpa using hx i
  interior_nonempty := ⟨0, mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) fun x hx i ↦
      (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx))⟩

/-- The norm of the cube is the maximum norm. -/
theorem gauge_cube_le_iff {x : EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 ≤ c) :
    gauge {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} x ≤ c ↔ ∀ i, |x i| ≤ c := by
  have hK := isSymmetricBody_cube ι
  constructor
  · intro h i
    obtain ⟨y, hy, hxy⟩ := hK.exists_mem_smul_eq x
    have h1 : x i = gauge {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} x * y i :=
      (congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) hxy).symm
    rw [h1, abs_mul, abs_of_nonneg (gauge_nonneg x)]
    exact (mul_le_of_le_one_right (gauge_nonneg x) (hy i)).trans h
  · intro h
    rcases hc.eq_or_lt with rfl | hc0
    · have h1 : x = 0 := by
        ext i
        exact abs_nonpos_iff.1 (h i)
      rw [h1, gauge_zero]
    · refine gauge_le_of_mem hc ⟨c⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hc0.ne' x⟩
      change |c⁻¹ * x i| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hc0), inv_mul_le_iff₀ hc0, mul_one]
      exact h i

private theorem cube_section_eq [DecidableEq ι] (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} : Set L) =
      {x : L | ∀ i, |⟪L.orthogonalProjectionOnto (EuclideanSpace.single i 1), x⟫| ≤ 1} := by
  ext x
  simp [EuclideanSpace.inner_single_left]

/-- The section of the cube `[-1, 1]ⁿ` by a linear subspace is a polytope. -/
theorem isPolytope_cube_section (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Convex.IsPolytope ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} : Set L) := by
  classical
  have h := ((isSymmetricBody_cube ι).preimage_subtype L).isCompact.isBounded
  rw [cube_section_eq] at h ⊢
  exact isPolytope_slabs _ h

/-- **The section of the cube `[-1, 1]ⁿ` by a linear subspace has at most `2 n` facets.** -/
theorem ncard_polytopeFacets_cube_section_le (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (polytopeFacets ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} : Set L)).ncard ≤
      2 * Fintype.card ι := by
  classical
  rw [cube_section_eq]
  exact ncard_polytopeFacets_slabs_le _

/-- **Almost ellipsoidal sections of the cube have logarithmic dimension.** The dimension of a
`t`-almost ellipsoidal section of `[-1, 1]ⁿ` is at most `2 t² log (2 n)`. In particular, this holds
for `t`-almost spherical sections. See J. Matoušek, *Lectures on Discrete Geometry*, p. 343. -/
theorem finrank_le_of_isAlmostEllipsoidal_cube_section {t : ℝ} (ht : 0 < t)
    (L : Submodule ℝ (EuclideanSpace ℝ ι)) (h : IsAlmostEllipsoidal t
      ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} : Set L)) :
    (finrank ℝ L : ℝ) ≤ 2 * t ^ 2 * Real.log (2 * Fintype.card ι) := by
  have hlog : 0 ≤ Real.log (2 * Fintype.card ι) := by
    exact_mod_cast Real.log_natCast_nonneg (2 * Fintype.card ι)
  rcases subsingleton_or_nontrivial L with hL | hL
  · rw [finrank_zero_of_subsingleton, Nat.cast_zero]
    positivity
  have h1 := finrank_div_le_log_ncard_polytopeFacets (isPolytope_cube_section L) ht h
  rw [div_le_iff₀' (by positivity)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 := two_le_ncard_polytopeFacets (isPolytope_cube_section L)
    ((isSymmetricBody_cube ι).preimage_subtype L)
  refine Real.log_le_log (by exact_mod_cast (by omega : 0 < _)) ?_
  exact_mod_cast ncard_polytopeFacets_cube_section_le L

end Cube

/-! ### Symmetric polytopes as sections -/

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The members of a finite set `F = -F` with at most `2 n` elements that does not contain `0` are
of the form `± aᵢ` for some `a₁, …, aₙ`, where each `aᵢ` belongs to `F` or is `0`. -/
private theorem exists_representatives (n : ℕ) (F : Finset E) (hneg : ∀ y ∈ F, -y ∈ F)
    (h0 : (0 : E) ∉ F) (hcard : F.card ≤ 2 * n) : ∃ a : Fin n → E,
      (∀ i, a i ∈ F ∨ a i = 0) ∧ ∀ y ∈ F, ∃ i, y = a i ∨ y = -a i := by
  classical
  induction n generalizing F with
  | zero =>
    rw [mul_zero, Nat.le_zero, Finset.card_eq_zero] at hcard
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hcard]⟩
  | succ n ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨fun _ ↦ 0, fun _ ↦ Or.inr rfl, by simp⟩
    have hne : -v ≠ v := fun h ↦ by
      have h1 : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h]
        exact neg_add_cancel v
      exact h0 ((smul_eq_zero.1 h1).resolve_left two_ne_zero ▸ hv)
    have hcard' : ((F.erase v).erase (-v)).card ≤ 2 * n := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hneg v hv⟩),
        Finset.card_erase_of_mem hv]
      omega
    obtain ⟨a, ha, hF⟩ := ih ((F.erase v).erase (-v)) (fun y hy ↦ by
      simp only [Finset.mem_erase] at hy ⊢
      exact ⟨fun h ↦ hy.2.1 (neg_injective h), fun h ↦ hy.1 (by rw [← h, neg_neg]),
        hneg y hy.2.2⟩) (fun h ↦ h0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))) hcard'
    refine ⟨Fin.cons v a, fun i ↦ ?_, fun y hy ↦ ?_⟩
    · refine Fin.cases (Or.inl hv) (fun j ↦ ?_) i
      exact (ha j).imp_left fun h ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    · by_cases h1 : y = v
      · exact ⟨0, Or.inl h1⟩
      by_cases h2 : y = -v
      · exact ⟨0, Or.inr h2⟩
      obtain ⟨i, hi⟩ := hF y (by simp [h1, h2, hy])
      exact ⟨i.succ, hi⟩

variable [FiniteDimensional ℝ E]

/-- A symmetric polytope with at most `2 n` facets is an intersection of `n` slabs. -/
theorem exists_eq_slabs {P : Set E} (hP : Convex.IsPolytope P) (hK : IsSymmetricBody P) {n : ℕ}
    (hn : (polytopeFacets P).ncard ≤ 2 * n) :
    ∃ a : Fin n → E, P = {x | ∀ i, |⟪a i, x⟫| ≤ 1} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨fun _ ↦ 0, ?_⟩
    ext x
    simp [Subsingleton.elim x 0, hK.zero_mem]
  obtain ⟨V, hV⟩ := hP
  obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 hK.mem_nhds
  rw [← hV] at h1 hn
  obtain ⟨hfin, hcard⟩ := extremePoints_polar_ncard_le hr h1
  have hpol := convexHull_eq_of_extremePoints_polar hr h1
  have h2 : {y : E | ∀ v ∈ V, ⟪y, v⟫ ≤ 1} = InnerProductSpace.oneSidedPolar P := by
    ext y
    rw [← hV, InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    simp [real_inner_comm]
  rw [h2] at hfin hcard hpol
  have hK' := hK.oneSidedPolar
  obtain ⟨a, ha, hF⟩ := exists_representatives n hfin.toFinset
    (fun y hy ↦ hfin.mem_toFinset.2 (hK'.neg_mem_extremePoints (hfin.mem_toFinset.1 hy)))
    (fun h ↦ hK'.zero_notMem_extremePoints (hfin.mem_toFinset.1 h)) (by
      rw [← ncard_eq_toFinset_card _ hfin]
      exact hcard.trans hn)
  refine ⟨a, ?_⟩
  rw [← hV, hpol]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx i
    rcases ha i with h | h
    · have h3 := hfin.mem_toFinset.1 h
      have h4 := hx _ (hK'.neg_mem_extremePoints h3)
      rw [inner_neg_left] at h4
      exact abs_le'.2 ⟨hx _ h3, h4⟩
    · simp [h]
  · intro hx y hy
    obtain ⟨i, rfl | rfl⟩ := hF y (hfin.mem_toFinset.2 hy)
    · exact (abs_le'.1 (hx i)).1
    · rw [inner_neg_left]
      exact (abs_le'.1 (hx i)).2

/-- **Symmetric polytopes are sections of cubes.** For a symmetric polytope `P` with at most `2 n`
facets there is an injective linear map to `ℝⁿ` that takes `P` to the section of the cube
`[-1, 1]ⁿ` by the range of the map. See J. Matoušek, *Lectures on Discrete Geometry*,
pp. 343–344. -/
theorem exists_linearMap_image_eq_cube_section {P : Set E} (hP : Convex.IsPolytope P)
    (hK : IsSymmetricBody P) {n : ℕ} (hn : (polytopeFacets P).ncard ≤ 2 * n) :
    ∃ f : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n), Function.Injective f ∧
      f '' P = {x | ∀ i, |x i| ≤ 1} ∩ (LinearMap.range f : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨a, ha⟩ := exists_eq_slabs hP hK hn
  let f : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ innerₛₗ ℝ (a i)
  have hf (x : E) (i) : f x i = ⟪a i, x⟫ := rfl
  have hmem (x : E) : x ∈ P ↔ ∀ i, |f x i| ≤ 1 := by
    rw [ha]
    rfl
  refine ⟨f, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero f).2 fun x hx ↦ ?_
    have h1 : gauge P x = 0 := by
      have h2 (c : ℝ) : c • x ∈ P := (hmem _).2 fun i ↦ by simp [map_smul, hx]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (gauge_nonneg x)
      rw [zero_add]
      exact gauge_le_of_mem hε.le ⟨ε⁻¹ • x, h2 _, smul_inv_smul₀ hε.ne' x⟩
    exact hK.gauge_eq_zero_iff.1 h1
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).1 hx, x, rfl⟩
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, (hmem x).2 hy, rfl⟩

end Symmetric

/-! ### Sections of logarithmic dimension -/

section Lower

/-- **Almost spherical polytopes with few facets.** In a space of dimension `k` there is a polytope
between the balls of radius `1` and `2` around the origin with at most `3ᵏ` facets. -/
theorem exists_isPolytope_ncard_polytopeFacets_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : ∃ P : Set E, Convex.IsPolytope P ∧
      closedBall 0 1 ⊆ P ∧ P ⊆ closedBall 0 2 ∧ (polytopeFacets P).ncard ≤ 3 ^ finrank ℝ E := by
  obtain ⟨N, hN1, hN, hcard⟩ := exists_finset_net_sphere E one_pos
  have h2 : {x : E | ∀ y ∈ N, ⟪y, x⟫ ≤ 1} ⊆ closedBall 0 2 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hx1 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hx2 : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx0
    obtain ⟨y, hy, hxy⟩ := hN _ hx2
    have h1 := norm_sub_sq_real ((‖x‖⁻¹ : ℝ) • x) y
    rw [hx2, hN1 _ hy, real_inner_smul_left, real_inner_comm] at h1
    have h3 : ‖(‖x‖⁻¹ : ℝ) • x - y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hxy
    have h4 : 1 / 2 ≤ ‖x‖⁻¹ * ⟪y, x⟫ := by linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hx1] at h4
    linarith [hx y hy]
  refine ⟨_, Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.2
    ⟨isBounded_closedBall.subset h2, N.card, fun i ↦ innerSL ℝ (N.equivFin.symm i : E),
      fun _ ↦ 1, ?_⟩, fun x hx y hy ↦ ?_, h2, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, innerSL_apply_apply]
    exact ⟨fun hx i ↦ hx _ (N.equivFin.symm i).2, fun hx y hy ↦ by
      simpa using hx (N.equivFin ⟨y, hy⟩)⟩
  · refine (real_inner_le_norm y x).trans ?_
    rw [hN1 y hy, one_mul]
    exact mem_closedBall_zero_iff.1 hx
  · refine (polytopeFacets_ncard_le rfl).2.trans ?_
    have h1 : (N.card : ℝ) ≤ (3 : ℝ) ^ finrank ℝ E := hcard.trans_eq (by norm_num)
    exact_mod_cast h1

/-- In a space of dimension `k` with `3ᵏ ≤ n` there are unit vectors `a₁, …, aₙ` such that every
unit vector has an inner product of absolute value at least `1 / 2` with one of them. -/
theorem exists_unit_vectors_half_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ} (hn : 3 ^ finrank ℝ E ≤ n) :
    ∃ a : Fin n → E, (∀ i, ‖a i‖ = 1) ∧ ∀ x : E, ∃ i, ‖x‖ / 2 ≤ |⟪a i, x⟫| := by
  obtain ⟨N, hN1, hN, hcard⟩ := exists_finset_net_sphere E one_pos
  have hcard' : N.card ≤ n := by
    refine le_trans ?_ hn
    have h1 : (N.card : ℝ) ≤ (3 : ℝ) ^ finrank ℝ E := hcard.trans_eq (by norm_num)
    exact_mod_cast h1
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv1 : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  obtain ⟨y₀, hy₀, -⟩ := hN _ hv1
  let a : Fin n → E := fun i ↦ if h : (i : ℕ) < N.card then N.equivFin.symm ⟨i, h⟩ else y₀
  have ha (y : E) (hy : y ∈ N) : ∃ i, a i = y := by
    refine ⟨⟨N.equivFin ⟨y, hy⟩, (N.equivFin ⟨y, hy⟩).2.trans_le hcard'⟩, ?_⟩
    simp [a]
  refine ⟨a, fun i ↦ ?_, fun x ↦ ?_⟩
  · simp only [a]
    split_ifs with h
    · exact hN1 _ (N.equivFin.symm ⟨i, h⟩).2
    · exact hN1 _ hy₀
  · rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨i, -⟩ := ha y₀ hy₀
      exact ⟨i, by simp⟩
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hx1 : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
    obtain ⟨y, hy, hxy⟩ := hN _ hx1
    obtain ⟨i, rfl⟩ := ha y hy
    refine ⟨i, ?_⟩
    have h1 := norm_sub_sq_real ((‖x‖⁻¹ : ℝ) • x) (a i)
    rw [hx1, hN1 _ hy, real_inner_smul_left, real_inner_comm] at h1
    have h2 : 1 / 2 ≤ ‖x‖⁻¹ * ⟪a i, x⟫ := by
      have h3 : ‖(‖x‖⁻¹ : ℝ) • x - a i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hxy
      linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hx0] at h2
    exact le_trans (by linarith) (le_abs_self _)

/-- Unit vectors `a₁, …, aₙ` with `max ∣⟪aᵢ, x⟫∣ ≥ ‖x‖ / 2` give a `2`-almost ellipsoidal section of
the cube. -/
private theorem exists_section_of_unit_vectors {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {a : Fin n → V} (ha1 : ∀ i, ‖a i‖ = 1)
    (ha : ∀ x : V, ∃ i, ‖x‖ / 2 ≤ |⟪a i, x⟫|) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = finrank ℝ V ∧
      IsAlmostEllipsoidal 2
        ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) := by
  let f : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ innerₛₗ ℝ (a i)
  have hf (x : V) (i) : f x i = ⟪a i, x⟫ := rfl
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx ↦ by
    obtain ⟨i, hi⟩ := ha x
    rw [← hf, hx] at hi
    simp only [PiLp.zero_apply, abs_zero] at hi
    exact norm_le_zero_iff.1 (by linarith)
  refine ⟨LinearMap.range f, LinearMap.finrank_range_of_inj hinj,
    (isSymmetricBody_cube (Fin n)).isAlmostEllipsoidal_section_range two_pos hinj (a := 1 / 2)
      (by norm_num) fun x ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := ha x
    have h1 := (gauge_cube_le_iff (gauge_nonneg _)).1 (le_refl
      (gauge {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} (f x))) i
    rw [hf] at h1
    linarith
  · rw [gauge_cube_le_iff (by positivity)]
    intro i
    rw [hf]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [ha1]
    linarith

/-- **Ellipsoidal sections of the cube.** For `3ᵏ ≤ n` the cube `[-1, 1]ⁿ` has a `2`-almost
ellipsoidal section by a linear subspace of dimension `k`. -/
theorem exists_isAlmostEllipsoidal_cube_section {k n : ℕ} (hk : 3 ^ k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧ IsAlmostEllipsoidal 2
      ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) := by
  have hV : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : 0 < n := lt_of_lt_of_le (by norm_num) hk
    refine ⟨⊥, finrank_bot ℝ _, IsAlmostSpherical.isAlmostEllipsoidal ?_ two_pos⟩
    refine ((isSymmetricBody_cube (Fin n)).isAlmostSpherical_section_iff two_pos _).2
      ⟨1, one_pos, fun x hx hx1 ↦ ?_⟩
    rw [(Submodule.mem_bot ℝ).1 hx, norm_zero] at hx1
    exact absurd hx1 zero_ne_one
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := finrank_pos_iff.1 (by rwa [hV])
  obtain ⟨a, ha1, ha⟩ := exists_unit_vectors_half_le (EuclideanSpace ℝ (Fin k)) (n := n)
    (by rwa [hV])
  rw [← hV]
  convert exists_section_of_unit_vectors ha1 ha

/-- **Spherical sections of the cube.** For `k ≥ 1` and `3^(2 k - 1) ≤ n` the cube `[-1, 1]ⁿ` has a
`2`-almost spherical section by a linear subspace of dimension `k`. -/
theorem exists_isAlmostSpherical_cube_section {k n : ℕ} (hk : 3 ^ (2 * k - 1) ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧ IsAlmostSpherical 2
      ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) := by
  obtain ⟨M, hM, h⟩ := exists_isAlmostEllipsoidal_cube_section hk
  obtain ⟨L, -, hL, h1⟩ := (isSymmetricBody_cube (Fin n)).exists_isAlmostSpherical_section two_pos M
    h (k := k) (by omega)
  exact ⟨L, hL, h1⟩

/-- **The cube has almost spherical sections of logarithmic dimension.** For every `n ≥ 1` the cube
`[-1, 1]ⁿ` has a `2`-almost spherical section by a linear subspace of dimension at least
`log n / 5`. See J. Matoušek, *Lectures on Discrete Geometry*, pp. 343–344. -/
theorem exists_isAlmostSpherical_cube_section_log {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Real.log n / 5 ≤ finrank ℝ L ∧
      IsAlmostSpherical 2 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) := by
  have hlog : Real.log 3 ≤ 1.1 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m, hm⟩ : ∃ m, Nat.log 3 n = m := ⟨_, rfl⟩
  have h1 : Real.log n ≤ (m + 1) * 1.1 := by
    have h2 : (n : ℝ) ≤ 3 ^ (m + 1) := by
      rw [← hm]
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
    calc Real.log n ≤ Real.log (3 ^ (m + 1)) := Real.log_le_log hn0 h2
      _ = (m + 1) * Real.log 3 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ _ := by gcongr
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · obtain ⟨M, hM, h⟩ := exists_section_of_unit_vectors (V := ℝ) (n := n) (a := fun _ ↦ 1)
      (fun _ ↦ norm_one) fun x ↦ ⟨⟨0, hn⟩, by simp⟩
    obtain ⟨L, -, hL, h2⟩ := (isSymmetricBody_cube (Fin n)).exists_isAlmostSpherical_section
      two_pos M h (k := 1) (by rw [hM, finrank_self])
    refine ⟨L, ?_, h2⟩
    rw [hL]
    norm_num at h1 ⊢
    linarith
  · have h3 : 3 ^ (2 * ((m + 1) / 2) - 1) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (hm ▸ Nat.pow_log_le_self 3 (by omega))
    obtain ⟨L, hL, h4⟩ := exists_isAlmostSpherical_cube_section h3
    refine ⟨L, ?_, h4⟩
    rw [hL]
    have h5 : (m : ℝ) ≤ 2 * ((m + 1) / 2 : ℕ) := by exact_mod_cast (by omega)
    have h6 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    linarith

end Lower

end TopComb

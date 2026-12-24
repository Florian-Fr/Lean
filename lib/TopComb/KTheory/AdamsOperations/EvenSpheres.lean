/-
Copyright (c) 2026 The TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.KTheory.AdamsOperations.Operation
public import TopComb.KTheory.ComplexProjectiveRing
public import TopComb.KTheory.HopfInvariant.BottClasses

/-!
# The Adams operations on even-dimensional spheres

For a complex vector space `V` of dimension `m ≥ 1` the Adams operation `ψᵖ`, `p` a prime, is the
multiplication by `pᵐ` on the classes of rank zero in `K(S^V)`. For `m = 1` the sphere is the
complex projective line; the general case follows from the multiplicativity of the Bott classes.

* `TopComb.KTheory.nonempty_onePoint_homeomorph_cp`: `S^V ≅ ℂP¹` for `dim V = 1`;
* `TopComb.KTheory.adamsPsi_sphereBottK`: `ψᵖ(b_V) = pᵐ b_V`.

## References

* J. F. Adams, *Vector fields on spheres*, Ann. of Math. 75 (1962), 603–632.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Matrix Topology OnePoint Module Metric TauCeti TauCeti.ComplexProjectiveSpace

/-! ### The complex projective line -/

theorem one_add_pow_of_sq {R : Type*} [CommRing R] {y : R} (h : y ^ 2 = 0) (n : ℕ) :
    (1 + y) ^ n = 1 + n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination n * h

theorem exists_eq_add_mul_cpY (a : K (ComplexProjectiveSpace 1)) :
    ∃ m n : ℤ, a = m + n * cpY 1 := by
  have hy : cpY 1 ^ 2 = 0 := cpY_pow_eq_zero 1
  obtain ⟨P, rfl⟩ := exists_cpEval_eq 1 a
  change ∃ m n : ℤ, Polynomial.aeval (cpY 1) P = m + n * cpY 1
  induction P using Polynomial.induction_on with
  | C c => exact ⟨c, 0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨m, n, h⟩ := hP
    obtain ⟨m', n', h'⟩ := hQ
    refine ⟨m + m', n + n', ?_⟩
    rw [map_add, h, h']
    push_cast
    ring
  | monomial i c h =>
    obtain ⟨m, n, h⟩ := h
    refine ⟨0, m, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, h, Polynomial.aeval_X]
    push_cast
    linear_combination (n : K (ComplexProjectiveSpace 1)) * hy

theorem adamsPsi_cpY {p : ℕ} [Fact p.Prime] : adamsPsi p (cpY 1) = p * cpY 1 := by
  have h1 : adamsPsi p (cpLine 1).toK = (cpLine 1).toK ^ p := by
    rw [← familyClass_proj]
    refine adamsPsi_familyClass_eq_pow (isProjFamily_proj _) fun x ↦ ?_
    obtain ⟨v, -, hv⟩ := cpLine_isLine 1 x
    exact ⟨v, hv⟩
  have h2 : (cpLine 1).toK = 1 + cpY 1 := by rw [cpY, add_sub_cancel]
  rw [h2, map_add, map_one, one_add_pow_of_sq (cpY_pow_eq_zero 1)] at h1
  exact add_left_cancel h1

/-- On the classes of rank zero in `K(ℂP¹)` the operation `ψᵖ` is the multiplication by `p`. -/
theorem adamsPsi_eq_of_rankAt_cp {p : ℕ} [Fact p.Prime] {x₀ : ComplexProjectiveSpace 1}
    {a : K (ComplexProjectiveSpace 1)} (ha : K.rankAt x₀ a = 0) : adamsPsi p a = p * a := by
  obtain ⟨m, n, rfl⟩ := exists_eq_add_mul_cpY a
  have hy : K.rankAt x₀ (cpY 1) = 0 := by
    have h := congrArg (K.rankAt x₀) (cpY_pow_eq_zero 1)
    rw [map_pow, map_zero] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  rw [map_add, map_mul, hy, mul_zero, add_zero, map_intCast, Int.cast_id] at ha
  rw [ha, map_add, map_mul, map_intCast, map_intCast, adamsPsi_cpY]
  push_cast
  ring

/-- The one-point compactification of a complex line is the complex projective line. -/
theorem nonempty_onePoint_homeomorph_cp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hV : finrank ℂ V = 1) : Nonempty (OnePoint V ≃ₜ ComplexProjectiveSpace 1) := by
  have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by omega)
  let L : V ≃L[ℂ] (Fin 1 → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by rw [hV]; simp)
  let c := affineChart (n := 1) 0
  have h1 : IsOpenEmbedding (affineParam (n := 1) 0) := by
    have h := c.symm.isOpenEmbedding (affineChart_target 0)
    rwa [show ⇑c.symm = affineParam (n := 1) 0 from funext fun z ↦ affineChart_symm_apply 0 z] at h
  let e : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have h2 : Set.range (affineParam (n := 1) 0) = {mk 1 e}ᶜ := by
    ext x
    have h3 : x ∈ Set.range (affineParam (n := 1) 0) ↔ x ∈ affineOpen (0 : Fin 2) := by
      refine ⟨?_, fun h ↦ ⟨_, affineParam_ratio 0 h⟩⟩
      rintro ⟨z, rfl⟩
      simp
    rw [h3]
    induction x using ComplexProjectiveSpace.inductionOn with
    | h v =>
    rw [mk_mem_affineOpen_iff, Set.mem_compl_singleton_iff, not_iff_not, mk_eq_mk_iff]
    constructor
    · intro h
      have h4 : ‖v.1 1‖ = 1 := by
        have h5 := EuclideanSpace.norm_sq_eq v.1
        rw [norm_eq_of_mem_sphere v, Fin.sum_univ_two, h, norm_zero] at h5
        nlinarith [norm_nonneg (v.1 1)]
      refine ⟨⟨v.1 1, by simpa using h4⟩, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · exact (by simp [e] : v.1 1 * e.1 0 = 0).trans h.symm
      · exact (by simp [e] : v.1 1 * e.1 1 = v.1 1)
    · rintro ⟨c, rfl⟩
      exact (by simp [e] : c.1 * e.1 0 = 0)
  exact ⟨L.toHomeomorph.onePointCongr.trans (OnePoint.equivOfIsEmbeddingOfRangeEq (mk 1 e) _
    h1.isEmbedding h2)⟩

/-- The Adams operations preserve the classes of rank zero at a point. -/
theorem rankAt_adamsPsi_eq_zero {p : ℕ} [Fact p.Prime] {Y : Type} [TopologicalSpace Y]
    {y : Y} {a : K Y} (ha : K.rankAt y a = 0) : K.rankAt y (adamsPsi p a) = 0 := by
  rw [rankAt_eq_zero_iff] at ha ⊢
  exact (pull_adamsPsi _ _).trans ((congrArg _ ha).trans (map_zero _))

/-! ### Bott classes -/

section Bott

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem adamsPsi_eq_of_finrank_one {p : ℕ} [Fact p.Prime] (hV : finrank ℂ V = 1)
    {a : K (OnePoint V)} (ha : K.rankAt ∞ a = 0) : adamsPsi p a = p * a := by
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph_cp hV
  let c : C(OnePoint V, ComplexProjectiveSpace 1) := e
  let d : C(ComplexProjectiveSpace 1, OnePoint V) := e.symm
  have h1 : a = pull c (pull d a) := by
    rw [pull_pull_apply]
    have : d.comp c = .id _ := by
      ext1 u
      exact e.symm_apply_apply u
    rw [this, pull_id, RingHom.id_apply]
  have h2 : K.rankAt (e ∞) (pull d a) = 0 := by
    rw [K.rankAt_pull]
    exact (congrArg (fun u ↦ K.rankAt u a) (e.symm_apply_apply ∞)).trans ha
  rw [h1, ← pull_adamsPsi, adamsPsi_eq_of_rankAt_cp h2, map_mul, map_natCast]

variable (V) in
/-- **The Adams operations on the Bott classes**: `ψᵖ(b_V) = pᵐ b_V` for `dim V = m ≥ 1`. -/
theorem adamsPsi_sphereBottK (p : ℕ) [Fact p.Prime] {m : ℕ} (hV : finrank ℂ V = m) (hm : 1 ≤ m) :
    adamsPsi p (sphereBottK V) = (p : ℤ) ^ m • sphereBottK V := by
  induction m, hm using Nat.le_induction generalizing V with
  | base =>
    rw [adamsPsi_eq_of_finrank_one hV rankAt_infty_sphereBottK, pow_one, zsmul_eq_mul,
      Int.cast_natCast]
  | succ m hm ih =>
    let U := EuclideanSpace ℂ (Fin 1)
    let W := EuclideanSpace ℂ (Fin m)
    have hU : finrank ℂ U = 1 := by simp [U]
    have hW : finrank ℂ W = m := by simp [W]
    let φ : (U × W) ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ (by
      rw [finrank_prod, hU, hW, hV, add_comm])
    have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    have h1 := rankAt_adamsPsi_eq_zero (p := p) (rankAt_infty_sphereBottK (V := V))
    obtain ⟨n, hn⟩ := exists_eq_smul_sphereBottK h1
    have h2 := congrArg (pull (sphereAddMap φ)) hn
    rw [pull_adamsPsi, map_zsmul, pull_sphereAdd_sphereBottK, map_mul, ← pull_adamsPsi,
      ← pull_adamsPsi, ih W hW, adamsPsi_eq_of_finrank_one hU (rankAt_infty_sphereBottK (V := U)),
      map_zsmul, map_mul, map_natCast] at h2
    rw [hn]
    congr 1
    refine (smul_mul_sphereBottK_injective (V := W) (U := U) ?_).symm
    refine Eq.trans ?_ h2
    simp only [zsmul_eq_mul]
    push_cast
    ring

end Bott

end TopComb.KTheory

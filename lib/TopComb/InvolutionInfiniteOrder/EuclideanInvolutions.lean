module

public import TopComb.FramedManifolds.AcyclicFibre
public import TopComb.Homotopy.MooreSpaces.ConeHomology
public import TopComb.Index.OrientationCalculus
public import TopComb.TransformationGroups.InvolutionOrder.FillingFixedSet

@[expose] public section

/-!
# Involutions of `ℝᴺ`: the orientation, and the cohomology relative to the end

A smooth involution `J` of `ℝᴺ` whose fixed set has a point at which the codimension is even
preserves the orientation (`TopComb.InvolutionInfiniteOrder.comap_involution_eq_self`): the
determinant of its derivative at this point is `1`.

For `c ≥ 0` the group `Hᵐ(ℝᴺ, {‖z‖ > c})` vanishes for `m ≥ 2`, `m ≠ N`
(`TopComb.InvolutionInfiniteOrder.subsingleton_pairH_end`), since `{‖z‖ > c}` has the homotopy type
of the sphere of dimension `N - 1`.
-/

noncomputable section

open Set Topology Module Metric TauCeti

open TopComb.FramedManifolds

open scoped ContDiff

namespace TopComb.InvolutionInfiniteOrder

/-- **The determinant of a linear involution** whose fixed space has even codimension is `1`. -/
theorem det_eq_one_of_involutive {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) (hL : ∀ v, L (L v) = v) (W : Submodule ℝ V) (hW : ∀ v, v ∈ W ↔ L v = v)
    (he : Even (finrank ℝ (V ⧸ W))) : LinearMap.det L = 1 := by
  have hLW : W ≤ W.comap L := fun v hv => (hW _).2 (by rw [hL, (hW v).1 hv])
  have h1 : L.restrict hLW = LinearMap.id := LinearMap.ext fun v => Subtype.ext ((hW v).1 v.2)
  have h2 : W.mapQ W L hLW = -LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    change W.mkQ (L v) = -W.mkQ v
    rw [← sub_eq_zero, sub_neg_eq_add, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero W).2 ((hW _).2 (by rw [map_add, hL, add_comm]))
  rw [LinearMap.det_eq_det_mul_det W L hLW, h1, h2, LinearMap.det_id, one_mul,
    ← neg_one_smul ℝ (LinearMap.id : V ⧸ W →ₗ[ℝ] V ⧸ W), LinearMap.det_smul, LinearMap.det_id,
    mul_one, he.neg_one_pow]

/-- **Smooth involutions of `ℝᴺ` with a fixed point of even codimension** preserve every
orientation. -/
theorem comap_involution_eq_self {N : ℕ} {J : Euc N → Euc N} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) {x : Euc N} (hx : J x = x)
    (he : Even (N - finrank ℝ (fixedSpace J x))) (o : HomologicalOrientation (Euc N) (Euc N) N)
    (hJe : IsOpenEmbedding J) : o.comap hJe = o := by
  have hE : finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  have hd := (hJ.differentiable (by simp) x).hasFDerivAt
  have hL : ∀ v, fderiv ℝ J x (fderiv ℝ J x v) = v := fun v => by
    have h1 : HasFDerivAt (J ∘ J) ((fderiv ℝ J x).comp (fderiv ℝ J x)) x :=
      HasFDerivAt.comp x (by rwa [hx]) hd
    rw [hi.comp_self] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id x)) v
  have hdet : (fderiv ℝ J x).det = 1 := by
    refine det_eq_one_of_involutive (fderiv ℝ J x : Euc N →ₗ[ℝ] Euc N) hL (fixedSpace J x)
      (fun v => mem_fixedSpace) ?_
    rwa [Submodule.finrank_quotient, hE]
  refine OrientationCalculus.comap_eq_self_of_localIndex o hE hJe x ?_
  have h2 := o.localIndex_eq_sign_det hE (f := ⟨J, hJe.continuous⟩) hd (by rw [hdet]; simp)
  rw [h2, hdet]
  simp

/-- The radial projection of the complement of a ball to the unit sphere. -/
def endToSphere (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    C({z : Euc (n + 1) | c < ‖z‖}, sphere (0 : Euc (n + 1)) 1) :=
  ⟨fun z => ⟨‖(z : Euc (n + 1))‖⁻¹ • (z : Euc (n + 1)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hc.trans_lt z.2).ne']⟩,
    ((continuous_subtype_val.norm.inv₀ fun z : {z : Euc (n + 1) | c < ‖z‖} =>
      norm_ne_zero_iff.2 (norm_pos_iff.1 (hc.trans_lt z.2))).smul
        continuous_subtype_val).subtype_mk _⟩

/-- The sphere of radius `c + 1` in the complement of the ball of radius `c`. -/
def sphereToEnd (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    C(sphere (0 : Euc (n + 1)) 1, {z : Euc (n + 1) | c < ‖z‖}) :=
  ⟨fun s => ⟨(c + 1) • (s : Euc (n + 1)), by
      change c < ‖(c + 1) • (s : Euc (n + 1))‖
      rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2, Real.norm_of_nonneg (by linarith)]
      linarith⟩, by fun_prop⟩

theorem endToSphere_comp_sphereToEnd (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (endToSphere n hc).comp (sphereToEnd n hc) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun s => Subtype.ext ?_
  change ‖(c + 1) • (s : Euc (n + 1))‖⁻¹ • (c + 1) • (s : Euc (n + 1)) = s
  have h1 : 0 < c + 1 := by linarith
  rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2, Real.norm_of_nonneg h1.le, mul_one, smul_smul,
    inv_mul_cancel₀ h1.ne', one_smul]

/-- The complement of a ball and the sphere have the same homotopy type. -/
def endEquivSphere (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ContinuousMap.HomotopyEquiv {z : Euc (n + 1) | c < ‖z‖}
      (sphere (0 : Euc (n + 1)) 1) where
  toFun := endToSphere n hc
  invFun := sphereToEnd n hc
  left_inv := by
    have h0 (z : {z : Euc (n + 1) | c < ‖z‖}) : 0 < ‖(z : Euc (n + 1))‖ := hc.trans_lt z.2
    refine ⟨⟨⟨fun q => ⟨((q.1 : ℝ) + (1 - q.1) * ((c + 1) * ‖(q.2 : Euc (n + 1))‖⁻¹)) •
      (q.2 : Euc (n + 1)), ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · change c < ‖_‖
      have h2 : 0 ≤ (c + 1) * ‖(q.2 : Euc (n + 1))‖⁻¹ := by positivity
      have h3 := q.1.2.1
      have h4 := sub_nonneg.2 q.1.2.2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, mul_assoc,
        inv_mul_cancel₀ (h0 q.2).ne', mul_one]
      have h5 : c < ‖(q.2 : Euc (n + 1))‖ := q.2.2
      rcases h3.eq_or_lt with h6 | h6
      · rw [← h6]
        linarith
      · nlinarith [mul_pos h6 (sub_pos.2 h5)]
    · have h1 : Continuous fun q : unitInterval × {z : Euc (n + 1) | c < ‖z‖} =>
          (q.2 : Euc (n + 1)) := continuous_subtype_val.comp continuous_snd
      have h2 : Continuous fun q : unitInterval × {z : Euc (n + 1) | c < ‖z‖} => (q.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((h2.add ((continuous_const.sub h2).mul (continuous_const.mul
        (h1.norm.inv₀ fun q => (h0 q.2).ne')))).smul h1).subtype_mk _
    · refine Subtype.ext ?_
      change ((0 : ℝ) + (1 - 0) * ((c + 1) * ‖(z : Euc (n + 1))‖⁻¹)) • (z : Euc (n + 1)) =
        (c + 1) • ‖(z : Euc (n + 1))‖⁻¹ • (z : Euc (n + 1))
      rw [zero_add, sub_zero, one_mul, smul_smul]
    · refine Subtype.ext ?_
      change ((1 : ℝ) + (1 - 1) * ((c + 1) * ‖(z : Euc (n + 1))‖⁻¹)) • (z : Euc (n + 1)) = z
      rw [sub_self, zero_mul, add_zero, one_smul]
  right_inv := by
    rw [endToSphere_comp_sphereToEnd]

/-- **Cohomology of `ℝᴺ` relative to the end**: `Hᵐ(ℝᴺ, {‖z‖ > c}; ℝ) = 0` for `m ≥ 2`, `m ≠ N`. -/
theorem subsingleton_pairH_end {n m : ℕ} (hm : m ≠ 0) (hmn : m ≠ n) {c : ℝ} (hc : 0 ≤ c) :
    Subsingleton (PairH ℝ (Euc (n + 1)) {z | c < ‖z‖} (m + 1)) := by
  have h1 : Subsingleton (AbsH ℝ {z : Euc (n + 1) | c < ‖z‖} m) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have : Subsingleton (AbsH ℝ (sphere (0 : Euc (n + 1)) 1) (j + 1)) :=
      MooreSpace.subsingleton_cohomology_sphere ℝ hmn
    exact (bijective_absPull_of_homotopyEquiv (k := ℝ) (endEquivSphere n hc)
      (j + 1)).surjective.subsingleton
  have : ContractibleSpace (Euc (n + 1)) := RealTopologicalVectorSpace.contractibleSpace
  exact (surjective_connecting {z : Euc (n + 1) | c < ‖z‖} m).subsingleton

end TopComb.InvolutionInfiniteOrder

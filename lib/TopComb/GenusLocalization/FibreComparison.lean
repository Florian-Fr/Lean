module

public import TopComb.CircleSigns.SignLemma
public import TopComb.GenusLocalization.FrameClasses
public import TopComb.GenusLocalization.FrameMatching
public import TopComb.GenusLocalization.LoopOrientations
public import TopComb.GenusLocalization.NormalFrames
public import TopComb.GenusLocalization.SupportTransport

/-!
# The normal bundle of the fixed set of an element at two fixed points

Let `M` be a connected manifold with a circle action, such that the tangent bundle of the complement
of a point is stably trivial, let `z` be an element of finite order of the circle, let `N` be a
component of the fixed set of `w = z²` with the normal bundle `ξ`, and let `p` and `p'` be fixed
points of the circle in `N`.

* `TopComb.GenusLocalization.exists_frame_path`: there is a path in `N` from `p` to `p'` such that
  the tangent bundle has a stable framing on the union of the orbits of the path;
* `TopComb.GenusLocalization.exists_fibre_comparison`: weight frames at `p` and `p'` give
  isomorphisms `β : ℂ^κ → ξ_p` and `β' : ℂ^κ → ξ_{p'}` such that all relative cohomology classes of
  `ξ` have the same pullback along `β` and `β'`, and such that `β'` has in the frame at `p'` the
  coordinates `T(z)`, where the sign of `det T` is the quotient of the products of the signs of the
  weights at `p'` and `p`;
* `TopComb.GenusLocalization.nonempty_normalOrientation`: `ξ` is orientable, if `w` acts
  non-trivially on `M` and there is a fixed point in `N`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology unitInterval TopologicalSpace

open scoped ContDiff Manifold ComplexConjugate Finset

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [MulAction Circle M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
  (hfr : HasFraming IM U V W) (hd : 3 ≤ finrank ℝ EM) {A : Type} [TopologicalSpace A]
  {f : A → M} (hf : IsEmbedding f) {w : Circle} (hw : ∀ x, w • f x = f x)

omit [ContMDiffConstSMul IM ∞ Circle M] [FiniteDimensional ℝ W] in
include hU hfr hd hf hw in
/-- **A path with a framing.** Two fixed points of the circle in a path connected set `A` of fixed
points of `w` can be joined by a path in `A`, such that the tangent bundle has a stable framing on
the union of the orbits of the path. If `w` acts trivially, then `A` has to be all of `M`, and the
path avoids an orbit. -/
theorem exists_frame_path [PathConnectedSpace A] (hA : (∀ y : M, w • y = y) → Surjective f)
    {x x' : A} {q : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : Fin q → ℤ} {e : ((Fin q → ℂ) × F) ≃L[ℝ] EM} (he : IsWeightFrame IM k (f x) e) :
    ∃ (S : Set M) (_ : TangentFraming IM S V W) (γ : I → A), Continuous γ ∧ γ 0 = x ∧ γ 1 = x' ∧
      ∀ (c : Circle) s, c • f (γ s) ∈ S := by
  have hne (y : M) := (isPathConnected_compl_point IM (by omega) y).nonempty
  by_cases hy : ∃ y₁ : M, w • y₁ ≠ y₁
  · obtain ⟨y₁, hy⟩ := hy
    obtain ⟨S, ⟨θ⟩, hS⟩ := exists_framing_of_smul_ne hU hfr hd hy
    let γ := PathConnectedSpace.somePath x x'
    exact ⟨S, θ, γ, γ.continuous, γ.source, γ.target, fun c s ↦ hS _ (hw _) c⟩
  · push Not at hy
    obtain ⟨y₁, γ, hγ, h0, h1, h2⟩ : ∃ (y₁ : M) (γ : I → M), Continuous γ ∧ γ 0 = f x ∧
        γ 1 = f x' ∧ ∀ (c : Circle) s, c • γ s ≠ y₁ := by
      by_cases hpp : f x = f x'
      · obtain ⟨y₁, hy₁⟩ := hne (f x)
        exact ⟨y₁, fun _ ↦ f x, continuous_const, rfl, hpp, fun c _ h ↦ hy₁ (by
          rw [mem_singleton_iff, ← h, he.smul_eq])⟩
      · exact exists_path_forall_smul_ne hd hpp he
    choose g hg using hA hy
    obtain ⟨θ⟩ := exists_tangentFraming_compl hU hfr (hne y₀) y₁
    refine ⟨_, θ, g ∘ γ, hf.continuous_iff.2 (hγ.congr fun s ↦ (hg _).symm),
      hf.injective ((hg _).trans h0), hf.injective ((hg _).trans h1), fun c s ↦ ?_⟩
    rw [comp_apply, hg]
    exact h2 c s

variable {E : CircleBundle M n} {T : TangentModel IM E} {EA : Type} [NormedAddCommGroup EA]
  [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA A] [MulAction Circle A] [IsManifold IA ∞ A] {EC : Type} [NormedAddCommGroup EC]
  [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC}
  [ChartedSpace HC Circle] (ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A) {φ : ξ.Total → M}
  (hφ : IsInvariantTube Circle IA IM f φ) (hwA : ∀ x : A, w • x = x)
  (hξ : ∀ x (v : ξ.Fiber x), w • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩ → v = 0)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] in
include hφ in
/-- The vertical derivative of the tube is continuous. -/
theorem continuous_tubeMap :
    Continuous fun p : ξ.Total ↦ tangentAt IM (f p.proj) (tubeMap ξ IM φ p.proj p.2) :=
  (continuous_verticalDerivative (IA := IA) hφ.isLocalDiffeomorph.contMDiff).congr fun p ↦
    (tangentAt_tubeMap hφ p.proj p.2).symm

include hw hφ hwA hξ in
omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [IsManifold IM ∞ M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M]
  [IsManifold IA ∞ A] in
/-- The differential of `w` fixes no vector `≠ 0` that is normal to `A`. -/
theorem eq_zero_of_dAct_tubeMap (x : A) (v : ξ.Fiber x)
    (h : dAct IM w (f x) (tubeMap ξ IM φ x v) = tubeMap ξ IM φ x v) : v = 0 := by
  have h₀ : tangentAt IM (w • f x) (dAct IM w (f x) (tubeMap ξ IM φ x v)) =
      tangentAt IM (f x) (tubeMap ξ IM φ x v) := by
    rw [h, hw]
  have h₁ : verticalDerivative IM φ (w • (⟨x, v⟩ : ξ.Total)) = verticalDerivative IM φ ⟨x, v⟩ := by
    refine (verticalDerivative_smul (IA := IA) hφ.isLocalDiffeomorph.contMDiff w
      ((contMDiff_const_smul (n := ∞) w).mdifferentiable (by simp))
        (hφ.map_smul w) (fun t p ↦ fiberScale_circle_smul ξ t w p) _).trans ?_
    rw [← tangentAt_tubeMap hφ]
    exact h₀
  obtain ⟨y, u, hu⟩ : ∃ y u, w • (⟨x, v⟩ : ξ.Total) = ⟨y, u⟩ := ⟨_, _, rfl⟩
  obtain rfl : y = x :=
    (congrArg TotalSpace.proj hu).symm.trans ((ξ.isGBundle.proj_smul w _).trans (hwA x))
  refine hξ _ v (hu.trans (congrArg _ ?_))
  rw [hu, ← tangentAt_tubeMap hφ, ← tangentAt_tubeMap hφ] at h₁
  have h₂ : tubeMap ξ IM φ y u = tubeMap ξ IM φ y v :=
    eq_of_heq (TotalSpace.mk.inj h₁).2
  exact verticalMap_injective hφ.isLocalDiffeomorph y h₂

include hU hfr hd hf hw hφ hwA hξ in
/-- **The comparison of the fibres of the normal bundle at two fixed points.** Weight frames at two
fixed points of the circle in `A`, whose coordinates are numbered such that the eigenvalues `η_j` of
`w = z²` agree, give isomorphisms `β` and `β'` of the space `ℂ^κ` of the coordinates with `η_j ≠ 1`
with the fibres of the normal bundle. All relative cohomology classes of the normal bundle have the
same pullback along `β` and `β'`. In the frames the isomorphisms have the coordinates `z` and
`T(z)`, and the quotient of the products of the signs of the weights is the sign of `det T`. -/
theorem exists_fibre_comparison [PathConnectedSpace A] (hA : (∀ y : M, w • y = y) → Surjective f)
    {z : Circle} (hz : IsOfFinOrder z) (hzw : z ^ 2 = w) {P : Set ℕ}
    (hP : ∀ i, i ∈ P ↔ ((w ^ i : Circle) : ℂ).im < 0) {x x' : A} {q : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Subsingleton F]
    {k k' : Fin q → ℕ} {b b' : Fin q → EuclideanSpace ℂ (Fin n)}
    {e e' : ((Fin q → ℂ) × F) ≃L[ℝ] EM} (he : IsTangentFrame T (f x) P k b e)
    (he' : IsTangentFrame T (f x') P k' b' e') {η : Fin q → ℂ}
    (hη : ∀ j, η j = ((w ^ signWeight P (k j) : Circle) : ℂ))
    (hrank : finrank ℝ ξ.Model = finrank ℝ (NormalCoord η)) :
    ∃ (ρ : Equiv.Perm (Fin q)) (e₂ : ((Fin q → ℂ) × F) ≃L[ℝ] EM)
      (β : NormalCoord η ≃ₗ[ℝ] ξ.Fiber x) (β' : NormalCoord η ≃ₗ[ℝ] ξ.Fiber x')
      (R : NormalCoord η →ₗ[ℝ] NormalCoord η)
      (hβ : Continuous fun z ↦ (⟨x, β z⟩ : ξ.Total))
      (hβ' : Continuous fun z ↦ (⟨x', β' z⟩ : ξ.Total)),
      IsTangentFrame T (f x') P (k' ∘ ρ) (b' ∘ ρ) e₂ ∧
      (∀ j, η j = ((w ^ signWeight P (k' (ρ j)) : Circle) : ℂ)) ∧
      (∀ z, normalProj F η (e.symm (tubeMap ξ IM φ x (β z))) = z) ∧
      (∀ z, normalProj F η (e₂.symm (tubeMap ξ IM φ x' (β' z))) = R z) ∧
      LinearMap.det R ≠ 0 ∧
      (∀ (K : Type) [CommRing K] (S : Set ξ.Total) (hS : ∀ x (v : ξ.Fiber x), ⟨x, v⟩ ∈ S → v = 0)
        (m : ℕ) (a : SupportGroup K S m),
        supportPull (A := {0}) ⟨_, hβ⟩ (fun _ h ↦ β.map_eq_zero_iff.1 (hS _ _ h)) m a =
          supportPull (A := {0}) ⟨_, hβ'⟩ (fun _ h ↦ β'.map_eq_zero_iff.1 (hS _ _ h)) m a) ∧
      ∏ j, signOf z (k' j) = ((SignType.sign (LinearMap.det R) : ℤ) : ℂ) * ∏ j, signOf z (k j) := by
  obtain ⟨S, θ, γ, hγ, rfl, rfl, hγS⟩ := exists_frame_path hU hfr hd hf hw hA (x' := x')
    he.isWeightFrame
  have hwf : IsOfFinOrder w := hzw ▸ hz.pow
  obtain ⟨ρ, hρ⟩ := he.exists_perm θ hwf hP (hf.continuous.comp hγ) (fun s ↦ hw _)
    (fun s ↦ by simpa using hγS 1 s) he'
  obtain ⟨e₂, he₂⟩ := he'.permute ρ
  obtain ⟨r, u, hr, hu, hur, hwr⟩ := exists_odd_exp hwf
  -- the weights agree modulo `r`
  have hdvd (j) : (r : ℤ) ∣ signWeight P (k' (ρ j)) - signWeight P (k j) := by
    have h1 : w ^ (signWeight P (k' (ρ j)) - signWeight P (k j)) = 1 := by
      rw [zpow_sub, hρ, mul_inv_cancel]
    rw [hwr] at h1
    obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 ((map_zsmul Circle.expHom _ _).trans h1)
    refine hur.symm.dvd_of_dvd_mul_right ⟨l, ?_⟩
    have h2 : (r : ℝ) ≠ 0 := by positivity
    have h3 := Real.pi_ne_zero
    rw [zsmul_eq_mul] at hl
    field_simp at hl
    exact_mod_cast (by linarith :
      ((signWeight P (k' (ρ j)) - signWeight P (k j) : ℤ) : ℝ) * u = r * l)
  choose l hl using hdvd
  have hDw (y) (v : ξ.Fiber y) (h : dAct IM (Circle.exp (2 * Real.pi * (u / r))) (f y)
      (tubeMap ξ IM φ y v) = tubeMap ξ IM φ y v) : v = 0 :=
    eq_zero_of_dAct_tubeMap hw ξ hφ hwA hξ y v (by rwa [← hwr] at h)
  obtain ⟨B, R, hB, h0, h1, hR, hRs, hRn⟩ := exists_normal_frame (E := EM) (tubeMap ξ IM φ)
    (continuous_tubeMap ξ hφ) θ hr hu hur (m := fun j ↦ signWeight P (k j)) hl (η := η)
      (fun j ↦ by rw [hη, weightVal_eq_zpow hwr]) (fun j ↦ by
        rw [hη]; exact im_signWeight_nonneg hP _) hrank hDw hγ (fun s ↦ hwr ▸ hw _) hγS
          he.isWeightFrame he₂.isWeightFrame
  have hBs (s : I) : Continuous fun z ↦ (⟨γ s, B s z⟩ : ξ.Total) :=
    hB.comp (continuous_const.prodMk continuous_id)
  refine ⟨ρ, e₂, B 0, B 1, R, hBs 0, hBs 1, he₂, fun j ↦ by rw [hρ, hη], h0, h1, hR,
    fun K _ S hS m a ↦ ?_, ?_⟩
  · exact supportPull_eq_of_homotopy K (fun s ↦ ⟨_, hBs s⟩) hB
      (fun s _ h ↦ (B s).map_eq_zero_iff.1 (hS _ _ h)) m a
  · rw [← Equiv.prod_comp ρ, prod_signOf_eq hr hu (hzw.trans hwr) (by rw [hzw]; exact hP) hl
      fun hodd ↦ hRn fun j hj ↦ ?_]
    · congr 1
      split_ifs with h
      · rw [sign_pos (hRs.2 h)]
        simp
      · rw [sign_neg (lt_of_le_of_ne (not_lt.1 (hRs.not.2 h)) hR)]
        simp
    · -- `-1` is not a power of an element of odd order
      have hwr' : w ^ r = 1 := by
        rw [hwr, ← Circle.exp_nsmul]
        refine Circle.exp_eq_one.2 ⟨u, ?_⟩
        rw [nsmul_eq_mul]
        field_simp
      have h₂ : η j ^ r = 1 := by
        rw [hη, ← Circle.coe_pow, ← zpow_natCast, zpow_comm, zpow_natCast, hwr', one_zpow,
          Circle.coe_one]
      rw [hj, hodd.neg_one_pow] at h₂
      norm_num at h₂

omit [SecondCountableTopology M] in
include hU hfr hd hw hφ hwA hξ in
/-- **The orientability of the normal bundle.** If the element `w` of finite order acts
non-trivially on `M`, then the normal bundle of a component `A` of its fixed set that contains a
fixed point of the circle is orientable. -/
theorem nonempty_normalOrientation [ConnectedSpace A] [LocallyPathConnectedSpace A]
    (hwf : IsOfFinOrder w) (hwt : ∃ y : M, w • y ≠ y) {P : Set ℕ}
    (hP : ∀ i, i ∈ P ↔ ((w ^ i : Circle) : ℂ).im < 0) {x : A} {q : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : Fin q → ℕ}
    {b : Fin q → EuclideanSpace ℂ (Fin n)} {e : ((Fin q → ℂ) × F) ≃L[ℝ] EM}
    (he : IsTangentFrame T (f x) P k b e) {η : Fin q → ℂ}
    (hη : ∀ j, η j = ((w ^ signWeight P (k j) : Circle) : ℂ))
    (hrank : finrank ℝ ξ.Model = finrank ℝ (NormalCoord η)) :
    Nonempty (VectorBundleOrientation ξ.Model ξ.Fiber (Fin (finrank ℝ ξ.Model))) := by
  obtain ⟨r, u, hr, hu, hur, hwr⟩ := exists_odd_exp hwf
  obtain ⟨y₁, hy⟩ := hwt
  obtain ⟨S, ⟨θ⟩, hS⟩ := exists_framing_of_smul_ne hU hfr hd hy
  have hDw (y) (v : ξ.Fiber y) (h : dAct IM (Circle.exp (2 * Real.pi * (u / r))) (f y)
      (tubeMap ξ IM φ y v) = tubeMap ξ IM φ y v) : v = 0 :=
    eq_zero_of_dAct_tubeMap hw ξ hφ hwA hξ y v (by rwa [← hwr] at h)
  refine nonempty_orientation_of_loops (F := ξ.Model) (E := ξ.Fiber) (by simp)
    ((finBasis ℝ (NormalCoord η)).reindex (finCongr hrank.symm)) x fun γ hγ h₀ h₁ ↦ ?_
  have he₀ : IsWeightFrame IM (fun j ↦ signWeight P (k j)) (f (γ 0)) e := by
    rw [h₀]
    exact he.isWeightFrame
  have he₁ : IsWeightFrame IM (fun j ↦ signWeight P (k j)) (f (γ 1)) e := by
    rw [h₁]
    exact he.isWeightFrame
  obtain ⟨B, R, hB, hB0, hB1, hR, hRs, -⟩ := exists_normal_frame (E := EM) (tubeMap ξ IM φ)
    (continuous_tubeMap ξ hφ) θ hr hu hur (n := 0) (by simp) (η := η)
      (fun j ↦ by rw [hη, weightVal_eq_zpow hwr]) (fun j ↦ by
        rw [hη]; exact im_signWeight_nonneg hP _) hrank hDw hγ (fun s ↦ hwr ▸ hw _)
          (fun c s ↦ hS _ (hw _) c) he₀ he₁
  refine ⟨B, R, fun v ↦ hB.comp (continuous_id.prodMk continuous_const), hRs.2 (by simp),
    fun v ↦ ?_⟩
  have key : ∀ y, y = x → ∀ (C : NormalCoord η ≃ₗ[ℝ] ξ.Fiber y),
      (∀ z, normalProj F η (e.symm (tubeMap ξ IM φ y (C z))) = z) → ∀ z v,
        normalProj F η (e.symm (tubeMap ξ IM φ (γ 1) z)) = v →
          (⟨γ 1, z⟩ : ξ.Total) = ⟨y, C v⟩ := by
    rintro y rfl C hC
    rw [h₁]
    rintro z _ rfl
    obtain ⟨z, rfl⟩ := C.surjective z
    rw [hC]
  exact key (γ 0) h₀ (B 0) hB0 (B 1 v) (R v) (hB1 v)

end TopComb.GenusLocalization

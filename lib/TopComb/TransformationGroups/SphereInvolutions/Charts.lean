module

public import TopComb.TransformationGroups.SphereInvolutions.InvolutionActions
public import TopComb.TransformationGroups.KnotManifoldSpheres
public import TopComb.Cech.UnitSpheres

/-!
# Invariant charts of involutions of spheres

* `TopComb.isFixedFrame_stdFrame`: the first `k` basis vectors form a frame of the fixed space of
  the linear involution;
* `TopComb.SphereInvolution.isPositiveChart_of_point`: whether an invariant chart preserves the
  orientations can be checked at one point;
* `TopComb.SphereInvolution.exists_isPositiveChart`: there are invariant charts, for `k < n`;
* `TopComb.SphereInvolution.isPreconnected_fixed`: the fixed set is connected, for `k ≠ 0`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

section Linear

variable {n k : ℕ}

theorem coe_linInvolution_self (n : ℕ) : ⇑(linInvolution n n) = id := by
  ext v i
  simp

theorem stdFrame_eq (hk : k ≤ n) (i : Fin k) :
    stdFrame n k i = EuclideanSpace.single (Fin.castLE hk i) 1 := dite_eq_left (i.2.trans_le hk)

theorem linInvolution_stdFrame (hk : k ≤ n) (i : Fin k) :
    linInvolution n k (stdFrame n k i) = stdFrame n k i := by
  rw [stdFrame_eq hk, linInvolution_single, ite_eq_left (by simp)]

theorem linearIndependent_stdFrame (hk : k ≤ n) : LinearIndependent ℝ (stdFrame n k) := by
  have h := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent.comp _
    (Fin.castLE_injective hk)
  rwa [show stdFrame n k = _ from funext (stdFrame_eq hk)]

theorem eq_sum_stdFrame (hk : k ≤ n) {v : Euc n} (h : linInvolution n k v = v) :
    v = ∑ i, v (Fin.castLE hk i) • stdFrame n k i := by
  ext j
  simp only [stdFrame_eq hk, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hj : (j : ℕ) < k
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k) (fun i _ hi => by
      have h5 : j ≠ Fin.castLE hk i := fun h => hi (Fin.ext (Fin.ext_iff.1 h).symm)
      rw [ite_eq_right h5, mul_zero]) (by simp)]
    simp
  · have h2 := congrArg (· j) h
    simp only [linInvolution_apply, ite_eq_right hj] at h2
    rw [Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right fun h => hj (by rw [h]; exact i.2), mul_zero]]
    linarith

theorem mem_span_stdFrame_iff (hk : k ≤ n) (v : Euc n) :
    v ∈ Submodule.span ℝ (range (stdFrame n k)) ↔ linInvolution n k v = v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy])
      (fun a x _ hx => by rw [map_smul, hx]) h
    rintro _ ⟨i, rfl⟩
    exact linInvolution_stdFrame hk i
  · rw [eq_sum_stdFrame hk h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem mfderiv_linInvolution (v : Euc n) (w : Euc n) :
    (mfderiv (𝓡 n) (𝓡 n) (linInvolution n k) v w : Euc n) = linInvolution n k w := by
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun
    (linInvolution n k).toContinuousLinearEquiv.toContinuousLinearMap.fderiv w

/-- The standard frame is a frame of the fixed set of the linear involution at each point. -/
theorem isFixedFrame_stdFrame (hk : k ≤ n) (v : Euc n) :
    IsFixedFrame (𝓡 n) (linInvolution n k) v (stdFrame n k) :=
  ⟨linearIndependent_stdFrame hk, fun w => (mem_span_stdFrame_iff hk w).trans
    (iff_of_eq (congrArg (· = (w : Euc n)) (mfderiv_linInvolution v w).symm))⟩

theorem isFixedFrame_id_stdFrame (v : Euc n) :
    IsFixedFrame (𝓡 n) (id : Euc n → Euc n) v (stdFrame n n) := by
  have h := isFixedFrame_stdFrame (le_refl n) v
  rwa [coe_linInvolution_self] at h

theorem isPreconnected_fixed_linInvolution :
    IsPreconnected {v : Euc n | linInvolution n k v = v} := by
  refine Convex.isPreconnected fun x hx y hy a b _ _ _ => ?_
  rw [mem_ofPred_eq, map_add, map_smul, map_smul, hx, hy]

/-- **The parametrization of a ball** by `ℝⁿ`. -/
def ballParam (c : Euc n) (r : ℝ) : Euc n → Euc n := OpenPartialHomeomorph.univBall c r

theorem ballParam_apply (c : Euc n) {r : ℝ} (hr : 0 < r) (v : Euc n) :
    ballParam c r v = c + r • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) := by
  rw [ballParam, OpenPartialHomeomorph.univBall, dite_eq_left hr]
  simp [OpenPartialHomeomorph.univUnitBall, OpenPartialHomeomorph.unitBallBall, add_comm]

theorem linInvolution_ballParam {c : Euc n} (hc : linInvolution n k c = c) {r : ℝ} (hr : 0 < r)
    (v : Euc n) : ballParam c r (linInvolution n k v) = linInvolution n k (ballParam c r v) := by
  rw [ballParam_apply c hr, ballParam_apply c hr, map_add, hc, map_smul, map_smul,
    LinearIsometryEquiv.norm_map]

theorem injective_ballParam (c : Euc n) (r : ℝ) : Function.Injective (ballParam c r) := by
  have h := (OpenPartialHomeomorph.univBall c r).injOn
  rwa [OpenPartialHomeomorph.univBall_source, injOn_univ] at h

theorem ballParam_mem (c : Euc n) {r : ℝ} (hr : 0 < r) (v : Euc n) :
    ballParam c r v ∈ ball c r := by
  rw [← OpenPartialHomeomorph.univBall_target c hr]
  exact (OpenPartialHomeomorph.univBall c r).map_source (by simp)

theorem isLocalDiffeomorph_ballParam (c : Euc n) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (ballParam c r) := fun v => by
  let Φ := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞)
    (OpenPartialHomeomorph.univBall c r)
    (OpenPartialHomeomorph.contDiff_univBall).contDiffOn
    (by
      rw [OpenPartialHomeomorph.univBall_target c hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm)
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ) (by simp [Φ]) fun w _ =>
    congrArg (fun e : PartialEquiv (Euc n) (Euc n) => e w)
      (TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _).symm

theorem mfderiv_ballParam_zero (c : Euc n) {r : ℝ} (hr : 0 < r) (w : Euc n) :
    (mfderiv (𝓡 n) (𝓡 n) (ballParam c r) 0 w : Euc n) = r • w := by
  have h1 : DifferentiableAt ℝ (fun v : Euc n => (√(1 + ‖v‖ ^ 2))⁻¹) 0 := by
    have : DifferentiableAt ℝ (fun v : Euc n => 1 + ‖v‖ ^ 2) 0 :=
      (differentiableAt_const _).add ((contDiff_norm_sq (n := 1) ℝ).differentiable (by simp) 0)
    have h0 : 1 + ‖(0 : Euc n)‖ ^ 2 ≠ 0 := by simp
    exact (this.sqrt h0).inv (by simp)
  have h2 := ((h1.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc n))).const_smul r).const_add c
  have h3 : ballParam c r = fun v => c + r • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) :=
    funext (ballParam_apply c hr)
  rw [mfderiv_eq_fderiv, h3]
  refine (DFunLike.congr_fun h2.fderiv w).trans ?_
  simp

theorem sameSide_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℝ} (hr : 0 < r)
    (b : Fin k → E) : SameSide (fun i => r • b i) b :=
  ⟨Matrix.diagonal fun _ => r, by simp [hr], fun i => by simp [Matrix.diagonal_apply]⟩

end Linear

namespace SphereInvolution

variable {n k : ℕ} {A B C : SphereInvolution n k}

theorem mdifferentiable (A : SphereInvolution n k) : MDifferentiable (𝓡 n) (𝓡 n) A :=
  A.contMDiff.mdifferentiable (by simp)

/-- **Invariant charts and orientations.** An injective local diffeomorphism `ℝⁿ → Sⁿ` that commutes
with the involutions preserves the orientations if it does so at one point of `ℝⁿ` and at one
point of `ℝᵏ`. -/
theorem isPositiveChart_of_point (hk : k ≤ n) {e : Euc n → USph n}
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (hi : Function.Injective e)
    (hA : ∀ v, e (linInvolution n k v) = A (e v)) {v w : Euc n} (hw : linInvolution n k w = w)
    (h : A.orientation.Positive (e v) fun i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n n i : Euc n))
    (h' : A.fixedOrientation.Positive (e w)
      fun i => mfderiv (𝓡 n) (𝓡 n) e w (stdFrame n k i : Euc n)) : A.IsPositiveChart e := by
  have hd : ContMDiff (𝓡 n) (𝓡 n) ∞ e := he.contMDiff
  have hcont : ∀ c : Euc n, Continuous fun v : Euc n =>
      (⟨e v, mfderiv (𝓡 n) (𝓡 n) e v c⟩ : TangentBundle (𝓡 n) (USph n)) := fun c =>
    (hd.continuous_tangentMap (by simp)).comp ((tangentBundleModelSpaceHomeomorph
      (𝓡 n)).symm.continuous.comp (Continuous.prodMk_left (X := Euc n) c))
  refine ⟨he, hi, hA, fun x => ?_, fun x hx => ?_⟩
  · refine (A.orientation.positive_iff_of_preconnected (γ := e)
      (b := fun v i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n n i : Euc n)) hd.continuous
      (fun i => hcont _) (fun _ => rfl) (fun y => ?_) x v).2 h
    exact (isFixedFrame_map_iff (he y) mdifferentiableAt_id mdifferentiableAt_id rfl
      (.of_forall fun _ => rfl)).2 (isFixedFrame_id_stdFrame y)
  · have : PreconnectedSpace {v : Euc n | linInvolution n k v = v} :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_fixed_linInvolution
    refine (A.fixedOrientation.positive_iff_of_preconnected
      (Z := {v : Euc n | linInvolution n k v = v}) (γ := fun v => e v)
      (b := fun v i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n k i : Euc n))
      (hd.continuous.comp continuous_subtype_val)
      (fun i => (hcont _).comp continuous_subtype_val) (fun y => by rw [← hA, y.2]) (fun y => ?_)
      ⟨x, hx⟩ ⟨w, hw⟩).2 h'
    exact (isFixedFrame_map_iff (he y) ((linInvolution n k).contDiff.contMDiff.mdifferentiable
      (n := 1) (by simp) _) (A.mdifferentiable _) y.2 (.of_forall hA)).2
        (isFixedFrame_stdFrame hk y)

/-- Composition of an invariant chart with an equivariant embedding of `ℝⁿ` that preserves the
orientations at one point. -/
theorem IsPositiveChart.comp (hk : k ≤ n) {e : Euc n → USph n} (h : A.IsPositiveChart e)
    {θ : Euc n → Euc n} (hθ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ θ) (hi : Function.Injective θ)
    (hL : ∀ v, θ (linInvolution n k v) = linInvolution n k (θ v)) {v : Euc n}
    (hv : linInvolution n k v = v)
    (h1 : SameSide (E := Euc n) (fun i => mfderiv (𝓡 n) (𝓡 n) θ v (stdFrame n n i : Euc n))
      (stdFrame n n))
    (h2 : SameSide (E := Euc n) (fun i => mfderiv (𝓡 n) (𝓡 n) θ v (stdFrame n k i : Euc n))
      (stdFrame n k)) : A.IsPositiveChart (e ∘ θ) := by
  have hc : ∀ w : Euc n, mfderiv (𝓡 n) (𝓡 n) (e ∘ θ) v w =
      mfderiv (𝓡 n) (𝓡 n) e (θ v) (mfderiv (𝓡 n) (𝓡 n) θ v w) := fun w =>
    mfderiv_comp_apply v ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hθ v).mdifferentiableAt (by simp)) w
  refine isPositiveChart_of_point hk (fun w => (hθ w).comp _ _ (h.isLocalDiffeomorph _))
    (h.injective.comp hi) (fun w => by rw [Function.comp_apply, hL, h.apply_eq]; rfl) hv
    (v := v) ?_ ?_
  · simp only [hc]
    exact ((h.positive (θ v)).iff_sameSide _).2
      ((sameSide_mfderiv_iff (h.isLocalDiffeomorph _)).2 h1)
  · simp only [hc]
    exact ((h.fixedPositive (θ v) (by rw [← hL, hv])).iff_sameSide _).2
      ((sameSide_mfderiv_iff (h.isLocalDiffeomorph _)).2 h2)

/-- The restriction of an invariant chart to a ball with a fixed centre. -/
theorem IsPositiveChart.comp_ballParam (hk : k ≤ n) {e : Euc n → USph n} (h : A.IsPositiveChart e)
    {c : Euc n} (hc : linInvolution n k c = c) {r : ℝ} (hr : 0 < r) :
    A.IsPositiveChart (e ∘ ballParam c r) := by
  refine h.comp hk (isLocalDiffeomorph_ballParam c hr) (injective_ballParam c r)
    (linInvolution_ballParam hc hr) (map_zero _) ?_ ?_ <;>
  · simp only [mfderiv_ballParam_zero c hr]
    exact sameSide_smul hr _

/-- A frame of the fixed space of a linear involution `D` extends to a linear isomorphism that
carries the linear involution of `ℝⁿ` to `D`. -/
theorem exists_linearEquiv_of_frame {D : Euc n →ₗ[ℝ] Euc n} (hD : ∀ v, D (D v) = v)
    {b : Fin k → Euc n} (hb : LinearIndependent ℝ b)
    (hs : ∀ v, v ∈ Submodule.span ℝ (range b) ↔ D v = v) :
    ∃ P : Euc n ≃ₗ[ℝ] Euc n, (∀ i, P (stdFrame n k i) = b i) ∧
      ∀ v, P (linInvolution n k v) = D (P v) := by
  let W : Submodule ℝ (Euc n) := LinearMap.ker (D + LinearMap.id)
  have hW : ∀ v, v ∈ W ↔ D v = -v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have hc : IsCompl (Submodule.span ℝ (range b)) W := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff_le_sup]
    refine ⟨fun x hx hx' => ?_, fun x _ => ?_⟩
    · have h1 := (hs x).1 hx
      rw [(hW x).1 hx'] at h1
      have h2 : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel x
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · refine Submodule.mem_sup.2 ⟨(2⁻¹ : ℝ) • (x + D x), (hs _).2 ?_, (2⁻¹ : ℝ) • (x - D x),
        (hW _).2 ?_, ?_⟩
      · rw [map_smul, map_add, hD, add_comm]
      · rw [map_smul, map_sub, hD, ← smul_neg, neg_sub]
      · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
        norm_num
  have hk : k = finrank ℝ (Submodule.span ℝ (range b)) := by
    rw [finrank_span_eq_card hb, Fintype.card_fin]
  have hn := Submodule.finrank_add_eq_of_isCompl hc
  rw [← hk, finrank_euclideanSpace, Fintype.card_fin] at hn
  let c := finBasis ℝ W
  let B := (Basis.prod (Basis.span hb) c).map (Submodule.prodEquivOfIsCompl _ _ hc)
  let e : Fin k ⊕ Fin (finrank ℝ W) ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  let P : Euc n ≃ₗ[ℝ] Euc n := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv B e.symm
  have h1 : ∀ i, P (EuclideanSpace.single (e i) 1) = B i := fun i => by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv_apply (e i) B e.symm
    simpa [P] using this
  have hl : ∀ i : Fin k, B (Sum.inl i) = b i := fun i => by simp [B, Basis.span_apply]
  have hr : ∀ i, B (Sum.inr i) = c i := fun i => by simp [B]
  have hel : ∀ i : Fin k, ((e (Sum.inl i) : Fin n) : ℕ) = i := fun i => by simp [e]
  have her : ∀ i, k ≤ ((e (Sum.inr i) : Fin n) : ℕ) := fun i => by simp [e]
  refine ⟨P, fun i => ?_, fun v => ?_⟩
  · rw [stdFrame_eq (by omega), ← hl, ← h1]
    congr 1
  · have h2 : P.toLinearMap ∘ₗ (linInvolution n k).toLinearEquiv.toLinearMap =
        D ∘ₗ P.toLinearMap := by
      refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j => ?_
      obtain ⟨i, rfl⟩ := e.surjective j
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, linInvolution_single, h1]
      rcases i with i | i
      · rw [ite_eq_left (by rw [hel]; exact i.2), h1, hl]
        exact ((hs _).1 (Submodule.subset_span ⟨i, rfl⟩)).symm
      · rw [ite_eq_right (not_lt.2 (her i)), hr, (hW _).1 (c i).2, ← hr, ← h1, ← map_neg]
        congr 1
        ext l
        simp only [PiLp.neg_apply, PiLp.single_apply]
        split_ifs <;> simp
    exact LinearMap.congr_fun h2 v

theorem isLocalDiffeomorphAt_symm {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {e : OpenPartialHomeomorph M (Euc n)} (h : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (h' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target) {v : Euc n} (hv : v ∈ e.target) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e.symm v :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := h'
      contMDiffOn_invFun := h }) hv fun _ _ => rfl

theorem sameSide_reflect_last [NeZero n] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : Euc n →ₗ[ℝ] F) :
    SameSide (fun i => L (linInvolution n (n - 1) (stdFrame n n i)))
      (flipFrame fun i => L (stdFrame n n i)) := by
  have hn := NeZero.pos n
  let l : Fin n := ⟨n - 1, by omega⟩
  refine ⟨Matrix.diagonal fun i => (if i = l then (-1 : ℝ) else 1) * if i = 0 then -1 else 1, ?_,
    fun i => ?_⟩
  · rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, zero_smul])
      (by simp), Matrix.diagonal_apply_eq, flipFrame]
    have h1 : linInvolution n (n - 1) (stdFrame n n i) =
        (if i = l then (-1 : ℝ) else 1) • stdFrame n n i := by
      rw [stdFrame_eq le_rfl, linInvolution_single]
      have h2 : (i : ℕ) < n - 1 ↔ ¬i = l := by
        rw [Fin.ext_iff]
        have := i.2
        change (i : ℕ) < n - 1 ↔ ¬(i : ℕ) = n - 1
        omega
      ext m
      simp only [Fin.castLE_rfl, id, h2, PiLp.single_apply, PiLp.smul_apply]
      by_cases hi : i = l <;> simp [hi]
    simp only [h1, map_smul]
    by_cases hi : i = 0 <;> simp [hi]

/-- **Invariant charts exist at each fixed point**, if the fixed set has positive codimension. -/
theorem exists_isPositiveChart (hk : k < n) (A : SphereInvolution n k) {x : USph n}
    (hx : A x = x) : ∃ e, A.IsPositiveChart e ∧ e 0 = x := by
  obtain ⟨ε, h1, h2, h3, h4, h5, h6⟩ := exists_linearizing_chart A.involutive A.contMDiff hx
  obtain ⟨b, hb⟩ := A.fixedOrientation.exists_positive hx
  let D : Euc n →ₗ[ℝ] Euc n := (mfderiv (𝓡 n) (𝓡 n) A x).toLinearMap
  have hD : ∀ v, D (D v) = v := fun v => by
    have h := mfderiv_comp_apply x (A.mdifferentiable _) (A.mdifferentiable x) v
    have h' : mfderiv (𝓡 n) (𝓡 n) (A ∘ A) x = mfderiv (𝓡 n) (𝓡 n) (id : USph n → USph n) x :=
      Filter.EventuallyEq.mfderiv_eq (.of_forall A.involutive)
    have h'' : (mfderiv (𝓡 n) (𝓡 n) (A ∘ A) x v : Euc n) = v := by
      rw [h', mfderiv_id]
      rfl
    exact ((mfderiv_apply_congr_point A hx _).symm.trans h.symm).trans h''
  obtain ⟨P, hP, hPL⟩ := exists_linearEquiv_of_frame hD hb.isFixedFrame.1 hb.isFixedFrame.2
  let Q : Euc n ≃L[ℝ] Euc n := P.toContinuousLinearEquiv
  have hQ : ∀ v, Q v = P v := fun _ => rfl
  -- A ball that is mapped into the domain of the chart.
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ v ∈ ball (0 : Euc n) r, P v ∈ ε.target := by
    have h7 : (0 : Euc n) ∈ ε.target := h2 ▸ ε.map_source h1
    have h8 := (Q.continuous.isOpen_preimage _ ε.open_target).mem_nhds
      (show Q 0 ∈ ε.target by rwa [map_zero])
    exact Metric.mem_nhds_iff.1 h8
  let θ : Euc n → Euc n := fun v => P (ballParam 0 r v)
  have hθ : ∀ v, θ v ∈ ε.target := fun v => hrU _ (ballParam_mem 0 hr v)
  have hθ0 : θ 0 = 0 := by simp [θ, ballParam]
  let f : Euc n → USph n := ε.symm ∘ θ
  have hf0 : f 0 = x := by
    change ε.symm (θ 0) = x
    rw [hθ0, ← h2, ε.left_inv h1]
  have hθd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ θ := fun v =>
    (isLocalDiffeomorph_ballParam 0 hr v).comp _ _ (Q.toDiffeomorph.isLocalDiffeomorph _)
  have hfd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := fun v =>
    (hθd v).comp _ _ (isLocalDiffeomorphAt_symm h3 h4 (hθ v))
  have hfi : Function.Injective f := fun v w hvw =>
    injective_ballParam 0 r (P.injective (ε.symm.injOn (hθ v) (hθ w) hvw))
  have hfA : ∀ v, f (linInvolution n k v) = A (f v) := fun v => by
    have h7 := h5 _ (ε.map_target (hθ v))
    rw [ε.right_inv (hθ v)] at h7
    have h8 : θ (linInvolution n k v) = D (θ v) := by
      change P (ballParam 0 r _) = _
      rw [linInvolution_ballParam (map_zero _) hr, hPL]
    change ε.symm (θ _) = A (ε.symm (θ v))
    rw [h8, ← ε.left_inv h7.1, h7.2]
    rfl
  have hε : ∀ y : Euc n, y = 0 → ∀ w, (mfderiv (𝓡 n) (𝓡 n) ε.symm y w : Euc n) = w := by
    rintro _ rfl w
    have h7 : (0 : Euc n) ∈ ε.target := hθ0 ▸ hθ 0
    have h8 : ε.symm 0 = x := by rw [← h2, ε.left_inv h1]
    have h9 : ∀ y : USph n, y = x → MDifferentiableAt (𝓡 n) (𝓡 n) ε y ∧
        ∀ u, (mfderiv (𝓡 n) (𝓡 n) ε y u : Euc n) = u := by
      rintro _ rfl
      exact ⟨h6.mdifferentiableAt, fun u => by rw [h6.mfderiv]; rfl⟩
    have h10 := mfderiv_comp_apply 0 (h9 _ h8).1
      ((isLocalDiffeomorphAt_symm h3 h4 h7).mdifferentiableAt (by simp)) w
    have h11 : mfderiv (𝓡 n) (𝓡 n) (ε ∘ ε.symm) 0 = mfderiv (𝓡 n) (𝓡 n) (id : Euc n → Euc n) 0 :=
      Filter.EventuallyEq.mfderiv_eq (ε.eventually_right_inverse h7)
    refine ((h9 _ h8).2 _).symm.trans (h10.symm.trans ?_)
    rw [h11, mfderiv_id]
    rfl
  have hfder : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) f 0 w : Euc n) = r • P w := fun w => by
    have h7 := mfderiv_comp_apply 0 ((isLocalDiffeomorphAt_symm h3 h4 (hθ 0)).mdifferentiableAt
      (by simp)) ((hθd 0).mdifferentiableAt (by simp)) w
    have h8 := mfderiv_comp_apply 0 (g := Q) (((Q.contDiff (n := 1)).contMDiff).mdifferentiable
      (by simp) _) ((isLocalDiffeomorph_ballParam 0 hr 0).mdifferentiableAt (by simp)) w
    refine h7.trans ((hε _ hθ0 _).trans (h8.trans ?_))
    rw [mfderiv_ballParam_zero 0 hr, mfderiv_eq_fderiv, Q.fderiv]
    exact map_smul P r w
  have hfix : A.fixedOrientation.Positive (f 0)
      fun i => mfderiv (𝓡 n) (𝓡 n) f 0 (stdFrame n k i : Euc n) :=
    ((hb.iff_sameSide _).2 (sameSide_smul hr b)).congr_point hf0.symm fun i => by
      rw [hfder, hP]
      rfl
  have : NeZero n := ⟨by omega⟩
  by_cases h : A.orientation.Positive (f 0)
      fun i => mfderiv (𝓡 n) (𝓡 n) f 0 (stdFrame n n i : Euc n)
  · exact ⟨f, isPositiveChart_of_point hk.le hfd hfi hfA (map_zero _) h hfix, hf0⟩
  -- Otherwise the last coordinate is reflected.
  let R := linInvolution n (n - 1)
  have hR : ∀ v w : Euc n, (mfderiv (𝓡 n) (𝓡 n) (f ∘ R) v w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) f (R v) (R w) := fun v w => by
    refine (mfderiv_comp_apply v ((hfd _).mdifferentiableAt (by simp)) ((R.contDiff.contMDiff
      (n := 1)).mdifferentiable (by simp) v) w).trans ?_
    rw [mfderiv_linInvolution]
  have hR0 : f (R 0) = f 0 := by rw [map_zero]
  have hR' : ∀ y : Euc n, y = 0 → ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) f y w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) f 0 w := by
    rintro _ rfl w
    rfl
  refine ⟨f ∘ R, isPositiveChart_of_point hk.le
    (fun v => (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hfd _))
    (hfi.comp R.injective) (fun v => ?_) (map_zero _) (v := 0) ?_ ?_, by
      rw [Function.comp_apply, hR0, hf0]⟩
  · change f (R (linInvolution n k v)) = A (f (R v))
    rw [← hfA]
    congr 1
    ext i
    simp only [R, linInvolution_apply]
    split_ifs <;> rfl
  · have h7 := (FixedOrientation.positive_flipFrame_iff (o := A.orientation) (x := f 0) rfl
      ((isFixedFrame_map_iff (hfd 0) mdifferentiableAt_id mdifferentiableAt_id rfl
        (.of_forall fun _ => rfl)).2 (isFixedFrame_id_stdFrame 0))).2 h
    refine ((h7.iff_sameSide _).2 (sameSide_reflect_last
      (mfderiv (𝓡 n) (𝓡 n) f 0).toLinearMap)).congr_point hR0.symm fun i => ?_
    rw [hR]
    exact hR' _ (map_zero _) _
  · refine hfix.congr_point hR0.symm fun i => ?_
    rw [hR, hR' _ (map_zero _)]
    congr 1
    rw [stdFrame_eq hk.le, linInvolution_single, ite_eq_left]
    have := i.2
    change (i : ℕ) < n - 1
    omega

theorem IsPositiveChart.contMDiff {e : Euc n → USph n} (h : A.IsPositiveChart e) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ e := h.isLocalDiffeomorph.contMDiff

theorem IsPositiveChart.isOpenEmbedding {e : Euc n → USph n} (h : A.IsPositiveChart e) :
    IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

/-- The fixed set has dimension `k` near the points of an invariant chart. -/
theorem IsPositiveChart.isLocallyEuclideanAt (hk : k ≤ n) {e : Euc n → USph n}
    (h : A.IsPositiveChart e) (h0 : A (e 0) = e 0) :
    IsLocallyEuclideanAt (⟨e 0, h0⟩ : {x | A x = x}) k := by
  let W : Submodule ℝ (Euc n) := Submodule.span ℝ (range (stdFrame n k))
  have hW : finrank ℝ W = k := by
    rw [finrank_span_eq_card (linearIndependent_stdFrame hk), Fintype.card_fin]
  have hWe : (W : Set (Euc n)) = e ⁻¹' {x | A x = x} := by
    ext v
    change v ∈ W ↔ A (e v) = e v
    rw [mem_span_stdFrame_iff hk, ← h.apply_eq, h.injective.eq_iff]
  let φ : Euc k ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by simp [hW])
  have h1 := (h.isOpenEmbedding.restrictPreimage {x | A x = x}).comp
    (φ.toHomeomorph.trans (Homeomorph.setCongr hWe)).isOpenEmbedding
  exact ⟨_, h1, 0, Subtype.ext (congrArg e (congrArg Subtype.val (map_zero φ)))⟩

/-- **The fixed set is a mod `2` cohomology sphere** of dimension `k`, if `k < n`. -/
theorem isModCohomologySphere_fixed (hk : k < n) (A : SphereInvolution n k) :
    Cech.IsModCohomologySphere 2 {x | A x = x} k := by
  let := involutionAction A A.involutive
  have hfix := fixedPoints_involutionAction A.involutive
  have : ContinuousConstSMul ℤˣ (USph n) := ⟨fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact continuous_id.congr fun x => (one_smul _ x).symm
    · exact A.contMDiff.continuous.congr fun x => (involutionAction_neg_one A.involutive x).symm⟩
  have hs := Cech.isModCohomologySphere_sphere (p := 2) (E := Euc (n + 1)) (n := n) (by simp)
    (by omega)
  have : CompactSpace {x | A x = x} := isCompact_iff_compactSpace.1
    (isClosed_eq A.contMDiff.continuous continuous_id).isCompact
  have hloc : ∀ z : {x | A x = x}, IsLocallyEuclideanAt z k := fun z => by
    obtain ⟨e, he, h0⟩ := exists_isPositiveChart hk A z.2
    have h1 : A (e 0) = e 0 := by rw [h0]; exact z.2
    have h2 := he.isLocallyEuclideanAt hk.le h1
    rwa [show (⟨e 0, h1⟩ : {x | A x = x}) = z from Subtype.ext h0] at h2
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  rcases Cech.fixed_isModCohomologySphere (p := 2) (G := ℤˣ)
    (IsPGroup.of_card (n := 1) (by simp)) Cech.finitistic_of_compactSpace hs with
    ⟨h, -⟩ | ⟨r, -, h, -⟩
  · rw [hfix] at h
    exact h.elim ⟨x, hx⟩
  · rw [hfix] at h
    exact Cech.IsModCohomologySphere.eq_of_isLocallyEuclideanAt (fun z => ⟨k, hloc z⟩)
      (hloc ⟨x, hx⟩) h ▸ h

/-- **The fixed set is connected** if its dimension `k` satisfies `0 < k < n`. -/
theorem isPreconnected_fixed (hk0 : k ≠ 0) (hk : k < n) (A : SphereInvolution n k) :
    IsPreconnected {x | A x = x} :=
  isPreconnected_iff_preconnectedSpace.2 ((A.isModCohomologySphere_fixed hk).preconnectedSpace hk0)

end SphereInvolution

end TopComb

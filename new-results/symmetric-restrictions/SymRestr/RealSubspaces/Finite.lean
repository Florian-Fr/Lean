module

public import SymRestr.RealSubspaces.Defs

/-!
# The nondegenerate zero subspaces are finite in number

* `SymRestr.hasFDerivAt_comp_forms`: the derivative of `A ↦ (fᵢ ∘ A)ᵢ` at `A₀` is the linear map
  `B ↦ (y ↦ Dfᵢ(A₀ y)(B y))ᵢ`;
* `SymRestr.finite_zeroSubspaces`: if all `k`-dimensional subspaces on which the forms `f₁, …, fₘ`
  vanish are nondegenerate, then there are finitely many of them.

For the second statement let `X₀` be a frame of such a subspace `V`, and let `Y₀` be a frame of
`V^⊥`. A frame `X` near `X₀` spans the graph of a small linear map `V → V^⊥`, that is, the image of
`X₀ + Y₀ g` for some `g` near zero. The derivative of `g ↦ (fᵢ ∘ (X₀ + Y₀ g))ᵢ` at zero is
injective, so `fᵢ ∘ X = 0` for all `i` implies `g = 0`. The frames form a compact set.
-/

@[expose] public section

noncomputable section

open Set Topology Module Filter

namespace SymRestr

variable {U W E F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {d : Fin m → ℕ}

/-- The linear map `B ↦ (y ↦ Dfᵢ(A y)(B y))ᵢ`. -/
def polarTuple (f : ∀ i, Form E (d i)) (A : U →L[ℝ] E) : (U →L[ℝ] E) →ₗ[ℝ] ∀ i, Form U (d i) :=
  LinearMap.pi fun i => (f i).polar A

@[simp] theorem polarTuple_apply (f : ∀ i, Form E (d i)) (A B : U →L[ℝ] E) (i : Fin m) (y : U) :
    polarTuple f A B i y = fderiv ℝ (fun x => f i x) (A y) (B y) :=
  Form.polar_apply _ _ _ _

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

theorem hasFDerivAt_dual_comp {k : ℕ} (Q : Form E k) (A₀ : U →L[ℝ] E) (ℓ : Dual ℝ (Form U k)) :
    HasFDerivAt (fun A : U →L[ℝ] E => ℓ (Q.comp A))
      (LinearMap.toContinuousLinearMap (ℓ ∘ₗ Q.polar A₀)) A₀ := by
  induction Form.mem_span_eval ℓ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨y, rfl⟩ := hx
    have h1 : HasFDerivAt (fun A : U →L[ℝ] E => A y) (ContinuousLinearMap.apply ℝ E y) A₀ :=
      (ContinuousLinearMap.apply ℝ E y).hasFDerivAt
    refine (((Q.differentiable (A₀ y)).hasFDerivAt).comp A₀ h1).congr_fderiv ?_
    ext B
    exact (Q.polar_apply A₀ B y).symm
  | zero => exact (hasFDerivAt_const (0 : ℝ) A₀).congr_fderiv (by ext; simp)
  | add a b _ _ ha hb => exact (ha.add hb).congr_fderiv (by ext; simp)
  | smul c a _ ha => exact (ha.const_smul c).congr_fderiv (by ext; simp)

/-- **The derivative of `A ↦ (fᵢ ∘ A)ᵢ`**, composed with a linear map `Φ` into a normed space. -/
theorem hasFDerivAt_comp_forms (Φ : (∀ i, Form U (d i)) →ₗ[ℝ] F) (f : ∀ i, Form E (d i))
    (A₀ : U →L[ℝ] E) : HasFDerivAt (fun A : U →L[ℝ] E => Φ fun i => (f i).comp A)
      (LinearMap.toContinuousLinearMap (Φ ∘ₗ polarTuple f A₀)) A₀ := by
  classical
  let b (i : Fin m) := finBasis ℝ (Form U (d i))
  have h1 (Q : ∀ i, Form U (d i)) :
      Φ Q = ∑ i, ∑ j, (b i).coord j (Q i) • Φ (Pi.single i (b i j)) := by
    conv_lhs => rw [← Finset.univ_sum_single Q, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← (b i).sum_repr (Q i)]
    simp_rw [← map_smul, ← map_sum]
    congr 1
    exact (map_sum (LinearMap.single ℝ (fun i => Form U (d i)) i) _ _).trans
      (Finset.sum_congr rfl fun j _ => Pi.single_smul _ _ _)
  have h2 : HasFDerivAt (fun A : U →L[ℝ] E =>
      ∑ i, ∑ j, (b i).coord j ((f i).comp A) • Φ (Pi.single i (b i j))) _ A₀ :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (hasFDerivAt_dual_comp (f i) A₀ ((b i).coord j)).smul_const _
  refine (h2.congr_of_eventuallyEq (.of_forall fun A => h1 _)).congr_fderiv ?_
  ext B
  simp only [_root_.sum_apply]
  exact (h1 (polarTuple f A₀ B)).symm

variable [FiniteDimensional ℝ W]

/-- Near a frame of a nondegenerate zero there are only frames of the same subspace. -/
theorem eventually_range_eq {f : ∀ i, Form E (d i)} {X₀ : U →ₗᵢ[ℝ] E} {Y₀ : W →ₗᵢ[ℝ] E}
    (h : IsAdaptedFrame (LinearMap.range X₀.toLinearMap) X₀ Y₀)
    (hn : Function.Injective (normalDeriv f X₀.toContinuousLinearMap Y₀.toContinuousLinearMap)) :
    ∀ᶠ X : U →ₗᵢ[ℝ] E in 𝓝 X₀, (∀ i, (f i).comp X.toContinuousLinearMap = 0) →
      LinearMap.range X.toLinearMap = LinearMap.range X₀.toLinearMap := by
  let X₁ := X₀.toContinuousLinearMap
  let Y₁ := Y₀.toContinuousLinearMap
  -- the map `g ↦ (fᵢ ∘ (X₀ + Y₀ g))ᵢ`
  let e : (∀ i, Form U (d i)) ≃ₗ[ℝ] (Fin (finrank ℝ (∀ i, Form U (d i))) → ℝ) :=
    (finBasis ℝ _).equivFun
  let φ (g : U →L[ℝ] W) := e fun i => (f i).comp (X₁ + Y₁ ∘L g)
  have hφ : ∀ᶠ g in 𝓝 (0 : U →L[ℝ] W), φ g = 0 → g = 0 := by
    let c : (U →L[ℝ] W) →L[ℝ] (U →L[ℝ] E) := ContinuousLinearMap.compL ℝ U W E Y₁
    have h1 : HasFDerivAt φ (LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ normalDeriv f X₁ Y₁))
        0 := by
      have h2 : HasFDerivAt (fun g : U →L[ℝ] W => X₁ + Y₁ ∘L g) c 0 :=
        (c.hasFDerivAt (x := 0)).const_add X₁
      have h3 := hasFDerivAt_comp_forms e.toLinearMap f (X₁ + Y₁ ∘L (0 : U →L[ℝ] W))
      refine (h3.comp (0 : U →L[ℝ] W) h2).congr_fderiv ?_
      rw [ContinuousLinearMap.comp_zero, add_zero]
      rfl
    have h4 : Function.Injective (e.toLinearMap ∘ₗ normalDeriv f X₁ Y₁) := e.injective.comp hn
    obtain ⟨K, _, hK⟩ := (e.toLinearMap ∘ₗ normalDeriv f X₁ Y₁).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 h4)
    have h5 := h1.eventually_ne (c := 0) ⟨K, hK⟩
    rw [eventually_nhdsWithin_iff] at h5
    filter_upwards [h5] with g hg h0
    by_contra hne
    exact hg hne h0
  -- the linear map with the graph spanned by `X`
  let A (X : U →ₗᵢ[ℝ] E) : U →L[ℝ] U := X₁.adjoint ∘L X.toContinuousLinearMap
  let B (X : U →ₗᵢ[ℝ] E) : U →L[ℝ] W := Y₁.adjoint ∘L X.toContinuousLinearMap
  have hAc : Continuous A := (ContinuousLinearMap.compL ℝ U E U X₁.adjoint).continuous.comp
    continuous_toContinuousLinearMap
  have hBc : Continuous B := (ContinuousLinearMap.compL ℝ U E W Y₁.adjoint).continuous.comp
    continuous_toContinuousLinearMap
  have hA0 : A X₀ = 1 := ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v =>
    (ContinuousLinearMap.adjoint_inner_left X₁ v (X₀ u)).trans (X₀.inner_map_map u v)
  have hB0 : B X₀ = 0 := ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => by
    refine (ContinuousLinearMap.adjoint_inner_left Y₁ v (X₀ u)).trans ?_
    rw [_root_.zero_apply, inner_zero_left]
    exact (Submodule.mem_orthogonal _ _).1 (h.2 ▸ ⟨v, rfl⟩ :
      Y₀ v ∈ (LinearMap.range X₀.toLinearMap)ᗮ) _ ⟨u, rfl⟩
  have hdec (X : U →ₗᵢ[ℝ] E) (u : U) : X₀ (A X u) + Y₀ (B X u) = X u := by
    refine sub_eq_zero.1 ((Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint
      (LinearMap.range X₀.toLinearMap))) _ ?_ ?_)
    · rw [← Submodule.orthogonal_orthogonal (LinearMap.range X₀.toLinearMap), ← h.2]
      refine (Submodule.mem_orthogonal' _ _).2 ?_
      rintro _ ⟨v, rfl⟩
      have h1 : inner ℝ (X₀ (A X u)) (Y₀ v) = 0 := (Submodule.mem_orthogonal _ _).1
        (h.2 ▸ ⟨v, rfl⟩ : Y₀ v ∈ (LinearMap.range X₀.toLinearMap)ᗮ) _ ⟨_, rfl⟩
      have h2 : inner ℝ (Y₀ (B X u)) (Y₀ v) = inner ℝ (X u) (Y₀ v) :=
        (Y₀.inner_map_map _ _).trans (ContinuousLinearMap.adjoint_inner_left Y₁ v (X u))
      change inner ℝ (X₀ (A X u) + Y₀ (B X u) - X u) (Y₀ v) = 0
      rw [inner_sub_left, inner_add_left, h1, h2, zero_add, sub_self]
    · refine (Submodule.mem_orthogonal' _ _).2 ?_
      rintro _ ⟨v, rfl⟩
      have h1 : inner ℝ (Y₀ (B X u)) (X₀ v) = 0 := (Submodule.mem_orthogonal' _ _).1
        (h.2 ▸ ⟨_, rfl⟩ : Y₀ (B X u) ∈ (LinearMap.range X₀.toLinearMap)ᗮ) _ ⟨_, rfl⟩
      have h2 : inner ℝ (X₀ (A X u)) (X₀ v) = inner ℝ (X u) (X₀ v) :=
        (X₀.inner_map_map _ _).trans (ContinuousLinearMap.adjoint_inner_left X₁ v (X u))
      change inner ℝ (X₀ (A X u) + Y₀ (B X u) - X u) (X₀ v) = 0
      rw [inner_sub_left, inner_add_left, h1, h2, add_zero, sub_self]
  have hunit : ∀ᶠ X in 𝓝 X₀, IsUnit (A X) :=
    hAc.continuousAt.eventually (hA0 ▸ Units.isOpen.mem_nhds isUnit_one)
  have hg : Tendsto (fun X => B X ∘L Ring.inverse (A X)) (𝓝 X₀) (𝓝 0) := by
    have h1 : Tendsto (fun X => Ring.inverse (A X)) (𝓝 X₀) (𝓝 (Ring.inverse (A X₀))) := by
      have h2 := NormedRing.inverse_continuousAt (1 : (U →L[ℝ] U)ˣ)
      rw [Units.val_one, ← hA0] at h2
      exact h2.comp hAc.continuousAt
    have h3 := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := U) (F := U) (G := W)).continuous.tendsto
      (B X₀, Ring.inverse (A X₀)) |>.comp ((hBc.continuousAt (x := X₀)).prodMk_nhds h1)
    rw [hB0, ContinuousLinearMap.zero_comp] at h3
    exact h3
  filter_upwards [hunit, hg.eventually hφ] with X hX hgX hf
  have h1 : A X * Ring.inverse (A X) = 1 := Ring.mul_inverse_cancel _ hX
  have h2 : Ring.inverse (A X) * A X = 1 := Ring.inverse_mul_cancel _ hX
  have h3 : B X ∘L Ring.inverse (A X) = 0 := hgX <| by
    refine (congrArg e (funext fun i => Form.ext fun u => ?_)).trans (map_zero e)
    have h4 := hdec X (Ring.inverse (A X) u)
    rw [show A X (Ring.inverse (A X) u) = u from DFunLike.congr_fun h1 u] at h4
    have h5 := congrArg (fun Q : Form U (d i) => Q (Ring.inverse (A X) u)) (hf i)
    exact (congrArg (f i) h4).trans h5
  have h4 : B X = 0 := by
    have : B X = (B X ∘L Ring.inverse (A X)) ∘L A X := by
      rw [ContinuousLinearMap.comp_assoc]
      exact (congrArg (B X ∘L ·) h2).symm
    rw [this, h3, ContinuousLinearMap.zero_comp]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_range_isometry X).trans
    (finrank_range_isometry X₀).symm)
  rintro _ ⟨u, rfl⟩
  refine ⟨A X u, ?_⟩
  have h5 := hdec X u
  rw [h4] at h5
  simpa using h5

omit [FiniteDimensional ℝ W] in
/-- **Finitely many zeros.** If all `k`-dimensional subspaces on which the forms vanish are
nondegenerate, there are finitely many of them. -/
theorem finite_zeroSubspaces {k : ℕ} {f : ∀ i, Form E (d i)}
    (hn : ∀ V ∈ realZeroSubspaces k f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V) :
    (realZeroSubspaces k f).Finite := by
  let U := EuclideanSpace ℝ (Fin k)
  have hU : finrank ℝ U = k := finrank_euclideanSpace_fin
  let K : Set (U →ₗᵢ[ℝ] E) := {X | ∀ i, (f i).comp X.toContinuousLinearMap = 0}
  have hK : IsClosed K := by
    have h : K = ⋂ i, ⋂ y, {X : U →ₗᵢ[ℝ] E | f i (X y) = 0} := by
      ext X
      simp only [K, mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun i =>
        ⟨fun h y => congrArg (fun Q : Form U (d i) => Q y) h, fun h => Form.ext h⟩
    rw [h]
    exact isClosed_iInter fun i => isClosed_iInter fun y => isClosed_eq
      ((f i).continuous_coe.comp (continuous_isometry_apply_const y)) continuous_const
  have hloc : ∀ X₀ ∈ K, ∃ N ∈ 𝓝 X₀, ∀ X ∈ N, X ∈ K →
      LinearMap.range X.toLinearMap = LinearMap.range X₀.toLinearMap := by
    intro X₀ hX₀
    have h1 := comp_eq_zero_iff.1 hX₀
    rw [hU] at h1
    obtain ⟨Y₀, hY₀⟩ := exists_isometry_range_eq
      (U := EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.range X₀.toLinearMap)ᗮ)))
      (LinearMap.range X₀.toLinearMap)ᗮ finrank_euclideanSpace_fin.symm
    have h2 : IsAdaptedFrame (LinearMap.range X₀.toLinearMap) X₀ Y₀ := ⟨rfl, hY₀⟩
    exact ⟨_, eventually_range_eq h2 ((isNondegenerateOn_iff_injective h1.2 h2).1 (hn _ h1)),
      fun X hX => hX⟩
  choose! N hN hNr using hloc
  obtain ⟨t, htK, ht⟩ := hK.isCompact.elim_nhds_subcover N hN
  refine (t.finite_toSet.image fun X => LinearMap.range X.toLinearMap).subset fun V hV => ?_
  obtain ⟨X, hX⟩ := exists_isometry_range_eq (U := U) V (hV.1.trans hU.symm)
  have hXK : X ∈ K := comp_eq_zero_iff.2 (by rw [hX, hU]; exact hV)
  obtain ⟨X₀, h0, hX₀⟩ := mem_iUnion₂.1 (ht hXK)
  exact ⟨X₀, h0, ((hNr X₀ (htK X₀ h0) X hX₀ hXK).symm.trans hX)⟩

end SymRestr

module

public import TopComb.TransformationGroups.BrieskornManifolds.AdaptedCharts

/-!
# Positive charts in which an equivariant function is a pair of coordinates

Let `T` be a smooth involution of a manifold `M` of dimension `k + 2`, with a connected fixed set of
dimension `k`, let `M` and the fixed set be oriented, and let `γ : M → ℂ` be a smooth function with
`γ T = -γ` whose differential is onto at the fixed points. Then there is one `s`, the identity or
the complex conjugation, such that every neighbourhood of every fixed point contains an invariant
chart `φ` that preserves the orientations of `M` and of the fixed set, with
`γ(φ(v)) = r(v) s(v_k + i v_{k+1})` and `r(v) > 0`.

Let a frame of `M` at a fixed point consist of a positive frame of the fixed set and two vectors
that `dγ` maps to positive multiples of `1` and `i`. All these frames define the same orientation of
`M` at the point (`TopComb.sameSide_of_plane`). Whether it is the given one is locally constant on
the fixed set, which decides `s`.

* `TopComb.IsPositiveInvariantChart`: invariant charts that preserve the orientations;
* `TopComb.isPositiveInvariantChart_of_point`: it can be checked at one point;
* `TopComb.exists_positive_chart_lastPlane`: the positive charts for `γ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb

section General

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] {T : M → M}

/-- **Positive invariant charts.** A diffeomorphism `φ` of `ℝⁿ` onto an open set of `M` that
commutes with the linear involution of `ℝⁿ` and with `T`, and that preserves the orientations of the
manifolds and of the fixed sets. -/
structure IsPositiveInvariantChart (o : FixedOrientation (𝓡 n) (id : M → M) n)
    (oF : FixedOrientation (𝓡 n) T k) (φ : Euc n → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ
  injective : Injective φ
  apply_eq : ∀ v, φ (linInvolution n k v) = T (φ v)
  positive : ∀ v, o.Positive (φ v) fun i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n n i : Euc n)
  fixedPositive : ∀ v, linInvolution n k v = v →
    oF.Positive (φ v) fun i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n k i : Euc n)

variable {o : FixedOrientation (𝓡 n) (id : M → M) n} {oF : FixedOrientation (𝓡 n) T k}
  {φ : Euc n → M}

omit [IsManifold (𝓡 n) ∞ M] in
theorem continuous_mfderiv_const [IsManifold (𝓡 n) 1 M] (hd : ContMDiff (𝓡 n) (𝓡 n) ∞ φ)
    (c : Euc n) : Continuous fun v : Euc n =>
      (⟨φ v, mfderiv (𝓡 n) (𝓡 n) φ v c⟩ : TangentBundle (𝓡 n) M) :=
  (hd.continuous_tangentMap (by simp)).comp ((tangentBundleModelSpaceHomeomorph
    (𝓡 n)).symm.continuous.comp (Continuous.prodMk_left (X := Euc n) c))

/-- A local diffeomorphism of `ℝⁿ` preserves the orientation at all points or at no point. -/
theorem positive_mfderiv_iff (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ) (v w : Euc n) :
    o.Positive (φ v) (fun i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n n i : Euc n)) ↔
      o.Positive (φ w) fun i => mfderiv (𝓡 n) (𝓡 n) φ w (stdFrame n n i : Euc n) := by
  refine o.positive_iff_of_preconnected (γ := φ)
    (b := fun v i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n n i : Euc n)) he.contMDiff.continuous
    (fun i => continuous_mfderiv_const he.contMDiff _) (fun _ => rfl) (fun y => ?_) v w
  exact (isFixedFrame_map_iff (he y) mdifferentiableAt_id mdifferentiableAt_id rfl
    (.of_forall fun _ => rfl)).2 (isFixedFrame_id_stdFrame y)

/-- An invariant chart preserves the orientation of the fixed set at all fixed points or at none. -/
theorem fixedPositive_mfderiv_iff (hk : k ≤ n) (hsm : ContMDiff (𝓡 n) (𝓡 n) ∞ T)
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ) (hA : ∀ v, φ (linInvolution n k v) = T (φ v))
    {v w : Euc n} (hv : linInvolution n k v = v) (hw : linInvolution n k w = w) :
    oF.Positive (φ v) (fun i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n k i : Euc n)) ↔
      oF.Positive (φ w) fun i => mfderiv (𝓡 n) (𝓡 n) φ w (stdFrame n k i : Euc n) := by
  have hd := he.contMDiff
  have : PreconnectedSpace {v : Euc n | linInvolution n k v = v} :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_fixed_linInvolution
  refine oF.positive_iff_of_preconnected
    (Z := {v : Euc n | linInvolution n k v = v}) (γ := fun v => φ v)
    (b := fun v i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n k i : Euc n))
    (hd.continuous.comp continuous_subtype_val)
    (fun i => (continuous_mfderiv_const hd _).comp continuous_subtype_val)
    (fun y => by rw [← hA, y.2]) (fun y => ?_) ⟨v, hv⟩ ⟨w, hw⟩
  exact (isFixedFrame_map_iff (he y) ((linInvolution n k).contDiff.contMDiff.mdifferentiable
    (n := 1) (by simp) _) ((hsm _).mdifferentiableAt (by simp)) y.2 (.of_forall hA)).2
      (isFixedFrame_stdFrame hk y)

/-- **Whether an invariant chart preserves the orientations can be checked at one point.** -/
theorem isPositiveInvariantChart_of_point (hk : k ≤ n) (hsm : ContMDiff (𝓡 n) (𝓡 n) ∞ T)
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ) (hi : Injective φ)
    (hA : ∀ v, φ (linInvolution n k v) = T (φ v)) {v w : Euc n} (hw : linInvolution n k w = w)
    (h : o.Positive (φ v) fun i => mfderiv (𝓡 n) (𝓡 n) φ v (stdFrame n n i : Euc n))
    (h' : oF.Positive (φ w) fun i => mfderiv (𝓡 n) (𝓡 n) φ w (stdFrame n k i : Euc n)) :
    IsPositiveInvariantChart o oF φ :=
  ⟨he, hi, hA, fun x => (positive_mfderiv_iff he x v).2 h,
    fun _ hx => (fixedPositive_mfderiv_iff hk hsm he hA hx hw).2 h'⟩

end General

/-! ### Frames given by a frame of the fixed set and a function to `ℂ` -/

/-- The basis `1, i` of `ℂ`. -/
def planeUnit : Fin 2 → ℂ := ![1, Complex.I]

variable {k : ℕ}

theorem lastPlane_stdFrame_natAdd (j : Fin 2) :
    lastPlane k (stdFrame (k + 2) (k + 2) (Fin.natAdd k j)) = planeUnit j := by
  rw [stdFrame_eq le_rfl, lastPlane_apply]
  fin_cases j <;> refine Complex.ext ?_ ?_ <;> simp [planeUnit]

theorem stdFrame_castAdd (i : Fin k) :
    stdFrame (k + 2) (k + 2) (Fin.castAdd 2 i) = stdFrame (k + 2) k i := by
  rw [stdFrame_eq le_rfl, stdFrame_eq (by omega)]
  rfl

theorem map_mem_span_range {E F κ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (b : κ → E) {u : E} (hu : u ∈ Submodule.span ℝ (range b)) :
    L u ∈ Submodule.span ℝ (range fun i => L (b i)) := by
  have h := Submodule.mem_map_of_mem (f := L) hu
  rwa [Submodule.map_span, ← range_comp] at h

/-- **Frames that are adapted to a function define the same orientation**: let `g : V → ℂ` be linear
with the kernel in the span of the first `k` vectors of `B'`. If the first `k` vectors of `B` and
`B'` define the same orientation of their span, and `g` maps the last two vectors of both to
positive multiples of `1` and `i`, then `B` and `B'` define the same orientation. -/
theorem sameSide_of_plane {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V →ₗ[ℝ] ℂ)
    {B B' : Fin (k + 2) → V}
    (h : SameSide (fun i => B (Fin.castAdd 2 i)) fun i => B' (Fin.castAdd 2 i))
    (hg : ∀ v, g v = 0 → v ∈ Submodule.span ℝ (range fun i : Fin k => B' (Fin.castAdd 2 i)))
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hB : ∀ j, g (B (Fin.natAdd k j)) = r • planeUnit j)
    (hB' : ∀ j, g (B' (Fin.natAdd k j)) = r' • planeUnit j) : SameSide B B' := by
  obtain ⟨A, hA, hBA⟩ := h
  have h1 : ∀ j : Fin 2, ∃ c : Fin k → ℝ, ∑ i, c i • B' (Fin.castAdd 2 i) =
      B (Fin.natAdd k j) - (r / r') • B' (Fin.natAdd k j) := fun j => by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hg _ ?_)
    rw [map_sub, map_smul, hB, hB', smul_smul, div_mul_cancel₀ _ hr'.ne', sub_self]
  choose C hC using h1
  let N : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks A 0 (Matrix.of C) ((r / r') • 1)
  refine ⟨N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i => ?_⟩
  · rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
      Matrix.det_one, mul_one]
    positivity
  · rw [Fin.sum_univ_add]
    induction i using Fin.addCases with
    | left i => simpa [N] using hBA i
    | right j =>
      have h2 : ∀ l, N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm (Fin.natAdd k j)
          (Fin.castAdd 2 l) = C j l := fun l => by simp [N]
      have h3 : ∀ l, N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm (Fin.natAdd k j)
          (Fin.natAdd k l) = if j = l then r / r' else 0 := fun l => by
        simp [N, Matrix.one_apply]
      simp only [h2, h3, hC, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j), sub_add_cancel]

/-! ### The charts -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc (k + 2)) M]
  [IsManifold (𝓡 (k + 2)) ∞ M] {T : M → M} {γ : M → ℂ}

theorem differentiable_planeRadius (ρ : ℝ) : Differentiable ℝ (planeRadius (k := k) ρ) := by
  intro v
  have h : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  have h' : √(1 + ‖v‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have h1 : DifferentiableAt ℝ (fun v : Euc (k + 2) => ‖v‖ ^ 2) v :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) v
  exact (((h1.const_add 1).sqrt h).inv h').const_mul ρ

omit [IsManifold (𝓡 (k + 2)) ∞ M] in
/-- The differential of `γ` in a chart in which `γ` is a multiple of the last two coordinates. -/
theorem mfderiv_apply_mfderiv_chart (hγ : ContMDiff (𝓡 (k + 2)) 𝓘(ℝ, ℂ) ∞ γ)
    {φ : Euc (k + 2) → M} (he : IsLocalDiffeomorph (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ φ) {ρ : ℝ}
    (h : ∀ v, γ (φ v) = (planeRadius ρ v : ℂ) * lastPlane k v) {v : Euc (k + 2)}
    (hv : lastPlane k v = 0) (w : Euc (k + 2)) :
    (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ (φ v)
      (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v w : Euc (k + 2)) : ℂ) =
      planeRadius ρ v • lastPlane k w := by
  have h1 := mfderiv_comp_apply v ((hγ _).mdifferentiableAt (by simp))
    ((he v).mdifferentiableAt (by simp)) w
  have h2 : HasFDerivAt (fun v => planeRadius ρ v • lastPlane k v)
      (planeRadius ρ v • lastPlane k +
        (fderiv ℝ (planeRadius ρ) v).smulRight (lastPlane k v)) v :=
    (differentiable_planeRadius ρ v).hasFDerivAt.smul (lastPlane k).hasFDerivAt
  have h3 : mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) (γ ∘ φ) v =
      mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) (fun v => planeRadius ρ v • lastPlane k v) v :=
    Filter.EventuallyEq.mfderiv_eq (.of_forall fun v => (h v).trans Complex.real_smul.symm)
  rw [h3, h2.hasMFDerivAt.mfderiv] at h1
  refine h1.symm.trans ?_
  change planeRadius ρ v • lastPlane k w +
    fderiv ℝ (planeRadius ρ) v w • lastPlane k v = _
  rw [hv, smul_zero, add_zero]

/-- The orientation at the fixed point `y` given by a positive frame of the fixed set and two
vectors that `dγ` maps to positive multiples of `1` and `i` is the given orientation of `M`. -/
def IsPlanePositive (o : FixedOrientation (𝓡 (k + 2)) (id : M → M) (k + 2))
    (oF : FixedOrientation (𝓡 (k + 2)) T k) (γ : M → ℂ) (y : M) : Prop :=
  ∀ B : Fin (k + 2) → TangentSpace (𝓡 (k + 2)) y, oF.Positive y (fun i => B (Fin.castAdd 2 i)) →
    (∃ r : ℝ, 0 < r ∧ ∀ j, (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ y (B (Fin.natAdd k j)) : ℂ) =
      r • planeUnit j) → o.Positive y B

variable {o : FixedOrientation (𝓡 (k + 2)) (id : M → M) (k + 2)}
  {oF : FixedOrientation (𝓡 (k + 2)) T k}

/-- The orientation given by `γ` and a chart in which `γ` is a multiple of the last two
coordinates. -/
theorem isPlanePositive_iff (hγ : ContMDiff (𝓡 (k + 2)) 𝓘(ℝ, ℂ) ∞ γ) {φ : Euc (k + 2) → M}
    (he : IsLocalDiffeomorph (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ φ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ v, γ (φ v) = (planeRadius ρ v : ℂ) * lastPlane k v) {v : Euc (k + 2)}
    (hv : linInvolution (k + 2) k v = v)
    (hF : oF.Positive (φ v) fun i =>
      mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v (stdFrame (k + 2) k i : Euc (k + 2))) :
    IsPlanePositive o oF γ (φ v) ↔ o.Positive (φ v) fun i =>
      mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v (stdFrame (k + 2) (k + 2) i : Euc (k + 2)) := by
  have h1 := mfderiv_apply_mfderiv_chart hγ he h ((linInvolution_eq_iff_lastPlane v).1 hv)
  let B' : Fin (k + 2) → TangentSpace (𝓡 (k + 2)) (φ v) := fun i =>
    mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v (stdFrame (k + 2) (k + 2) i : Euc (k + 2))
  have h2 : (fun i : Fin k => B' (Fin.castAdd 2 i)) = fun i =>
      mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v (stdFrame (k + 2) k i : Euc (k + 2)) :=
    funext fun i => congrArg (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v) (stdFrame_castAdd i)
  have h3 : ∀ j, (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ (φ v) (B' (Fin.natAdd k j)) : ℂ) =
      planeRadius ρ v • planeUnit j := fun j =>
    (h1 _).trans (congrArg (planeRadius ρ v • ·) (lastPlane_stdFrame_natAdd j))
  have hF' : oF.Positive (φ v) fun i : Fin k => B' (Fin.castAdd 2 i) := h2 ▸ hF
  refine ⟨fun h4 => h4 B' hF' ⟨_, planeRadius_pos hρ v, h3⟩, fun h4 B hB ⟨r, hr, hB'⟩ => ?_⟩
  refine (h4.iff_sameSide B).2 (sameSide_of_plane
    (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ (φ v)).toLinearMap ((hF'.iff_sameSide _).1 hB) (fun w hw => ?_)
    hr (planeRadius_pos hρ v) hB' h3)
  -- The kernel of `dγ` is spanned by the frame of the fixed set.
  let L := (he v).mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ u : Euc (k + 2), L u = mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v u := fun u => by
    rw [← (he v).mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl
  obtain ⟨u, rfl⟩ := L.surjective w
  have h5 : planeRadius ρ v • lastPlane k u = 0 := by
    refine (h1 u).symm.trans (Eq.trans ?_ hw)
    exact congrArg (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ (φ v)) (hL u).symm
  have h6 := (mem_span_stdFrame_iff (by omega) u).2 ((linInvolution_eq_iff_lastPlane u).2
    ((smul_eq_zero.1 h5).resolve_left (planeRadius_pos hρ v).ne'))
  have h7 := map_mem_span_range
    (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ v : Euc (k + 2) →L[ℝ] _).toLinearMap _ h6
  rw [h2]
  exact (congrArg (· ∈ Submodule.span ℝ _) (hL u)).mpr h7

/-- **Positive charts in which `γ` is the pair of the last two coordinates.** Let `T` be a smooth
involution of a `(k + 2)`-manifold `M` with connected fixed set, `o` and `oF` orientations of `M`
and of the `k`-dimensional fixed set, and `γ : M → ℂ` a smooth function with `γ T = -γ` whose
differential is onto at the fixed points. There is one `s`, the identity or the complex conjugation,
such that each neighbourhood `U` of each fixed point `x` contains the image of a positive invariant
chart `φ` with `φ(0) = x` and `γ(φ(v)) = ρ (1 + |v|²)^{-1/2} s(v_k + i v_{k+1})`, `ρ > 0`. -/
theorem exists_positive_chart_lastPlane (hT : Involutive T)
    (hsm : ContMDiff (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ T) (hγ : ContMDiff (𝓡 (k + 2)) 𝓘(ℝ, ℂ) ∞ γ)
    (hγT : ∀ y, γ (T y) = -γ y)
    (hd : ∀ x, T x = x → Surjective (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ x))
    (hF : IsPreconnected {x | T x = x}) (o : FixedOrientation (𝓡 (k + 2)) (id : M → M) (k + 2))
    (oF : FixedOrientation (𝓡 (k + 2)) T k) :
    ∃ s : ℂ ≃ₗᵢ[ℝ] ℂ, (s = LinearIsometryEquiv.refl ℝ ℂ ∨ s = Complex.conjLIE) ∧
      ∀ x, T x = x → ∀ U ∈ 𝓝 x, ∃ φ : Euc (k + 2) → M, IsPositiveInvariantChart o oF φ ∧
        φ 0 = x ∧ (∀ v, φ v ∈ U) ∧ ∃ ρ : ℝ, 0 < ρ ∧
          ∀ v, γ (φ v) = (planeRadius ρ v : ℂ) * s (lastPlane k v) := by
  have h0 : linInvolution (k + 2) k 0 = 0 := map_zero _
  -- Charts that are positive on the fixed set.
  have key : ∀ x, T x = x → ∀ U ∈ 𝓝 x, ∃ φ : Euc (k + 2) → M,
      IsLocalDiffeomorph (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ φ ∧ Injective φ ∧
      (∀ v, φ (linInvolution (k + 2) k v) = T (φ v)) ∧ φ 0 = x ∧ (∀ v, φ v ∈ U) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ v, γ (φ v) = (planeRadius ρ v : ℂ) * lastPlane k v) ∧
      oF.Positive (φ 0) fun i =>
        mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ 0 (stdFrame (k + 2) k i : Euc (k + 2)) := by
    intro x hx U hU
    obtain ⟨b, hb⟩ := oF.exists_positive hx
    obtain ⟨φ, h1, h2, h3, h4, h5, ρ, hρ, h6, h7⟩ :=
      exists_chart_lastPlane hT hsm hγ hγT hx (hd x hx) hb.isFixedFrame hU
    exact ⟨φ, h1, h2, h3, h4, h5, ⟨ρ, hρ, h6⟩,
      ((hb.iff_sameSide _).2 (sameSide_smul hρ b)).congr_point h4.symm h7⟩
  -- Whether the orientation given by `γ` is the given one is constant on the fixed set.
  have hconst : ∀ x y, T x = x → T y = y →
      (IsPlanePositive o oF γ x ↔ IsPlanePositive o oF γ y) := by
    have : PreconnectedSpace {x | T x = x} := isPreconnected_iff_preconnectedSpace.1 hF
    have h : IsLocallyConstant fun x : {x | T x = x} => IsPlanePositive o oF γ x.1 := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
      obtain ⟨φ, h1, h2, h3, h4, -, ⟨ρ, hρ, h6⟩, h7⟩ := key x x.2 univ univ_mem
      have h8 : ∀ᶠ y in 𝓝 x.1, y ∈ range φ :=
        h1.isOpenMap.isOpen_range.mem_nhds ⟨0, h4⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually h8] with y hy
      obtain ⟨v, hv⟩ := hy
      have hv' : linInvolution (k + 2) k v = v := h2 (by rw [h3, hv]; exact y.2)
      have h9 := (fixedPositive_mfderiv_iff (oF := oF) (by omega) hsm h1 h3 hv' h0).2 h7
      have h10 := (isPlanePositive_iff (o := o) hγ h1 hρ h6 hv' h9).trans
        ((positive_mfderiv_iff h1 v 0).trans (isPlanePositive_iff hγ h1 hρ h6 h0 h7).symm)
      rw [hv, h4] at h10
      exact propext h10
    exact fun x y hx hy => iff_of_eq (h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)
  by_cases hgood : ∀ x, T x = x → IsPlanePositive o oF γ x
  · refine ⟨_, Or.inl rfl, fun x hx U hU => ?_⟩
    obtain ⟨φ, h1, h2, h3, h4, h5, ⟨ρ, hρ, h6⟩, h7⟩ := key x hx U hU
    have h8 := (isPlanePositive_iff (o := o) hγ h1 hρ h6 h0 h7).1 (h4.symm ▸ hgood x hx)
    exact ⟨φ, isPositiveInvariantChart_of_point (by omega) hsm h1 h2 h3 h0 h8 h7, h4, h5, ρ, hρ, h6⟩
  -- Otherwise the last coordinate is reflected.
  refine ⟨_, Or.inr rfl, fun x hx U hU => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4, h5, ⟨ρ, hρ, h6⟩, h7⟩ := key x hx U hU
  have hbad : ¬IsPlanePositive o oF γ (φ 0) := fun h => hgood fun y hy =>
    (hconst x y hx hy).1 (h4 ▸ h)
  have h8 := fun h => hbad ((isPlanePositive_iff (o := o) hγ h1 hρ h6 h0 h7).2 h)
  let R := linInvolution (k + 2) (k + 1)
  have hR0 : φ (R 0) = φ 0 := congrArg φ (map_zero R)
  have hR : ∀ w : Euc (k + 2), (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) (φ ∘ R) 0 w : Euc (k + 2)) =
      mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ 0 (R w) := fun w => by
    refine (mfderiv_comp_apply 0 ((h1 _).mdifferentiableAt (by simp)) ((R.contDiff.contMDiff
      (n := 1)).mdifferentiable (by simp) 0) w).trans ?_
    rw [mfderiv_linInvolution]
    exact mfderiv_apply_congr_point φ (map_zero R) _
  refine ⟨φ ∘ R, isPositiveInvariantChart_of_point (by omega) hsm
    (fun v => (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (h1 _))
    (h2.comp R.injective) (fun v => ?_) h0 (v := 0) ?_ ?_, hR0.trans h4, fun v => h5 _, ρ, hρ,
    fun v => ?_⟩
  · change φ (R (linInvolution (k + 2) k v)) = T (φ (R v))
    rw [← h3]
    congr 1
    ext i
    simp only [R, linInvolution_apply]
    split_ifs <;> rfl
  · have h9 := (FixedOrientation.positive_flipFrame_iff (o := o) (x := φ 0) rfl
      ((isFixedFrame_map_iff (h1 0) mdifferentiableAt_id mdifferentiableAt_id rfl
        (.of_forall fun _ => rfl)).2 (isFixedFrame_id_stdFrame 0))).2 h8
    exact ((h9.iff_sameSide _).2 (SphereInvolution.sameSide_reflect_last
      (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ 0).toLinearMap)).congr_point hR0.symm fun i => hR _
  · refine h7.congr_point hR0.symm fun i => (hR _).trans ?_
    congr 1
    rw [stdFrame_eq (by omega), linInvolution_single, ite_eq_left]
    have := i.2
    change (i : ℕ) < k + 1
    omega
  · refine (h6 (R v)).trans ?_
    have h9 : planeRadius ρ (R v) = planeRadius ρ v := by rw [planeRadius, R.norm_map, planeRadius]
    have h10 : lastPlane k (R v) = Complex.conjLIE (lastPlane k v) := by
      refine Complex.ext ?_ ?_
      · change linInvolution (k + 2) (k + 1) v (Fin.natAdd k 0) = v (Fin.natAdd k 0)
        rw [linInvolution_apply, ite_eq_left (by simp)]
      · change linInvolution (k + 2) (k + 1) v (Fin.natAdd k 1) = -v (Fin.natAdd k 1)
        rw [linInvolution_apply, ite_eq_right (by simp)]
    rw [h9, h10]

end TopComb

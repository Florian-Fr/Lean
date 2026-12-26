module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TopComb.TransformationGroups.SphereInvolutions.InvolutionActions

/-!
# Normal fields on the fixed set of an involution

Let `T` be a smooth involution of the manifold `M`, possibly with boundary, and `F` its fixed set.
The normal space of `F` at `x ∈ F` is the `(-1)`-eigenspace of `dT_x`, and the tangent space of `F`
is the space of the fixed vectors.

* `TopComb.NormalFieldCuts.IsNormalField`: a smooth vector field `ξ` on `M` with `dT(ξ) = -ξ` on
  `F`; only the values on `F` matter;
* `TopComb.NormalFieldCuts.fieldDeriv`: the derivative `D_y ξ` of a vector field in the
  trivialization of the tangent bundle at `y`;
* `TopComb.NormalFieldCuts.IsTransverseField`: `ξ` is transverse to zero as a section of the normal
  bundle of `F`;
* `TopComb.NormalFieldCuts.zeroSet`: the set of the zeros of `ξ` on `F`;
* `TopComb.NormalFieldCuts.fieldDeriv_related`: at a zero of `ξ` the derivative `D_y ξ` does not
  depend on coordinates.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Bundle

open TauCeti

open scoped ContDiff

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Normal fields** on the fixed set of `T`: smooth vector fields `ξ` with `dT(ξ) = -ξ` at the
fixed points. A smooth section of the normal bundle of the fixed set is the restriction of such a
field. -/
structure IsNormalField [IsManifold I ∞ M] (T : M → M) (ξ : ∀ x : M, TangentSpace I x) : Prop where
  contMDiff : ContMDiff I I.tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle I M)
  normal : ∀ x, T x = x → (mfderiv I I T x (ξ x) : E) = -(ξ x : E)

/-- **The derivative of a vector field** at `y`, in the trivialization of the tangent bundle at
`y`. -/
def fieldDeriv [IsManifold I ∞ M] (ξ : ∀ x : M, TangentSpace I x) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y :=
  mvfderiv I (fun x => (trivializationAt E (TangentSpace I) y ⟨x, ξ x⟩).2) y

/-- **The zero set** of a normal field on the fixed set of `T`. -/
def zeroSet (T : M → M) (ξ : ∀ x : M, TangentSpace I x) : Set M := {x | T x = x ∧ ξ x = 0}

/-- **Transverse normal fields**: at each zero `y` of `ξ` on the fixed set `F` of `T` the derivative
of `ξ` maps the tangent space `{v | dT(v) = v}` of `F` onto the normal space `{w | dT(w) = -w}`. -/
def IsTransverseField [IsManifold I ∞ M] (T : M → M) (ξ : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ y ∈ zeroSet I T ξ, ∀ w : TangentSpace I y, (mfderiv I I T y w : E) = -(w : E) →
    ∃ v : TangentSpace I y, (mfderiv I I T y v : E) = v ∧ fieldDeriv I ξ y v = w

variable {I} [IsManifold I ∞ M] {ξ : ∀ x : M, TangentSpace I x}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The derivative of a directional derivative** at a zero `y` of the field `ξ`: for a smooth map
`k` to a vector space the derivative of `x ↦ dk_x(ξ_x)` at `y` is `dk_y ∘ D_y ξ`. -/
theorem mvfderiv_directional {k : M → V} {y : M} (hk : ContMDiffAt I 𝓘(ℝ, V) ∞ k y)
    (hξ : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I M)) y) (h0 : ξ y = 0)
    (v : TangentSpace I y) :
    mvfderiv I (fun x => mvfderiv I k x (ξ x)) y v = mvfderiv I k y (fieldDeriv I ξ y v) := by
  let D : M → E →L[ℝ] V := inTangentCoordinates I 𝓘(ℝ, V) id k (mfderiv I 𝓘(ℝ, V) k) y
  let s : M → E := fun x => (trivializationAt E (TangentSpace I) y ⟨x, ξ x⟩).2
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ D y := hk.mfderiv_const (m := ∞) (by simp)
  have hs : ContMDiffAt I 𝓘(ℝ, E) ∞ s y := (contMDiffAt_section_iff y).1 hξ
  have hsrc : (chartAt H y).source ∈ 𝓝 y := chart_source_mem_nhds H y
  have h1 : (fun x => mvfderiv I k x (ξ x)) =ᶠ[𝓝 y] fun x => D x (s x) := by
    filter_upwards [hsrc, hk.continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds V (k y))] with x hx hx'
    have h2 := inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, V)) id k (mfderiv I 𝓘(ℝ, V) k) hx hx'
    have h3 : (tangentBundleCore I M).coordChange (achart H y) (achart H x) x (s x) = ξ x := by
      exact ((tangentBundleCore I M).coordChange_comp (achart H x) (achart H y) (achart H x) x
        ⟨⟨mem_chart_source H x, hx⟩, mem_chart_source H x⟩ (ξ x)).trans
          ((tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) (ξ x))
    change _ = (inTangentCoordinates I 𝓘(ℝ, V) id k (mfderiv I 𝓘(ℝ, V) k) y x) (s x)
    rw [h2]
    change _ = (tangentBundleCore 𝓘(ℝ, V) V).coordChange _ _ (k x)
      (mfderiv I 𝓘(ℝ, V) k x ((tangentBundleCore I M).coordChange (achart H y) (achart H x) x
        (s x)))
    rw [h3, tangentBundleCore_coordChange_model_space]
    rfl
  have hs0 : s y = 0 := by
    change (trivializationAt E (TangentSpace I) y ⟨y, ξ y⟩).2 = 0
    rw [h0]
    exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) y).zeroSection ℝ
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) y))
  have h4 : ∀ w : E, D y w = mvfderiv I k y w := fun w => by
    have h5 := inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, V)) id k (mfderiv I 𝓘(ℝ, V) k)
      (x₀ := y) (x := y) (mem_chart_source H y) (mem_chart_source V (k y))
    change (inTangentCoordinates I 𝓘(ℝ, V) id k (mfderiv I 𝓘(ℝ, V) k) y y) w = _
    rw [h5]
    change (tangentBundleCore 𝓘(ℝ, V) V).coordChange _ _ (k y)
      (mfderiv I 𝓘(ℝ, V) k y ((tangentBundleCore I M).coordChange (achart H y) (achart H y) y
        w)) = _
    rw [(tangentBundleCore I M).coordChange_self (achart H y) y (mem_chart_source H y),
      tangentBundleCore_coordChange_model_space]
    rfl
  have hDs := (hD.prodMk_space hs).mdifferentiableAt (by simp)
  have h3 := mvfderiv_comp_apply_of_differentiableAt (I := I)
    (φ := fun p : (E →L[ℝ] V) × E => p.1 p.2) (g := fun x => (D x, s x)) (x := y)
    (isBoundedBilinearMap_apply.differentiableAt _) hDs v
  have h7 := (ContinuousLinearMap.snd ℝ (E →L[ℝ] V) E).mvfderiv_comp_apply hDs v
  rw [h1.mvfderiv_eq]
  refine h3.trans ?_
  rw [(isBoundedBilinearMap_apply.hasFDerivAt _).fderiv, isBoundedBilinearMap_apply.deriv_apply]
  change D y (mvfderiv I (fun x => (D x, s x)) y v).2 +
    (mvfderiv I (fun x => (D x, s x)) y v).1 (s y) = _
  rw [hs0, map_zero, add_zero, h4]
  exact congrArg _ h7.symm

/-- **The derivative at a zero does not depend on coordinates**: if the map `φ` carries the field
`η` to `ξ` near `x` and `η` is zero at `x`, then `dφ ∘ D_x η = D_{φ(x)} ξ ∘ dφ`. -/
theorem fieldDeriv_related {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {φ : N → M} {η : ∀ x : N, TangentSpace I' x} {x : N}
    (hφ : ContMDiffAt I' I ∞ φ x)
    (hη : ContMDiffAt I' I'.tangent ∞ (fun x => (⟨x, η x⟩ : TangentBundle I' N)) x)
    (hξ : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I M)) (φ x))
    (hr : ∀ᶠ z in 𝓝 x, mfderiv I' I φ z (η z) = ξ (φ z)) (h0 : η x = 0) (v : TangentSpace I' x) :
    (mfderiv I' I φ x (fieldDeriv I' η x v) : E) =
      fieldDeriv I ξ (φ x) (mfderiv I' I φ x v) := by
  let k : M → E := extChartAt I (φ x)
  have hk : ContMDiffAt I 𝓘(ℝ, E) ∞ k (φ x) := contMDiffAt_extChartAt
  have hk' : ∀ᶠ z in 𝓝 (φ x), ContMDiffAt I 𝓘(ℝ, E) 1 k z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hk.of_le (by simp))
  have hφ' : ∀ᶠ z in 𝓝 x, ContMDiffAt I' I 1 φ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hφ.of_le (by simp))
  have hu : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => mvfderiv I k y (ξ y)) (φ x) :=
    hk.mvfderiv hξ (by simp)
  have h1 := mvfderiv_directional (hk.comp x hφ) hη h0 v
  have h2 : (fun z => mvfderiv I' (k ∘ φ) z (η z)) =ᶠ[𝓝 x]
      (fun y => mvfderiv I k y (ξ y)) ∘ φ := by
    filter_upwards [hr, hφ', hφ.continuousAt.eventually hk'] with z h3 h4 h5
    rw [mvfderiv_comp_apply z (h5.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp)), h3]
    rfl
  have h0' : ξ (φ x) = 0 := by rw [← hr.self_of_nhds, h0, map_zero]
  rw [h2.mvfderiv_eq, mvfderiv_comp_apply x (hu.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)), mvfderiv_directional hk hξ h0',
    mvfderiv_comp_apply x (hk.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp)),
    mvfderiv_apply_of_eventuallyEq_extChartAt .rfl,
    mvfderiv_apply_of_eventuallyEq_extChartAt .rfl] at h1
  exact h1.symm

/-- **The derivative at a zero in the trivialization at another point** `y₀`: the coordinates of `ξ`
have the derivative given by the coordinates of `D_y ξ`. -/
theorem mvfderiv_trivializationAt {y₀ y : M} (hy : y ∈ (chartAt H y₀).source)
    (hξ : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I M)) y) (h0 : ξ y = 0)
    (v : TangentSpace I y) :
    mvfderiv I (fun x => (trivializationAt E (TangentSpace I) y₀ ⟨x, ξ x⟩).2) y v =
      (trivializationAt E (TangentSpace I) y₀ ⟨y, fieldDeriv I ξ y v⟩).2 := by
  have h1 : ∀ x ∈ (chartAt H y₀).source, ∀ w : TangentSpace I x,
      (trivializationAt E (TangentSpace I) y₀ ⟨x, w⟩).2 = mvfderiv I (extChartAt I y₀) x w :=
    fun x hx w => by
      have h2 := DFunLike.congr_fun
        (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I) hx) w
      have h3 := congrFun ((trivializationAt E (TangentSpace I) y₀).coe_linearMapAt_of_mem (R := ℝ)
        (by simpa using hx : x ∈ (trivializationAt E (TangentSpace I) y₀).baseSet)) w
      exact h3.symm.trans (h2.trans (mvfderiv_apply_eq_mfderiv_apply _ _ _).symm)
  have hk : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I y₀) y := contMDiffAt_extChartAt' hy
  rw [Filter.EventuallyEq.mvfderiv_eq (f := fun x => mvfderiv I (extChartAt I y₀) x (ξ x))
    (Filter.eventually_of_mem ((chartAt H y₀).open_source.mem_nhds hy) fun x hx => h1 x hx _),
    mvfderiv_directional hk hξ h0, h1 y hy]

section Involution

variable [I.Boundaryless] [FiniteDimensional ℝ E] {T : M → M}

/-- **Functions that vanish on the fixed set** have the derivative zero on its tangent space. -/
theorem mvfderiv_eq_zero_of_fixed (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) {y : M}
    (hy : T y = y) {g : M → V} (hg : MDifferentiableAt I 𝓘(ℝ, V) g y)
    (h0 : ∀ᶠ x in 𝓝 y, T x = x → g x = 0) {v : TangentSpace I y}
    (hv : (mfderiv I I T y v : E) = v) : mvfderiv I g y v = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨e, he, he0, hes, het, heT, hed⟩ := exists_linearizing_chart hT hsm hy
  have h1 : (0 : E) ∈ e.target := he0 ▸ e.map_source he
  have h2 : e.symm 0 = y := by rw [← he0, e.left_inv he]
  let G : E → V := g ∘ e.symm
  let v' : E := v
  have hes' : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm 0 := het.contMDiffAt (e.open_target.mem_nhds h1)
  have hG : DifferentiableAt ℝ G 0 := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (0 : E) (g := g) ?_
      (hes'.mdifferentiableAt (by simp)))
    rwa [h2]
  have hG' : g =ᶠ[𝓝 y] G ∘ e := by
    filter_upwards [e.open_source.mem_nhds he] with x hx
    exact (congrArg g (e.left_inv hx)).symm
  have h3 : fderiv ℝ G 0 v' = 0 := by
    have h4 : HasDerivAt (fun t : ℝ => G (t • v')) (fderiv ℝ G 0 v') 0 := by
      have h5 : HasDerivAt (fun t : ℝ => t • v') v' 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v'
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := G) ?_ h5
      rw [zero_smul]
      exact hG.hasFDerivAt
    have h6 : Tendsto (fun t : ℝ => t • v') (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • v' := by fun_prop
      simpa using this.tendsto 0
    refine h4.unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq ?_)
    have h7 : Tendsto e.symm (𝓝 0) (𝓝 y) := by
      have := hes'.continuousAt.tendsto
      rwa [h2] at this
    filter_upwards [h6.eventually (h7.eventually h0),
      h6.eventually (e.open_target.mem_nhds h1)] with t h8 h9
    refine h8 ?_
    obtain ⟨h10, h11⟩ := heT _ (e.map_target h9)
    refine e.injOn h10 (e.map_target h9) (h11.trans ?_)
    rw [e.right_inv h9]
    exact (map_smul (mfderiv I I T y) t v).trans (congrArg (t • ·) hv)
  rw [hG'.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt (by rwa [he0])
    hed.mdifferentiableAt, he0, mvfderiv_apply_eq_mfderiv_apply, hed.mfderiv]
  exact h3

/-- **The derivative of a normal field along the fixed set**: at a zero `y` the derivative maps the
tangent space of the fixed set to its normal space. -/
theorem mfderiv_fieldDeriv (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T)
    (hξ : IsNormalField I T ξ) {y : M} (hy : y ∈ zeroSet I T ξ) {v : TangentSpace I y}
    (hv : (mfderiv I I T y v : E) = v) :
    (mfderiv I I T y (fieldDeriv I ξ y v) : E) = -(fieldDeriv I ξ y v : E) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨e, he, -, hes, -, heT, hed⟩ := exists_linearizing_chart hT hsm hy.1
  let L : E →L[ℝ] E := mfderiv I I T y
  have hesm : ContMDiffAt I 𝓘(ℝ, E) ∞ e y := hes.contMDiffAt (e.open_source.mem_nhds he)
  let u : M → E := fun x => mvfderiv I e x (ξ x)
  have hu : MDifferentiableAt I 𝓘(ℝ, E) u y :=
    (hesm.mvfderiv (hξ.contMDiff y) (by simp)).mdifferentiableAt (by simp)
  have hLu : MDifferentiableAt I 𝓘(ℝ, E) (L ∘ u) y := L.mdifferentiableAt.comp y hu
  have h1 : ∀ᶠ x in 𝓝 y, T x = x → (L ∘ u + u) x = 0 := by
    filter_upwards [e.open_source.mem_nhds he] with x hx hTx
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) e x :=
      (hes.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h3 : e ∘ T =ᶠ[𝓝 x] L ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact (heT z hz).2
    have h4 := DFunLike.congr_fun h3.mvfderiv_eq (ξ x)
    rw [L.mvfderiv_comp_apply h2, mvfderiv_comp_apply x (by rwa [hTx])
      (hsm.mdifferentiableAt (by simp))] at h4
    have h5 : mvfderiv I e (T x) (mfderiv I I T x (ξ x)) = -u x := by
      have h6 : ∀ z, z = x → ∀ w : E, mvfderiv I e z w = mvfderiv I e x w := by
        rintro z rfl w
        rfl
      refine (h6 _ hTx _).trans ((congrArg (mvfderiv I e x) (hξ.normal x hTx)).trans ?_)
      exact map_neg (mvfderiv I e x) (ξ x)
    change L (u x) + u x = 0
    rw [← h4, h5, neg_add_cancel]
  have h2 := mvfderiv_eq_zero_of_fixed hT hsm hy.1 (hLu.add hu) h1 hv
  have h3 : ∀ w : TangentSpace I y, mvfderiv I e y w = w := fun w => by
    rw [mvfderiv_apply_eq_mfderiv_apply, hed.mfderiv]
    rfl
  have h4 := mvfderiv_directional hesm (hξ.contMDiff y) hy.2 v
  rw [h3] at h4
  rw [mvfderiv_add hLu hu] at h2
  have h5 : L (mvfderiv I u y v) + mvfderiv I u y v = 0 := by
    rw [← L.mvfderiv_comp_apply hu]
    exact h2
  have h6 : mvfderiv I u y v = fieldDeriv I ξ y v := h4
  rw [h6] at h5
  exact eq_neg_of_add_eq_zero_left h5

end Involution

end TopComb.NormalFieldCuts

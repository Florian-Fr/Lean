module

public import TopComb.Smooth.HaarAverage
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Geometry.Lie.Basic

/-!
# Integration of isotopies

Let a compact Lie group `G` act smoothly on a boundaryless manifold `M`, and let
`F : ℝ × M → M` be a smooth motion of `M` through diffeomorphisms `F_t`, with smooth inverses,
starting at the identity. If `F` is equivariant outside a compact set `K` (that is, every
`x ∉ K` satisfies `F(t, g x) = g F(t, x)` for all `t` and `g`), then there is an equivariant
diffeotopy `Ψ` of `M` which agrees with `F` at every point `x` of the subspace of equivariance
`F^G = {x | F(t, g x) = g F(t, x) for all t, g}`, and which is stationary on every time interval
on which `F` is (`TopComb.exists_equivariant_diffeotopy_of_real`). This is the construction of
G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Section VI.3
(Theorem VI.3.1, p. 313).

The proof is the book's, organized so that no completeness argument for the averaged field is
needed. The velocity field `X t y = ∂_s F(s, F_t⁻¹ y)|_{s = t}` of the motion
(`TopComb.isotopyVelocity`) is averaged over `G` with its Haar measure, giving an invariant
time-dependent vector field `Y` (`TopComb.averageVectorField`). Along the motion of a point of
`F^G` the two fields agree. The difference `Y - X`, pulled back by `F_t`, is a time-dependent field
`W` which vanishes outside `K`, so its time-dependent flow `χ` is defined for all times. The motion
`Ψ_t = F_t ∘ χ_t` solves the equation of `Y`, and so does `t ↦ g Ψ_t(x)` by invariance of
`Y`; by uniqueness of solutions, `Ψ` is equivariant. At a point of `F^G` the field `W` vanishes,
so `Ψ_t = F_t` there.

* `TopComb.diffeotopyOfReal`: the diffeotopy given by a smooth motion on `ℝ × M` with smooth
  inverses, starting at the identity.
* `TopComb.isotopyVelocity`: the velocity field of a motion.
* `TopComb.exists_equivariant_diffeotopy_of_real`: the integration of isotopies, for motions on
  `ℝ × M`.
* `TopComb.exists_equivariant_diffeotopy`: the integration of isotopies, for diffeotopies which are
  independent of `t` near `0` and near `1`, as in Bredon's definition of an isotopy (Section VI.3).
  Such a diffeotopy extends to `ℝ × M` through the projection of `ℝ` onto `[0, 1]`
  (`TopComb.contMDiff_comp_projIcc`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Bundle TauCeti
open scoped Topology ContDiff Manifold

namespace TopComb

section Sub

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The difference of two `C^n` fields of tangent vectors along the same map `b : P → M` is a
`C^n` field along `b`. -/
theorem contMDiff_totalSpace_sub {n : ℕ∞ω} {b : P → M} {v w : P → E}
    (hv : ContMDiff IP I.tangent n (fun p ↦ (⟨b p, v p⟩ : TangentBundle I M)))
    (hw : ContMDiff IP I.tangent n (fun p ↦ (⟨b p, w p⟩ : TangentBundle I M))) :
    ContMDiff IP I.tangent n (fun p ↦ (⟨b p, v p - w p⟩ : TangentBundle I M)) := by
  intro p₀
  have hb : ContMDiffAt IP I n b p₀ := (contMDiffAt_totalSpace_iff.1 (hv p₀)).1
  refine contMDiffAt_totalSpace_iff.2 ⟨hb, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (b p₀)
  refine ((contMDiffAt_totalSpace_iff.1 (hv p₀)).2.sub
    (contMDiffAt_totalSpace_iff.1 (hw p₀)).2).congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (b p₀)))] with p hp
  exact (e.continuousLinearEquivAt ℝ (b p) hp).map_sub (v p) (w p)

end Sub

section Motion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The diffeotopy of a motion on `ℝ × M`.** A smooth map `F : ℝ × M → M` with a smooth map
`Finv` inverting every time slice, `F(0, ·) = id`, restricts to a diffeotopy of `M` over the unit
interval. -/
def diffeotopyOfReal (F Finv : ℝ × M → M) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (hFinv : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Finv) (hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2)
    (hFF' : ∀ p : ℝ × M, F (p.1, Finv p) = p.2) (h0 : ∀ x, F (0, x) = x) :
    TauCeti.Diffeotopy I ∞ M := by
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : unitInterval ↦ (t : ℝ)) := contMDiff_subtypeVal_Icc
  exact
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := fun p ↦ (p.1, F ((p.1 : ℝ), p.2))
              invFun := fun p ↦ (p.1, Finv ((p.1 : ℝ), p.2))
              left_inv := fun p ↦ Prod.ext rfl (hFF ((p.1 : ℝ), p.2))
              right_inv := fun p ↦ Prod.ext rfl (hFF' ((p.1 : ℝ), p.2)) }
          contMDiff_toFun := contMDiff_fst.prodMk (hF.comp
            ((ht.comp contMDiff_fst).prodMk contMDiff_snd))
          contMDiff_invFun := contMDiff_fst.prodMk (hFinv.comp
            ((ht.comp contMDiff_fst).prodMk contMDiff_snd)) }
      fst_apply := fun _ ↦ rfl
      snd_apply_zero' := fun x ↦ h0 x }

@[simp]
theorem diffeotopyOfReal_apply {F Finv : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (hFinv : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Finv) (hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2)
    (hFF' : ∀ p : ℝ × M, F (p.1, Finv p) = p.2) (h0 : ∀ x, F (0, x) = x)
    (p : unitInterval × M) :
    diffeotopyOfReal F Finv hF hFinv hFF hFF' h0 p = F ((p.1 : ℝ), p.2) :=
  rfl

variable (I) in
/-- **The velocity field of a motion.** For a motion `F : ℝ × M → M` with inverses `Finv` of its
time slices, the time-dependent vector field `X t y = ∂_s F(s, F_t⁻¹ y)|_{s = t}`, read in the
model space. -/
def isotopyVelocity (F Finv : ℝ × M → M) (t : ℝ) (y : M) : TangentSpace I y :=
  (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ F (s, Finv (t, y))) t 1 : E)

variable [IsManifold I ∞ M] {F Finv : ℝ × M → M}

omit [IsManifold I ∞ M] in
/-- The velocity of the motion at the point `F(t, x)` is the velocity of the curve
`s ↦ F(s, x)` at `s = t`. -/
theorem isotopyVelocity_apply (hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2) (t : ℝ) (x : M) :
    (isotopyVelocity I F Finv t (F (t, x)) : E) = mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ F (s, x)) t 1 := by
  simp only [isotopyVelocity]
  rw [hFF (t, x)]

/-- The velocity field of a smooth motion with smooth inverses is a smooth time-dependent vector
field. -/
theorem contMDiff_isotopyVelocity (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (hFinv : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Finv) (hFF' : ∀ p : ℝ × M, F (p.1, Finv p) = p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, isotopyVelocity I F Finv p.1 p.2⟩ : TangentBundle I M)) := by
  have hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ (uncurry fun (z : M) (s : ℝ) ↦ F (s, z)) :=
    hF.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hT := hf.contMDiff_tangentMap_family (n := ∞) (by simp)
  have hclock : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ ↦ (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  refine (hT.comp (hFinv.prodMk (hclock.comp contMDiff_fst))).congr fun p ↦ ?_
  exact (tangentBundle_mk_congr (hFF' p) _).symm

omit [IsManifold I ∞ M] in
/-- The curves `s ↦ F(s, x)` of a smooth motion are integral curves of its velocity field. -/
theorem hasMFDerivAt_isotopyVelocity (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2) (t : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ F (s, x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (isotopyVelocity I F Finv t (F (t, x)))) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F (s, x)) t :=
    ((hF.comp (contMDiff_id.prodMk (contMDiff_const (c := x)))) t).mdifferentiableAt (by simp)
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (isotopyVelocity I F Finv t (F (t, x))) =
      mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ F (s, x)) t := by
    refine ContinuousLinearMap.ext_ring (R₁ := ℝ) ?_
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
      isotopyVelocity_apply hFF]
    rfl
  rw [heq]
  exact hd.hasMFDerivAt

end Motion

section Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [MulAction G M] [ContMDiffSMul J I ∞ G M]

omit [LieGroup J ∞ G] in
include J in
/-- The differential of `a⁻¹ •` at `a y` inverts the differential of `a •` at `y`. -/
theorem mfderiv_inv_smul_apply_mfderiv_smul (a : G) (y : M) (v : E) :
    (mfderiv I I (fun z : M ↦ a⁻¹ • z) (a • y) (mfderiv I I (fun z : M ↦ a • z) y v) : E) = v := by
  have hsm : ∀ (c : G) (z : M), MDifferentiableAt I I (fun w : M ↦ c • w) z := fun c z ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (n := ∞) c) z).mdifferentiableAt (by simp)
  have hid : (fun z : M ↦ a⁻¹ • z) ∘ (fun z : M ↦ a • z) = id := funext (inv_smul_smul a)
  refine (mfderiv_comp_apply y (hsm a⁻¹ (a • y)) (hsm a y) v).symm.trans ?_
  refine (mfderiv_apply_congr_map (I := I) (I' := I) hid y v).trans ?_
  rw [mfderiv_id]
  rfl

variable {F Finv : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
  (hFinv : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Finv) (hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2)
  (hFF' : ∀ p : ℝ × M, F (p.1, Finv p) = p.2)

include hF hFinv hFF' in
/-- The differential of `F_t` at `F_t⁻¹ y` inverts the differential of `F_t⁻¹` at `y`. -/
theorem mfderiv_motion_apply_mfderiv_inverse (t : ℝ) (y : M) (v : E) :
    (mfderiv I I (fun z ↦ F (t, z)) (Finv (t, y)) (mfderiv I I (fun z ↦ Finv (t, z)) y v) : E) =
      v := by
  have hd : ∀ {f : ℝ × M → M}, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ f → ∀ z,
      MDifferentiableAt I I (fun w ↦ f (t, w)) z := fun hf z ↦
    ((hf.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)) z).mdifferentiableAt (by simp)
  have hid : (fun z ↦ F (t, z)) ∘ (fun z ↦ Finv (t, z)) = id := funext fun z ↦ hFF' (t, z)
  refine (mfderiv_comp_apply y (hd hF _) (hd hFinv y) v).symm.trans ?_
  refine (mfderiv_apply_congr_map (I := I) (I' := I) hid y v).trans ?_
  rw [mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

variable (I G) in
/-- The Haar average of the velocity field of a motion: the time-dependent vector field
`Y t = ∫ d(a⁻¹) X_t(a ·) da` of Bredon's proof of Theorem VI.3.1. -/
def averagedIsotopyVelocity (F Finv : ℝ × M → M) (t : ℝ) : (x : M) → TangentSpace I x :=
  averageVectorField I (TauCeti.haarProb G) (isotopyVelocity I F Finv t)

variable (I G) in
/-- The correction field `W t x = d(F_t)⁻¹ (Y t - X t)(F_t x)`, whose flow `χ` makes
`F_t ∘ χ_t` an integral curve of the averaged field `Y`. -/
def isotopyCorrection (F Finv : ℝ × M → M) (t : ℝ) (x : M) : TangentSpace I x :=
  (mfderiv I I (fun y ↦ Finv (t, y)) (F (t, x))
    (averagedIsotopyVelocity I G F Finv t (F (t, x)) - isotopyVelocity I F Finv t (F (t, x))) : E)

omit [FiniteDimensional ℝ E] [T2Space M] in
include J hF hFinv hFF' in
/-- The averaged velocity field is a smooth time-dependent vector field. -/
theorem contMDiff_averagedIsotopyVelocity :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞ (fun p : ℝ × M ↦
      (⟨p.2, averagedIsotopyVelocity I G F Finv p.1 p.2⟩ : TangentBundle I M)) :=
  contMDiff_averageVectorField_family (J := J) (contMDiff_isotopyVelocity hF hFinv hFF')

omit [LieGroup J ∞ G] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [T2Space G] in
include J hF hFF in
/-- Along the motion of a point of the subspace of equivariance, the averaged velocity is the
velocity. -/
theorem averagedIsotopyVelocity_eq {x : M} (hx : ∀ (s : ℝ) (g : G), F (s, g • x) = g • F (s, x))
    (t : ℝ) :
    (averagedIsotopyVelocity I G F Finv t (F (t, x)) : E) =
      isotopyVelocity I F Finv t (F (t, x)) := by
  have hsm : ∀ (c : G) (z : M), MDifferentiableAt I I (fun w : M ↦ c • w) z := fun c z ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (n := ∞) c) z).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F (s, x)) t :=
    ((hF.comp (contMDiff_id.prodMk (contMDiff_const (c := x)))) t).mdifferentiableAt (by simp)
  refine averageVectorField_eq_of_forall _ fun a ↦ ?_
  have hcurve : (fun s ↦ F (s, a • x)) = (fun y : M ↦ a • y) ∘ (fun s ↦ F (s, x)) :=
    funext fun s ↦ hx s a
  -- The velocity at `a • F(t, x) = F(t, a • x)` is the image of the velocity at `F(t, x)`.
  have h1 : (isotopyVelocity I F Finv t (a • F (t, x)) : E) =
      mfderiv I I (fun y : M ↦ a • y) (F (t, x)) (isotopyVelocity I F Finv t (F (t, x))) := by
    rw [← hx t a, isotopyVelocity_apply hFF, isotopyVelocity_apply hFF]
    refine (mfderiv_apply_congr_map (I := 𝓘(ℝ, ℝ)) (I' := I) hcurve t 1).trans ?_
    exact mfderiv_comp_apply t (hsm a _) hcd 1
  show (mfderiv I I (fun y : M ↦ a⁻¹ • y) (a • F (t, x))
    (isotopyVelocity I F Finv t (a • F (t, x))) : E) = isotopyVelocity I F Finv t (F (t, x))
  rw [h1]
  exact mfderiv_inv_smul_apply_mfderiv_smul (J := J) a _ _

omit [FiniteDimensional ℝ E] [T2Space M] in
include J hF hFinv hFF hFF' in
/-- The correction field is a smooth time-dependent vector field. -/
theorem contMDiff_isotopyCorrection :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞ (fun p : ℝ × M ↦
      (⟨p.2, isotopyCorrection I G F Finv p.1 p.2⟩ : TangentBundle I M)) := by
  have hpF : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ℝ × M ↦ (p.1, F p)) :=
    contMDiff_fst.prodMk hF
  -- The field `Y - X` along the motion `(t, x) ↦ F(t, x)`.
  have hYX := contMDiff_totalSpace_sub
    ((contMDiff_averagedIsotopyVelocity (G := G) (J := J) hF hFinv hFF').comp hpF)
    ((contMDiff_isotopyVelocity hF hFinv hFF').comp hpF)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry fun (t : ℝ) (y : M) ↦ Finv (t, y)) := hFinv
  have hT := hf.contMDiff_tangentMap_family (n := ∞) (by simp)
  refine (hT.comp (contMDiff_fst.prodMk hYX)).congr fun p ↦ ?_
  exact (tangentBundle_mk_congr (hFF p) _).symm

omit [LieGroup J ∞ G] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [T2Space G] in
include J hF hFF in
/-- The correction field vanishes at the points of the subspace of equivariance. -/
theorem isotopyCorrection_eq_zero {x : M}
    (hx : ∀ (s : ℝ) (g : G), F (s, g • x) = g • F (s, x)) (t : ℝ) :
    isotopyCorrection I G F Finv t x = 0 := by
  simp only [isotopyCorrection]
  rw [averagedIsotopyVelocity_eq (J := J) hF hFF hx t, sub_self, map_zero]
  rfl

omit [LieGroup J ∞ G] [ContMDiffSMul J I ∞ G M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [T2Space G] in
/-- On a time interval on which the motion is stationary, the correction field vanishes. -/
theorem isotopyCorrection_eq_zero_of_stationary {a b c : ℝ}
    (hst : ∀ u ∈ Ioo a b, ∀ x, F (u, x) = F (c, x)) {u : ℝ} (hu : u ∈ Ioo a b) (x : M) :
    isotopyCorrection I G F Finv u x = 0 := by
  have hX : ∀ y, isotopyVelocity I F Finv u y = 0 := by
    intro y
    have hev : (fun s ↦ F (s, Finv (u, y))) =ᶠ[𝓝 u] fun _ ↦ F (c, Finv (u, y)) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun s hs ↦ hst s hs _
    simp only [isotopyVelocity]
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl
  have hY : ∀ y, averagedIsotopyVelocity I G F Finv u y = 0 := by
    intro y
    simp only [averagedIsotopyVelocity, averageVectorField, averageVectorFieldIntegrand, hX,
      map_zero]
    exact integral_zero G E
  simp only [isotopyCorrection, hX, hY, sub_self, map_zero]
  rfl

omit [FiniteDimensional ℝ E] in
include J hF hFinv hFF hFF' in
/-- **The corrected motion solves the averaged equation.** If the correction field `W` has a
complete suspension, the curve `t ↦ F(t, χ_t x)`, where `χ` is the time-dependent flow of `W` from
time `0`, is an integral curve of the averaged velocity field. -/
theorem hasMFDerivAt_motion_correctionFlow
    (hc : IsCompleteVectorField (timeDependentSuspensionField (isotopyCorrection I G F Finv)))
    (x : M) (u : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s ↦ F (s, timeDependentFlowOf (isotopyCorrection I G F Finv) 0 s x)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (averagedIsotopyVelocity I G F Finv u
        (F (u, timeDependentFlowOf (isotopyCorrection I G F Finv) 0 u x)))) := by
  set W := isotopyCorrection I G F Finv
  set z := timeDependentFlowOf W 0 u x
  have hW1 := (contMDiff_isotopyCorrection (G := G) (J := J) hF hFinv hFF hFF').of_le
    (m := 1) (by simp)
  have hχ := hasMFDerivAt_timeDependentFlowOf hW1
    (show ((0, u), x) ∈ timeDependentFlowDomain W by
      rw [timeDependentFlowDomain_eq_univ hc]; trivial)
  have hcurve := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) u).prodMk hχ
  have hFd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I F (u, z) :=
    (hF (u, z)).mdifferentiableAt (by simp)
  have h2 : (mfderiv I I (fun y ↦ F (u, y)) z (W u z) : E) =
      averagedIsotopyVelocity I G F Finv u (F (u, z)) - isotopyVelocity I F Finv u (F (u, z)) :=
    (mfderiv_apply_congr_point (fun y ↦ F (u, y)) (hFF (u, z)).symm _).trans
      (mfderiv_motion_apply_mfderiv_inverse hF hFinv hFF' u (F (u, z)) _)
  -- The velocity `(1, W u z)` of the curve `s ↦ (s, χ_s x)`.
  set L : ℝ →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from W u z)) with hL
  have key : (mfderiv (𝓘(ℝ, ℝ).prod I) I F (u, z) (L 1) : E) =
      averagedIsotopyVelocity I G F Finv u (F (u, z)) := by
    refine (mfderiv_prod_eq_add_apply hFd (v := L 1)).trans ?_
    change (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ F (s, z)) u 1 : E) +
      mfderiv I I (fun y ↦ F (u, y)) z ((1 : ℝ) • W u z) = _
    rw [one_smul, ← isotopyVelocity_apply hFF, h2, add_sub_cancel]
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (averagedIsotopyVelocity I G F Finv u (F (u, z))) =
      (mfderiv (𝓘(ℝ, ℝ).prod I) I F (u, z)).comp L := by
    refine ContinuousLinearMap.ext_ring (R₁ := ℝ) ?_
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, ← key]
    rfl
  rw [heq]
  exact hFd.hasMFDerivAt.comp u hcurve

omit [FiniteDimensional ℝ E] in
include J hF hFinv hFF hFF' in
/-- **The corrected motion is equivariant.** If the correction field has a complete suspension,
the motion `(t, x) ↦ F(t, χ_t x)` commutes with the action of `G`. -/
theorem motion_correctionFlow_smul
    (hc : IsCompleteVectorField (timeDependentSuspensionField (isotopyCorrection I G F Finv)))
    (h0 : ∀ x, F (0, x) = x) (g : G) (x : M) (t : ℝ) :
    F (t, timeDependentFlowOf (isotopyCorrection I G F Finv) 0 t (g • x)) =
      g • F (t, timeDependentFlowOf (isotopyCorrection I G F Finv) 0 t x) := by
  set W := isotopyCorrection I G F Finv
  have hY1 := (contMDiff_averagedIsotopyVelocity (G := G) (J := J) hF hFinv hFF').of_le
    (m := 1) (by simp)
  have hsm : ∀ (c : G) (z : M), MDifferentiableAt I I (fun w : M ↦ c • w) z := fun c z ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (n := ∞) c) z).mdifferentiableAt (by simp)
  have hγ₁ : ∀ u ∈ Ioo (-(|t| + 1)) (|t| + 1), HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s ↦ g • F (s, timeDependentFlowOf W 0 s x)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (averagedIsotopyVelocity I G F Finv u
        (g • F (u, timeDependentFlowOf W 0 u x)))) := by
    intro u _
    set p := F (u, timeDependentFlowOf W 0 u x)
    have hcomp := (hsm g p).hasMFDerivAt.comp u
      (hasMFDerivAt_motion_correctionFlow (J := J) hF hFinv hFF hFF' hc x u)
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (averagedIsotopyVelocity I G F Finv u (g • p)) =
        (mfderiv I I (fun w : M ↦ g • w) p).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (averagedIsotopyVelocity I G F Finv u p)) := by
      refine ContinuousLinearMap.ext_ring (R₁ := ℝ) ?_
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        one_smul]
      exact (mfderiv_smul_averageVectorField (J := J) (TauCeti.haarProb G)
        (isotopyVelocity I F Finv u) g p).symm
    rw [heq]
    exact hcomp
  have hγ₂ : ∀ u ∈ Ioo (-(|t| + 1)) (|t| + 1), HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s ↦ F (s, timeDependentFlowOf W 0 s (g • x))) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (averagedIsotopyVelocity I G F Finv u
        (F (u, timeDependentFlowOf W 0 u (g • x))))) := fun u _ ↦
    hasMFDerivAt_motion_correctionFlow (J := J) hF hFinv hFF hFF' hc (g • x) u
  have h0m : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
  have htm : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have e1 := timeDependentFlowOf_eq_of_hasMFDerivAt hY1 hγ₁ h0m htm
  have e2 := timeDependentFlowOf_eq_of_hasMFDerivAt hY1 hγ₂ h0m htm
  simp only [timeDependentFlowOf_self, h0] at e1 e2
  exact e2.symm.trans e1

end Equivariant

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Extension of a motion which is stationary near the ends.** A smooth map
`f : [0, 1] × M → N` which is independent of `t` for `t < ε` and for `t > 1 - ε` extends to the
smooth map `(t, x) ↦ f(proj t, x)` on `ℝ × M`, where `proj` is the projection of `ℝ` onto
`[0, 1]`. -/
theorem contMDiff_comp_projIcc {f : unitInterval × M → N}
    (hf : ContMDiff ((𝓡∂ 1).prod I) I' ∞ f) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t : unitInterval, (t : ℝ) < ε → ∀ x, f (t, x) = f (0, x))
    (h1 : ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ x, f (t, x) = f (1, x)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞
      (fun p : ℝ × M ↦ f (projIcc 0 1 zero_le_one p.1, p.2)) := by
  rintro ⟨t, x⟩
  by_cases ht0 : t < ε
  · have hc : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ (fun p : ℝ × M ↦ f (0, p.2)) :=
      hf.comp (contMDiff_const.prodMk contMDiff_snd)
    refine (hc (t, x)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show (t, x) ∈ {p : ℝ × M | p.1 < ε} from ht0)] with p hp
    refine h0 _ ?_ p.2
    rw [coe_projIcc]
    exact max_lt hε ((min_le_right _ _).trans_lt hp)
  by_cases ht1 : 1 - ε < t
  · have hc : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ (fun p : ℝ × M ↦ f (1, p.2)) :=
      hf.comp (contMDiff_const.prodMk contMDiff_snd)
    refine (hc (t, x)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (t, x) ∈ {p : ℝ × M | 1 - ε < p.1} from ht1)] with p hp
    refine h1 _ ?_ p.2
    rw [coe_projIcc]
    exact (lt_min (by linarith) hp).trans_le (le_max_right _ _)
  have hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) t :=
    (contMDiffOn_projIcc t ⟨by linarith, by linarith⟩).contMDiffAt
      (Icc_mem_nhds (by linarith) (by linarith))
  exact (hf (projIcc 0 1 zero_le_one t, x)).comp (t, x)
    ((hp.comp (t, x) contMDiffAt_fst).prodMk contMDiffAt_snd)

end Extension

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul J I ∞ G M]

include J

/-- **Integration of isotopies.** Let a compact Lie group `G` act smoothly on a boundaryless
Hausdorff manifold `M`, and let `F : ℝ × M → M` be a smooth motion with `F(0, ·) = id`, whose time
slices have inverses given by a smooth map `Finv : ℝ × M → M`. Assume that `F` is equivariant
outside a compact set `K`: every `x ∉ K` satisfies `F(t, g x) = g F(t, x)` for all `t` and `g`.
Then there is an equivariant diffeotopy `Ψ` of `M` such that

* `Ψ(t, x) = F(t, x)` for every point `x` of the subspace of equivariance
  `{x | F(t, g x) = g F(t, x) for all t, g}`, and
* `Ψ` is stationary on every open time interval on which `F` is stationary.

This is the construction of Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.3.1 (p. 313), for motions given on all of `ℝ × M`. -/
theorem exists_equivariant_diffeotopy_of_real {F Finv : ℝ × M → M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F) (hFinv : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Finv)
    (hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2) (hFF' : ∀ p : ℝ × M, F (p.1, Finv p) = p.2)
    (h0 : ∀ x, F (0, x) = x) {K : Set M} (hK : IsCompact K)
    (hKe : ∀ x ∉ K, ∀ (t : ℝ) (g : G), F (t, g • x) = g • F (t, x)) :
    ∃ Ψ : Diffeotopy I ∞ M,
      (∀ (t : unitInterval) (g : G) (x : M), Ψ (t, g • x) = g • Ψ (t, x)) ∧
      (∀ x, (∀ (t : ℝ) (g : G), F (t, g • x) = g • F (t, x)) →
        ∀ t : unitInterval, Ψ (t, x) = F (t, x)) ∧
      (∀ a b c : ℝ, (∀ u ∈ Ioo a b, ∀ x, F (u, x) = F (c, x)) →
        ∀ t u : unitInterval, (t : ℝ) ∈ Ioo a b → (u : ℝ) ∈ Ioo a b →
          ∀ x, Ψ (t, x) = Ψ (u, x)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have : T2Space G := J.t2Space_of_lieGroup ∞
  borelize G
  set W := isotopyCorrection I G F Finv
  have hW := contMDiff_isotopyCorrection (G := G) (J := J) hF hFinv hFF hFF'
  have hW1 := hW.of_le (m := 1) (by simp)
  have hWK : ∀ u, ∀ y ∉ K, W u y = 0 := fun u y hy ↦
    isotopyCorrection_eq_zero (J := J) hF hFF (hKe y hy) u
  have hc := isCompleteVectorField_timeDependentSuspensionField hW1 hK hWK
  refine ⟨(timeDependentFlowDiffeotopy (n := ⊤) (by simp) hW hc).trans
    (diffeotopyOfReal F Finv hF hFinv hFF hFF' h0), ?_, ?_, ?_⟩
  · intro t g x
    simp only [Diffeotopy.trans_apply, timeDependentFlowDiffeotopy_apply, diffeotopyOfReal_apply]
    exact motion_correctionFlow_smul (J := J) hF hFinv hFF hFF' hc h0 g x t
  · intro x hx t
    simp only [Diffeotopy.trans_apply, timeDependentFlowDiffeotopy_apply, diffeotopyOfReal_apply]
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero hW1
      (fun u ↦ isotopyCorrection_eq_zero (J := J) hF hFF hx u)]
  · intro a b c hst t u ht hu x
    simp only [Diffeotopy.trans_apply, timeDependentFlowDiffeotopy_apply, diffeotopyOfReal_apply]
    have hfix : ∀ y, timeDependentFlowOf W u t y = y := fun y ↦
      timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero hW1 u t fun v hv ↦
        isotopyCorrection_eq_zero_of_stationary hst (ordConnected_Ioo.uIcc_subset hu ht hv) y
    rw [← timeDependentFlowOf_trans hc hW1 0 u t x, hfix, hst t ht, hst u hu]

/-- **Integration of isotopies.** Let a compact Lie group `G` act smoothly on a boundaryless
Hausdorff manifold `M`, and let `Φ` be a diffeotopy of `M` (so `Φ_0 = id`) which is independent of
`t` for `t < ε` and for `t > 1 - ε`. Assume that the complement of the subspace of equivariance
`Φ^G = {x | Φ_t(g x) = g Φ_t(x) for all t, g}` has compact closure. Then there is an equivariant
diffeotopy `Ψ` of `M` which coincides with `Φ` on `[0, 1] × Φ^G` and is independent of `t` for
`t < ε` and for `t > 1 - ε`. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.3.1 (p. 313), for isotopies starting at the identity. -/
theorem exists_equivariant_diffeotopy (Φ : Diffeotopy I ∞ M) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t : unitInterval, (t : ℝ) < ε → ∀ x, Φ (t, x) = x)
    (h1 : ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ x, Φ (t, x) = Φ (1, x))
    (hK : IsCompact (closure {x | ∀ (t : unitInterval) (g : G), Φ (t, g • x) = g • Φ (t, x)}ᶜ)) :
    ∃ Ψ : Diffeotopy I ∞ M,
      (∀ (t : unitInterval) (g : G) (x : M), Ψ (t, g • x) = g • Ψ (t, x)) ∧
      (∀ x ∈ {x | ∀ (t : unitInterval) (g : G), Φ (t, g • x) = g • Φ (t, x)},
        ∀ t : unitInterval, Ψ (t, x) = Φ (t, x)) ∧
      (∀ t : unitInterval, (t : ℝ) < ε → ∀ x, Ψ (t, x) = x) ∧
      (∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ x, Ψ (t, x) = Ψ (1, x)) := by
  set S := {x | ∀ (t : unitInterval) (g : G), Φ (t, g • x) = g • Φ (t, x)}
  set pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hsa : ∀ t x, Φ.symm (t, Φ (t, x)) = x := fun t x ↦ by
    rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
    exact Φ.symm_apply_apply (t, x)
  have has : ∀ t x, Φ (t, Φ.symm (t, x)) = x := fun t x ↦ by
    rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
    exact Φ.apply_symm_apply (t, x)
  have hΦ0 : ∀ t : unitInterval, (t : ℝ) < ε → ∀ x, Φ (t, x) = Φ (0, x) := fun t ht x ↦ by
    rw [h0 t ht, Φ.apply_zero]
  have hS0 : ∀ t : unitInterval, (t : ℝ) < ε → ∀ x, Φ.symm (t, x) = Φ.symm (0, x) :=
    fun t ht x ↦ by rw [Φ.symm.apply_zero, Φ.symm_apply_eq_self_iff, h0 t ht]
  have hS1 : ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ x, Φ.symm (t, x) = Φ.symm (1, x) :=
    fun t ht x ↦ by
      conv_rhs => rw [← has t x, h1 t ht]
      rw [hsa]
  have hF := contMDiff_comp_projIcc Φ.contMDiff hε hΦ0 h1
  have hFinv := contMDiff_comp_projIcc Φ.symm.contMDiff hε hS0 hS1
  have hF0 : ∀ x, Φ (pr 0, x) = x := fun x ↦ by
    rw [show pr 0 = 0 from projIcc_left _, Φ.apply_zero]
  have hKe : ∀ x ∉ closure Sᶜ, ∀ (t : ℝ) (g : G), Φ (pr t, g • x) = g • Φ (pr t, x) := by
    intro x hx t g
    have hxS : x ∈ S := by
      by_contra h
      exact hx (subset_closure h)
    exact hxS _ g
  obtain ⟨Ψ, hequi, hcoin, hstat⟩ := exists_equivariant_diffeotopy_of_real (J := J)
    (F := fun p ↦ Φ (pr p.1, p.2)) (Finv := fun p ↦ Φ.symm (pr p.1, p.2)) hF hFinv
    (fun p ↦ hsa _ _) (fun p ↦ has _ _) hF0 hK hKe
  refine ⟨Ψ, hequi, fun x hx t ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [hcoin x (fun s g ↦ hx _ g) t]
    simp only [pr, projIcc_val]
  · have hst : ∀ u ∈ Ioo (-1 : ℝ) ε, ∀ y, Φ (pr u, y) = Φ (pr 0, y) := fun u hu y ↦ by
      rw [hF0, h0]
      rw [coe_projIcc]
      exact max_lt hε ((min_le_right _ _).trans_lt hu.2)
    rw [hstat (-1) ε 0 hst t 0 ⟨by linarith [t.2.1], ht⟩ ⟨by norm_num, hε⟩ x, Ψ.apply_zero]
  · have hst : ∀ u ∈ Ioo (1 - ε) 2, ∀ y, Φ (pr u, y) = Φ (pr 1, y) := fun u hu y ↦ by
      rw [show pr 1 = 1 from projIcc_right _, h1]
      rw [coe_projIcc]
      exact (lt_min (by linarith) hu.1).trans_le (le_max_right _ _)
    exact hstat (1 - ε) 2 1 hst t 1 ⟨ht, by linarith [t.2.2]⟩
      ⟨by simp [hε], by norm_num⟩ x

end Main

end TopComb

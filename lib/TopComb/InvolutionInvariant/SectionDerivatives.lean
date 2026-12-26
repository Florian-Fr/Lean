module

public import TopComb.InvolutionInvariant.NormalFrames
public import TopComb.InvolutionInvariant.NormalCoordinates

@[expose] public section

/-!
# The derivative of the section of a normal field in coordinates

The section `S` of `ν ⊕ ν ⊕ η` over a neighbourhood of `θ(X)` that is given by a normal field `ξ`
has at a zero `y` the derivative `(D_y ξ(u₊), u₋, w)`, where `u₊ + u₋` is the decomposition of the
tangent part and `w` the normal part of a vector of `V`. In a frame of `ν_y` this is the derivative
of the normal coordinates at `y` (`TopComb.InvolutionInvariant.fderiv_normalSection_coord`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.NormalFieldCuts TopComb.OddFunctionTubes
open scoped InnerProductSpace

namespace TopComb.InvolutionInvariant

variable {E H X V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X} {η : ∀ x : X, TangentSpace I x}

omit [IsManifold I ∞ X] [FiniteDimensional ℝ V] in
/-- The derivative of `g ∘ r` depends only on the tangent part. -/
theorem fderiv_comp_fderiv_retr (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {g : X → V'} (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) (x : X) (a : V) :
    fderiv ℝ (g ∘ r) (θ x) (fderiv ℝ (θ ∘ r) (θ x) a) = fderiv ℝ (g ∘ r) (θ x) a := by
  have h : fderiv ℝ (g ∘ r) (θ x) (a - fderiv ℝ (θ ∘ r) (θ x) a) = 0 := by
    refine hr.fderiv_comp_normal hg fun u ↦ ?_
    rw [← hr.fderiv_retr_mvfderiv hθ x u, ← hr.inner_fderiv hθ, map_sub, hr.fderiv_retr_idem hθ,
      sub_self, inner_zero_left]
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The derivative of `r` gives the tangent part. -/
theorem mvfderiv_mfderiv_retr (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (x : X) (a : V) :
    mvfderiv I θ x (mfderiv 𝓘(ℝ, V) I r (θ x) a : E) = fderiv ℝ (θ ∘ r) (θ x) a := by
  have h := mfderiv_comp_apply_of_eq (θ x) ((hθ x).mdifferentiableAt (n := ∞) (by simp))
    ((hr.contMDiffAt (hr.apply_mem x)).mdifferentiableAt (n := ∞) (by simp)) (hr.retr_apply x) a
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- **The derivative of the section** of a normal field at a fixed point. -/
theorem fderiv_normalSection (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθT : ∀ x, θ (T x) = σ (θ x)) (hη : IsNormalField I T η) {x : X}
    (hx : T x = x) (a : V) : fderiv ℝ (normalSection I σ θ r η) (θ x) a =
      (fderiv ℝ ((fun x ↦ mvfderiv I θ x (η x)) ∘ r) (θ x) (average σ a),
        normalProj σ (θ ∘ r) (θ x)
          (fderiv ℝ (θ ∘ r) (θ x) a - fderiv ℝ (θ ∘ r) (θ x) (average σ a)),
        a - fderiv ℝ (θ ∘ r) (θ x) a) := by
  let s : X → V := fun x ↦ mvfderiv I θ x (η x)
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ s := hθ.mvfderiv hη.contMDiff (by simp)
  have hσx : average σ (θ x) = θ x := average_of_eq (by rw [← hθT, hx])
  have hxO := hr.apply_mem x
  have hbase : r (average σ (θ x)) = x := by rw [hσx, hr.retr_apply]
  -- maps composed with the average
  have h₁ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : V → V'}
      (hg : DifferentiableAt ℝ g (θ x)) :
      HasFDerivAt (fun v ↦ g (average σ v)) ((fderiv ℝ g (θ x)) ∘L average σ) (θ x) := by
    have h : HasFDerivAt g (fderiv ℝ g (θ x)) (average σ (θ x)) := by
      rw [hσx]
      exact hg.hasFDerivAt
    exact h.comp (θ x) (average σ).hasFDerivAt
  have hR := (hr.contDiffAt_retr hθ hxO).differentiableAt (by simp)
  have hRθ : (θ ∘ r) (average σ (θ x)) = θ x := congrArg θ hbase
  have hR₀ : (θ ∘ r) (θ x) = θ x := congrArg θ (hr.retr_apply x)
  have hB := h₁ hR
  have hB' : DifferentiableAt ℝ (fun v ↦ (θ ∘ r) (average σ v)) (θ x) := hB.differentiableAt
  have hN : DifferentiableAt ℝ (fun v ↦ normalProj σ (θ ∘ r) ((θ ∘ r) (average σ v))) (θ x) :=
    DifferentiableAt.comp (g := normalProj σ (θ ∘ r)) (θ x) (by
      rw [hRθ]
      exact (contDiffAt_normalProj σ (hr.contDiffAt_retr hθ hxO)).differentiableAt (by simp)) hB'
  have hD : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (θ ∘ r) ((θ ∘ r) (average σ v))) (θ x) :=
    DifferentiableAt.comp (g := fderiv ℝ (θ ∘ r)) (θ x) (by
      rw [hRθ]
      exact ((hr.contDiffAt_retr hθ hxO).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)) hB'
  have h₂ := (hasFDerivAt_id (θ x)).sub hR.hasFDerivAt
  have hS : HasFDerivAt (normalSection I σ θ r η) _ (θ x) :=
    (h₁ ((hr.contDiffAt_comp hs hxO).differentiableAt (by simp))).prodMk
      ((hN.hasFDerivAt.clm_apply (hR.hasFDerivAt.sub hB)).prodMk
        (h₂.sub (hD.hasFDerivAt.clm_apply h₂)))
  rw [hS.fderiv]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (normalProj σ (θ ∘ r) ((θ ∘ r) (average σ (θ x))))
      (fderiv ℝ (θ ∘ r) (θ x) a - fderiv ℝ (θ ∘ r) (θ x) (average σ a)) +
        (fderiv ℝ (fun v ↦ normalProj σ (θ ∘ r) ((θ ∘ r) (average σ v))) (θ x) a)
          ((θ ∘ r) (θ x) - (θ ∘ r) (average σ (θ x))) = _
    rw [hRθ, hR₀, sub_self, map_zero, add_zero]
  · change (a - fderiv ℝ (θ ∘ r) (θ x) a) - ((fderiv ℝ (θ ∘ r) ((θ ∘ r) (average σ (θ x))))
      (a - fderiv ℝ (θ ∘ r) (θ x) a) +
        (fderiv ℝ (fun v ↦ fderiv ℝ (θ ∘ r) ((θ ∘ r) (average σ v))) (θ x) a)
          (θ x - (θ ∘ r) (θ x))) = _
    rw [hRθ, hR₀, sub_self, map_zero, add_zero, map_sub, hr.fderiv_retr_idem hθ, sub_self,
      sub_zero]

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

omit [FiniteDimensional ℝ V] in
/-- **The derivative of the section in coordinates.** Let `c` be a map with the derivative of normal
coordinates for the frame `j` of `ν_x`, and `k` a frame of the image of `ν_x` with `k ∘ j = dθ_x` on
`ν_x` and `k ∘ p = N`. Then the first two components of the section have in the frame `k` the
derivative of `c ∘ r`. -/
theorem fderiv_normalSection_coord (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv I θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff I I ∞ T)
    (hη : IsNormalField I T η) {x : X} (hx : x ∈ zeroSet I T η) {k : R →L[ℝ] V} (hk : Injective k)
    {p : V →L[ℝ] R} (hp : ∀ v, k (p v) = normalProj σ (θ ∘ r) (θ x) v) {j : E →L[ℝ] R}
    (hj : ∀ v : E, (mfderiv I I T x v : E) = -v → k (j v) = mvfderiv I θ x v)
    {c : E →L[ℝ] R × R}
    (h₁ : ∀ v : E, (mfderiv I I T x v : E) = v → c v = (j (fieldDeriv I η x v), 0))
    (h₂ : ∀ v : E, (mfderiv I I T x v : E) = -v → c v = (0, j v))
    (hν : ∀ v : E, (mfderiv I I T x v : E) = v →
      (mfderiv I I T x (fieldDeriv I η x v) : E) = -(fieldDeriv I η x v : E)) (a : V) :
    (p (fderiv ℝ (normalSection I σ θ r η) (θ x) a).1,
      p (fderiv ℝ (normalSection I σ θ r η) (θ x) a).2.1) =
        c (mfderiv 𝓘(ℝ, V) I r (θ x) a : E) := by
  let D : V →L[ℝ] V := fderiv ℝ (θ ∘ r) (θ x)
  let dθ : E →L[ℝ] V := mvfderiv I θ x
  let L : E →L[ℝ] E := mfderiv I I T x
  let u : E := mfderiv 𝓘(ℝ, V) I r (θ x) a
  have hu : dθ u = D a := mvfderiv_mfderiv_retr hr hθ x a
  have hθL (v : E) : dθ (L v) = σ (dθ v) := mvfderiv_mfderiv_invol hsm hθ hθT hx.1 v
  have hLL (v : E) : L (L v) = v := hθi x (by
    change dθ (L (L v)) = dθ v
    rw [hθL, hθL, hσ])
  let u₁ : E := (1 / 2 : ℝ) • (u + L u)
  let u₂ : E := u - u₁
  have hu₁ : L u₁ = u₁ := by rw [map_smul, map_add, hLL, add_comm]
  have hu₂ : L u₂ = -u₂ := by
    change L (u - u₁) = -(u - u₁)
    rw [map_sub, hu₁]
    have h : (2 : ℝ) • u₁ = u + L u := by rw [smul_smul]; norm_num
    rw [two_smul] at h
    rw [← sub_eq_zero]
    calc L u - u₁ - -(u - u₁) = (u + L u) - (u₁ + u₁) := by abel
      _ = 0 := by rw [h, sub_self]
  have hav : D (average σ a) = dθ u₁ := by
    rw [average_apply, map_smul, map_add, hr.fderiv_retr_invol hθ hθT hx.1, ← hu, ← hθL, ← map_add,
      ← map_smul]
  have hpk (v : E) (hv : L v = -v) : p (dθ v) = j v := hk (by
    rw [hp, hj v hv]
    exact (hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi hx.1).2 ⟨v, hv, rfl⟩)
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ (fun x ↦ mvfderiv I θ x (η x)) :=
    hθ.mvfderiv hη.contMDiff (by simp)
  have h₃ : fderiv ℝ ((fun x ↦ mvfderiv I θ x (η x)) ∘ r) (θ x) (average σ a) =
      dθ (fieldDeriv I η x u₁) := by
    rw [← fderiv_comp_fderiv_retr hr hθ hs, hav]
    exact (hr.fderiv_comp_apply hs hθ x u₁).trans
      (mvfderiv_directional (hθ x) (hη.contMDiff x) hx.2 u₁)
  have h₄ : normalProj σ (θ ∘ r) (θ x) (D a - D (average σ a)) = dθ u₂ := by
    rw [hav, ← hu, ← map_sub]
    exact (hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi hx.1).2 ⟨u₂, hu₂, rfl⟩
  have h₅ : c u = c u₁ + c u₂ := by rw [← map_add, add_sub_cancel]
  rw [fderiv_normalSection hr hθ hθT hη hx.1, h₃, h₄, hpk _ (hν u₁ hu₁), hpk _ hu₂]
  refine Eq.trans ?_ h₅.symm
  rw [h₁ u₁ hu₁, h₂ u₂ hu₂, Prod.mk_add_mk, add_zero, zero_add]

omit [FiniteDimensional ℝ V] in
/-- A map `N` with values in the image of the injective map `k` factors through `k`. -/
theorem exists_factor {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k : R →L[ℝ] V} (hk : Injective k) {N : W →L[ℝ] V} (h : ∀ v, ∃ w, k w = N v) :
    ∃ p : W →L[ℝ] R, ∀ v, k (p v) = N v := by
  choose p hp using h
  let p' : W →ₗ[ℝ] R :=
    { toFun := p
      map_add' := fun a b ↦ hk (by rw [hp, map_add, map_add, hp, hp])
      map_smul' := fun a b ↦ hk (by rw [hp, map_smul, map_smul, hp, RingHom.id_apply]) }
  exact ⟨LinearMap.toContinuousLinearMap p', hp⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
/-- **The frame of** `ν_x` given by an isomorphism `j` of `ν_x` with `R`, with its left inverse. -/
theorem exists_normalFrame [FiniteDimensional ℝ R] (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv I θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff I I ∞ T) {x : X}
    (hx : T x = x) {j : E →L[ℝ] R} (hj : BijOn j {v | (mfderiv I I T x v : E) = -v} univ) :
    ∃ (k : R →L[ℝ] V) (p : V →L[ℝ] R), Injective k ∧
      (∀ w, normalProj σ (θ ∘ r) (θ x) (k w) = k w) ∧
      (∀ v : E, (mfderiv I I T x v : E) = -v → k (j v) = mvfderiv I θ x v) ∧
      ∀ v, k (p v) = normalProj σ (θ ∘ r) (θ x) v := by
  let L : E →L[ℝ] E := mfderiv I I T x
  let dθ : E →L[ℝ] V := mvfderiv I θ x
  choose i hi hi' using fun w : R ↦ hj.surjOn (mem_univ w)
  have hi₀ {u v : E} (hu : L u = -u) (hv : L v = -v) (h : j u = j v) : u = v := hj.injOn hu hv h
  let i' : R →ₗ[ℝ] E :=
    { toFun := i
      map_add' := fun a b ↦ hi₀ (hi _)
        (by rw [map_add, show L (i a) = _ from hi a, show L (i b) = _ from hi b, neg_add])
        (by rw [map_add, hi', hi', hi'])
      map_smul' := fun a b ↦ hi₀ (hi _)
        (by rw [map_smul, show L (i b) = _ from hi b, smul_neg])
        (by rw [map_smul, hi', hi', RingHom.id_apply]) }
  let k : R →L[ℝ] V := dθ ∘L LinearMap.toContinuousLinearMap i'
  have hk : Injective k := fun a b h ↦ by
    have h₁ : i a = i b := hθi x h
    rw [← hi' a, h₁, hi']
  have hkj (v : E) (hv : L v = -v) : k (j v) = dθ v := congrArg dθ (hi₀ (hi _) hv (hi' _))
  obtain ⟨p, hp⟩ := exists_factor (N := normalProj σ (θ ∘ r) (θ x)) hk fun v ↦ by
    obtain ⟨u, hu, huv⟩ := (hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi hx).1
      (hr.normalProj_idem hθ hθT hσ hx v)
    exact ⟨j u, (hkj u hu).trans huv⟩
  exact ⟨k, p, hk, fun w ↦ (hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi hx).2 ⟨i w, hi w, rfl⟩,
    hkj, hp⟩

end TopComb.InvolutionInvariant

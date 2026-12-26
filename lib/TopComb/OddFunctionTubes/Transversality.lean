module

public import TopComb.OddFunctionTubes.GraphTube
public import TopComb.TransformationGroups.InvolutionOrder.OddTransversality

/-!
# Transversality of odd functions on the fixed set

Let `J` be a smooth involution of a Euclidean space `E` with fixed set `F`, and `f₀` a smooth
function with `f₀ ∘ J = -f₀`. For almost all linear forms `a` on `E` the function
`f_a(x) = f₀(x) + χ(x) a(x - J x)` of `TopComb.oddPerturbation` is transverse on `F ∩ {χ ≠ 0}` in
the sense of `TopComb.OddFunctionTubes.IsOddTransverse`
(`TopComb.OddFunctionTubes.exists_null_set_transverse`). There is no condition on `dim F`.

Near `x₀ ∈ F` let `φ` be a smooth retraction to `F`. The forms `a` for which `x ∈ F` is a critical
point of `f_a` are the values at `(x, c)` of
`Θ(z, c) = c ∘ (1 + dJ) / 2 - (2 χ)⁻¹ df₀`, taken at `φ(z)`. By Sard's theorem almost all `a` are
regular values of `Θ`, and `f_a` is transverse at the points of `F` near `x₀` for these `a`.

* `TopComb.OddFunctionTubes.exists_isOddTransverse`: an odd function that is regular at its zeros in
  `{χ = 0}` agrees on this set with an odd function that is transverse on the fixed set and
  regular at its zeros outside of the fixed set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module MeasureTheory

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E} {f₀ χ : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The derivative of an odd function at the image of a point under the involution. -/
theorem fderiv_odd_apply (hJ : ContDiff ℝ ∞ J) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfJ : ∀ x, f (J x) = -f x) (x a : E) :
    fderiv ℝ f (J x) (fderiv ℝ J x a) = -fderiv ℝ f x a := by
  have h1 := (hf.differentiable (by simp) (J x)).hasFDerivAt.comp x
    (hJ.differentiable (by simp) x).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique ((hf.differentiable (by simp)
    x).hasFDerivAt.neg.congr_of_eventuallyEq (.of_forall hfJ))) a

omit [FiniteDimensional ℝ E] in
/-- The Hessian of an odd function at a critical point on the fixed set. -/
theorem hessian_odd_apply (hJ : ContDiff ℝ ∞ J) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfJ : ∀ x, f (J x) = -f x) {x : E} (hx : J x = x) (hd : fderiv ℝ f x = 0) (a b : E) :
    fderiv ℝ (fderiv ℝ f) x (fderiv ℝ J x a) (fderiv ℝ J x b) =
      -fderiv ℝ (fderiv ℝ f) x a b := by
  have h0 := ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h1 : HasFDerivAt (fun z => fderiv ℝ f (J z))
      ((fderiv ℝ (fderiv ℝ f) x).comp (fderiv ℝ J x)) x := by
    refine HasFDerivAt.comp x ?_ (hJ.differentiable (by simp) x).hasFDerivAt
    rwa [hx]
  have h2 : HasFDerivAt (fun z => fderiv ℝ J z b)
      ((ContinuousLinearMap.apply ℝ E b).comp (fderiv ℝ (fderiv ℝ J) x)) x :=
    (ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp x
      ((hJ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h3 := h1.clm_apply h2
  have h4 : HasFDerivAt (fun z => -fderiv ℝ f z b)
      (-((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ f) x))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h0).neg
  have h5 := DFunLike.congr_fun (h3.unique (h4.congr_of_eventuallyEq
    (.of_forall fun z => fderiv_odd_apply hJ hf hfJ z b))) a
  have h6 : fderiv ℝ f (J x) = 0 := by rw [hx, hd]
  simpa [h6] using h5

/-- **Local retractions to the fixed set.** -/
theorem exists_fixed_localRetract (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {x₀ : E}
    (hx₀ : J x₀ = x₀) : ∃ φ : E → E, φ x₀ = x₀ ∧ ∀ᶠ z in 𝓝 x₀, ContDiffAt ℝ ∞ φ z ∧
      J (φ z) = φ z ∧ (J z = z → φ z = z) := by
  let L := fderiv ℝ J x₀
  have hL : ∀ u, L (L u) = u := fun u => by
    have := fderiv_invol_apply hJ hi x₀ u
    rwa [hx₀] at this
  -- linear coordinates at `x₀`
  let l : E → E := fun z => (1 / 2 : ℝ) • ((z - x₀) + L (J z - x₀))
  have hl : ContDiff ℝ ∞ l := ((contDiff_id.sub contDiff_const).add
    (L.contDiff.comp (hJ.sub contDiff_const))).const_smul (1 / 2 : ℝ)
  have hlJ : ∀ z, l (J z) = L (l z) := fun z => by
    change (1 / 2 : ℝ) • ((J z - x₀) + L (J (J z) - x₀)) =
      L ((1 / 2 : ℝ) • ((z - x₀) + L (J z - x₀)))
    rw [hi z, map_smul, map_add, hL, add_comm]
  have hl0 : l x₀ = 0 := by
    change (1 / 2 : ℝ) • ((x₀ - x₀) + L (J x₀ - x₀)) = 0
    rw [hx₀, sub_self, map_zero, add_zero, smul_zero]
  have hld : ∀ a, fderiv ℝ l x₀ a = a := fun a => by
    have h1 : HasFDerivAt l _ x₀ := (((hasFDerivAt_id x₀).sub_const x₀).add (L.hasFDerivAt.comp x₀
      ((hJ.differentiable (by simp) x₀).hasFDerivAt.sub_const x₀))).const_smul (1 / 2 : ℝ)
    rw [h1.fderiv]
    change (1 / 2 : ℝ) • (a + L (L a)) = a
    rw [hL]
    module
  obtain ⟨Φ, h1, h2, h3⟩ := exists_openPartialHomeomorph_nhds_compact hl
    (isCompact_singleton (x := x₀)) (injOn_singleton _ _) rfl fun x hx a ha => by
      rwa [mem_singleton_iff.1 hx, hld] at ha
  have hs : x₀ ∈ Φ.source := h1 rfl
  have hΦ0 : Φ x₀ = 0 := (h2 x₀).trans hl0
  have ht : (0 : E) ∈ Φ.target := hΦ0 ▸ Φ.map_source hs
  have hs0 : Φ.symm 0 = x₀ := by rw [← hΦ0, Φ.left_inv hs]
  let k : E → E := fun z => (1 / 2 : ℝ) • (l z + L (l z))
  have hk : ContDiff ℝ ∞ k := (hl.add (L.contDiff.comp hl)).const_smul (1 / 2 : ℝ)
  have hk0 : k x₀ = 0 := by
    change (1 / 2 : ℝ) • (l x₀ + L (l x₀)) = 0
    rw [hl0, map_zero, add_zero, smul_zero]
  have hkc : Tendsto k (𝓝 x₀) (𝓝 0) := hk0 ▸ hk.continuous.tendsto x₀
  have hφc : Tendsto (fun z => Φ.symm (k z)) (𝓝 x₀) (𝓝 x₀) := by
    have h4 := (Φ.symm.continuousAt ht).tendsto
    rw [hs0] at h4
    exact h4.comp hkc
  have hφJ : Tendsto (fun z => J (Φ.symm (k z))) (𝓝 x₀) (𝓝 x₀) := by
    have h4 := (hJ.continuous.tendsto x₀).comp hφc
    rwa [hx₀] at h4
  refine ⟨fun z => Φ.symm (k z), (congrArg Φ.symm hk0).trans hs0, ?_⟩
  filter_upwards [hkc.eventually (Φ.open_target.mem_nhds ht), Φ.open_source.mem_nhds hs,
    hφJ.eventually (Φ.open_source.mem_nhds hs)] with z h4 h5 h6
  refine ⟨(h3 _ h4).comp z hk.contDiffAt, ?_, fun h7 => ?_⟩
  · refine Φ.injOn h6 (Φ.map_target h4) ?_
    have h8 : l (Φ.symm (k z)) = k z := by rw [← h2, Φ.right_inv h4]
    rw [h2, h2, hlJ, h8]
    change L ((1 / 2 : ℝ) • (l z + L (l z))) = (1 / 2 : ℝ) • (l z + L (l z))
    rw [map_smul, map_add, hL, add_comm]
  · have h8 : L (l z) = l z := by rw [← hlJ, h7]
    have h9 : k z = Φ z := by
      change (1 / 2 : ℝ) • (l z + L (l z)) = _
      rw [h8, h2]
      module
    change Φ.symm (k z) = z
    rw [h9, Φ.left_inv h5]

/-- The forms `a` with a critical point of `f_a` at the fixed point `φ(z)`. -/
def criticalForm (J : E → E) (f₀ χ : E → ℝ) (φ : E → E) (q : E × (E →L[ℝ] ℝ)) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (q.2 + q.2.comp (fderiv ℝ J (φ q.1))) -
    (2 * χ (φ q.1))⁻¹ • fderiv ℝ f₀ (φ q.1)

omit [FiniteDimensional ℝ E] in
theorem fderiv_oddPerturbation_fixed (hJ : ContDiff ℝ ∞ J) (hf : ContDiff ℝ ∞ f₀)
    (hχ : ContDiff ℝ ∞ χ) (a : E →L[ℝ] ℝ) {x : E} (hx : J x = x) (v : E) :
    fderiv ℝ (oddPerturbation J f₀ χ a) x v =
      fderiv ℝ f₀ x v + χ x * a (v - fderiv ℝ J x v) := by
  rw [fderiv_oddPerturbation hJ hf hχ, hx, sub_self, map_zero, zero_mul, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The point `x` is critical for the function given by `criticalForm`. -/
theorem fderiv_criticalForm (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hf : ContDiff ℝ ∞ f₀) (hfJ : ∀ x, f₀ (J x) = -f₀ x) {φ : E → E}
    {q : E × (E →L[ℝ] ℝ)} (hx : J (φ q.1) = φ q.1) (hx' : χ (φ q.1) ≠ 0) (v : E) :
    fderiv ℝ f₀ (φ q.1) v + χ (φ q.1) *
      criticalForm J f₀ χ φ q (v - fderiv ℝ J (φ q.1) v) = 0 := by
  have h1 := fderiv_invol_apply hJ hi (φ q.1) v
  have h2 := fderiv_odd_apply hJ hf hfJ (φ q.1) v
  rw [hx] at h1 h2
  change _ + χ (φ q.1) * ((1 / 2 : ℝ) * (q.2 (v - fderiv ℝ J (φ q.1) v) +
    q.2 (fderiv ℝ J (φ q.1) (v - fderiv ℝ J (φ q.1) v))) -
      (2 * χ (φ q.1))⁻¹ * fderiv ℝ f₀ (φ q.1) (v - fderiv ℝ J (φ q.1) v)) = 0
  rw [map_sub (fderiv ℝ J (φ q.1)), h1, map_sub, map_sub, map_sub, h2]
  field_simp
  ring

/-- **Transversality on the fixed set**, for almost all `a`. -/
theorem exists_null_set_transverse [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (ν : Measure (E →L[ℝ] ℝ)) [ν.IsAddHaarMeasure] (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) (hf : ContDiff ℝ ∞ f₀) (hfJ : ∀ x, f₀ (J x) = -f₀ x)
    (hχ : ContDiff ℝ ∞ χ) (hχJ : ∀ x, χ (J x) = χ x) :
    ν {a | ∃ x, J x = x ∧ χ x ≠ 0 ∧ fderiv ℝ (oddPerturbation J f₀ χ a) x = 0 ∧
      ∃ v, fderiv ℝ (fderiv ℝ (oddPerturbation J f₀ χ a)) x v = 0 ∧ fderiv ℝ J x v ≠ v} = 0 := by
  let B : E → Set (E →L[ℝ] ℝ) := fun x =>
    {a | J x = x ∧ χ x ≠ 0 ∧ fderiv ℝ (oddPerturbation J f₀ χ a) x = 0 ∧
      ∃ v, fderiv ℝ (fderiv ℝ (oddPerturbation J f₀ χ a)) x v = 0 ∧ fderiv ℝ J x v ≠ v}
  suffices h : ∀ x₀ ∈ {x | J x = x ∧ χ x ≠ 0}, ∃ U ∈ 𝓝 x₀, ν (⋃ x ∈ U, B x) = 0 by
    choose! U hU h0 using h
    obtain ⟨t, htF, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := {x | J x = x ∧ χ x ≠ 0}) (f := U) fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
    refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun x hx => h0 x (htF hx))
    rintro a ⟨x, hx, hx', h1⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht ⟨hx, hx'⟩)
    exact mem_iUnion₂.2 ⟨y, hy, mem_iUnion₂.2 ⟨x, hxy, hx, hx', h1⟩⟩
  rintro x₀ ⟨hx₀, hχ₀⟩
  obtain ⟨φ, hφ₀, hφ⟩ := exists_fixed_localRetract hJ hi hx₀
  have hφχ : ∀ᶠ z in 𝓝 x₀, χ (φ z) ≠ 0 := by
    refine (hχ.continuous.continuousAt.comp hφ.self_of_nhds.1.continuousAt).eventually_ne ?_
    rwa [Function.comp_apply, hφ₀]
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 (hφ.and hφχ)
  let Θ := criticalForm J f₀ χ φ
  have hΘ : ∀ q ∈ O ×ˢ (univ : Set (E →L[ℝ] ℝ)), ContDiffAt ℝ ∞ Θ q := by
    rintro ⟨z, c⟩ ⟨hz, -⟩
    obtain ⟨⟨h1, -, -⟩, h2⟩ := hO z hz
    have h3 : ContDiffAt ℝ ∞ (fun q : E × (E →L[ℝ] ℝ) => φ q.1) (z, c) :=
      ContDiffAt.comp (z, c) (g := φ) h1 contDiffAt_fst
    have h4 := (hJ.fderiv_right (m := ∞) (by simp)).contDiffAt.comp (z, c) h3
    have h5 := (hf.fderiv_right (m := ∞) (by simp)).contDiffAt.comp (z, c) h3
    have h6 := hχ.contDiffAt.comp (z, c) h3
    exact ((contDiffAt_snd.add (contDiffAt_snd.clm_comp h4)).const_smul (1 / 2 : ℝ)).sub
      (((contDiffAt_const.mul h6).inv (mul_ne_zero two_ne_zero h2)).smul h5)
  refine ⟨O, hOo.mem_nhds h0O, measure_mono_null ?_ (TauCeti.addHaar_image_criticalPoints_eq_zero ν
    hΘ (WithTop.coe_le_coe.2 (le_top (a := ((_ : ℕ) : ℕ∞)))))⟩
  intro a ha
  obtain ⟨x, hxO, hx, hχx, hd, v, hv, hvJ⟩ := mem_iUnion₂.1 ha
  obtain ⟨⟨h1, -, h3⟩, -⟩ := hO x hxO
  have hφx := h3 hx
  have hfa := contDiff_oddPerturbation hJ hf hχ a
  -- the form `a` is the value at `(x, a)`
  have hΘa : Θ (x, a) = a := by
    ext w
    have h4 := DFunLike.congr_fun hd w
    rw [fderiv_oddPerturbation_fixed hJ hf hχ a hx, map_sub] at h4
    have h4' : fderiv ℝ f₀ x w + χ x * (a w - a (fderiv ℝ J x w)) = 0 := h4
    change (1 / 2 : ℝ) * (a w + a (fderiv ℝ J (φ x) w)) -
      (2 * χ (φ x))⁻¹ * fderiv ℝ f₀ (φ x) w = a w
    rw [hφx]
    field_simp
    linarith
  refine ⟨(x, a), ⟨⟨hxO, mem_univ _⟩, fun hs => hvJ ?_⟩, hΘa⟩
  let f := oddPerturbation J f₀ χ a
  let A := fderiv ℝ J x
  have hA : ∀ u, A (A u) = u := fun u => by
    have := fderiv_invol_apply hJ hi x u
    rwa [hx] at this
  let v' := v - A v
  have hv' : fderiv ℝ (fderiv ℝ f) x v' = 0 := by
    have h4 : fderiv ℝ (fderiv ℝ f) x (A v) = 0 := ContinuousLinearMap.ext fun u => by
      rw [← hA u, hessian_odd_apply hJ hfa (oddPerturbation_apply_neg hi hfJ hχJ a) hx hd, hv]
      simp
    rw [map_sub, h4, hv, sub_zero]
  have hAv' : v' - A v' = (2 : ℝ) • v' := by
    change v - A v - A (v - A v) = (2 : ℝ) • (v - A v)
    rw [map_sub, hA]
    module
  -- all forms vanish on `v'`
  have key : ∀ c : E →L[ℝ] ℝ, c v' = 0 := fun c => by
    obtain ⟨r, hr⟩ := hs c
    have hΘd := ((hΘ (x, a) ⟨hxO, mem_univ _⟩).differentiableAt (by simp)).hasFDerivAt
    have hφd : HasFDerivAt (fun q : E × (E →L[ℝ] ℝ) => φ q.1)
        ((fderiv ℝ φ x).comp (.fst ℝ E (E →L[ℝ] ℝ))) (x, a) :=
      HasFDerivAt.comp (x, a) (g := φ) (h1.differentiableAt (by simp)).hasFDerivAt
        hasFDerivAt_fst
    have hd2 : HasFDerivAt (fun q : E × (E →L[ℝ] ℝ) => fderiv ℝ f (φ q.1)) _ (x, a) :=
      HasFDerivAt.comp (x, a) (g := fderiv ℝ f) (((hfa.fderiv_right (m := 1)
        (by simp)).differentiable (by simp) (φ x)).hasFDerivAt) hφd
    have hd3 := hd2.clm_apply (hasFDerivAt_const v' (x, a))
    have hd4 : HasFDerivAt (fun q : E × (E →L[ℝ] ℝ) => χ (φ q.1)) _ (x, a) :=
      HasFDerivAt.comp (x, a) (g := χ) (hχ.differentiable (by simp) (φ x)).hasFDerivAt hφd
    have hd5 : HasFDerivAt (fun q : E × (E →L[ℝ] ℝ) => fderiv ℝ J (φ q.1)) _ (x, a) :=
      HasFDerivAt.comp (x, a) (g := fderiv ℝ J) (((hJ.fderiv_right (m := 1)
        (by simp)).differentiable (by simp) (φ x)).hasFDerivAt) hφd
    have hd6 := (hΘd.sub_const a).clm_apply
      ((hd5.clm_apply (hasFDerivAt_const v' (x, a))).const_sub v')
    have hd7 := hd3.add (hd4.mul hd6)
    have h8 : (fun q : E × (E →L[ℝ] ℝ) => fderiv ℝ f (φ q.1) v' +
        χ (φ q.1) * (Θ q - a) (v' - fderiv ℝ J (φ q.1) v')) =ᶠ[𝓝 (x, a)] fun _ => 0 := by
      have h9 : ∀ᶠ q : E × (E →L[ℝ] ℝ) in 𝓝 (x, a), q.1 ∈ O :=
        continuous_fst.continuousAt.eventually_mem (hOo.mem_nhds hxO)
      filter_upwards [h9] with q hq
      obtain ⟨⟨-, k1, -⟩, k2⟩ := hO q.1 hq
      have k3 := fderiv_criticalForm hJ hi hf hfJ (φ := φ) (q := q) k1 k2 v'
      rw [fderiv_oddPerturbation_fixed hJ hf hχ a k1, _root_.sub_apply, ← k3]
      ring
    have h10 := DFunLike.congr_fun (hd7.unique
      ((hasFDerivAt_const (0 : ℝ) (x, a)).congr_of_eventuallyEq h8)) r
    have hΘa' : Θ (x, a) - a = 0 := sub_eq_zero.2 hΘa
    have h11 : fderiv ℝ (fderiv ℝ f) x (fderiv ℝ φ x r.1) v' = 0 := by
      rw [(hfa.contDiffAt.isSymmSndFDerivAt (by simp)).eq, hv']
      rfl
    have h12 : fderiv ℝ Θ (x, a) r = c := hr
    simp only [hφx, hΘa'] at h10
    have h14 : fderiv ℝ (fderiv ℝ f) x (fderiv ℝ φ x r.1) v' +
        χ x * (fderiv ℝ Θ (x, a) r v' - fderiv ℝ Θ (x, a) r (A v')) = 0 := by simpa using h10
    have h15 := congrArg c hAv'
    rw [h11, h12, zero_add, ← map_sub, h15, map_smul, smul_eq_mul] at h14
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h14).resolve_left hχx)).resolve_left two_ne_zero
  have h13 := key (innerSL ℝ v')
  have h14 : v' = 0 := inner_self_eq_zero.1 h13
  exact (sub_eq_zero.1 h14).symm

/-- **Odd functions, transverse on the fixed set.** Let `J` be a smooth involution of the Euclidean
space `E`, `f₀` a smooth function with `f₀ ∘ J = -f₀`, and `χ ≥ 0` a smooth function with
`χ ∘ J = χ`, such that `f₀` is regular at its zeros in `{χ = 0}`. Then there is a smooth function
`f` with `f ∘ J = -f` and `f = f₀` on `{χ = 0}` that is transverse on the fixed set `F` of `J` and
regular at its zeros outside of `F` and at its zeros in `{χ = 0}`. -/
theorem exists_isOddTransverse (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hf : ContDiff ℝ ∞ f₀) (hfJ : ∀ x, f₀ (J x) = -f₀ x) (hχ : ContDiff ℝ ∞ χ)
    (hχJ : ∀ x, χ (J x) = χ x) (hχ0 : ∀ x, 0 ≤ χ x)
    (hreg : ∀ x, χ x = 0 → f₀ x = 0 → fderiv ℝ f₀ x ≠ 0) :
    ∃ f : E → ℝ, IsOddTransverse J f ∧
      (∀ x, f x = 0 → fderiv ℝ f x = 0 → J x = x ∧ χ x ≠ 0) ∧ ∀ x, χ x = 0 → f x = f₀ x := by
  borelize (E →L[ℝ] ℝ)
  let ν : Measure (E →L[ℝ] ℝ) := Measure.addHaar
  have h0 := measure_union_null (exists_null_set_off_fixed ν hJ hf hχ)
    (exists_null_set_transverse ν hJ hi hf hfJ hχ hχJ)
  obtain ⟨a, ha⟩ := (measure_eq_zero_iff_ae_notMem.1 h0).exists
  have h1 : ∀ x, oddPerturbation J f₀ χ a x = 0 → fderiv ℝ (oddPerturbation J f₀ χ a) x = 0 →
      J x = x ∧ χ x ≠ 0 := fun x hx hd => by
    have h2 : χ x ≠ 0 := fun h1 => by
      have h2 : fderiv ℝ χ x = 0 := IsLocalMin.fderiv_eq_zero
        (.of_forall fun z => h1.trans_le (hχ0 z))
      refine hreg x h1 (by simpa [oddPerturbation, h1] using hx)
        (ContinuousLinearMap.ext fun v => ?_)
      have h3 := DFunLike.congr_fun hd v
      rw [fderiv_oddPerturbation hJ hf hχ, h1, h2] at h3
      simpa using h3
    exact ⟨by_contra fun h3 => ha (.inl ⟨x, h3, h2, hx, hd⟩), h2⟩
  have hodd := oddPerturbation_apply_neg hi hfJ hχJ a
  refine ⟨oddPerturbation J f₀ χ a, ⟨hJ, hi, contDiff_oddPerturbation hJ hf hχ a, hodd,
    fun x hx hd v hv => by_contra fun h2 => ?_⟩, h1, fun x hx => by simp [oddPerturbation, hx]⟩
  have h3 : oddPerturbation J f₀ χ a x = 0 := by
    have := hodd x
    rw [hx] at this
    linarith
  exact ha (.inr ⟨x, hx, (h1 x h3 hd).2, hd, v, hv, h2⟩)

end TopComb.OddFunctionTubes

module

public import TopComb.OddFunctionTubes.GraphTube
public import TopComb.OddFunctionTubes.NormalForm

/-!
# The tube of the critical points of an odd function on the fixed set

Let `J` be a smooth involution of the Euclidean space `X` with fixed set `F`, and `f` a smooth
function with `f ∘ J = -f` whose section `df|ν` of the dual of the normal bundle `ν` of `F` is
transverse to zero (`TopComb.OddFunctionTubes.IsOddTransverse`). Let `Y ⊆ F` be the set of the zeros
of this section, `ν_x = {v | dJ_x(v) = -v}` the fibre of `ν`, and suppose that `Y` is compact.

* `TopComb.OddFunctionTubes.normalPart`: the projection `(1 - dJ_x) / 2`, for `x ∈ F` with image
  `ν_x`;
* `TopComb.OddFunctionTubes.IsOddTube`: a tube `e : {(y, u, w) | u, w ∈ ν_y, |u|² + |w|² < ρ²} → X`
  with `e(y, 0, 0) = y`, `e(y, w, u) = J e(y, u, w)` and `f(e(y, u, w)) = (|w|² - |u|²) / 4`;
* `TopComb.OddFunctionTubes.exists_isOddTube`: the existence of such a tube.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff InnerProductSpace

namespace TopComb.OddFunctionTubes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The operator `(1 - dJ_x) / 2`. For a fixed point `x` of the smooth involution `J` it is the
projection onto the `(-1)`-eigenspace of `dJ_x`. -/
def normalPart (J : X → X) (x : X) : X →L[ℝ] X := (1 / 2 : ℝ) • (.id ℝ X - fderiv ℝ J x)

theorem normalPart_apply (J : X → X) (x a : X) :
    normalPart J x a = (1 / 2 : ℝ) • (a - fderiv ℝ J x a) := rfl

theorem contDiff_normalPart {J : X → X} (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (normalPart J) :=
  (contDiff_const.sub (hJ.fderiv_right (by simp))).const_smul (1 / 2 : ℝ)

theorem normalPart_eq_iff {J : X → X} {x a : X} :
    normalPart J x a = a ↔ fderiv ℝ J x a = -a := by
  rw [normalPart_apply]
  constructor
  · intro h
    have h1 : fderiv ℝ J x a = a - (2 : ℝ) • ((1 / 2 : ℝ) • (a - fderiv ℝ J x a)) := by module
    rw [h1, h]
    module
  · intro h
    rw [h]
    module

theorem normalPart_idem {J : X → X} (hJ : ContDiff ℝ ∞ J) (hJJ : ∀ x, J (J x) = x) {x : X}
    (hx : J x = x) (a : X) : normalPart J x (normalPart J x a) = normalPart J x a := by
  have h1 := fderiv_invol_apply hJ hJJ x a
  rw [hx] at h1
  rw [normalPart_eq_iff, normalPart_apply, map_smul, map_sub, h1]
  module

variable [FiniteDimensional ℝ X]

/-- **Tubes of the critical points on the fixed set.** The map `e` is a diffeomorphism of the ball
bundle `{(y, u, w) | y ∈ Y, u, w ∈ ν_y, |u|² + |w|² < ρ²}` onto an open subset of `X`, with inverse
`H`. It maps `(y, 0, 0)` to `y`, carries the exchange of `u` and `w` to `J`, and
`f(e(y, u, w)) = (|w|² - |u|²) / 4`. -/
structure IsOddTube (J : X → X) (f : X → ℝ) (ρ : ℝ)
    (e : totalSpace (fixedCritical J f) (normalPart J) → X) (H : X → X × X × X) : Prop where
  pos : 0 < ρ
  smooth : SmoothOnSubset e (ballBundle _ _ ρ)
  isOpen_image : ∀ O ⊆ ballBundle _ _ ρ, IsOpen O → IsOpen (e '' O)
  left_inv : ∀ p ∈ ballBundle _ _ ρ, H (e p) = p
  smooth_inv : ContDiffOn ℝ ∞ H (e '' ballBundle _ _ ρ)
  apply_zero : ∀ y, e (zeroTotal y) = y
  apply_swap : ∀ p ∈ ballBundle _ _ ρ, e (swapTotal p) = J (e p)
  apply_eq : ∀ p ∈ ballBundle _ _ ρ, f (e p) = (‖p.1.2.2‖ ^ 2 - ‖p.1.2.1‖ ^ 2) / 4

omit [FiniteDimensional ℝ X] in
theorem norm_antidiagonal (u : X) :
    ‖(√2)⁻¹ • (WithLp.toLp 2 (u, -u) : WithLp 2 (X × X))‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, WithLp.prod_norm_sq_eq_of_L2, norm_inv, inv_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  change 2⁻¹ * (‖u‖ ^ 2 + ‖-u‖ ^ 2) = _
  rw [norm_neg]
  ring

/-- **The tube of the critical points of an odd function on the fixed set.** -/
theorem exists_isOddTube {J : X → X} {f : X → ℝ} (h : IsOddTransverse J f)
    (hY : IsCompact (fixedCritical J f)) : ∃ ρ e H, IsOddTube J f ρ e H := by
  have hJ := h.contDiff_invol
  have hJJ := h.invol
  obtain ⟨R, g, M, hR, hRg⟩ := exists_tubeModel h hY
  have hθ := contDiff_graphMap hJ
  have hθd := fun y : X => (hθ.differentiable (by simp) y).hasFDerivAt
  let fst : WithLp 2 (X × X) →L[ℝ] X := WithLp.fstL 2 ℝ X X
  have hRfst : ∀ v, R v = v → graphMap J (fst v) = v := fun v hv => by
    obtain ⟨x, rfl⟩ := hR v hv
    rfl
  -- the fibres
  have hν : ∀ y ∈ fixedCritical J f, ∀ u : X, fderiv ℝ J y u = -u →
      normalProj (swapL X) R (graphMap J y) (WithLp.toLp 2 (u, -u)) = WithLp.toLp 2 (u, -u) := by
    intro y hy u hu
    refine (M.normalProj_eq_iff ⟨y, hy, rfl⟩).2 ⟨?_, ?_⟩
    · have h1 := ((M.contDiffAt ⟨y, hy, rfl⟩).differentiableAt (by simp)).hasFDerivAt.comp y (hθd y)
      have h2 := DFunLike.congr_fun (h1.unique ((hθd y).congr_of_eventuallyEq
        ((hRg y hy).mono fun x hx => hx.1))) u
      rw [ContinuousLinearMap.comp_apply, fderiv_graphMap hJ, hu] at h2
      exact h2
    · rw [swapL_toLp]
      refine congrArg (WithLp.toLp 2) (Prod.ext rfl (neg_neg u).symm)
  have hν' : ∀ y ∈ fixedCritical J f, ∀ a, normalProj (swapL X) R (graphMap J y) a = a →
      fderiv ℝ J y (fst a) = -fst a ∧ a = WithLp.toLp 2 (fst a, -fst a) := by
    intro y hy a ha
    obtain ⟨h1, h2⟩ := (M.normalProj_eq_iff ⟨y, hy, rfl⟩).1 ha
    have h3 := ((M.contDiffAt ⟨y, hy, rfl⟩).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (graphMap J) (fderiv ℝ (graphMap J) y) (fst (R (graphMap J y))) := by
      rw [M.retr_eq ⟨y, hy, rfl⟩]
      exact hθd y
    have h3' : (graphMap J ∘ ⇑fst ∘ R) =ᶠ[𝓝 (graphMap J y)] R :=
      (M.retr_retr _ ⟨y, hy, rfl⟩).mono fun v hv => hRfst (R v) hv
    have h5 := DFunLike.congr_fun ((h4.comp (graphMap J y) (fst.hasFDerivAt.comp _ h3)).unique
      (h3.congr_of_eventuallyEq h3')) a
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
      fderiv_graphMap hJ] at h5
    have h6 : a = WithLp.toLp 2 (fst a, -fst a) := by
      have h7 : (WithLp.ofLp a).2 = -(WithLp.ofLp a).1 :=
        congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).1) h2
      change a = WithLp.toLp 2 ((WithLp.ofLp a).1, -(WithLp.ofLp a).1)
      rw [← h7]
    refine ⟨?_, h6⟩
    have h8 := h5.trans h6
    exact congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).2) h8
  -- the total spaces
  let c : ℝ := (√2)⁻¹
  have hc : √2 * c = 1 := mul_inv_cancel₀ (by positivity)
  have hc' : c * √2 = 1 := inv_mul_cancel₀ (by positivity)
  let l : X → WithLp 2 (X × X) := fun u => c • WithLp.toLp 2 (u, -u)
  have hl : ContDiff ℝ ∞ l := (contDiff_toLp contDiff_id contDiff_neg).const_smul c
  have hlf : ∀ u, √2 • fst (l u) = u := fun u => by
    change √2 • c • u = u
    rw [smul_smul, hc, one_smul]
  have hfl : ∀ a : WithLp 2 (X × X), a = WithLp.toLp 2 (fst a, -fst a) → l (√2 • fst a) = a := by
    intro a ha
    conv_rhs => rw [ha]
    change c • WithLp.toLp 2 (√2 • fst a, -(√2 • fst a)) = _
    rw [← smul_neg]
    change WithLp.toLp 2 (c • √2 • fst a, c • √2 • -fst a) = _
    rw [smul_smul, smul_smul, hc', one_smul, one_smul]
  let Λ : totalSpace (fixedCritical J f) (normalPart J) → M.total := fun p =>
    ⟨(graphMap J p.1.1, l p.1.2.1, l p.1.2.2), ⟨p.1.1, p.2.1, rfl⟩,
      by rw [map_smul, hν _ p.2.1 _ (normalPart_eq_iff.1 p.2.2.1)],
      by rw [map_smul, hν _ p.2.1 _ (normalPart_eq_iff.1 p.2.2.2)]⟩
  have hfstθ : ∀ v ∈ graphMap J '' fixedCritical J f,
      fst v ∈ fixedCritical J f ∧ graphMap J (fst v) = v := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩
  have hfib : ∀ p : M.total, ∀ a, normalProj (swapL X) R p.1.1 a = a →
      normalPart J (fst p.1.1) (√2 • fst a) = √2 • fst a ∧ l (√2 • fst a) = a := by
    intro p a ha
    obtain ⟨h1, h2⟩ := hfstθ _ p.2.1
    rw [← h2] at ha
    obtain ⟨h3, h4⟩ := hν' _ h1 a ha
    exact ⟨by rw [map_smul, normalPart_eq_iff.2 h3], hfl a h4⟩
  let Λ' : M.total → totalSpace (fixedCritical J f) (normalPart J) := fun p =>
    ⟨(fst p.1.1, √2 • fst p.1.2.1, √2 • fst p.1.2.2), (hfstθ _ p.2.1).1,
      (hfib p _ p.2.2.1).1, (hfib p _ p.2.2.2).1⟩
  have hΛ : ∀ p, Λ' (Λ p) = p := fun p =>
    Subtype.ext (Prod.ext rfl (Prod.ext (hlf _) (hlf _)))
  have hΛ' : ∀ p, Λ (Λ' p) = p := fun p =>
    Subtype.ext (Prod.ext (hfstθ _ p.2.1).2
      (Prod.ext (hfib p _ p.2.2.1).2 (hfib p _ p.2.2.2).2))
  have hΛd : IsSubsetDiffeo Λ univ
      (fun p => (fst p.1, √2 • fst p.2.1, √2 • fst p.2.2)) :=
    { isOpen := isOpen_univ
      smooth := ⟨fun p => (graphMap J p.1, l p.2.1, l p.2.2),
        ((hθ.comp contDiff_fst).prodMk ((hl.comp (contDiff_fst.comp contDiff_snd)).prodMk
          (hl.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn, fun _ _ => rfl⟩
      isOpen_image := fun O _ hO => by
        rw [congrFun (image_eq_preimage_of_inverse hΛ hΛ') O]
        refine hO.preimage ?_
        fun_prop
      left_inv := fun p _ => congrArg Subtype.val (hΛ p)
      smooth_inv := ContDiff.contDiffOn (by fun_prop) }
  -- the tube
  obtain ⟨ρ₁, hρ₁, e, H, he, he0, heσ, heg⟩ := M.exists_normalForm
  have hnorm : ∀ p, normSqTotal (Λ p) = normSqTotal p := fun p =>
    congrArg₂ (· + ·) (norm_antidiagonal _) (norm_antidiagonal _)
  have hmaps : MapsTo Λ (ballBundle _ _ ρ₁) (ballBundle _ _ ρ₁) := fun p hp => by
    change normSqTotal (Λ p) < ρ₁ ^ 2
    rw [hnorm]
    exact hp
  have h1 := he.comp (hΛd.mono (subset_univ _) (isOpen_ballBundle ρ₁)) hmaps
  let e' : totalSpace (fixedCritical J f) (normalPart J) → X := fun p => fst (e (Λ p))
  have hθe : ∀ p, graphMap J (e' p) = e (Λ p) := fun p => hRfst _ (e (Λ p)).2
  let D : Set X := {x | ∀ᶠ z in 𝓝 x, R (graphMap J z) = graphMap J z ∧ g (graphMap J z) = f z}
  have hD : IsOpen D := isOpen_setOfPred_eventually_nhds
  have hΛz : ∀ y : fixedCritical J f, Λ (zeroTotal y) =
      zeroTotal ⟨graphMap J y, mem_image_of_mem _ y.2⟩ := fun y => by
    have h2 : l 0 = 0 := by
      change c • WithLp.toLp 2 ((0 : X), -(0 : X)) = 0
      rw [neg_zero]
      exact smul_zero c
    exact Subtype.ext (Prod.ext rfl (Prod.ext h2 h2))
  have he'0 : ∀ y, e' (zeroTotal y) = y := fun y => by
    change fst (e (Λ (zeroTotal y))) = y
    rw [hΛz, he0]
    rfl
  have he's : SmoothOnSubset e' (ballBundle _ _ ρ₁) := h1.smooth.comp_left fst.contDiff
  obtain ⟨ρ, hρ, h2⟩ := exists_ballBundle_subset hY (contDiff_normalPart hJ).continuous.continuousOn
    (he's.continuousOn.isOpen_inter_preimage (isOpen_ballBundle ρ₁) hD) fun y =>
      ⟨zeroTotal_mem_ballBundle y hρ₁, by rw [mem_preimage, he'0]; exact hRg y y.2⟩
  have h3 : ballBundle _ _ ρ ⊆ ballBundle _ _ ρ₁ := fun p hp => (h2 hp).1
  refine ⟨ρ, e', _, hρ, he's.mono h3, fun O hO hOo => ?_, fun p hp => ?_,
    h1.smooth_inv.comp hθ.contDiffOn ?_, he'0, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨G, hG, hGO⟩ := isOpen_induced_iff.1 (h1.isOpen_image O (hO.trans h3) hOo)
    have h4 : e' '' O = D ∩ graphMap J ⁻¹' G := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have h5 : e (Λ p) ∈ (Subtype.val ⁻¹' G : Set {v | R v = v}) := by
          rw [hGO]
          exact ⟨p, hp, rfl⟩
        refine ⟨(h2 (hO hp)).2, ?_⟩
        rw [mem_preimage, hθe]
        exact h5
      · rintro ⟨h5, h6⟩
        have h7 : (⟨graphMap J x, h5.self_of_nhds.1⟩ : {v | R v = v}) ∈ Subtype.val ⁻¹' G := h6
        rw [hGO] at h7
        obtain ⟨p, hp, hpx⟩ := h7
        exact ⟨p, hp, congrArg (fun v : {v | R v = v} => fst v) hpx⟩
    rw [h4]
    exact hD.inter (hG.preimage hθ.continuous)
  · exact (congrArg _ (hθe p)).trans (h1.left_inv p (h3 hp))
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, h3 hp, rfl⟩, (hθe p).symm⟩
  · have h4 : (e (Λ (swapTotal p)) : WithLp 2 (X × X)) = swapL X (e (Λ p)) :=
      heσ _ (hmaps (h3 hp))
    change fst (e (Λ (swapTotal p))) = _
    rw [h4, ← hθe]
    rfl
  · have h4 := ((h2 hp).2 : e' p ∈ D).self_of_nhds.2
    rw [← h4, hθe, heg _ (hmaps (h3 hp))]
    exact congrArg₂ (fun a b : ℝ => (a - b) / 4) (norm_antidiagonal _) (norm_antidiagonal _)

namespace IsOddTube

omit [FiniteDimensional ℝ X]

variable {J : X → X} {f : X → ℝ} {ρ : ℝ}
  {e : totalSpace (fixedCritical J f) (normalPart J) → X} {H : X → X × X × X}

theorem isOpen_range (h : IsOddTube J f ρ e H) : IsOpen (e '' ballBundle _ _ ρ) :=
  h.isOpen_image _ subset_rfl (isOpen_ballBundle ρ)

theorem mem_range (h : IsOddTube J f ρ e H) (y : fixedCritical J f) :
    (y : X) ∈ e '' ballBundle _ _ ρ :=
  ⟨zeroTotal y, zeroTotal_mem_ballBundle y h.pos, h.apply_zero y⟩

theorem contDiffAt_inv (h : IsOddTube J f ρ e H) {x : X} (hx : x ∈ e '' ballBundle _ _ ρ) :
    ContDiffAt ℝ ∞ H x := h.smooth_inv.contDiffAt (h.isOpen_range.mem_nhds hx)

/-- **The derivative of the fibre coordinates.** At the points `y ∈ Y` the derivative of the
coordinates `(u, w)` of the tube maps onto `ν_y × ν_y`. -/
theorem exists_fderiv_inv_eq (h : IsOddTube J f ρ e H) (y : fixedCritical J f) {a b : X}
    (ha : normalPart J y a = a) (hb : normalPart J y b = b) :
    ∃ v, fderiv ℝ H y v = (0, a, b) := by
  obtain ⟨E, hE, hEe⟩ := h.smooth
  let q : ℝ → totalSpace (fixedCritical J f) (normalPart J) := fun t =>
    ⟨((y : X), t • a, t • b), y.2, by rw [map_smul, ha], by rw [map_smul, hb]⟩
  have hq0 : q 0 = zeroTotal y :=
    Subtype.ext (Prod.ext rfl (Prod.ext (zero_smul ℝ a) (zero_smul ℝ b)))
  have hqc : Continuous q := by fun_prop
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ ballBundle _ _ ρ :=
    hqc.continuousAt.eventually_mem ((isOpen_ballBundle ρ).mem_nhds (by
      rw [hq0]
      exact zeroTotal_mem_ballBundle y h.pos))
  have hl : HasDerivAt (fun t : ℝ => ((y : X), t • a, t • b)) (0, a, b) 0 := by
    have h1 : ∀ c : X, HasDerivAt (fun t : ℝ => t • c) c 0 := fun c => by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
    exact (hasDerivAt_const (0 : ℝ) (y : X)).prodMk ((h1 a).prodMk (h1 b))
  let S : Set (X × X × X) :=
    Subtype.val '' ballBundle (fixedCritical J f) (normalPart J) ρ
  have hE0 : DifferentiableWithinAt ℝ E S (q 0).1 :=
    (hE _ ⟨q 0, hq.self_of_nhds, rfl⟩).differentiableWithinAt (by simp)
  have h2 : HasDerivAt (fun t => e (q t))
      (fderivWithin ℝ E S (q 0).1 (0, a, b)) 0 := by
    have h3 := HasFDerivWithinAt.comp_hasDerivAt (0 : ℝ)
      (f := fun t : ℝ => ((y : X), t • a, t • b)) hE0.hasFDerivWithinAt hl
        (hq.mono fun t ht => ⟨q t, ht, rfl⟩)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq] with t ht using hEe _ ht
  have h4 : HasFDerivAt H (fderiv ℝ H y) (e (q 0)) := by
    rw [hq0, h.apply_zero]
    exact ((h.contDiffAt_inv (h.mem_range y)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, (h4.comp_hasDerivAt (0 : ℝ) h2).unique (hl.congr_of_eventuallyEq ?_)⟩
  filter_upwards [hq] with t ht using h.left_inv _ ht

end IsOddTube

end TopComb.OddFunctionTubes

module

public import TopComb.OddFunctionTubes.TubeCut
public import TopComb.OddFunctionTubes.OddExtension
public import TopComb.OddFunctionTubes.OddTube

/-!
# Cutting a Euclidean space along an odd function

The constructions of `TopComb.OddFunctionTubes.TubeCut` for a finite dimensional inner product space
`E`, a smooth involution `J` of `E` that is a cone near infinity, and an odd function `f`,
transverse on the fixed set of `J`, that is constant along the rays near infinity.

* `TopComb.OddFunctionTubes.IsOddTube.isTubeOf`: the tube of the critical points of `f` on the fixed
  set as a tube in the sense of `TopComb.OddFunctionTubes.IsTubeOf`;
* `TopComb.OddFunctionTubes.isCollarOf_radial`: the collar given by the rays;
* `TopComb.OddFunctionTubes.exists_euclidean_cut`: the sets `low`, `part` and `core` with the
  deformation of `low ∪ part` into `core`;
* `TopComb.OddFunctionTubes.exists_isOddTube_of_sphere`: such a function and a tube for an
  involution of a manifold `M ≅ Sⁿ`, extended to `ℝⁿ⁺¹`, and an odd function on `M` with regular
  value `0`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module unitInterval

open scoped ContDiff Manifold

namespace TopComb.OddFunctionTubes

section Tube

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Y : Set V} {Q : V → V →L[ℝ] V}

/-- The function `|u|²` on the points `(y, u, w)`. -/
def fstSq (p : totalSpace Y Q) : ℝ := ‖p.1.2.1‖ ^ 2

/-- The function `|w|²` on the points `(y, u, w)`. -/
def sndSq (p : totalSpace Y Q) : ℝ := ‖p.1.2.2‖ ^ 2

/-- The map `(y, u, w) ↦ (y, u, (1 - t) w)`. -/
def shrinkTotal (t : ℝ) (p : totalSpace Y Q) : totalSpace Y Q :=
  ⟨(p.1.1, p.1.2.1, (1 - t) • p.1.2.2), p.2.1, p.2.2.1, by rw [map_smul, p.2.2.2]⟩

variable [FiniteDimensional ℝ V] {J : V → V} {f : V → ℝ} {ρ : ℝ}
  {e : totalSpace (fixedCritical J f) (normalPart J) → V} {H : V → V × V × V}

/-- **The tube of the critical points on the fixed set**, for the disk bundles of a smaller radius.
-/
theorem IsOddTube.isTubeOf (he : IsOddTube J f ρ e H) (hJ : ContDiff ℝ ∞ J)
    (hY : IsCompact (fixedCritical J f)) {S : ℝ} (hS : 0 < S) (hSρ : 4 * S ≤ ρ ^ 2) :
    IsTubeOf J f fstSq sndSq shrinkTotal swapTotal e S where
  pos := hS
  continuous_fst := by unfold fstSq; fun_prop
  continuous_snd := by unfold sndSq; fun_prop
  fst_nonneg _ := sq_nonneg _
  snd_nonneg _ := sq_nonneg _
  continuous_contract := by unfold shrinkTotal; fun_prop
  contract_zero p := Subtype.ext (Prod.ext rfl (Prod.ext rfl
    (show (1 - (0 : ℝ)) • p.1.2.2 = p.1.2.2 by rw [sub_zero, one_smul])))
  fst_contract _ _ := rfl
  snd_contract t p := by
    change ‖(1 - t) • p.1.2.2‖ ^ 2 = (1 - t) ^ 2 * ‖p.1.2.2‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  fst_swap _ := rfl
  snd_swap _ := rfl
  isCompact_le c := isCompact_diskBundle hY (contDiff_normalPart hJ).continuous.continuousOn c
  continuousOn := by
    obtain ⟨E, hE, hEe⟩ := he.smooth
    refine ((hE.continuousOn.comp continuous_subtype_val.continuousOn
      fun p hp => ⟨p, hp, rfl⟩).congr fun p hp => hEe p hp).mono
      fun p (hp : normSqTotal p < 4 * S) => (hp.trans_le hSρ : normSqTotal p < ρ ^ 2)
  injOn p hp q hq hpq := by
    have h1 := he.left_inv p (LT.lt.trans_le hp hSρ)
    have h2 := he.left_inv q (LT.lt.trans_le hq hSρ)
    exact Subtype.ext (h1.symm.trans ((congrArg H hpq).trans h2))
  isOpen_image O hO := he.isOpen_image O fun p hp => LT.lt.trans_le (hO hp) hSρ
  apply_swap p hp := he.apply_swap p (LT.lt.trans_le hp hSρ)
  apply_eq p hp := he.apply_eq p (LT.lt.trans_le hp hSρ)

end Tube

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E} {f : E → ℝ} {R a : ℝ}

/-- **The collar given by the rays**, with the level function `max(|z|, R)`. -/
theorem isCollarOf_radial (hR : 0 < R) (hRa : R < a) (hJ : Continuous J) (hi : ∀ z, J (J z) = z)
    (hf : Continuous f) (hfJ : ∀ z, f (J z) = -f z) (hJn : ∀ z, R < ‖z‖ → ‖J z‖ = ‖z‖)
    (hfr : ∀ z, R ≤ ‖z‖ → ∀ t : ℝ, 1 ≤ t → f (t • z) = f z) :
    IsCollarOf J f (fun z => max ‖z‖ R) a fun z q => (q / ‖z‖) • z := by
  have hle : ∀ z : E, a ≤ max ‖z‖ R → a ≤ ‖z‖ := fun z hz =>
    (le_max_iff.1 hz).resolve_right hRa.not_ge
  have hn : ∀ (z : E) q, a ≤ max ‖z‖ R → a ≤ q → ‖(q / ‖z‖) • z‖ = q := fun z q hz hq => by
    have h1 := hle z hz
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg z)),
      div_mul_cancel₀ _ (by linarith)]
  have hv : ∀ z : E, a ≤ ‖z‖ → f z = f ((R / ‖z‖) • z) := fun z hz => by
    have h1 : 0 < ‖z‖ := by linarith
    have h2 : ‖(R / ‖z‖) • z‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le h1.le), div_mul_cancel₀ _ h1.ne']
    rw [← hfr _ h2.ge (‖z‖ / R) ((one_le_div hR).2 (by linarith)), smul_smul,
      div_mul_div_cancel₀ hR.ne', div_self h1.ne', one_smul]
  refine ⟨hJ, hi, hf, hfJ, by fun_prop, fun z => ?_, fun q => ?_, ?_, fun z hz => ?_,
    fun z q hz hq => ?_, fun z q hz hq => ?_⟩
  · by_cases h1 : R < ‖z‖
    · exact congrArg (max · R) (hJn z h1)
    · have h2 : ‖J z‖ ≤ R := not_lt.1 fun h2 => h1 (by
        have := hJn _ h2
        rw [hi] at this
        rwa [this])
      exact (max_eq_right h2).trans (max_eq_right (not_lt.1 h1)).symm
  · exact (isCompact_closedBall (0 : E) q).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun z hz =>
        mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hz)
  · refine ContinuousOn.smul (continuousOn_snd.div (by fun_prop) fun p hp => ?_) (by fun_prop)
    have := hle _ hp.1
    linarith
  · have h1 := hle z hz
    change (max ‖z‖ R / ‖z‖) • z = z
    rw [max_eq_left (by linarith), div_self (by linarith), one_smul]
  · rw [hn z q hz hq, max_eq_left (by linarith)]
  · have h1 := hn z q hz hq
    have h2 := hle z hz
    change f ((q / ‖z‖) • z) = f z
    rw [hv z h2, hv _ (hq.trans h1.ge), h1, smul_smul, div_mul_div_cancel₀ (by linarith)]

end Collar

section Euclidean

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E} {f : E → ℝ} {ρ R : ℝ}
  {e : totalSpace (fixedCritical J f) (normalPart J) → E} {H : E → E × E × E}

/-- **Cutting a Euclidean space along an odd function.** Let `f` be odd and transverse on the fixed
set of `J`, let `J` preserve the norm for `|z| > R`, let `f` be constant along the rays for `|z| ≥
R`, and let the zeros of `f` with vanishing derivative be fixed points of `J` in the ball of radius
`R`. For each tube `e` there are a radius `4 S ≤ ρ²`, a level `a` and small numbers `δ` for which
the identity of `low ∪ part` is homotopic to a map with values in `core`. -/
theorem exists_euclidean_cut (h : IsOddTransverse J f) (he : IsOddTube J f ρ e H) (hR : 0 < R)
    (hb : ∀ z, f z = 0 → fderiv ℝ f z = 0 → J z = z ∧ ‖z‖ < R)
    (hJn : ∀ z, R < ‖z‖ → ‖J z‖ = ‖z‖)
    (hfr : ∀ z, R ≤ ‖z‖ → ∀ t : ℝ, 1 ≤ t → f (t • z) = f z) :
    ∃ (S a : ℝ) (ht : IsTubeOf J f fstSq sndSq shrinkTotal swapTotal e S), R < a ∧ 4 * S ≤ ρ ^ 2 ∧
      IsCollarOf J f (fun z => max ‖z‖ R) a (fun z q => (q / ‖z‖) • z) ∧
      (∀ p, fstSq p + sndSq p < 4 * S → max ‖e p‖ R < a) ∧
      ∃ δ₀, 0 < δ₀ ∧ 128 * δ₀ ≤ S ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
        ∃ ψ : C(↥(ht.low (fun z => max ‖z‖ R) a δ ∪ ht.part (fun z => max ‖z‖ R) a),
            ↥(ht.low (fun z => max ‖z‖ R) a δ ∪ ht.part (fun z => max ‖z‖ R) a)),
          (ContinuousMap.id _).Homotopic ψ ∧
            ∀ x, (ψ x : E) ∈ ht.core (fun z => max ‖z‖ R) a δ := by
  have hY := isCompact_fixedCritical h hb
  have hρ : 0 < ρ ^ 2 := pow_pos he.pos 2
  have ht₀ := he.isTubeOf h.contDiff_invol hY (S := ρ ^ 2 / 4) (by linarith) (by linarith)
  have ht := he.isTubeOf h.contDiff_invol hY (S := ρ ^ 2 / 8) (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := (((ht₀.isCompact_le (ρ ^ 2 / 2)).image_of_continuousOn
    (ht₀.continuousOn.mono fun p (hp : _ ≤ _) => (by linarith :
      fstSq p + sndSq p < 4 * (ρ ^ 2 / 4)))).isBounded).exists_norm_le
  have hCe : ∀ p, fstSq p + sndSq p < 4 * (ρ ^ 2 / 8) → max ‖e p‖ R < max C R + 1 := fun p hp =>
    (max_le_max (hC _ ⟨p, (by linarith : fstSq p + sndSq p ≤ ρ ^ 2 / 2), rfl⟩) le_rfl).trans_lt
      (lt_add_one _)
  have ha : R < max C R + 1 := (le_max_right C R).trans_lt (lt_add_one _)
  have hc := isCollarOf_radial hR ha h.contDiff_invol.continuous h.invol h.contDiff.continuous h.odd
    hJn hfr
  refine ⟨ρ ^ 2 / 8, max C R + 1, ht, ha, by linarith, hc, hCe,
    ht.exists_homotopic_core hc hCe fun z hz hl => ?_⟩
  have h3 : HasStrictFDerivAt f (fderiv ℝ f z) z :=
    h.contDiff.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  refine hasFlatChart_real (OpenPartialHomeomorph.refl E) (mem_univ z) (f' := fderiv ℝ f z) h3
    fun h0 => ?_
  let y : fixedCritical J f := ⟨z, (hb z hz h0).1, h0⟩
  let p₀ : totalSpace (fixedCritical J f) (normalPart J) := zeroTotal y
  have h1 : fstSq p₀ + sndSq p₀ = 0 := by
    change ‖(0 : E)‖ ^ 2 + ‖(0 : E)‖ ^ 2 = 0
    simp
  have h2 := ht.level_apply (p := p₀) (by rw [h1]; linarith)
  rw [he.apply_zero, h1, min_eq_left (by linarith)] at h2
  exact hl.ne' h2

end Euclidean

/-- **The data of an odd function on a sphere.** Let `f` be a smooth real function on
`M ≅ Sⁿ`, regular at its zeros, and `T` a map with `f ∘ T = -f` that is the end of a smooth
involution `J` of `ℝⁿ⁺¹`. There are an odd function `F` on `ℝⁿ⁺¹` with the end `f` and a tube of its
critical points on the fixed set of `J` that satisfy the hypotheses of
`TopComb.OddFunctionTubes.exists_euclidean_cut`. -/
theorem exists_isOddTube_of_sphere {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfr : ∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) {T : M → M} (hT : ∀ s, f (T s) = -f s)
    {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {R₀ : ℝ}
    (hJT : ∀ s, ∀ r > R₀, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) :
    ∃ (F : Euc (n + 1) → ℝ) (R ρ : ℝ) (e : totalSpace (fixedCritical J F) (normalPart J) → _)
      (H : Euc (n + 1) → _), IsOddTransverse J F ∧ IsOddTube J F ρ e H ∧ 0 < R ∧ R₀ < R ∧
      (∀ z, F z = 0 → fderiv ℝ F z = 0 → J z = z ∧ ‖z‖ < R) ∧ (∀ z, R < ‖z‖ → ‖J z‖ = ‖z‖) ∧
      (∀ z, R ≤ ‖z‖ → ∀ t : ℝ, 1 ≤ t → F (t • z) = F z) ∧
      ∀ s, ∀ r ≥ R, F (r • (h s : Euc (n + 1))) = f s := by
  obtain ⟨F, R, hR, hR₀, hF, hb, hFe⟩ := exists_isOddTransverse_extension h hf hfr hT hJ hi hJT
  obtain ⟨ρ, e, H, he⟩ := exists_isOddTube hF (isCompact_fixedCritical hF hb)
  refine ⟨F, R, ρ, e, H, hF, he, hR, hR₀, hb, fun z hz => ?_, fun z hz t ht => ?_, hFe⟩
  · obtain ⟨s, hs⟩ := exists_eq_norm_smul h.toEquiv (hR.trans hz)
    have h1 : J z = ‖z‖ • (h (T s) : Euc (n + 1)) := by
      conv_lhs => rw [hs]
      exact hJT s _ (hR₀.trans hz)
    rw [h1, norm_smul_usph (norm_nonneg z)]
  · obtain ⟨s, hs⟩ := exists_eq_norm_smul h.toEquiv (hR.trans_le hz)
    have h1 : F z = f s := by
      conv_lhs => rw [hs]
      exact hFe s _ hz
    have h2 : F (t • z) = f s := by
      conv_lhs => rw [hs, smul_smul]
      exact hFe s _ (hz.trans (le_mul_of_one_le_left (norm_nonneg z) ht))
    rw [h1, h2]

end TopComb.OddFunctionTubes

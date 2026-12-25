module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.ProductStrip
public import TopComb.TransformationGroups.SemifreeDisks.InvariantField

/-!
# Strips without critical points are products

* `TopComb.exists_product_strip`: if a smooth function `f` on a manifold has no critical point in
  the compact strip `f⁻¹[a, b]` and its level `f⁻¹(a)` is the image of an injective immersion of the
  manifold `M`, then the strip is the image of `M × [a, b]` under a local diffeomorphism of
  `M × ℝ`, bijectively and with `f` as the second coordinate.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE

namespace TopComb

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]

/-- **Strips without critical points are products.** Let the smooth function `f` on the manifold `W`
have no critical point in the compact strip `f⁻¹[a, b]`, and let the level `f⁻¹(a)` be the image of
an injective immersion `i` of `M`, of codimension one. Then there is a local diffeomorphism
`Ψ : M × ℝ → W` with `Ψ(x, a) = i(x)` that maps `M × [a, b]` bijectively onto the strip, with
`f(Ψ(x, t)) = t`. -/
theorem exists_product_strip [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space W]
    [SigmaCompactSpace W] (hdim : finrank ℝ E = n + 1) {f : W → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a ≤ b) (hC : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ u ∈ f ⁻¹' Icc a b, ¬ IsCriticalPointAt I f u) {i : M → W}
    (hi : ContMDiff (𝓡 n) I ∞ i) (hinj : Injective i)
    (hdi : ∀ x, Injective (mfderiv (𝓡 n) I i x)) (hr : range i = f ⁻¹' {a}) :
    ∃ Ψ : M × ℝ → W, IsLocalDiffeomorph (modelQ n) I ∞ Ψ ∧ (∀ x, Ψ (x, a) = i x) ∧
      (∀ x, ∀ t ∈ Icc a b, f (Ψ (x, t)) = t) ∧
      (∀ x x', ∀ t ∈ Icc a b, Ψ (x, t) = Ψ (x', t) → x = x') ∧
      ∀ w, f w ∈ Icc a b → ∃ x t, t ∈ Icc a b ∧ Ψ (x, t) = w := by
  obtain ⟨Z, hZ, hZc, hZ1, hZr⟩ := exists_unitSpeedVectorField_on_strip I f hf a b hC hreg
  have hcomp := exists_globalIntegralCurve_of_compactSupport Z hZ hZc
  obtain ⟨Θ, hΘ, h0, hadd, hint⟩ : ∃ Θ : ℝ → W → W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Θ) ∧
      (∀ u, Θ 0 u = u) ∧ (∀ s t u, Θ (s + t) u = Θ s (Θ t u)) ∧
      ∀ u, IsMIntegralCurve (fun t => Θ t u) Z :=
    ⟨fun t u => curveAt Z hcomp u t, contMDiff_curveAt Z hZ hcomp, curveAt_zero Z hcomp,
      fun s t u => by
        rw [add_comm]
        exact curveAt_add Z (hZ.of_le (m := 1) (by simp)) hcomp u t s,
      curveAt_integralCurve Z hcomp⟩
  have hfi : ∀ x, f (i x) = a := fun x => (hr ▸ mem_range_self x : i x ∈ f ⁻¹' {a})
  have hd : ∀ u t, HasDerivAt (fun t => f (Θ t u)) (mvfderiv I f (Θ t u) (Z (Θ t u))) t :=
    fun u => SemifreeDisks.hasDerivAt_along hf (hint u)
  -- The function along the flow lines that start or end in the strip.
  have hdown : ∀ u, f u ∈ Icc a b → f (Θ (f u - a) u) = a := fun u hu => by
    have h1 : ∀ r ∈ Icc 0 (f u - a), f (Θ r u) ∈ Icc a b := fun r hr => by
      have h2 := SemifreeDisks.le_of_deriv_mem_Icc (hd u) (fun t => hZr _) hr.1
      simp only [h0] at h2
      exact ⟨by linarith [hr.2], h2.1.trans hu.2⟩
    have h3 := SemifreeDisks.eq_sub_of_deriv_eq (hd u) (sub_nonneg.2 hu.1)
      fun r hr => hZ1 _ (h1 r hr)
    simp only [h0] at h3
    linarith
  have hup : ∀ u, f u = a → ∀ t ∈ Icc a b, f (Θ (a - t) u) = t := fun u hu t ht => by
    have hle : ∀ r ∈ Icc (a - t) 0, f (Θ r u) ∈ Icc a b := fun r hr => by
      have h2 := SemifreeDisks.le_of_deriv_mem_Icc (hd u) (fun t => hZr _) hr.2
      simp only [h0] at h2
      exact ⟨by linarith, by linarith [hr.1, ht.2]⟩
    have h3 := SemifreeDisks.eq_sub_of_deriv_eq (hd u) (sub_nonpos.2 ht.1)
      fun r hr => hZ1 _ (hle r hr)
    simp only [h0] at h3
    linarith
  let Ψ : M × ℝ → W := fun p => Θ (a - p.2) (i p.1)
  have hΨ : ContMDiff (modelQ n) I ∞ Ψ :=
    hΘ.comp ((contMDiff_const.sub contMDiff_snd).prodMk (hi.comp contMDiff_fst))
  have hΨa : ∀ x, Ψ (x, a) = i x := fun x => by
    change Θ (a - a) (i x) = i x
    rw [sub_self, h0]
  have hs : ∀ t, ContMDiff I I ∞ (Θ t) := fun t => hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let G : ℝ → W ≃ₘ^∞⟮I, I⟯ W := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun u => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun u => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hs _
      contMDiff_invFun := hs _ }
  -- At the level of `a` the differential is injective.
  have hloc : ∀ x, IsLocalDiffeomorphAt (modelQ n) I ∞ Ψ (x, a) := fun x => by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΨ.contMDiffOn isOpen_univ
      (mem_univ _) (BoundarylessManifold.isInteriorPoint' _) (by simp) ?_ (by simp [hdim])
    have hΨd := hΨ.mdifferentiable (by simp) (x, a)
    let D : Euc n × ℝ →L[ℝ] E := mfderiv (modelQ n) I Ψ (x, a)
    let Di : Euc n →L[ℝ] E := mfderiv (𝓡 n) I i x
    let Df : E →L[ℝ] ℝ := mvfderiv I f (i x)
    let c : E := mfderiv 𝓘(ℝ, ℝ) I (fun t => Ψ (x, t)) a (1 : ℝ)
    have hD : ∀ v s, D (v, s) = Di v + s • c := fun v s => by
      have h1 := mfderiv_prod_eq_add_apply (v := (v, s)) hΨd
      have h2 : (mfderiv (𝓡 n) I (fun z => Ψ (z, a)) x v : E) = Di v :=
        mfderiv_apply_congr_map (I := 𝓡 n) (I' := I) (funext hΨa) x v
      have h3 : (mfderiv 𝓘(ℝ, ℝ) I (fun t => Ψ (x, t)) a s : E) = s • c := by
        let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (fun t => Ψ (x, t)) a
        change L s = s • L 1
        rw [← L.map_smul, smul_eq_mul, mul_one]
      exact h1.trans (congrArg₂ (· + ·) h2 h3)
    have hDi : ∀ v, Df (Di v) = 0 := fun v => by
      have h1 := mfderiv_comp_apply x (hf.mdifferentiable (by simp) (i x))
        (hi.mdifferentiable (by simp) x) v
      rw [show f ∘ i = fun _ => a from funext hfi, mfderiv_const] at h1
      exact h1.symm
    have hDc : Df c = 1 := by
      have h1 : HasDerivAt (fun t => f (Ψ (x, t))) 1 a := by
        have h2 := hd (i x) (a - a)
        rw [sub_self] at h2
        have h3 : mvfderiv I f (Θ 0 (i x)) (Z (Θ 0 (i x))) = -1 := hZ1 _ (by
          rw [mem_preimage, h0, hfi]
          exact left_mem_Icc.2 hab)
        rw [h3, ← sub_self a] at h2
        have h4 := h2.scomp a ((hasDerivAt_id a).const_sub a)
        rw [smul_eq_mul, neg_mul_neg, one_mul] at h4
        exact h4
      have h2 := mfderiv_comp_apply a (g := f) (f := fun t => Ψ (x, t))
        (hf.mdifferentiable (by simp) _)
        ((hΨ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) a) (1 : ℝ)
      have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ fun t => Ψ (x, t)) a (1 : ℝ) : ℝ) = 1 := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun t => f (Ψ (x, t))) a 1 = 1
        rw [fderiv_apply_one_eq_deriv, h1.deriv]
      exact (mfderiv_apply_congr_point f (hΨa x) c).symm.trans (h2.symm.trans h3)
    have hker : ∀ w, D w = 0 → w = 0 := by
      rintro ⟨v, s⟩ hw
      rw [hD] at hw
      have h1 := congrArg Df hw
      rw [map_add, hDi, map_smul, hDc, map_zero, zero_add, smul_eq_mul, mul_one] at h1
      rw [h1, zero_smul, add_zero] at hw
      exact Prod.ext (hdi x (hw.trans (map_zero Di).symm)) h1
    exact (injective_iff_map_eq_zero D).2 hker
  refine ⟨Ψ, fun p => ?_, hΨa, fun x t ht => hup _ (hfi x) t ht, fun x x' t _ h => ?_,
    fun w hw => ?_⟩
  · -- The other points by translation with the flow.
    have h1 : Ψ = fun q => G (a - p.2) (Ψ (q.1, q.2 - p.2 + a)) := funext fun q => by
      change Θ (a - q.2) (i q.1) = Θ (a - p.2) (Θ (a - (q.2 - p.2 + a)) (i q.1))
      rw [← hadd]
      congr 1
      ring
    let S : Diffeomorph (modelQ n) (modelQ n) (M × ℝ) (M × ℝ) ∞ :=
      { toFun := fun q => (q.1, q.2 - p.2 + a)
        invFun := fun q => (q.1, q.2 - a + p.2)
        left_inv := fun q => Prod.ext rfl (by simp)
        right_inv := fun q => Prod.ext rfl (by simp)
        contMDiff_toFun := contMDiff_fst.prodMk
          ((contMDiff_snd.sub contMDiff_const).add contMDiff_const)
        contMDiff_invFun := contMDiff_fst.prodMk
          ((contMDiff_snd.sub contMDiff_const).add contMDiff_const) }
    have h2 : S p = (p.1, a) := Prod.ext rfl (by change p.2 - p.2 + a = a; ring)
    have h3 : IsLocalDiffeomorphAt (modelQ n) I ∞ Ψ (S p) := h2 ▸ hloc p.1
    rw [h1]
    exact ((S.isLocalDiffeomorph p).comp (hg := h3)).comp
      (hg := (G (a - p.2)).isLocalDiffeomorph _)
  · exact hinj ((G (a - t)).injective h)
  · have h1 : Θ (f w - a) w ∈ range i := by
      rw [hr]
      exact hdown w hw
    obtain ⟨x, hx⟩ := h1
    refine ⟨x, f w, hw, ?_⟩
    change Θ (a - f w) (i x) = w
    rw [hx, ← hadd, sub_add_sub_cancel, sub_self, h0]

end TopComb

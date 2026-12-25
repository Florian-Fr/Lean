module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Slab

/-!
# Product strips of a manifold with involution

* `TopComb.SmoothInvolution.IsLevel`: an object `A` is a level of a function `f` on a manifold with
  an involution, by an equivariant immersion that is compatible with the orientations;
* `TopComb.SmoothInvolution.lEquivalent_of_product`: if the strip `f⁻¹[a, b]` is invariant and a
  product `M × [a, b]`, then the objects at its two ends are `L`-equivalent.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {J : W → W} {o : FixedOrientation I (id : W → W) (n + 1)} {o' : FixedOrientation I J (k + 1)}
  {f : W → ℝ} {a b : ℝ}

/-- **Objects as levels.** Let `J` be a map of the manifold `W` with orientations `o` of `W` and
`o'` of the fixed set, and let `f` be a function on `W`. The object `A` is the level `f⁻¹(a)` by the
equivariant injective immersion `i`: a positive frame of `A`, preceded by a vector along which `f`
increases, is positive for `o`, and likewise for the fixed sets. -/
structure IsLevel (A : SmoothInvolution n k M) (o : FixedOrientation I (id : W → W) (n + 1))
    (o' : FixedOrientation I J (k + 1)) (f : W → ℝ) (a : ℝ) (i : M → W) : Prop where
  contMDiff : ContMDiff (𝓡 n) I ∞ i
  injective : Function.Injective i
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡 n) I i x)
  range_eq : range i = f ⁻¹' {a}
  apply_eq : ∀ x, i (A x) = J (i x)
  positive : ∀ x b, A.orientation.Positive x b → ∀ ν : TangentSpace I (i x),
    0 < mvfderiv I f (i x) ν →
      o.Positive (i x) (Fin.cons ν fun j => mfderiv (𝓡 n) I i x (b j))
  fixedPositive : ∀ x b, A.fixedOrientation.Positive x b → ∀ ν : TangentSpace I (i x),
    0 < mvfderiv I f (i x) ν → (mfderiv I I J (i x) ν : E) = ν →
      o'.Positive (i x) (Fin.cons ν fun j => mfderiv (𝓡 n) I i x (b j))

theorem IsLevel.apply_mem {A : SmoothInvolution n k M} {i : M → W} (h : A.IsLevel o o' f a i)
    (x : M) : f (i x) = a :=
  (h.range_eq ▸ mem_range_self x : i x ∈ f ⁻¹' {a})

section Product

variable {Ψ : M × ℝ → W} {c : ℝ}

/-- **The restriction of an orientation to a product strip.** -/
def _root_.TopComb.FixedOrientation.restrictStrip {T : W → W} {m : ℕ} (o : FixedOrientation I T m)
    (hΨ : IsLocalDiffeomorph (modelQ n) I ∞ Ψ) (hc : 0 < c) (hT : MDifferentiable I I T)
    {J' : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1} (hJ : MDifferentiable (modelC n) (modelC n) J')
    (h : ∀ z, Ψ (cylSlab a c (J' z)) = T (Ψ (cylSlab a c z))) :
    FixedOrientation (modelC n) J' m where
  Positive z b := J' z = z ∧ o.Positive (Ψ (cylSlab a c z)) fun j =>
    mfderiv (modelQ n) I Ψ (cylSlab a c z) (mfderiv (modelC n) (modelQ n) (cylSlab a c) z (b j))
  apply_eq_of_positive h := h.1
  orientsNear z hz := by
    set p := cylSlab a c z with hp
    have hl := hΨ p
    have hTp : T (Ψ p) = Ψ p := by rw [← h, hz]
    obtain ⟨G, hG, hGd, hr, hr'⟩ : ∃ G : W → M × ℝ, G (Ψ p) = p ∧
        IsLocalDiffeomorphAt I (modelQ n) ∞ G (Ψ p) ∧ (∀ᶠ y in 𝓝 (Ψ p), Ψ (G y) = y) ∧
        ∀ᶠ y in 𝓝 p, G (Ψ y) = y :=
      ⟨hl.localInverse, hl.localInverse_left_inv hl.localInverse_mem_target,
        hl.localInverse_isLocalDiffeomorphAt, hl.localInverse_eventuallyEq_right,
        hl.localInverse_eventuallyEq_left⟩
    have hΨc : ContinuousAt Ψ p := hl.contMDiffAt.continuousAt
    have hTc : Tendsto (fun y => T (Ψ y)) (𝓝 p) (𝓝 (Ψ p)) := by
      have h1 : ContinuousAt (fun y => T (Ψ y)) p := (hT _).continuousAt.comp hΨc
      simpa only [ContinuousAt, hTp] using h1
    have hT' : ∀ᶠ y in 𝓝 p, MDifferentiableAt (modelQ n) (modelQ n) (fun y => G (T (Ψ y))) y := by
      filter_upwards [hTc.eventually hGd.eventually] with y hy
      exact (hy.mdifferentiableAt (by simp)).comp y
        ((hT _).comp y ((hΨ y).mdifferentiableAt (by simp)))
    have h1 : OrientsNear (modelQ n) (fun y => G (T (Ψ y)))
        (fun y b => o.Positive (Ψ y) fun j => mfderiv (modelQ n) I Ψ y (b j)) p :=
      (o.orientsNear (Ψ p) hTp).comap (by simp only [hTp, hG]) hl hT' (.of_forall fun y => hT _)
        (hTc.eventually hr) (.of_forall fun _ _ _ => Iff.rfl)
    have hs : Continuous (cylSlab (M := M) a c) := (contMDiff_slab (n := n)).continuous
    have h2 : Tendsto (fun y => cylSlab a c (J' y)) (𝓝 z) (𝓝 p) := by
      have h3 : ContinuousAt (fun y => cylSlab a c (J' y)) z :=
        hs.continuousAt.comp (hJ z).continuousAt
      simpa only [ContinuousAt, hz] using h3
    refine (orientsNear_slab hc h1 hT' hJ ?_).congr EventuallyEq.rfl
      (.of_forall fun y hy b => (and_iff_right hy).symm)
    filter_upwards [h2.eventually hr'] with y hy
    rw [← h, hy]

/-- A level of `f` is an end of the cylinder `M × [0, 1]` that is embedded as a product strip. -/
theorem isCylinderEnd_of_isLevel {A : SmoothInvolution n k N} {e : N → W} {i : Icc (0 : ℝ) 1}
    {τ : ℝ} (hA : A.IsLevel o o' f τ e) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hΨ : IsLocalDiffeomorph (modelQ n) I ∞ Ψ) (hc : 0 < c) (hJ : MDifferentiable I I J)
    {J' : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1} (hJd : MDifferentiable (modelC n) (modelC n) J')
    (hJ' : ∀ z, Ψ (cylSlab a c (J' z)) = J (Ψ (cylSlab a c z)))
    (hinj : Function.Injective fun z => Ψ (cylSlab a c z))
    (hfΨ : ∀ z : M × Icc (0 : ℝ) 1, f (Ψ (cylSlab a c z)) = a + c * z.2)
    (h : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M) (hh : ∀ x, Ψ (cylSlab a c (h x, i)) = e x) :
    A.IsCylinderEnd (o.restrictStrip (a := a) hΨ hc mdifferentiable_id (J' := id)
      mdifferentiable_id fun _ => rfl) (o'.restrictStrip (a := a) hΨ hc hJ hJd hJ') i := by
  let θ : M × Icc (0 : ℝ) 1 → W := fun z => Ψ (cylSlab a c z)
  have hsm : ContMDiff (modelC n) (modelQ n) ∞ (cylSlab (M := M) a c) := contMDiff_slab
  have hθ : ContMDiff (modelC n) I ∞ θ := hΨ.contMDiff.comp hsm
  have hθd := hθ.mdifferentiable (by simp)
  have hdθ : ∀ z ν, (mfderiv (modelC n) I θ z ν : E) = mfderiv (modelQ n) I Ψ (cylSlab a c z)
      (mfderiv (modelC n) (modelQ n) (cylSlab a c) z ν) := fun z ν =>
    mfderiv_comp_apply z ((hΨ _).mdifferentiableAt (by simp)) (hsm.mdifferentiable (by simp) z) ν
  have hdf : ∀ z ν, mvfderiv I f (θ z) (mfderiv (modelC n) I θ z ν) = c * heightDeriv z ν := by
    intro z ν
    have h1 : HasDerivAt (fun t : ℝ => a + c * t) c (z.2 : ℝ) := by
      simpa using ((hasDerivAt_id (z.2 : ℝ)).const_mul c).const_add a
    have h2 := mfderiv_comp_apply z (g := fun t : ℝ => a + c * t)
      (f := fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      h1.differentiableAt.mdifferentiableAt
      (((contMDiff_subtypeVal_Icc (n := 1)).comp
        (contMDiff_snd (I := 𝓡 n) (M := M))).mdifferentiable (by simp) z) ν
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv] at h2
    have h3 := mfderiv_comp_apply z (hf.mdifferentiable (by simp) (θ z)) (hθd z) ν
    rw [show f ∘ θ = (fun t : ℝ => a + c * t) ∘ fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ) from
      funext hfΨ] at h3
    exact h3.symm.trans (h2.trans (mul_comm (heightDeriv z ν) c))
  have hv : ∀ x (v : Euc n), (mfderiv (modelC n) I θ (h x, i)
      (((mfderiv (𝓡 n) (𝓡 n) h x v : Euc n), 0) : Euc n × Euc 1) : E) =
        mfderiv (𝓡 n) I e x v := fun x v => by
    have h1 := mfderiv_comp_apply x (g := fun y : M => (y, i)) (f := h) (I'' := modelC n)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (h.mdifferentiable (by simp) x) v
    rw [mfderiv_prod_left] at h1
    have h2 := mfderiv_comp_apply x (g := θ) (f := fun x => (h x, i)) (hθd _)
      ((h.mdifferentiable (by simp) x).prodMk mdifferentiableAt_const) v
    rw [show θ ∘ (fun x => (h x, i)) = e from funext hh] at h2
    exact (h2.trans (congrArg (mfderiv (modelC n) I θ (h x, i)) h1)).symm
  -- Frames of the cylinder and frames of `W`.
  have hfr : ∀ {j : ℕ} x (b : Fin j → Euc n) (ν : Euc n × Euc 1) (l : Fin (j + 1)),
      ((Fin.cons (mfderiv (modelC n) I θ (h x, i) ν) fun j => mfderiv (𝓡 n) I e x (b j) :
        Fin (j + 1) → E) l) = mfderiv (modelQ n) I Ψ (cylSlab a c (h x, i))
          (mfderiv (modelC n) (modelQ n) (cylSlab a c) (h x, i)
            ((Fin.cons ν fun j => (mfderiv (𝓡 n) (𝓡 n) h x (b j), 0) :
              Fin (j + 1) → Euc n × Euc 1) l)) := fun x b ν =>
    Fin.cases (hdθ _ _) fun l => (hv x (b l)).symm.trans (hdθ _ _)
  have hd0 : ∀ x (v v' : E), v = v' → mvfderiv I f (θ (h x, i)) v = mvfderiv I f (e x) v' := by
    rintro x v _ rfl
    exact mfderiv_apply_congr_point f (hh x) v
  refine ⟨h, fun x => hinj ?_, fun x b ν hb hν => ⟨rfl, ?_⟩, fun x b ν hb hν hν' => ?_⟩
  · change θ (J' (h x, i)) = θ (h (A x), i)
    exact ((hJ' _).trans (congrArg J (hh x))).trans ((hA.apply_eq x).symm.trans (hh _).symm)
  · refine (hA.positive x b hb (mfderiv (modelC n) I θ (h x, i) ν) ?_).congr_point (hh x).symm
      fun l => (hfr x b ν l).symm
    exact (mul_pos hc hν).trans_eq ((hdf (h x, i) ν).symm.trans (hd0 x _ _ rfl))
  · have hfix : J' (h x, i) = (h x, i) := hinj (by
      refine (hJ' _).trans ?_
      change J (Ψ (cylSlab a c (h x, i))) = Ψ (cylSlab a c (h x, i))
      rw [hh, ← hA.apply_eq, A.fixedOrientation.apply_eq_of_positive hb])
    refine ⟨hfix, (hA.fixedPositive x b hb (mfderiv (modelC n) I θ (h x, i) ν) ?_ ?_).congr_point
      (hh x).symm fun l => (hfr x b ν l).symm⟩
    · exact (mul_pos hc hν).trans_eq ((hdf (h x, i) ν).symm.trans (hd0 x _ _ rfl))
    · have h1 := mfderiv_mfderiv_of_commute (hθd (h x, i)) (hJd _) (hJ _) hfix
        (.of_forall hJ') ν
      have h2 := h1.trans (congrArg (mfderiv (modelC n) I θ (h x, i)) hν')
      exact (mfderiv_apply_congr_point J (hh x) _).symm.trans h2

/-- **The two ends of a product strip are `L`-equivalent.** Let `J` be a smooth involution of the
manifold `W` with orientations of `W` and of the fixed set, let `A` and `B` be the levels `f⁻¹(a)`
and `f⁻¹(b)`, and let `Ψ : M × ℝ → W` be a local diffeomorphism that maps `M × [a, b]` bijectively
onto the invariant strip `f⁻¹[a, b]`, with `f(Ψ(x, t)) = t` and with the embedding of `A` at
`t = a`. Then `A` and `B` are `L`-equivalent. -/
theorem lEquivalent_of_product [T2Space W] [CompactSpace M] {A : SmoothInvolution n k M}
    {B : SmoothInvolution n k N} {i₀ : M → W} {i₁ : N → W} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hJ : ContMDiff I I ∞ J) (hJi : Function.Involutive J) (hab : a < b)
    (hA : A.IsLevel o o' f a i₀) (hB : B.IsLevel o o' f b i₁)
    (hΨ : IsLocalDiffeomorph (modelQ n) I ∞ Ψ) (hΨ₀ : ∀ x, Ψ (x, a) = i₀ x)
    (hfΨ : ∀ x, ∀ t ∈ Icc a b, f (Ψ (x, t)) = t)
    (hinj : ∀ x x', ∀ t ∈ Icc a b, Ψ (x, t) = Ψ (x', t) → x = x')
    (himg : ∀ w, f w ∈ Icc a b → ∃ x t, t ∈ Icc a b ∧ Ψ (x, t) = w)
    (hJf : ∀ w, f w ∈ Icc a b → f (J w) ∈ Icc a b) : A.LEquivalent B := by
  set c := b - a with hc_def
  have hc : 0 < c := sub_pos.2 hab
  have hac : a + c = b := by rw [hc_def]; ring
  have hsl : ∀ z : M × Icc (0 : ℝ) 1, (cylSlab a c z).2 ∈ Icc a b := fun z => by
    have h1 := mul_nonneg hc.le z.2.2.1
    have h2 := mul_le_mul_of_nonneg_left z.2.2.2 hc.le
    exact ⟨le_add_of_nonneg_right h1, by change a + c * z.2 ≤ b; linarith⟩
  have hsl' : ∀ (x : M) t, t ∈ Icc a b → ∃ z, cylSlab a c z = (x, t) := fun x t ht =>
    ⟨(x, ⟨(t - a) / c, div_nonneg (by linarith [ht.1]) hc.le,
      (div_le_one hc).2 (by linarith [ht.2])⟩), Prod.ext rfl (by
        change a + c * ((t - a) / c) = t
        rw [mul_div_cancel₀ _ hc.ne']
        ring)⟩
  -- The embedding of `M × [0, 1]`.
  let θ : M × Icc (0 : ℝ) 1 → W := fun z => Ψ (cylSlab a c z)
  have hsm : ContMDiff (modelC n) (modelQ n) ∞ (cylSlab (M := M) a c) := contMDiff_slab
  have hθ : ContMDiff (modelC n) I ∞ θ := hΨ.contMDiff.comp hsm
  have hfθ : ∀ z, f (θ z) = a + c * z.2 := fun z => hfΨ z.1 _ (hsl z)
  have hθi : Function.Injective θ := fun z z' h => by
    have h1 : (cylSlab a c z).2 = (cylSlab a c z').2 := by
      rw [← hfΨ z.1 _ (hsl z), ← hfΨ z'.1 _ (hsl z')]
      exact congrArg f h
    refine injective_slab hc (Prod.ext (hinj z.1 z'.1 _ (hsl z) (h.trans ?_)) h1)
    change Ψ ((cylSlab a c z').1, (cylSlab a c z').2) = Ψ (z'.1, (cylSlab a c z).2)
    rw [h1]
    rfl
  have hθr : ∀ w, f w ∈ Icc a b → ∃ z, θ z = w := fun w hw => by
    obtain ⟨x, t, ht, rfl⟩ := himg w hw
    obtain ⟨z, hz⟩ := hsl' x t ht
    exact ⟨z, congrArg Ψ hz⟩
  have hθf : ∀ z, f (θ z) ∈ Icc a b := fun z => by
    have := hsl z
    rwa [← hfΨ z.1 _ (hsl z)] at this
  -- The involution of `M × [0, 1]`.
  have hex : ∀ z, ∃ z', θ z' = J (θ z) := fun z => hθr _ (hJf _ (hθf z))
  choose J' hJ' using hex
  have hJ'i : Function.Involutive J' := fun z => hθi (by rw [hJ', hJ', hJi])
  have hθe : IsEmbedding θ := (hθ.continuous.isClosedEmbedding hθi).isEmbedding
  have hJ'c : Continuous J' := hθe.continuous_iff.2 ((hJ.continuous.comp hθ.continuous).congr
    fun z => (hJ' z).symm)
  have hJ's : ContMDiff (modelC n) (modelC n) ∞ J' := by
    have h1 : ContMDiff (modelC n) (modelQ n) ∞ fun z => cylSlab a c (J' z) := fun z => by
      have hl := hΨ (cylSlab a c (J' z))
      have h2 : ContMDiffAt I (modelQ n) ∞ hl.localInverse (J (θ z)) := by
        rw [← hJ']
        exact hl.contMDiffAt_localInverse
      refine (h2.comp z ((hJ.comp hθ) z)).congr_of_eventuallyEq ?_
      filter_upwards [(hsm.continuous.comp hJ'c).continuousAt.eventually
        hl.localInverse_eventuallyEq_left] with y hy
      refine hy.symm.trans (congrArg hl.localInverse ?_)
      exact hJ' y
    refine (contMDiff_fst.comp h1).prodMk (contMDiff_Icc_of_coe ?_)
    refine (((contMDiff_snd.comp h1).sub (contMDiff_const (c := a))).div_const c).congr fun z => ?_
    change ((J' z).2 : ℝ) = (a + c * (J' z).2 - a) / c
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']
  have hJ'd := hJ's.mdifferentiable (by simp)
  -- The diffeomorphism at the upper end.
  have hex' : ∀ y : N, ∃ x, Ψ (x, b) = i₁ y := fun y => by
    obtain ⟨x, t, ht, h⟩ := himg (i₁ y) (by rw [hB.apply_mem]; exact right_mem_Icc.2 hab.le)
    have h1 : t = b := by rw [← hfΨ x t ht, h, hB.apply_mem]
    exact ⟨x, h1 ▸ h⟩
  choose h₁ hh₁ using hex'
  have hbs : ContMDiff (𝓡 n) (modelQ n) ∞ fun x : M => (x, b) :=
    contMDiff_id.prodMk contMDiff_const
  have hb := right_mem_Icc.2 hab.le
  have hbe : IsEmbedding fun x : M => Ψ (x, b) :=
    ((hΨ.contMDiff.comp hbs).continuous.isClosedEmbedding
      fun x x' h => hinj x x' b hb h).isEmbedding
  have hh₁c : Continuous h₁ := hbe.continuous_iff.2
    (hB.contMDiff.continuous.congr fun y => (hh₁ y).symm)
  have hh₁s : ContMDiff (𝓡 n) (𝓡 n) ∞ h₁ := fun y => by
    have hl := hΨ (h₁ y, b)
    have h2 : ContMDiffAt I (modelQ n) ∞ hl.localInverse (i₁ y) := by
      rw [← hh₁]
      exact hl.contMDiffAt_localInverse
    refine ((contMDiffAt_fst (M := M) (N := ℝ)).comp y
      (h2.comp y (hB.contMDiff y))).congr_of_eventuallyEq ?_
    filter_upwards [((hbs.continuous).comp hh₁c).continuousAt.eventually
      hl.localInverse_eventuallyEq_left] with x hx
    refine congrArg Prod.fst (hx.symm.trans (congrArg hl.localInverse ?_))
    exact hh₁ x
  have hh₁l : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ h₁ := fun y => by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hh₁s.contMDiffOn isOpen_univ
      (mem_univ y) (BoundarylessManifold.isInteriorPoint' y) (by simp) ?_ (by simp)
    have h2 := mfderiv_comp y (g := fun x : M => Ψ (x, b)) (f := h₁)
      ((hΨ.contMDiff.comp hbs).mdifferentiable (by simp) _) (hh₁s.mdifferentiable (by simp) y)
    have h3 := hB.injective_mfderiv y
    rw [← show (fun x : M => Ψ (x, b)) ∘ h₁ = i₁ from funext hh₁, h2] at h3
    exact Function.Injective.of_comp (f := mfderiv (𝓡 n) I (fun x : M => Ψ (x, b)) (h₁ y)) h3
  have hh₁b : Function.Bijective h₁ := ⟨fun y y' h => hB.injective (by rw [← hh₁, h, hh₁]),
    fun x => by
      have h2 : Ψ (x, b) ∈ range i₁ := by rw [hB.range_eq]; exact hfΨ x b hb
      obtain ⟨y, hy⟩ := h2
      exact ⟨y, hinj _ _ b hb ((hh₁ y).trans hy)⟩⟩
  exact ⟨J', _, _, hJ's, hJ'i,
    isCylinderEnd_of_isLevel hA hf hΨ hc (hJ.mdifferentiable (by simp)) hJ'd hJ' hθi hfθ
      (Diffeomorph.refl _ _ _) fun x => by
        rw [slab_zero]
        exact hΨ₀ x,
    isCylinderEnd_of_isLevel hB hf hΨ hc (hJ.mdifferentiable (by simp)) hJ'd hJ' hθi hfθ
      (hh₁l.diffeomorphOfBijective hh₁b) fun x => by
        rw [slab_one, hac, hh₁l.coe_diffeomorphOfBijective hh₁b]
        exact hh₁ x⟩

end Product

end TopComb.SmoothInvolution

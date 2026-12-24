module

public import TopComb.TransformationGroups.SmoothKnots.BaseTubeUniqueness

/-!
# Knot manifolds and diffeomorphisms of pairs

* `TopComb.IsKnotOrbitMap.comp_diffeomorph`: if `φ : M → X` identifies the pair `(M/G, M^G)` with
  `(X, Σ)` and `g : X → X'` is a diffeomorphism with `g(Σ) = Σ'`, then `g ∘ φ` identifies the pair
  `(M/G, M^G)` with `(X', Σ')` (G. E. Bredon, *Introduction to Compact Transformation Groups*,
  Academic Press, 1972, p. 334);
* `TopComb.IsKnotTube.comp_conj`: the tube `(z, y) ↦ τ(z̄, y)`.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

section Transport

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X']
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')} {φ : M → X}

theorem IsKnotTube.comp_diffeomorph {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    (h : IsKnotTube Z φ τ κ) (g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
    (hg : g '' (Subtype.val '' Z) = Subtype.val '' Z') : IsKnotTube Z' (g ∘ φ) τ (g ∘ κ) := by
  obtain ⟨κ', hκ', hκκ⟩ := h.exists_base_inverse
  have h1 : (g ∘ κ) '' {p | 0 ≤ p.1.1} = g '' (κ '' {p | 0 ≤ p.1.1}) := image_comp _ _ _
  refine ⟨h.isLocalDiffeomorph, h.injective, h.map_smul,
    g.contMDiff_toFun.comp_contMDiffOn h.contMDiffOn_base, ?_, ⟨κ' ∘ g.symm, ?_, fun p hp ↦ ?_⟩,
    fun v y ↦ congrArg g (h.proj_eq v y), ?_⟩
  · rw [h1]
    exact g.toHomeomorph.isOpenMap _ h.isOpen_base
  · rw [h1]
    refine hκ'.comp g.contMDiff_invFun.contMDiffOn ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, g.symm_apply_apply]
    exact hx
  · rw [Function.comp_apply, Function.comp_apply, g.symm_apply_apply, hκκ p hp]
  · rw [← hg, ← h.range_zero]
    exact range_comp g _

/-- Diffeomorphisms preserve the boundary. -/
theorem _root_.Diffeomorph.mem_boundary_iff (g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X') (x : X) :
    g x ∈ (𝓡∂ (k + 2 + 1)).boundary X' ↔ x ∈ (𝓡∂ (k + 2 + 1)).boundary X :=
  ((g.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm

/-- **Knot manifolds over diffeomorphic pairs.** If `φ : M → X` identifies `(M/G, M^G)` with
`(X, Σ)`, and `g : X → X'` is a diffeomorphism with `g(Σ) = Σ'`, then `g ∘ φ` identifies
`(M/G, M^G)` with `(X', Σ')`. -/
theorem IsKnotOrbitMap.comp_diffeomorph (hφ : IsKnotOrbitMap n Z φ)
    (g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
    (hg : g '' (Subtype.val '' Z) = Subtype.val '' Z') : IsKnotOrbitMap n Z' (g ∘ φ) := by
  have hinj : Injective g := g.injective
  have hmem : ∀ x, g x ∈ (Subtype.val '' Z' : Set X') ↔ x ∈ (Subtype.val '' Z : Set X) := fun x ↦ by
    rw [← hg, hinj.mem_set_image]
  have hgc : Continuous g := g.contMDiff_toFun.continuous
  refine ⟨⟨⟨g.toHomeomorph.isOpenQuotientMap.comp hφ.isOpenQuotientMap, fun x y ↦ ?_⟩, ?_⟩,
    fun p ↦ ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, hinj.eq_iff, hφ.eq_iff]
  · intro U hU hUZ f
    have h1 : Disjoint (g ⁻¹' U) (Subtype.val '' Z) :=
      disjoint_left.2 fun x hx hxZ ↦ disjoint_left.1 hUZ hx ((hmem x).2 hxZ)
    refine Iff.trans ?_ (hφ.smooth_iff (g ⁻¹' U) (hU.preimage hgc) h1 (f ∘ g))
    refine ⟨fun h ↦ h.comp g.contMDiff_toFun.contMDiffOn fun x hx ↦ hx, fun h ↦ ?_⟩
    have h2 := h.comp (t := g ⁻¹' U) (s := U) g.contMDiff_invFun.contMDiffOn fun x hx ↦ by
      change g (g.symm x) ∈ U
      rwa [g.apply_symm_apply]
    refine h2.congr fun x _ ↦ ?_
    change f x = f (g (g.symm x))
    rw [g.apply_symm_apply]
  · rw [hφ.orbitTypeOf_eq]
    classical
    exact if_congr (hmem _).symm rfl (if_congr (g.mem_boundary_iff _).symm rfl rfl)
  · obtain ⟨N, i₁, i₂, i₃, τ, κ, h⟩ := hφ.exists_tube
    exact ⟨N, i₁, i₂, i₃, τ, g ∘ κ, h.comp_diffeomorph g hg⟩

/-! ### Multiplication by complex numbers and conjugation -/

/-- The multiplication of `ℂⁿ` by a complex number. -/
def complexMul (c : ℂ) (z : FramePair n) : FramePair n := frameRight (conj c) 0 z

theorem complexMul_eq (c : ℂ) (z : FramePair n) :
    complexMul c z = (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [complexMul, frameRight, Complex.conj_re, Complex.conj_im, Complex.zero_re,
      Complex.zero_im]
    module

theorem complexMul_smul (c : ℂ) (g : orthogonalGroup (Fin n) ℝ) (z : FramePair n) :
    complexMul c (g • z) = g • complexMul c z := frameRight_smul _ _ _ _

theorem complexMul_complexMul (c d : ℂ) (z : FramePair n) :
    complexMul c (complexMul d z) = complexMul (c * d) z := by
  rw [complexMul, complexMul, frameRight_frameRight, complexMul]
  simp [mul_comm]

theorem complexMul_one (z : FramePair n) : complexMul 1 z = z := by
  rw [complexMul, map_one, frameRight_one]

theorem contDiff_complexMul :
    ContDiff ℝ ∞ fun p : ℂ × FramePair n ↦ complexMul p.1 p.2 := by
  simp only [complexMul_eq]
  have hr : ContDiff ℝ ∞ fun p : ℂ × FramePair n ↦ p.1.re :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ fun p : ℂ × FramePair n ↦ p.1.im :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℂ × FramePair n ↦ p.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℂ × FramePair n ↦ p.2.2 := contDiff_snd.comp contDiff_snd
  exact ((hr.smul h1).sub (hi.smul h2)).prodMk ((hi.smul h1).add (hr.smul h2))

/-- `θ(c z) = (|c|⁴ θ₀(z), c² θ₁(z))`. -/
theorem gramTheta_complexMul (c : ℂ) (z : FramePair n) :
    gramTheta (complexMul c z) =
      (Complex.normSq c ^ 2 * (gramTheta z).1, c ^ 2 * (gramTheta z).2) := by
  have h1 : pairGram (complexMul c z) =
      ((pairGram z).1 * Complex.normSq c, c ^ 2 * (pairGram z).2) := by
    rw [complexMul, pairGram_frameRight]
    refine Prod.ext ?_ ?_
    · simp
    · simp
      ring
  refine Prod.ext ?_ ?_
  · rw [gramTheta_fst, h1, gramTheta_fst, map_mul, map_pow]
    ring
  · rw [gramTheta_snd, h1, gramTheta_snd]

/-- The complex conjugation of `ℂⁿ`. -/
def pairConj : FramePair n ≃L[ℝ] FramePair n :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.neg ℝ)

theorem pairConj_apply (z : FramePair n) : pairConj z = (z.1, -z.2) := rfl

theorem pairConj_pairConj (z : FramePair n) : pairConj (pairConj z) = z := by
  rw [pairConj_apply, pairConj_apply, neg_neg]

theorem gramTheta_pairConj (z : FramePair n) :
    gramTheta (pairConj z) = ((gramTheta z).1, conj (gramTheta z).2) := by
  have h1 : pairGram (pairConj z) = ((pairGram z).1, conj (pairGram z).2) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [pairConj_apply, pairGram_fst, pairGram_snd_re, pairGram_snd_im]
  refine Prod.ext ?_ ?_
  · rw [gramTheta_fst, h1, gramTheta_fst, Complex.normSq_conj]
  · rw [gramTheta_snd, h1, gramTheta_snd]

/-- **The conjugate tube** `(z, y) ↦ τ(z̄, y)`. -/
theorem IsKnotTube.comp_conj {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    (h : IsKnotTube Z φ τ κ) (hb : IsBaseTube Z κ) :
    IsKnotTube Z φ (fun q : FramePair n × N ↦ τ (pairConj q.1, q.2))
      fun q : (ℝ × ℂ) × N ↦ κ ((q.1.1, conj q.1.2), q.2) := by
  have hc := hb.comp_conj
  let e : (FramePair n × N) ≃ₘ⟮𝓘(ℝ, FramePair n).prod (𝓡 k), 𝓘(ℝ, FramePair n).prod (𝓡 k)⟯
      (FramePair n × N) :=
    { toFun := fun q ↦ (pairConj q.1, q.2)
      invFun := fun q ↦ (pairConj q.1, q.2)
      left_inv := fun q ↦ Prod.ext (pairConj_pairConj q.1) rfl
      right_inv := fun q ↦ Prod.ext (pairConj_pairConj q.1) rfl
      contMDiff_toFun := (pairConj.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      contMDiff_invFun := (pairConj.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd }
  refine ⟨fun q ↦ IsLocalDiffeomorphAt.comp (f := e) (g := τ) (hg := h.isLocalDiffeomorph _)
    (hf := e.isLocalDiffeomorph q), h.injective.comp e.injective, fun g v y ↦ ?_, hc.contMDiffOn,
    hc.isOpen_image, hc.exists_inverse, fun v y ↦ ?_, hc.range_zero⟩
  · beta_reduce
    rw [← h.map_smul]
    congr 2
    exact Prod.ext rfl (smul_neg g v.2).symm
  · beta_reduce
    rw [h.proj_eq, gramTheta_pairConj]

end Transport

end TopComb

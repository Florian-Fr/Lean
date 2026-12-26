module

public import TopComb.InvolutionInvariant.StratumVanishing

@[expose] public section

/-!
# The fixed set in a collar

Let `W` be a compact manifold with an involution `T`, with an equivariant collar of the boundary `M`
with the involution `τ`. At the interior points of the collar the normal spaces of the fixed sets of
`T` and of `τ` have the same dimension (`TopComb.InvolutionInvariant.mem_stratum_iff_proj`). The
part of the fixed set of `T` in the collar has the homotopy type of the part of the fixed set of `τ`
(`TopComb.InvolutionInvariant.subsingleton_absH_collar`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

variable {m : ℕ} {W M X : Type} [TopologicalSpace W] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {T : W → W} {τ : M → M} {i : M → W}
  {c : ClosedCollar W M} {e : X → W} {q : ℕ}

/-- The involution in the coordinates of the collar. -/
theorem invol_param (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) {t : ℝ} (h₀ : 0 ≤ t)
    (h₁ : t < c.size) (y : M) : T (c.param (t, y)) = c.param (t, τ y) := by
  have h₂ := c.dist_param t y h₀ h₁
  have h₃ : c.dist (T (c.param (t, y))) = t := (hc.dist_invol _).trans h₂
  have h₄ := hc.proj_invol _ (h₂.trans_lt h₁)
  rw [c.proj_param t y h₀ h₁] at h₄
  rw [← c.param_dist _ (h₃.trans_lt h₁), h₃, h₄]

/-- **The normal spaces of the fixed set in a collar.** -/
theorem finrank_normalSpace_proj (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hτ : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) {x : W}
    (hx₀ : 0 < c.dist x) (hx₁ : c.dist x < c.size) (hx : T x = x) (hy : τ (c.proj x) = c.proj x) :
    finrank ℝ (normalSpace (𝓡∂ (m + 1)) T x) = finrank ℝ (normalSpace (𝓡 m) τ (c.proj x)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let F := EuclideanSpace ℝ (Fin m)
  let σ : M → W := fun y ↦ c.param (c.dist x, y)
  have hσx : σ (c.proj x) = x := c.param_dist x hx₁
  have hσ : MDifferentiableAt (𝓡 m) (𝓡∂ (m + 1)) σ (c.proj x) :=
    (hc.contMDiff_slice hx₀.le hx₁ _).mdifferentiableAt (n := ∞) (by simp)
  have hp : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡 m) c.proj x :=
    (hc.contMDiffAt_proj hx₁).mdifferentiableAt (n := ∞) (by simp)
  have hT := (hsm x).mdifferentiableAt (n := ∞) (by simp)
  have hτ' := (hτ (c.proj x)).mdifferentiableAt (n := ∞) (by simp)
  have hd := (hc.contMDiff_dist x).mdifferentiableAt (n := ∞) (by simp)
  have hO : ∀ᶠ z in 𝓝 x, c.dist z < c.size :=
    (isOpen_lt c.continuous_dist continuous_const).mem_nhds hx₁
  let a : E →L[ℝ] E := mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T x
  let b : F →L[ℝ] F := mfderiv (𝓡 m) (𝓡 m) τ (c.proj x)
  let P : E →L[ℝ] F := mfderiv (𝓡∂ (m + 1)) (𝓡 m) c.proj x
  let L : F →L[ℝ] E := mfderiv (𝓡 m) (𝓡∂ (m + 1)) σ (c.proj x)
  let δ : E →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c.dist x
  have h₁ (w : F) : P (L w) = w := by
    have h := mfderiv_comp_apply_of_eq (c.proj x) hp hσ hσx w
    rw [show c.proj ∘ σ = id from funext fun y ↦ c.proj_param _ y hx₀.le hx₁, mfderiv_id] at h
    exact h.symm
  have h₂ (v : E) : P (a v) = b (P v) := by
    refine (mfderiv_comp_apply_of_eq x hp hT hx v).symm.trans (Eq.trans ?_
      (mfderiv_comp_apply_of_eq x hτ' hp rfl v))
    exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (hO.mono fun z ↦ hc.proj_invol z)) v
  have h₃ (w : F) : a (L w) = L (b w) := by
    refine (mfderiv_comp_apply_of_eq (c.proj x) hT hσ hσx w).symm.trans (Eq.trans ?_
      (mfderiv_comp_apply_of_eq (c.proj x) hσ hτ' hy w))
    rw [show T ∘ σ = σ ∘ τ from funext fun y ↦ invol_param hc hx₀.le hx₁ y]
  have h₄ (v : E) : δ (a v) = δ v := by
    refine (mfderiv_comp_apply_of_eq x hd hT hx v).symm.trans ?_
    rw [show c.dist ∘ T = c.dist from funext hc.dist_invol]
    rfl
  have h₅ (v : E) (hP : P v = 0) (hδ : δ v = 0) : v = 0 := by
    have hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) c.param (c.dist x, c.proj x) :=
      ((hc.contMDiffOn_param _ ⟨hx₀.le, hx₁⟩).contMDiffAt (by
        filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds hx₀ hx₁)] with z hz
        exact ⟨hz.1.le, hz.2⟩)).mdifferentiableAt (n := ∞) (by simp)
    have h := mfderiv_comp_apply x hq (hd.prodMk hp) v
    have h₆ : mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (c.param ∘ fun z ↦ (c.dist z, c.proj z)) x =
        mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) id x :=
      Filter.EventuallyEq.mfderiv_eq (hO.mono fun z ↦ c.param_dist z)
    rw [h₆, mfderiv_id, mfderiv_prodMk hd hp] at h
    have h₇ : ((δ v, P v) : ℝ × F) = 0 := Prod.ext hδ hP
    exact h.trans ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) c.param
      (c.dist x, c.proj x)) h₇).trans (map_zero _))
  let A : Submodule ℝ E := normalSpace (𝓡∂ (m + 1)) T x
  let B : Submodule ℝ F := normalSpace (𝓡 m) τ (c.proj x)
  have h₈ (v : E) (hv : v ∈ A) : P v ∈ B := by
    have hv : a v = -v := hv
    change b (P v) = -P v
    rw [← h₂, hv, map_neg]
  refine (LinearEquiv.ofBijective ((P : E →ₗ[ℝ] F).restrict h₈) ⟨?_, fun w ↦ ?_⟩).finrank_eq
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦
      Subtype.ext (h₅ v (congrArg Subtype.val hv) ?_)
    have h : a v = -v := v.2
    have h' := h₄ v
    rw [h, map_neg] at h'
    linarith
  · have h : b w = -w := w.2
    refine ⟨⟨L w, ?_⟩, Subtype.ext (h₁ w)⟩
    change a (L w) = -L w
    rw [h₃, h, map_neg]

/-- **The fixed set in a collar.** -/
theorem mem_stratum_iff_proj (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hτ : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) {x : W}
    (hx₀ : 0 < c.dist x) (hx₁ : c.dist x < c.size) :
    x ∈ stratum (𝓡∂ (m + 1)) T q ↔ c.proj x ∈ stratum (𝓡 m) τ q := by
  have h₁ : T x = x ↔ τ (c.proj x) = c.proj x := by
    refine ⟨fun h ↦ by rw [← hc.proj_invol x hx₁, h], fun h ↦ ?_⟩
    have h₂ := invol_param hc hx₀.le hx₁ (c.proj x)
    rwa [h, c.param_dist x hx₁] at h₂
  have h₂ (h : T x = x) := finrank_normalSpace_proj hc hsm hτ hx₀ hx₁ h (h₁.1 h)
  exact ⟨fun h ↦ ⟨h₁.1 h.1, (h₂ h.1).symm.trans h.2⟩,
    fun h ↦ ⟨h₁.2 h.1, (h₂ (h₁.2 h.1)).trans h.2⟩⟩

/-- **The part of the fixed set in a collar** has no cohomology in the degrees in which the part of
the fixed set of the boundary has none. -/
theorem subsingleton_absH_collar (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hτ : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (he : IsOpenEmbedding e) (hr : range e = {x | 0 < c.dist x}) {d : ℕ}
    (h : Subsingleton (AbsH ℝ (stratum (𝓡 m) τ q) d)) {s : ℝ} (hs : 0 < s) (hsc : s < c.size) :
    Subsingleton (AbsH ℝ {x : X | e x ∈ stratum (𝓡∂ (m + 1)) T q ∧ c.dist (e x) < s} d) := by
  set K := {x : X | e x ∈ stratum (𝓡∂ (m + 1)) T q ∧ c.dist (e x) < s}
  have hpos (x : X) : 0 < c.dist (e x) := hr.subset (mem_range_self x)
  let j : C(K, stratum (𝓡 m) τ q) := ⟨fun x ↦ ⟨c.proj (e x),
    (mem_stratum_iff_proj hc hsm hτ (hpos x) (x.2.2.trans hsc)).1 x.2.1⟩,
    (c.continuousOn_proj.comp_continuous (he.continuous.comp continuous_subtype_val)
      fun x ↦ x.2.2.trans hsc).subtype_mk _⟩
  -- the points of the collar in the interior
  let D := {p : ℝ × stratum (𝓡 m) τ q | 0 < p.1 ∧ p.1 < s}
  have hD (p : D) : c.dist (c.param (p.1.1, p.1.2)) = p.1.1 :=
    c.dist_param _ _ p.2.1.le (p.2.2.trans hsc)
  have hDe (p : D) : c.param (p.1.1, p.1.2) ∈ range e := by
    rw [hr]
    exact p.2.1.trans_eq (hD p).symm
  have hcD : Continuous fun p : D ↦ c.param (p.1.1, p.1.2) :=
    c.continuousOn_param.comp_continuous (by fun_prop) fun p ↦ ⟨p.2.1.le, p.2.2.trans hsc⟩
  let G : D → X := fun p ↦ he.isEmbedding.toHomeomorph.symm ⟨_, hDe p⟩
  have hG (p : D) : e (G p) = c.param (p.1.1, p.1.2) :=
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hDe p⟩)
  have hGK (p : D) : G p ∈ K := by
    have h₁ := p.2.2.trans hsc
    refine ⟨(mem_stratum_iff_proj hc hsm hτ (hpos _) ?_).2 ?_, ?_⟩
    · rwa [hG, hD]
    · rw [hG, c.proj_param _ _ p.2.1.le h₁]
      exact p.1.2.2
    · rw [hG, hD]
      exact p.2.2
  have hGc : Continuous G := he.isEmbedding.toHomeomorph.symm.continuous.comp (hcD.subtype_mk hDe)
  let Γ : C(D, K) := ⟨fun p ↦ ⟨G p, hGK p⟩, hGc.subtype_mk hGK⟩
  let r : C(stratum (𝓡 m) τ q, K) :=
    Γ.comp ⟨fun y ↦ ⟨(s / 2, y), half_pos hs, half_lt_self hs⟩, by fun_prop⟩
  let H : (ContinuousMap.id K).Homotopy (r.comp j) :=
    { toFun := fun p ↦ Γ ⟨((1 - p.1) * c.dist (e p.2) + p.1 * (s / 2), j p.2), by
        have h₁ := (convex_Ioo 0 s) ⟨hpos p.2, p.2.2.2⟩ ⟨half_pos hs, half_lt_self hs⟩
          (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
        exact h₁⟩
      continuous_toFun := by
        have h₁ := c.continuous_dist
        have h₂ := he.continuous
        exact Γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun x ↦ by
        have h₁ : (1 - 0) * c.dist (e x) + 0 * (s / 2) = c.dist (e x) := by ring
        have h₂ := c.param_dist (e x) (x.2.2.trans hsc)
        rw [← h₁] at h₂
        exact Subtype.ext (he.injective ((hG _).trans h₂))
      map_one_left := fun x ↦ congrArg Γ (Subtype.ext (Prod.ext (by simp) rfl)) }
  refine ⟨fun a b ↦ ?_⟩
  have h₁ (a : AbsH ℝ K d) : a = absPull j d (absPull r d a) := by
    rw [absPull_absPull, ← absPull_eq_of_homotopy H, absPull_id]
  rw [h₁ a, h₁ b, h.elim (absPull r d a) (absPull r d b)]

end TopComb.InvolutionInvariant

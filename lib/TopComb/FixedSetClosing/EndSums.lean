module

public import TopComb.FixedSetClosing.CylinderEnds
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

@[expose] public section

/-!
# Disjoint unions of cylindrical ends, and pushing a manifold away from its end

* `TopComb.FixedSetClosing.IsCylinderEnd.sum`: the end of a disjoint union;
* `TopComb.FixedSetClosing.isSurgery_of_isSumGluing`: a connected sum `S₁ # S₂` is the connected
  sum along two charts of `S₁ ⊔ S₂`;
* `TopComb.FixedSetClosing.IsCylinderEnd.exists_pushing`: a manifold `N` with a cylindrical end is
  diffeomorphic, by a map that is homotopic to the identity, to the open subset of `N` without the
  points `c(t, a)`, `t ≥ 0`.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

open TopComb.SphereInvolution (inversion)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Disjoint unions -/

section Sum

variable {N₁ N₂ S₁ S₂ S : Type} [TopologicalSpace N₁] [ChartedSpace E N₁] [TopologicalSpace N₂]
  [ChartedSpace E N₂] [TopologicalSpace S₁] [ChartedSpace (Euc d) S₁] [TopologicalSpace S₂]
  [ChartedSpace (Euc d) S₂] [TopologicalSpace S] [ChartedSpace (Euc d) S]
  {c₁ : ℝ × S₁ → N₁} {c₂ : ℝ × S₂ → N₂} {H₁ : N₁ → ℝ} {H₂ : N₂ → ℝ}

/-- The end of a disjoint union. -/
def sumEnd (c₁ : ℝ × S₁ → N₁) (c₂ : ℝ × S₂ → N₂) (q : ℝ × (S₁ ⊕ S₂)) : N₁ ⊕ N₂ :=
  q.2.elim (fun a ↦ .inl (c₁ (q.1, a))) fun a ↦ .inr (c₂ (q.1, a))

/-- **Disjoint unions of manifolds with cylindrical ends.** -/
theorem IsCylinderEnd.sum (h₁ : IsCylinderEnd d E c₁ H₁) (h₂ : IsCylinderEnd d E c₂ H₂) :
    IsCylinderEnd d E (sumEnd c₁ c₂) (Sum.elim H₁ H₂) where
  isLocalDiffeomorph := by
    rintro ⟨t, a | a⟩
    · have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
          (Prod.map (id : ℝ → ℝ) (Sum.inl : S₁ → S₁ ⊕ S₂)) (t, a) :=
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (isLocalDiffeomorph_sumInl a)
      have h4 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, E) ∞
          (sumEnd c₁ c₂ ∘ Prod.map (id : ℝ → ℝ) (Sum.inl : S₁ → S₁ ⊕ S₂)) (t, a) :=
        (h₁.isLocalDiffeomorph (t, a)).comp (hg := isLocalDiffeomorph_sumInl (M' := N₂) _)
      exact h4.of_comp_right h3
    · have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
          (Prod.map (id : ℝ → ℝ) (Sum.inr : S₂ → S₁ ⊕ S₂)) (t, a) :=
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (isLocalDiffeomorph_sumInr a)
      have h4 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, E) ∞
          (sumEnd c₁ c₂ ∘ Prod.map (id : ℝ → ℝ) (Sum.inr : S₂ → S₁ ⊕ S₂)) (t, a) :=
        (h₂.isLocalDiffeomorph (t, a)).comp (hg := isLocalDiffeomorph_sumInr (M := N₁) _)
      exact h4.of_comp_right h3
  injective := by
    rintro ⟨t, a | a⟩ ⟨t', a' | a'⟩ h
    · have h3 := h₁.injective (Sum.inl_injective h)
      exact Prod.ext (congrArg (fun q : ℝ × S₁ ↦ q.1) h3)
        (congrArg (fun q : ℝ × S₁ ↦ (Sum.inl q.2 : S₁ ⊕ S₂)) h3)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · have h3 := h₂.injective (Sum.inr_injective h)
      exact Prod.ext (congrArg (fun q : ℝ × S₂ ↦ q.1) h3)
        (congrArg (fun q : ℝ × S₂ ↦ (Sum.inr q.2 : S₁ ⊕ S₂)) h3)
  continuous := h₁.continuous.sumElim h₂.continuous
  height_apply := by
    rintro ⟨t, a | a⟩
    · exact h₁.height_apply (t, a)
    · exact h₂.height_apply (t, a)
  exists_of_lt := by
    rintro (x | x) hx
    · obtain ⟨q, rfl⟩ := h₁.exists_of_lt x hx
      exact ⟨(q.1, .inl q.2), rfl⟩
    · obtain ⟨q, rfl⟩ := h₂.exists_of_lt x hx
      exact ⟨(q.1, .inr q.2), rfl⟩
  isCompact r := by
    refine (((h₁.isCompact r).image continuous_inl).union
      ((h₂.isCompact r).image continuous_inr)).of_isClosed_subset
      (isClosed_le (h₁.continuous.sumElim h₂.continuous) continuous_const) ?_
    rintro (x | x) hx
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨x, hx, rfl⟩

/-- The two charts of a disjoint union. -/
def sumChart (φ₁ : Euc d → S₁) (φ₂ : Euc d → S₂) : Bool → Euc d → S₁ ⊕ S₂
  | true => fun v ↦ .inl (φ₁ v)
  | false => fun v ↦ .inr (φ₂ v)

/-- **A connected sum of two manifolds** is the connected sum along two charts of their disjoint
union. -/
theorem isSurgery_of_isSumGluing {φ₁ : Euc d → S₁} {φ₂ : Euc d → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
    (h : IsSumGluing φ₁ φ₂ j₁ j₂) : IsSurgery (sumChart φ₁ φ₂) (Sum.elim j₁ j₂) where
  isLocalDiffeomorph b v := by
    cases b
    · exact (h.isLocalDiffeomorph₂ v).comp (hg := isLocalDiffeomorph_sumInr (M := S₁) _)
    · exact (h.isLocalDiffeomorph₁ v).comp (hg := isLocalDiffeomorph_sumInl (M' := S₂) _)
  injective b := by
    cases b
    · exact Sum.inr_injective.comp h.injective₂
    · exact Sum.inl_injective.comp h.injective₁
  eq_of_eq b b' v w hvw := by
    cases b <;> cases b'
    · rfl
    · exact (Sum.inr_ne_inl hvw).elim
    · exact (Sum.inl_ne_inr hvw).elim
    · rfl
  isLocalDiffeomorphAt := by
    rintro (a | a) ha
    · exact IsLocalDiffeomorphAt.of_comp_right (f := Sum.elim j₁ j₂)
        (h.isLocalDiffeomorphAt₁ a fun h' ↦ ha true (congrArg Sum.inl h'))
        (isLocalDiffeomorph_sumInl a)
    · exact IsLocalDiffeomorphAt.of_comp_right (f := Sum.elim j₁ j₂)
        (h.isLocalDiffeomorphAt₂ a fun h' ↦ ha false (congrArg Sum.inr h'))
        (isLocalDiffeomorph_sumInr a)
  glue b v hv := by
    cases b
    · change j₂ (φ₂ v) = j₁ (φ₁ (inversion d v))
      rw [h.glue _ (inversion_ne_zero hv), inversion_inversion]
    · exact h.glue v hv
  exists_of_eq := by
    rintro (a | a) (a' | a') ha ha' haa'
    · exact .inl (congrArg _ (h.injOn₁ (fun h' ↦ ha true (congrArg Sum.inl h'))
        (fun h' ↦ ha' true (congrArg Sum.inl h')) haa'))
    · obtain ⟨v, hv, h1, h2⟩ := h.exists_of_eq a a' (fun h' ↦ ha true (congrArg Sum.inl h'))
        (fun h' ↦ ha' false (congrArg Sum.inr h')) haa'
      exact .inr ⟨true, v, hv, congrArg Sum.inl h1.symm, congrArg Sum.inr h2.symm⟩
    · obtain ⟨v, hv, h1, h2⟩ := h.exists_of_eq a' a (fun h' ↦ ha' true (congrArg Sum.inl h'))
        (fun h' ↦ ha false (congrArg Sum.inr h')) haa'.symm
      refine .inr ⟨false, inversion d v, inversion_ne_zero hv, congrArg Sum.inr h2.symm, ?_⟩
      rw [inversion_inversion]
      exact congrArg Sum.inl h1.symm
    · exact .inl (congrArg _ (h.injOn₂ (fun h' ↦ ha false (congrArg Sum.inr h'))
        (fun h' ↦ ha' false (congrArg Sum.inr h')) haa'))
  exists_eq z := by
    rcases h.union_eq_univ.ge (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨.inl a, fun b ↦ ?_, rfl⟩
      cases b
      · exact Sum.inl_ne_inr
      · exact fun h' ↦ ha (Sum.inl_injective h')
    · refine ⟨.inr a, fun b ↦ ?_, rfl⟩
      cases b
      · exact fun h' ↦ ha (Sum.inr_injective h')
      · exact Sum.inr_ne_inl

end Sum

/-! ### Pushing away from the end -/

/-- **A diffeomorphism of the line onto a negative half-line** that is the identity on
`(-∞, -5/2]`. -/
theorem exists_strictMono_neg : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ StrictMono f ∧ (∀ t, deriv f t ≠ 0) ∧
    (∀ t, f t < 0) ∧ ∀ t ≤ -5 / 2, f t = t := by
  let s : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t + 5)
  let β : ℝ → ℝ := fun t ↦ -(Real.exp (-t) / 20)
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ : ContDiff ℝ ∞ β := by fun_prop
  let f : ℝ → ℝ := fun t ↦ t + s t * (β t - t)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (hs.mul (hβ.sub contDiff_id))
  have hsm : Monotone s := Real.smoothTransition.monotone.comp fun a b h ↦ by linarith
  have hs0 : ∀ t, 0 ≤ s t := fun t ↦ Real.smoothTransition.nonneg _
  have hs1 : ∀ t, s t ≤ 1 := fun t ↦ Real.smoothTransition.le_one _
  have hsd : ∀ t, 0 ≤ deriv s t := fun t ↦ hsm.deriv_nonneg
  have e3 : Real.exp 3 < 21 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    have h3 := Real.exp_pos 1
    nlinarith [mul_pos h3 h3]
  have hl : ∀ t ≤ -5 / 2, s t = 0 := fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr : ∀ t, -2 ≤ t → s t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le (by linarith)
  have hβd : ∀ t, HasDerivAt β (Real.exp (-t) / 20) t := fun t ↦ by
    have := (((hasDerivAt_neg t).exp).div_const 20).neg
    refine this.congr_deriv (by ring)
  have hd : ∀ t, HasDerivAt f (1 + (deriv s t * (β t - t) + s t * (Real.exp (-t) / 20 - 1))) t :=
    fun t ↦ (hasDerivAt_id t).add (((hs.differentiable (by simp) t).hasDerivAt).mul
      ((hβd t).sub (hasDerivAt_id t)))
  have hpos : ∀ t, 0 < 1 + (deriv s t * (β t - t) + s t * (Real.exp (-t) / 20 - 1)) := fun t ↦ by
    have h1 : 0 ≤ deriv s t * (β t - t) := by
      rcases lt_or_ge t (-5 / 2) with h | h
      · have : deriv s t = 0 := by
          have h2 : s =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [Iio_mem_nhds h] with u hu using hl u (le_of_lt hu)
          rw [h2.deriv_eq, deriv_const]
        rw [this, zero_mul]
      · rcases le_or_gt t (-2) with h' | h'
        · refine mul_nonneg (hsd t) ?_
          have : Real.exp (-t) ≤ Real.exp 3 := Real.exp_le_exp.2 (by linarith)
          simp only [β]
          linarith
        · have : deriv s t = 0 := by
            have h2 : s =ᶠ[𝓝 t] fun _ ↦ 1 := by
              filter_upwards [Ioi_mem_nhds h'] with u hu using hr u (le_of_lt hu)
            rw [h2.deriv_eq, deriv_const]
          rw [this, zero_mul]
    have h2 : 0 < 1 + s t * (Real.exp (-t) / 20 - 1) := by
      have h3 := Real.exp_pos (-t)
      rcases (hs1 t).lt_or_eq with h | h
      · nlinarith [mul_nonneg (hs0 t) h3.le]
      · rw [h]
        linarith
    linarith
  refine ⟨f, hf, strictMono_of_deriv_pos fun t ↦ by rw [(hd t).deriv]; exact hpos t,
    fun t ↦ by rw [(hd t).deriv]; exact (hpos t).ne', fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hβ0 : β t < 0 := neg_neg_of_pos (div_pos (Real.exp_pos _) (by norm_num))
    change t + s t * (β t - t) < 0
    rcases le_or_gt (-2) t with h | h
    · rw [hr t h]
      linarith
    · rcases (hs0 t).lt_or_eq with h1 | h1
      · nlinarith [hs1 t]
      · rw [← h1]
        linarith
  · change t + s t * (β t - t) = t
    rw [hl t ht, zero_mul, add_zero]

section Pushing

variable {N S : Type} [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] {c : ℝ × S → N} {H : N → ℝ}

open Classical in
/-- The map `c(t, a) ↦ c(f(t), a)` of an end, extended by the identity. -/
def push (c : ℝ × S → N) (f : ℝ → ℝ) (x : N) : N :=
  if h : ∃ q, c q = x then c (f h.choose.1, h.choose.2) else x

omit [TopologicalSpace N] [TopologicalSpace S] [ChartedSpace E N] [ChartedSpace (Euc d) S] in
theorem push_apply (hc : Injective c) (f : ℝ → ℝ) (q : ℝ × S) :
    push c f (c q) = c (f q.1, q.2) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  refine (dite_eq_left h).trans ?_
  rw [hc h.choose_spec]

omit [TopologicalSpace N] [TopologicalSpace S] [ChartedSpace E N] [ChartedSpace (Euc d) S] in
theorem push_of_notMem {f : ℝ → ℝ} {x : N} (h : x ∉ range c) : push c f x = x := dite_eq_right h

namespace IsCylinderEnd

variable (hc : IsCylinderEnd d E c H)

include hc

theorem push_of_height {f : ℝ → ℝ} (hf : ∀ t ≤ -5 / 2, f t = t) {x : N} (hx : H x ≤ -5 / 2) :
    push c f x = x := by
  by_cases h : ∃ q, c q = x
  · obtain ⟨q, rfl⟩ := h
    rw [hc.height_apply] at hx
    rw [push_apply hc.injective, hf _ ((le_max_left _ _).trans hx)]
  · exact push_of_notMem h

theorem notMem_range {x : N} (hx : x ∉ range c) : H x ≤ -3 :=
  not_lt.1 fun h ↦ hx (hc.exists_of_lt x h)

theorem isLocalDiffeomorph_push {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hd : ∀ t, deriv f t ≠ 0)
    (hf : ∀ t ≤ -5 / 2, f t = t) : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (push c f) := by
  intro x
  by_cases h : x ∈ range c
  · obtain ⟨q, rfl⟩ := h
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
        (Prod.map f (id : S → S)) q :=
      (isLocalDiffeomorph_of_deriv_ne_zero hs (by simp) hd _).prodMap
        ((Diffeomorph.refl (𝓡 d) S ∞).isLocalDiffeomorph _)
    refine IsLocalDiffeomorphAt.of_comp_right (f := push c f) ?_ (hc.isLocalDiffeomorph q)
    refine isLocalDiffeomorphAt_congr (h1.comp (hg := hc.isLocalDiffeomorph _)) (.of_forall ?_)
    exact fun q' ↦ push_apply hc.injective f q'
  · refine isLocalDiffeomorphAt_congr ((Diffeomorph.refl 𝓘(ℝ, E) N ∞).isLocalDiffeomorph x) ?_
    have h1 : H x < -5 / 2 := (hc.notMem_range h).trans_lt (by norm_num)
    filter_upwards [(isOpen_lt hc.continuous continuous_const).mem_nhds h1] with y hy
      using hc.push_of_height hf (le_of_lt hy)

theorem injective_push {f : ℝ → ℝ} (hm : StrictMono f) : Injective (push c f) := by
  have h1 : ∀ x, x ∉ range c → push c f x ∉ range c := fun x hx ↦ by rwa [push_of_notMem hx]
  have h2 : ∀ q, push c f (c q) ∈ range c := fun q ↦ ⟨_, (push_apply hc.injective f q).symm⟩
  intro x y hxy
  by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    rw [push_apply hc.injective, push_apply hc.injective] at hxy
    have h3 := hc.injective hxy
    exact congrArg c (Prod.ext (hm.injective (Prod.ext_iff.1 h3).1) (Prod.ext_iff.1 h3).2)
  · obtain ⟨p, rfl⟩ := hx
    exact (h1 y hy (hxy ▸ h2 p)).elim
  · obtain ⟨q, rfl⟩ := hy
    exact (h1 x hx (hxy ▸ h2 q)).elim
  · rwa [push_of_notMem hx, push_of_notMem hy] at hxy

/-- Families of pushes are continuous. -/
theorem continuous_push {X : Type} [TopologicalSpace X] {g : X → ℝ → ℝ}
    (hgc : Continuous fun p : X × ℝ ↦ g p.1 p.2) (hg : ∀ τ, ∀ t ≤ -5 / 2, g τ t = t) :
    Continuous fun p : X × N ↦ push c (g p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨τ, x⟩ ↦ ?_
  by_cases h : x ∈ range c
  · obtain ⟨q, rfl⟩ := h
    have h1 : IsOpenEmbedding (Prod.map (id : X → X) c) :=
      IsOpenEmbedding.id.prodMap hc.isOpenEmbedding
    have h2 : ContinuousAt ((fun p : X × N ↦ push c (g p.1) p.2) ∘ Prod.map (id : X → X) c)
        (τ, q) := by
      have h3 : Continuous fun p : X × (ℝ × S) ↦ c (g p.1 p.2.1, p.2.2) :=
        hc.isOpenEmbedding.continuous.comp ((hgc.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
      exact h3.continuousAt.congr (.of_forall fun p ↦ (push_apply hc.injective _ p.2).symm)
    exact h1.continuousAt_iff.1 h2
  · have h1 : H x < -5 / 2 := (hc.notMem_range h).trans_lt (by norm_num)
    refine continuousAt_snd.congr ?_
    filter_upwards [((isOpen_lt hc.continuous continuous_const).preimage
      (continuous_snd (X := X))).mem_nhds h1] with y hy
    exact (hc.push_of_height (hg y.1) (le_of_lt hy)).symm

/-- **Pushing a manifold away from its end.** -/
theorem exists_pushing : ∃ (σ : N → N) (f : ℝ → ℝ) (D : unitInterval × N → N), Injective σ ∧
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ ∧ (∀ t, f t < 0) ∧ (∀ q, σ (c q) = c (f q.1, q.2)) ∧
    (∀ x, H x ≤ -5 / 2 → σ x = x) ∧ Continuous D ∧ (∀ x, D (0, x) = x) ∧ (∀ x, D (1, x) = σ x) ∧
    (∀ τ x, x ∉ range c → D (τ, x) = x) ∧
    ∀ τ q, ∃ t, D (τ, c q) = c (t, q.2) ∧ (t < 0 ∨ t ≤ q.1) := by
  obtain ⟨f, hs, hm, hd, h₀, h₁⟩ := exists_strictMono_neg
  let g : unitInterval → ℝ → ℝ := fun τ t ↦ (1 - (τ : ℝ)) * t + τ * f t
  have hg : ∀ τ, ∀ t ≤ -5 / 2, g τ t = t := fun τ t ht ↦ by
    simp only [g, h₁ t ht]
    ring
  refine ⟨push c f, f, fun p ↦ push c (g p.1) p.2, hc.injective_push hm,
    hc.isLocalDiffeomorph_push hs hd h₁, h₀, push_apply hc.injective f,
    fun x hx ↦ hc.push_of_height h₁ hx, ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun τ x hx ↦ push_of_notMem hx, fun τ q ↦ ⟨g τ q.1, push_apply hc.injective _ q, ?_⟩⟩
  · have := hs.continuous
    exact hc.continuous_push (by fun_prop) hg
  · by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      simp [push_apply hc.injective, g]
    · exact push_of_notMem h
  · by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      simp [push_apply hc.injective, g]
    · exact (push_of_notMem h).trans (push_of_notMem h).symm
  · have h2 := τ.2.1
    have h3 := τ.2.2
    have h4 := h₀ q.1
    rcases lt_or_ge q.1 0 with h | h
    · left
      rcases h2.lt_or_eq with h5 | h5
      · have := mul_neg_of_pos_of_neg h5 h4
        have h6 : (1 - (τ : ℝ)) * q.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le
        simp only [g]
        linarith
      · simp only [g, ← h5]
        linarith
    · right
      have : (τ : ℝ) * f q.1 ≤ τ * q.1 := mul_le_mul_of_nonneg_left (by linarith) h2
      simp only [g]
      linarith

end IsCylinderEnd

end Pushing

end TopComb.FixedSetClosing

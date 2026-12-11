module

public import TopComb.MW.GenPos.PushOffK.Caps

@[expose] public section

/-!
# The collar off the obstacle, in barycentric coordinates

**Main result** (`TopComb.MW.PushOffK.exists_collar`). Let `Xs F` be a complex in barycentric
coordinates, and let `W ⊆ WL` be vertex sets spanning full subcomplexes `Dom F W ⊆ XiOf F WL`
(`J ⊆ L`). Assume the cap hypotheses (`TopComb.MW.PushOffK.CapData`): faces in `W` have at most `k + 1`
vertices, the links of faces in `W` are PL spheres of the right dimension, `k + w + 3 ≤ m`,
`2 k + 3 ≤ m`, `dim XiOf F WL ≤ w + 1`, and `dim O ≤ m - k - 3`. Then there is a PL embedding
`Â` of `Dom F W × [0,1]` into `Xs F` with:
* `Â (z, 0) = z`;
* `Â (z, t)` off `XiOf F WL` and off `O` for `t > 0`;
* `‖Â (z, t) - z‖ ≤ t`.

`Â` is the collar map `TopComb.MW.PushOffK.collarMap` of the caps `Ψ` (`TopComb.MW.PushOffK.exists_capInv`).
A point `Â (z, t)` with `t > 0` is `(1 - t) a + t Ψ d`: here `d` lies in the open dual cell of
`σ = amax d`, `a` lies on the simplex of `σ`, and `Ψ d` lies in the link of `σ`. Injectivity:
* if the two faces agree, the coordinates on `σ` determine `t`, `a` and `Ψ d`;
* if they differ, the later cap avoids the radial projection of the earlier join (`CapInv.gen`).
-/

noncomputable section

open Set Module TopComb Finset TauCeti

namespace TopComb.MW.PushOffK

variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V → Prop} {W : Finset V}

/-- The full subcomplex spanned by `WL` (the obstacle). -/
def XiOf (F : Finset V → Prop) (WL : Finset V) : Set (V → ℝ) := {z | z ∈ Xs F ∧ SuppIn z WL}

omit [DecidableEq V] in
theorem supp_nonempty_of_sum {z : V → ℝ} (h : ∑ x, z x = 1) : (supp z).Nonempty := by
  by_contra h'
  rw [Finset.not_nonempty_iff_eq_empty] at h'
  have : ∀ x, z x = 0 := fun x => by
    by_contra hx; have := mem_supp.2 hx; rw [h'] at this; exact Finset.notMem_empty _ this
  simp [this] at h

theorem dom_eq_iUnion (hF : IsFaces F) : Dom F W = ⋃ σ ∈ facesJ F W, dual F W σ := by
  ext z
  constructor
  · intro hz
    exact Set.mem_iUnion₂.2 ⟨amax z, mem_facesJ.2 (amax_face hF hz), hz, le_rfl⟩
  · intro hz
    obtain ⟨σ, -, hz⟩ := Set.mem_iUnion₂.1 hz
    exact hz.1

section Collar

variable {Ξ O : Set (V → ℝ)} {Ψ : (V → ℝ) → V → ℝ}

/-- **The representation** of a collar point at positive height: `Â (z, t) = (1 - t) a + t Ψ d`
and `z = (1 - t) a + t d`, with `d` in the open dual cell of a face `σ` and `a` on the simplex of
`σ`. -/
theorem collarMap_rep (hF : IsFaces F) {z : V → ℝ} (hz : z ∈ Dom F W) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : ∃ σ ∈ facesJ F W, ∃ d ∈ odual F W σ, ∃ a ∈ stdSimplex σ,
      (∀ x, 0 ≤ a x) ∧ collarMap Ψ (z, t) = (1 - t) • a + t • Ψ d ∧ z = (1 - t) • a + t • d := by
  set d := t⁻¹ • wfD z t
  have hd : d ∈ Dom F W := wfD_mem_dom hz ht
  refine ⟨amax d, mem_facesJ.2 (amax_face hF hd), d, mem_dual_amax hd, ?_⟩
  rcases ht.2.lt_or_eq with ht1 | rfl
  · set a := (1 - t)⁻¹ • wfA z t
    have ha : a ∈ Dom F W := wfA_mem_dom hF hz ⟨ht.1.le, ht1⟩
    refine ⟨a, ⟨fun x hx => ?_, ha.1.2.1⟩, ha.1.1, collarMap_eq Ψ z ht1.ne,
      wf_split z ht.1.ne' ht1.ne⟩
    by_contra h
    exact hx (supp_wfA_subset_amax hz ht.1 (mem_supp.2 h))
  · refine ⟨bary (amax d), ⟨fun x hx => bary_of_notMem hx,
      sum_bary (amax_nonempty hd.1)⟩, bary_nonneg _, ?_, ?_⟩
    · rw [collarMap_one]
      simp [d, wfD_one]
    · simp [d, wfD_one]

/-- A point `(1 - t) a + t c` with `a` on the simplex of `σ` and `c` in the link of `σ` lies in
`Xs F`. -/
theorem join_mem_Xs (hF : IsFaces F) {σ : Finset V} {a c : V → ℝ} (ha : a ∈ stdSimplex σ)
    (ha0 : ∀ x, 0 ≤ a x) (hc : c ∈ Lk F σ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • a + t • c ∈ Xs F := by
  obtain ⟨⟨hc0, hc1, -⟩, -, hcF⟩ := hc
  have hsum : ∑ x, ((1 - t) • a + t • c) x = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha.2, hc1]
    ring
  refine ⟨fun x => ?_, hsum, hF _ _ hcF (fun x hx => ?_) (supp_nonempty_of_sum hsum)⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := ha0 x; have := hc0 x
    nlinarith [ht.1, ht.2]
  · rw [mem_supp] at hx
    rw [Finset.mem_union]
    by_cases hxσ : x ∈ σ
    · exact .inr hxσ
    · refine .inl (mem_supp.2 fun h0 => hx ?_)
      simp [ha.1 x hxσ, h0]

/-- **The collar** in barycentric coordinates. -/
theorem exists_collar {WL : Finset V} {m k w : ℕ} (D : CapData (XiOf F WL) O F W m k w)
    (hWL : W ⊆ WL) :
    ∃ A : (V → ℝ) × ℝ → V → ℝ, TauCeti.IsPLOn A (Dom F W ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn A (Dom F W ×ˢ Icc (0 : ℝ) 1) ∧ (∀ z ∈ Dom F W, A (z, 0) = z) ∧
      MapsTo A (Dom F W ×ˢ Icc (0 : ℝ) 1) (Xs F) ∧
      (∀ z ∈ Dom F W, ∀ t ∈ Ioc (0 : ℝ) 1, A (z, t) ∉ XiOf F WL ∧ A (z, t) ∉ O) ∧
      ∀ z ∈ Dom F W, ∀ t ∈ Icc (0 : ℝ) 1, ‖A (z, t) - z‖ ≤ t := by
  have hF := D.faces
  obtain ⟨Ψ, hΨ⟩ := exists_capInv D
  have hΨpl : TauCeti.IsPLOn Ψ (Dom F W) := by
    rw [dom_eq_iUnion hF]
    exact isPLOn_biUnion _ (fun σ _ => isCompactPolyhedron_dual hF σ) hΨ.pl
  -- the cap point of a representation
  have hcap : ∀ σ ∈ facesJ F W, ∀ d ∈ odual F W σ, Ψ d ∈ Lk F σ := fun σ hσ d hd =>
    hΨ.lk σ hσ (odual_subset_dual hd)
  -- avoidance, at positive height
  have havoid : ∀ z ∈ Dom F W, ∀ t ∈ Ioc (0 : ℝ) 1,
      collarMap Ψ (z, t) ∉ XiOf F WL ∧ collarMap Ψ (z, t) ∉ O := by
    intro z hz t ht
    obtain ⟨σ, hσ, d, hd, a, ha, ha0, hA, -⟩ := collarMap_rep (Ψ := Ψ) hF hz ht
    have hc := hcap σ hσ d hd
    rw [hA]
    constructor
    · rintro ⟨-, hW'⟩
      refine hΨ.avoidΞ σ hσ d hd ⟨hc.1, fun x hx => ?_⟩
      have h0 := hW' x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      have ha0 : a x = 0 := ha.1 x fun h => hx (hWL ((mem_facesJ.1 hσ).2.1 h))
      rw [ha0, mul_zero, zero_add] at h0
      exact (mul_eq_zero.1 h0).resolve_left ht.1.ne'
    · intro hO
      exact hΨ.avoidO σ hσ d hd ⟨hc.2.1, hc.1.2.1, a, ha.1, t, ht, hO⟩
  refine ⟨collarMap Ψ, isPLOn_collarMap hF hΨpl, ?_, fun z hz => collarMap_zero hz.1.1 hz.1.2.1 Ψ,
    ?_, havoid, ?_⟩
  · -- injectivity
    rintro ⟨z₁, t₁⟩ ⟨hz₁, ht₁⟩ ⟨z₂, t₂⟩ ⟨hz₂, ht₂⟩ heq
    change z₁ ∈ Dom F W at hz₁
    change z₂ ∈ Dom F W at hz₂
    change t₁ ∈ Icc (0 : ℝ) 1 at ht₁
    change t₂ ∈ Icc (0 : ℝ) 1 at ht₂
    have hdomΞ : ∀ z ∈ Dom F W, z ∈ XiOf F WL := fun z hz =>
      ⟨hz.1, fun x hx => hz.2 x fun h => hx (hWL h)⟩
    rcases ht₁.1.eq_or_lt with rfl | ht₁0 <;> rcases ht₂.1.eq_or_lt with rfl | ht₂0
    · rw [collarMap_zero hz₁.1.1 hz₁.1.2.1, collarMap_zero hz₂.1.1 hz₂.1.2.1] at heq
      rw [heq]
    · exfalso
      rw [collarMap_zero hz₁.1.1 hz₁.1.2.1] at heq
      exact (havoid z₂ hz₂ t₂ ⟨ht₂0, ht₂.2⟩).1 (heq ▸ hdomΞ z₁ hz₁)
    · exfalso
      rw [collarMap_zero hz₂.1.1 hz₂.1.2.1] at heq
      exact (havoid z₁ hz₁ t₁ ⟨ht₁0, ht₁.2⟩).1 (heq.symm ▸ hdomΞ z₂ hz₂)
    obtain ⟨σ₁, hσ₁, d₁, hd₁, a₁, ha₁, -, hA₁, hz₁e⟩ :=
      collarMap_rep (Ψ := Ψ) hF hz₁ ⟨ht₁0, ht₁.2⟩
    obtain ⟨σ₂, hσ₂, d₂, hd₂, a₂, ha₂, -, hA₂, hz₂e⟩ :=
      collarMap_rep (Ψ := Ψ) hF hz₂ ⟨ht₂0, ht₂.2⟩
    rw [hA₁, hA₂] at heq
    have hc₁ := hcap σ₁ hσ₁ d₁ hd₁
    have hc₂ := hcap σ₂ hσ₂ d₂ hd₂
    by_cases hσσ : σ₁ = σ₂
    · subst hσσ
      -- the sum over `σ₁` reads off `t`
      have hsum : ∀ (a c : V → ℝ) (t : ℝ), a ∈ stdSimplex σ₁ → (∀ v ∈ σ₁, c v = 0) →
          ∑ x ∈ σ₁, ((1 - t) • a + t • c) x = 1 - t := by
        intro a c t ha hc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_congr rfl hc, Finset.sum_const_zero, mul_zero, add_zero]
        rw [← sum_eq_sum_of_suppIn ha.1, ha.2, mul_one]
      have htt : t₁ = t₂ := by
        have h1 := hsum a₁ _ t₁ ha₁ hc₁.2.1
        have h2 := hsum a₂ _ t₂ ha₂ hc₂.2.1
        rw [heq] at h1
        linarith
      subst htt
      -- off `σ₁`, the points agree with `t • Ψ d`
      have hcc : Ψ d₁ = Ψ d₂ := by
        funext x
        by_cases hx : x ∈ σ₁
        · rw [hc₁.2.1 x hx, hc₂.2.1 x hx]
        · have := congrFun heq x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha₁.1 x hx, ha₂.1 x hx,
            mul_zero, zero_add] at this
          exact mul_left_cancel₀ ht₁0.ne' this
      have hdd := hΨ.inj σ₁ hσ₁ (odual_subset_dual hd₁) (odual_subset_dual hd₂) hcc
      have haa : (1 - t₁) • a₁ = (1 - t₁) • a₂ := by
        rw [hcc] at heq
        exact add_right_cancel heq
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      rw [hz₁e, hz₂e, haa, hdd]
    · exfalso
      -- the later cap avoids the earlier join
      have hmem : ∀ {σ σ' : Finset V} {a c a' c' : V → ℝ} {t t' : ℝ} {d' : V → ℝ},
          a ∈ stdSimplex σ → c ∈ Lk F σ → t ∈ Ioc (0 : ℝ) 1 → a' ∈ stdSimplex σ' →
          d' ∈ dual F W σ' → c' = Ψ d' → t' ∈ Icc (0 : ℝ) 1 →
          (1 - t) • a + t • c = (1 - t') • a' + t' • c' →
          c ∈ radial σ (joinFace σ' (Ψ '' dual F W σ')) := by
        intro σ σ' a c a' c' t t' d' ha hc ht ha' hd' hc' ht' he
        exact ⟨hc.2.1, hc.1.2.1, a, ha.1, t, ht, a', ha', c', ⟨d', hd', hc'.symm⟩, t', ht', he⟩
      rcases hΨ.gen σ₁ hσ₁ σ₂ hσ₂ hσσ with h1 | h1
      · exact h1 d₁ hd₁ (hmem ha₁ hc₁ ⟨ht₁0, ht₁.2⟩ ha₂ (odual_subset_dual hd₂) rfl ht₂ heq)
      · exact h1 d₂ hd₂ (hmem ha₂ hc₂ ⟨ht₂0, ht₂.2⟩ ha₁ (odual_subset_dual hd₁) rfl ht₁
          heq.symm)
  · -- into `Xs F`
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    change z ∈ Dom F W at hz
    change t ∈ Icc (0 : ℝ) 1 at ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [collarMap_zero hz.1.1 hz.1.2.1]; exact hz.1
    obtain ⟨σ, hσ, d, hd, a, ha, ha0, hA, -⟩ := collarMap_rep (Ψ := Ψ) hF hz ⟨ht0, ht.2⟩
    rw [hA]
    exact join_mem_Xs hF ha ha0 (hcap σ hσ d hd) ht
  · -- closeness
    intro z hz t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [collarMap_zero hz.1.1 hz.1.2.1]; simp
    obtain ⟨σ, hσ, d, hd, a, ha, -, hA, hze⟩ := collarMap_rep (Ψ := Ψ) hF hz ⟨ht0, ht.2⟩
    have hc := hcap σ hσ d hd
    rw [hA]
    rw [hze]
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0.le]
    refine mul_le_of_le_one_right ht0.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_)
    have h1 : Ψ d x ≤ 1 := hc.1.2.1 ▸ Finset.single_le_sum (fun y _ => hc.1.1 y) (mem_univ x)
    have h2 : d x ≤ 1 := hd.1.1.2.1 ▸ Finset.single_le_sum (fun y _ => hd.1.1.1 y) (mem_univ x)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hc.1.1 x, hd.1.1.1 x]

end Collar

end TopComb.MW.PushOffK

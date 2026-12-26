module

public import TopComb.IndexClasses.ComplexBundles

@[expose] public section

/-!
# Cycles given by smooth sections

Let `S` be a smooth section over an open set `O ⊆ X` of the pull back of a bundle `ξ` over `K` along
`g : O → K`, transverse to zero and with a compact zero set `A`
(`TopComb.BaseBordism.IsTransverseZeroSet`).

* `TopComb.IndexClasses.exists_cycle_of_section`: there is a cycle with the zero set `A` that is a
  positive multiple of `S` near `A`.
* `TopComb.IndexClasses.OrBundle.IsCarrier`: `K` itself is the zero set of the cycle `c`. Then the
  index of the form `(x, y) ↦ ⟨x y, c⟩` on `Hᵐ(K; ℝ)` is `⟨L_{2m}(ξ), c⟩`
  (`TopComb.IndexClasses.OrBundle.IsCarrier.cupIndex_lam`).
-/

noncomputable section

open Set Function Topology Module Bornology Filter
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped ContDiff unitInterval

namespace TopComb.IndexClasses

section Collapse

variable {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} {O : Set X}
  {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

/-- **The cycle of a section**: near its zero set `A` it is the section up to positive factors. -/
theorem exists_cycle_of_section (H : IsTransverseZeroSet P O g Q S A) :
    ∃ (c : C(X, ThomSpace P)) (_ : zeroSet c = A) (hO : finiteSet c ⊆ O) (t : C(finiteSet c, ℝ)),
      IsCycle c ∧ (∀ x, 0 < t x) ∧ (∀ x, (finiteMap c x).pt = g (inclusionMap hO x)) ∧
        ∀ x, (finiteMap c x).vec = t x • S x := by
  classical
  obtain ⟨V, hV, hAV, hVO, hVc⟩ :=
    exists_open_between_and_isCompact_closure H.isCompact H.isOpen H.subset
  obtain ⟨β, hβ, hβr, hβV, -⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV H.isClosed hAV
  have hV' : V ⊆ O := subset_closure.trans hVO
  have hβ₀ (x) : 0 ≤ β x := (hβr ⟨x, rfl⟩).1
  have hβ₁ (x) : x ∈ V ↔ β x ≠ 0 := by rw [← hβV, mem_support]
  let u (x : V) : Tot P := .of (g ⟨x, hV' x.2⟩) ((β x)⁻¹ • S x) (by
    rw [map_smul, H.apply_section ⟨x, hV' x.2⟩])
  have hu : Continuous u := Tot.continuous_iff.2 ⟨by
    change Continuous fun x : V ↦ g ⟨x, hV' x.2⟩
    fun_prop, ((hβ.continuous.comp continuous_subtype_val).inv₀ fun x : V ↦ (hβ₁ x).1 x.2).smul
      (H.continuous_section.comp (continuous_inclusion hV'))⟩
  let c₀ : X → ThomSpace P := fun x ↦ if h : x ∈ V then .coe (u ⟨x, h⟩) else .infty
  have hc₀ (x : V) : c₀ x = .coe (u x) := dite_eq_left x.2
  have hc₁ (x) (h : x ∉ V) : c₀ x = .infty := dite_eq_right h
  have hc₂ (x) (h : c₀ x ≠ .infty) : x ∈ V := by
    by_contra h'
    exact h (hc₁ x h')
  have hc : Continuous c₀ := by
    refine ThomSpace.continuous_iff.2 ⟨fun a ha ↦ ?_, fun R ↦ ?_⟩
    · refine (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨a, hc₂ a ha⟩)).1 ?_
      exact ((ThomSpace.continuous_coe.comp hu).congr fun x ↦ (hc₀ x).symm).continuousAt
    · have h₁ : IsClosed (closure V ∩ (fun x ↦ R * β x - ‖S x‖) ⁻¹' Ici 0) :=
        ((continuous_const.mul hβ.continuous).continuousOn.sub
          (H.contDiffOn.continuousOn.mono hVO).norm).preimage_isClosed_of_isClosed isClosed_closure
            isClosed_Ici
      convert h₁ using 1
      ext x
      have key (hx : x ∈ V) : ‖(β x)⁻¹ • S x‖ ≤ R ↔ 0 ≤ R * β x - ‖S x‖ := by
        have h₃ : 0 < β x := (hβ₀ x).lt_of_ne ((hβ₁ x).1 hx).symm
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hβ₀ x), inv_mul_le_iff₀ h₃, mul_comm,
          sub_nonneg]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hx : x ∈ V := hc₂ x (hzx ▸ ThomSpace.coe_ne_infty z)
        obtain rfl := ThomSpace.coe_injective (hzx.trans (hc₀ ⟨x, hx⟩))
        exact ⟨subset_closure hx, (key hx).1 hz⟩
      · rintro ⟨hx, hx'⟩
        have hxV : x ∈ V := by
          by_contra h
          have h₃ : β x = 0 := by_contra fun h' ↦ h ((hβ₁ x).2 h')
          have h₄ : S x = 0 := by
            rwa [mem_preimage, h₃, mul_zero, zero_sub, mem_Ici, neg_nonneg, norm_le_zero_iff]
              at hx'
          exact h (hAV ((H.mem_iff x).2 ⟨hVO hx, h₄⟩))
        exact ⟨u ⟨x, hxV⟩, (key hxV).2 hx', (hc₀ ⟨x, hxV⟩).symm⟩
  let c : C(X, ThomSpace P) := ⟨c₀, hc⟩
  have hfin (x) (h : x ∈ finiteSet c) : x ∈ V := hc₂ x h
  have hmap (x : finiteSet c) : finiteMap c x = u ⟨x, hfin x x.2⟩ :=
    ThomSpace.coe_injective ((coe_finiteMap c x).trans (hc₀ ⟨x, hfin x x.2⟩))
  have hvec (x) (hx : x ∈ V) : (c x).vec = (β x)⁻¹ • S x := congrArg ThomSpace.vec (hc₀ ⟨x, hx⟩)
  have hproj (x) (hx : x ∈ V) : (c x).proj = Q x :=
    (congrArg ThomSpace.proj (hc₀ ⟨x, hx⟩)).trans (H.proj_eq ⟨x, hV' hx⟩).symm
  have hzero : zeroSet c = A := by
    ext x
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun h' ↦ ThomSpace.coe_ne_infty _
      ((hc₀ ⟨x, hAV h⟩).symm.trans h'), ?_⟩⟩
    · have hx := hfin x h.1
      refine (H.mem_iff x).2 ⟨hV' hx, ?_⟩
      exact (smul_eq_zero.1 ((hvec x hx).symm.trans h.2)).resolve_left
        (inv_ne_zero ((hβ₁ x).1 hx))
    · rw [hvec x (hAV h), ((H.mem_iff x).1 h).2, smul_zero]
  have hvec' (x) (hx : x ∈ V) : (fun x ↦ (c x).vec) =ᶠ[𝓝 x] fun x ↦ (β x)⁻¹ • S x := by
    filter_upwards [hV.mem_nhds hx] using hvec
  have hS (x) (hx : x ∈ V) : ContDiffAt ℝ ∞ S x :=
    H.contDiffOn.contDiffAt (H.isOpen.mem_nhds (hV' hx))
  refine ⟨c, hzero, fun x hx ↦ hV' (hfin x hx), ⟨fun x ↦ (β x)⁻¹,
    (hβ.continuous.comp continuous_subtype_val).inv₀ fun x ↦ (hβ₁ x).1 (hfin x x.2)⟩,
    ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z ↦ ?_⟩, hVc.isBounded.subset fun x hx ↦
      subset_closure (hfin x hx)⟩, fun x ↦ inv_pos.2 ((hβ₀ x).lt_of_ne
        ((hβ₁ x).1 (hfin x x.2)).symm), fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx' := hfin x hx
    refine (H.contDiffOn_proj.contDiffAt (H.isOpen.mem_nhds (hV' hx'))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hx'] using hproj
  · have hx' := hfin x hx
    exact ((hβ.contDiffAt.inv ((hβ₁ x).1 hx')).smul (hS x hx')).congr_of_eventuallyEq (hvec' x hx')
  · have hx' := hfin x hx.1
    obtain ⟨-, h₀⟩ := (H.mem_iff x).1 (hzero ▸ hx)
    obtain ⟨w, hw⟩ := H.transverse x (hV' hx') h₀ z
    refine ⟨β x • w, ?_⟩
    have h₁ := ((hS x hx').differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun x ↦ (β x)⁻¹) (fderiv ℝ (fun x ↦ (β x)⁻¹) x) x :=
      ((hβ.contDiffAt.inv ((hβ₁ x).1 hx')).differentiableAt (by simp)).hasFDerivAt
    have h₃ := (h₂.smul h₁).congr_of_eventuallyEq (hvec' x hx')
    rw [h₃.fderiv, hproj x hx', ← hw]
    congr 1
    simp [h₀, smul_smul, mul_inv_cancel₀ ((hβ₁ x).1 hx')]
  · rw [hmap]
    rfl
  · rw [hmap]
    rfl

end Collapse

/-- The integral is not zero on the image of the Gysin homomorphism of a cycle with zeros. -/
theorem exists_isGysin_integ_ne_zero {X K E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {P : C(K, E →L[ℝ] E)}
    (hP : ∀ x, IsIdempotentElem (P x)) {r d n : ℕ} (hF : finrank ℝ F = r)
    (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r) (hr₂ : 2 ≤ r)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} (hΘ : IsFibrewiseNonzero F Θ)
    {c : C(X, ThomSpace P)} (hc : IsCycle c) (h : d + r = n) (hd : 2 ≤ d)
    {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (a : zeroSet c) {N : Set X} (hN : IsOpen N)
    (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c)) (hρ : ∀ z, ρ (inclusionMap hYN z) = z) :
    ∃ x y, IsGysin h (thomPull c Θ) x y ∧ integ u (zeroSet c) y ≠ 0 := by
  subst hF
  have := hu.finiteDimensional
  obtain ⟨R, hR⟩ := (hc.isBounded.subset (zeroSet_subset c)).subset_closedBall 0
  have hR₀ : 0 ≤ R := dist_nonneg.trans (hR a.2)
  have hQ := bijective_integ hu (Metric.mem_closedBall_self hR₀) (starConvex_closedBall R hR₀)
    Metric.isBounded_closedBall
  have hξ : integ u (Metric.closedBall 0 R) ≠ 0 := by
    intro h₀
    obtain ⟨y, hy⟩ := hQ.2 1
    rw [h₀] at hy
    exact zero_ne_one hy
  obtain ⟨x, hx, -⟩ := hc.isTransverse.exists_gysinEval_ne_zero hP hr hΘ hr₂ hd hu.finrank_eq hN hYN
    ρ hρ hR (convex_closedBall 0 R) Metric.isBounded_closedBall h hξ a
  refine ⟨x, _, isGysin_gysin (isClosed_zeroSet c) hN hYN ρ hρ h _ x, fun h₀ ↦ hx ?_⟩
  rw [← h₀]
  exact integ_widen hu hR Metric.isBounded_closedBall _

namespace OrBundle

variable {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
  {ξ : OrBundle K} {O : Set X} {g : C(O, K)} {Q : X → ξ.E →L[ℝ] ξ.E} {S : X → ξ.E} {A : Set X}

/-! ### Bases that are zero sets -/

/-- **Carriers**: the zero set of the cycle `c` is `K`. -/
structure IsCarrier (ξ : OrBundle K) (c : C(X, ThomSpace ξ.P)) : Prop where
  isCycle : IsCycle c
  bijective : Bijective (zeroMap c)

/-- A section with the zero set `φ(K)`, for a section `φ` of `g`, gives a carrier. -/
theorem exists_isCarrier [FiniteDimensional ℝ X] (H : IsTransverseZeroSet ξ.P O g Q S A)
    (φ : C(K, X)) (hφ : ∀ x, x ∈ A ↔ ∃ y, φ y = x)
    (hg : ∀ y (h : φ y ∈ O), g ⟨φ y, h⟩ = y) :
    ∃ (c : C(X, ThomSpace ξ.P)) (_ : zeroSet c = A) (hO : finiteSet c ⊆ O)
      (t : C(finiteSet c, ℝ)), ξ.IsCarrier c ∧ (∀ x, 0 < t x) ∧
        (∀ x, (finiteMap c x).pt = g (inclusionMap hO x)) ∧
          ∀ x, (finiteMap c x).vec = t x • S x := by
  obtain ⟨c, hA, hO, t, hc, ht, h₁, h₂⟩ := exists_cycle_of_section H
  refine ⟨c, hA, hO, t, ⟨hc, ?_⟩, ht, h₁, h₂⟩
  have key (z : zeroSet c) : φ (zeroMap c z) = z := by
    obtain ⟨y, hy⟩ := (hφ z).1 (hA ▸ z.2)
    have h₃ : zeroMap c z = y := by
      refine (h₁ (inclusionMap (zeroSet_subset c) z)).trans ?_
      have h₄ := hg y (hy ▸ hO (zeroSet_subset c z.2))
      rw [← h₄]
      exact congrArg g (Subtype.ext hy.symm)
    rw [h₃, hy]
  refine ⟨fun z z' h ↦ Subtype.ext (by rw [← key z, h, key]), fun y ↦ ?_⟩
  have hy : φ y ∈ zeroSet c := hA ▸ (hφ _).2 ⟨y, rfl⟩
  refine ⟨⟨φ y, hy⟩, (h₁ _).trans (hg y _)⟩

variable {c : C(X, ThomSpace ξ.P)} {d n : ℕ} {u : PairH ℝ X {0}ᶜ n}

namespace IsCarrier

variable (hc : ξ.IsCarrier c)
include hc

/-- The base is homeomorphic to the zero set. -/
theorem isHomeomorph [T2Space K] (hu : IsGenerator u) : IsHomeomorph (zeroMap c) := by
  have := hc.isCycle.compactSpace hu
  exact isHomeomorph_iff_continuous_bijective.2 ⟨(zeroMap c).continuous, hc.bijective⟩

/-- The functional `⟨x, c⟩` as a functional on the zero set. -/
theorem exists_isEval_eq (hu : IsGenerator u) (h : d + ξ.rk = n) :
    ∃ μ, ξ.IsEval h u c μ ∧ ξ.lam h u c = μ ∘ₗ absPull (zeroMap c) d := by
  obtain ⟨μ, hμ⟩ := exists_isEval hu hc.isCycle h
  exact ⟨μ, hμ, LinearMap.ext fun x ↦ (hμ _ _ (isGysin_thomMap h c x)).symm⟩

/-- **The index of the form of a carrier** is the value of the stable class. -/
theorem cupIndex_lam [T2Space K] [PathConnectedSpace K]
    [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)] (hu : IsUnitClass u) (h : d + ξ.rk = n)
    (hr : d + 2 ≤ ξ.rk) {m : ℕ} (hm : m + m = d) (hm' : Even m) :
    (cupIndex hm (ξ.lam h u c) : ℝ) = ξ.lam h u c (ξ.cls d) := by
  obtain ⟨μ, hμ, e⟩ := hc.exists_isEval_eq hu.gen h
  have hb : Bijective (absPull (k := ℝ) (zeroMap c) m) :=
    bijective_absPull_homeomorph ((hc.isHomeomorph hu.gen).homeomorph) m
  rw [ξ.cls_eq_L hr, ← isIndexClass_L ξ hr ⟨m, hm.symm⟩ X n h u c hu hc.isCycle,
    idx_eq hu.gen hc.isCycle h hm hm' hμ, e, cupIndex_comp_absPull _ _ hb]

/-- The functional `⟨x, c⟩` is not zero, if `K` is not empty. -/
theorem lam_ne_zero [T2Space K] [Nonempty K] (hu : IsGenerator u) (h : d + ξ.rk = n)
    (hd : 2 ≤ d) : ξ.lam h u c ≠ 0 := by
  obtain ⟨a, -⟩ := hc.bijective.2 (Classical.arbitrary K)
  obtain ⟨N, hN, hAN, ρ, hρ⟩ := exists_gysin hu hc.isCycle h
  obtain ⟨x, y, hy, h₀⟩ := exists_isGysin_integ_ne_zero (F := EuclideanSpace ℝ (Fin ξ.rk)) ξ.idem
    finrank_euclideanSpace_fin ξ.finrank_range (ξ.unit (Classical.arbitrary K)).two_le
    ξ.isFibrewiseNonzero hc.isCycle h hd hu a hN hAN ρ hρ
  obtain ⟨μ, hμ, e⟩ := hc.exists_isEval_eq hu h
  obtain ⟨x', hx'⟩ := (bijective_absPull_homeomorph (k := ℝ) (hc.isHomeomorph hu).homeomorph d).2 x
  intro h₁
  refine h₀ ((hμ x y hy).symm.trans ?_)
  rw [← hx']
  exact (LinearMap.congr_fun e x').symm.trans (LinearMap.congr_fun h₁ x')

end IsCarrier

end OrBundle

end TopComb.IndexClasses

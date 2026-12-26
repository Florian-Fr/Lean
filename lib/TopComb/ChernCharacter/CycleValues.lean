module

public import TopComb.ChernCharacter.LocalValues
public import TopComb.FramedManifolds.TopClass
public import TopComb.InvolutionInvariant.ChartValues

/-!
# The values of the cycle of a manifold

Let `C` be a closed connected oriented smooth manifold of positive even dimension `d` in a vector
space `X`, with a smooth retraction `ρ` of a neighbourhood, and let `c` be the cycle of the normal
section. Its value on `y ⌣ Θ` for the class `Θ` of a normalized bundle and `y ∈ Hᵈ(C; ℝ)` is
`± σ^{d/2} ⟨y, [C]⟩`, for the number `σ` that compares the unit classes with the integral classes
(`IndexClasses.OrBundle.exists_lam_eq_topEval`). For a class `Φ` with the values `± 1` on the
fibres the value on `y ⌣ Φ` is `± ⟨y, [C]⟩`
(`IndexClasses.exists_integ_thomPull_eq_topEval`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Topology Module Set TauCeti Bornology Manifold
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionInvariant
open TopComb.ComplexProjectionBundle (thomScale thomScale_ne_zero pointThom exists_pointThom_eq
  abs_pairEval_pointThom)

open scoped ContDiff

namespace TopComb.IndexClasses

section Units

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem exists_pairEval_linPull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : V ≃L[ℝ] E) (u : PairH ℝ E {0}ᶜ (n + 1)) {z : PairHomology V {0}ᶜ (n + 1)}
    (hz : IsLocalOrientation (0 : V) (n + 1) z) : ∃ z' : PairHomology E {0}ᶜ (n + 1),
      IsLocalOrientation (0 : E) (n + 1) z' ∧ pairEval z (linPull φ (n + 1) u) = pairEval z' u := by
  let χ : C((univ : Set V), E) := ⟨fun x ↦ φ x, by fun_prop⟩
  have hχ : IsOpenEmbedding χ :=
    φ.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  exact exists_pairEval_eq (p := ⟨(0 : V), mem_univ _⟩) isOpen_univ hχ
    (map_zero φ) (Λ := u) (a := linPull φ _ u) (pairPull_pairPull _ _ _ _ _ _) hz

theorem abs_pairEval_mul_aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} (hE : finrank ℂ E = k + 1)
    {Λ : PairH ℝ V {0}ᶜ (2 * k + 1 + 1)} (hΛ : IsUnitClass Λ) (φ : V ≃L[ℝ] E)
    {z : PairHomology V {0}ᶜ (2 * k + 1 + 1)}
    (hz : IsLocalOrientation (0 : V) (2 * k + 1 + 1) z) :
    |pairEval (n := 2 * k + 1) z Λ| * |thomScale| ^ (k + 1) = 1 := by
  have := hΛ.finiteDimensional
  obtain ⟨u, hu, hu'⟩ := exists_pointThom_eq hE
  obtain ⟨z', hz', h⟩ := exists_pairEval_linPull (n := 2 * k + 1) φ u hz
  have h₁ := abs_pairEval_pointThom hE hz'
  have h₂ : pairEval (n := 2 * k + 1) z' (pointThom ℝ hE) =
      thomScale ^ (k + 1) * pairEval (n := 2 * k + 1) z' u :=
    (congrArg _ hu').trans ((pairEval (n := 2 * k + 1) z').map_smul _ _)
  rw [h₂, ← h, abs_mul, abs_pow, mul_comm] at h₁
  rcases (hu.linPull φ).eq_or_eq_neg hΛ with h₃ | h₃
  · rwa [h₃]
  · rwa [h₃, map_neg, abs_neg]

/-- **The values of the unit classes** on the local orientations: `|⟨z, Λ⟩| |σ|ᵏ = 1` in the
dimension `2 k`. -/
theorem IsUnitClass.abs_pairEval_mul {Λ : PairH ℝ V {0}ᶜ (n + 1)} (hΛ : IsUnitClass Λ)
    {z : PairHomology V {0}ᶜ (n + 1)} (hz : IsLocalOrientation (0 : V) (n + 1) z) :
    |pairEval z Λ| * |thomScale| ^ ((n + 1) / 2) = 1 := by
  have := hΛ.finiteDimensional
  obtain ⟨k, hk, -⟩ := id hΛ
  obtain rfl : n = 2 * k + 1 := by omega
  have hE : finrank ℂ (EuclideanSpace ℂ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
  have h := abs_pairEval_mul_aux hE hΛ
    (.ofFinrankEq (by rw [hΛ.finrank_eq, finrank_real_of_complex, hE]; ring)) hz
  rwa [show (2 * k + 1 + 1) / 2 = k + 1 by omega]

/-- A class with the values `± 1` on the local orientations is `± σᵏ Λ` for a unit class `Λ`. -/
theorem isUnitClass_smul (hn : Even (n + 1)) [FiniteDimensional ℝ V] (hV : finrank ℝ V = n + 1)
    {u : PairH ℝ V {0}ᶜ (n + 1)} {z : PairHomology V {0}ᶜ (n + 1)}
    (hz : IsLocalOrientation (0 : V) (n + 1) z) (h : |pairEval z u| = 1) :
    IsUnitClass ((thomScale ^ ((n + 1) / 2))⁻¹ • u) := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨Λ, hΛ⟩ := exists_isUnitClass (V := V) (k := (n + 1) / 2 - 1) (by omega) hV
  obtain ⟨c, rfl⟩ := hΛ.exists_smul_eq u
  have h₁ := hΛ.abs_pairEval_mul hz
  have hσ : thomScale ^ ((n + 1) / 2) ≠ 0 := pow_ne_zero _ thomScale_ne_zero
  have h₂ : |c| = |thomScale ^ ((n + 1) / 2)| := by
    rw [map_smul, smul_eq_mul, abs_mul] at h
    rw [abs_pow]
    have h₃ : |pairEval z Λ| ≠ 0 := left_ne_zero_of_mul_eq_one h₁
    exact mul_right_cancel₀ h₃ (h.trans (h₁.symm.trans (mul_comm _ _)))
  rcases abs_eq_abs.1 h₂ with rfl | rfl
  · rwa [smul_smul, inv_mul_cancel₀ hσ, one_smul]
  · rw [smul_smul, mul_neg, inv_mul_cancel₀ hσ, neg_one_smul]
    exact hΛ.neg

end Units

section Charts

variable {F C : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace C]
  [ChartedSpace F C]

theorem centredChart_self (p : C) :
    centredChart 𝓘(ℝ, F) p ⟨p, mem_chart_source F p⟩ = 0 := sub_self _

theorem isOpenEmbedding_centredChart (p : C) : IsOpenEmbedding (centredChart 𝓘(ℝ, F) p) := by
  have h := (Homeomorph.addRight (-extChartAt 𝓘(ℝ, F) p p)).isOpenEmbedding.comp
    (chartAt F p).isOpenEmbedding_restrict
  refine (congrArg IsOpenEmbedding (funext fun x ↦ ?_)).mp h
  exact (sub_eq_add_neg _ _).symm

end Charts

namespace OrBundle

variable {X F C : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace C] [T2Space C]
  [ChartedSpace F C] [IsManifold 𝓘(ℝ, F) ∞ C] {ξ : OrBundle C} {O : Set X}
  {g : C(O, C)} {Q : X → ξ.E →L[ℝ] ξ.E} {S : X → ξ.E} {φ : C(C, X)} {ρ : X → C} {d : ℕ}

/-- The value on the class of a chart of the manifold. -/
theorem lam_toAbs_of_centredChart (H : IsTransverseZeroSet ξ.P O g Q S (range φ))
    {c : C(X, ThomSpace ξ.P)}
    (hA : zeroSet c = range φ) (hO : finiteSet c ⊆ O) (hb : IsBounded (finiteSet c))
    (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x) (hφ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, X) ∞ φ)
    (hρ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, F) ∞ ρ O) (hg : ∀ x : O, g x = ρ x) (hρφ : ∀ y, ρ (φ y) = y)
    (p : C) {Λ : PairH ℝ F {0}ᶜ d} (hΛ : IsUnitClass Λ) {a : PairH ℝ C {p}ᶜ d}
    (ha : res (chartAt F p).source d a = pairPull (centredChart 𝓘(ℝ, F) p)
      (mapsTo_chart (isOpenEmbedding_centredChart p).injective (centredChart_self p)) d Λ)
    {n : ℕ} (h : d + ξ.rk = n) {u : PairH ℝ X {0}ᶜ n} (hu : IsUnitClass u) :
    ξ.lam h u c (toAbs {p}ᶜ d a) = 1 ∨ ξ.lam h u c (toAbs {p}ᶜ d a) = -1 := by
  let W : Set C := (chartAt F p).source
  let e := extChartAt 𝓘(ℝ, F) p
  have hW : e.source = W := extChartAt_source _ p
  have hOφ (y) : φ y ∈ O := H.subset ⟨y, rfl⟩
  let O₂ : Set X := O ∩ ρ ⁻¹' W
  have hO₂ : IsOpen O₂ := hρ.continuousOn.isOpen_inter_preimage H.isOpen (chartAt F p).open_source
  let τ (x : X) : F := e (ρ x) - e p
  have hτ : ContDiffOn ℝ ∞ τ O₂ := by
    refine ContDiffOn.sub ?_ contDiffOn_const
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := p)).comp
      (hρ.mono inter_subset_left) fun x hx ↦ hx.2)
  have hz : φ p ∈ O₂ := ⟨hOφ p, by
    change ρ (φ p) ∈ W
    rw [hρφ]
    exact mem_chart_source F p⟩
  have htr (v : F) : ∃ w, fderiv ℝ S (φ p) w = 0 ∧ fderiv ℝ τ (φ p) w = v := by
    let ψ (v : F) : X := φ (e.symm (v + e p))
    have hψ₀ : ψ 0 = φ p := by
      change φ (e.symm (0 + e p)) = φ p
      rw [zero_add, extChartAt_to_inv]
    have ht' : ∀ᶠ v in 𝓝 (0 : F), v + e p ∈ e.target := by
      have h₃ : Filter.Tendsto (fun v : F ↦ v + e p) (𝓝 0) (𝓝 (e p)) := by
        have h₄ : Continuous fun v : F ↦ v + e p := by fun_prop
        simpa using h₄.tendsto 0
      exact h₃.eventually (extChartAt_target_mem_nhds p)
    have hψ : DifferentiableAt ℝ ψ 0 := by
      have h₃ : ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
        contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
      have h₄ : DifferentiableAt ℝ (φ ∘ e.symm) (0 + e p) := by
        rw [zero_add]
        exact (h₃.contDiffAt (extChartAt_target_mem_nhds p)).differentiableAt (by simp)
      exact DifferentiableAt.comp (g := φ ∘ e.symm) (f := fun v : F ↦ v + e p) (0 : F) h₄
        (by fun_prop : DifferentiableAt ℝ (fun v : F ↦ v + e p) 0)
    have hS : HasFDerivAt S (fderiv ℝ S (φ p)) (ψ 0) := by
      rw [hψ₀]
      exact ((H.contDiffOn.contDiffAt (H.isOpen.mem_nhds (hOφ p))).differentiableAt
        (by simp)).hasFDerivAt
    have hτ' : HasFDerivAt τ (fderiv ℝ τ (φ p)) (ψ 0) := by
      rw [hψ₀]
      exact ((hτ.contDiffAt (hO₂.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨fderiv ℝ ψ 0 v, ?_, ?_⟩
    · have h₃ : HasFDerivAt (S ∘ ψ) (0 : F →L[ℝ] ξ.E) 0 :=
        (hasFDerivAt_const (0 : ξ.E) (0 : F)).congr_of_eventuallyEq
          (.of_forall fun v ↦ ((H.mem_iff _).1 ⟨_, rfl⟩).2)
      exact congrArg (fun T : F →L[ℝ] ξ.E ↦ T v) ((hS.comp 0 hψ.hasFDerivAt).unique h₃)
    · have h₃ : HasFDerivAt (τ ∘ ψ) (.id ℝ F) 0 :=
        (hasFDerivAt_id (0 : F)).congr_of_eventuallyEq (by
          filter_upwards [ht'] with v hv
          change e (ρ (φ (e.symm (v + e p)))) - e p = v
          rw [hρφ, e.right_inv hv, add_sub_cancel_right])
      exact congrArg (fun T : F →L[ℝ] F ↦ T v) ((hτ'.comp 0 hψ.hasFDerivAt).unique h₃)
  refine lam_toAbs_of_chart H hA hO hb t ht h₁ h₂ (W := W) ⟨p, mem_chart_source F p⟩
    (isOpenEmbedding_centredChart p).injective (centredChart_self p) hO₂ inter_subset_left
    (fun x hx ↦ ?_) hτ (fun x hx ↦ ?_) hz ⟨p, rfl⟩ (fun x hx ↦ ?_) htr hΛ ha h hu
  · rw [hg]
    exact hx.2
  · change e (ρ x) - e p = e (g x) - e p
    rw [hg]
  · obtain ⟨y, hy⟩ := hx
    rw [hg, ← hy, hρφ]
    exact ⟨fun h ↦ congrArg φ h, fun h ↦ (hρφ y).symm.trans ((congrArg ρ h).trans (hρφ p))⟩

/-- **The value of the cycle of a manifold**: `± σ^{d/2} ⟨y, [C]⟩` on `y ⌣ Θ`. -/
theorem exists_lam_eq_topEval [CompactSpace C] [ConnectedSpace C]
    (H : IsTransverseZeroSet ξ.P O g Q S (range φ)) {c : C(X, ThomSpace ξ.P)}
    (hA : zeroSet c = range φ) (hO : finiteSet c ⊆ O) (hb : IsBounded (finiteSet c))
    (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x) (hφ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, X) ∞ φ)
    (hρ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, F) ∞ ρ O) (hg : ∀ x : O, g x = ρ x) (hρφ : ∀ y, ρ (φ y) = y)
    (o : HomologicalOrientation C F d) (hd : finrank ℝ F = d) (hd₀ : d ≠ 0) (he : Even d)
    {n : ℕ} (h : d + ξ.rk = n) {u : PairH ℝ X {0}ᶜ n} (hu : IsUnitClass u) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y, ξ.lam h u c y = ε * thomScale ^ (d / 2) * topEval (k := ℝ) o hd y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd₀
  obtain ⟨p⟩ : Nonempty C := inferInstance
  obtain ⟨m, hm⟩ := he
  obtain ⟨Λ, hΛ⟩ := exists_isUnitClass (V := F) (n := d + 1) (k := (d + 1) / 2 - 1) (by omega) hd
  obtain ⟨a, ha⟩ := exists_res_eq (p := ⟨p, mem_chart_source F p⟩) (chartAt F p).open_source
    (isOpenEmbedding_centredChart p).injective (centredChart_self p) Λ
  obtain ⟨z', hz', h₃⟩ := exists_pairEval_eq (p := ⟨p, mem_chart_source F p⟩)
    (chartAt F p).open_source (isOpenEmbedding_centredChart p) (centredChart_self p) ha (o p).2
  have h₄ := hΛ.abs_pairEval_mul hz'
  have h₅ : topEval (k := ℝ) o hd (toAbs {p}ᶜ (d + 1) a) = pairEval z' Λ :=
    (topEval_toAbs o hd p a).trans h₃
  have h₆ := lam_toAbs_of_centredChart H hA hO hb t ht h₁ h₂ hφ hρ hg hρφ p hΛ ha h hu
  rw [← h₅] at h₄
  set y₀ := toAbs {p}ᶜ (d + 1) a
  set T := topEval (k := ℝ) o hd
  have hT : T y₀ ≠ 0 := fun h ↦ by simp [h] at h₄
  have h₇ (y) : ξ.lam h u c y = ξ.lam h u c y₀ * (T y₀)⁻¹ * T y := by
    have : y = (T y * (T y₀)⁻¹) • y₀ := (bijective_topEval (k := ℝ) o hd).1 (by
      rw [map_smul, smul_eq_mul]
      exact (inv_mul_cancel_right₀ hT _).symm)
    conv_lhs => rw [this, map_smul, smul_eq_mul]
    ring
  refine ⟨ξ.lam h u c y₀ * (T y₀)⁻¹ * (thomScale ^ ((d + 1) / 2))⁻¹, ?_, fun y ↦ ?_⟩
  · refine abs_eq_abs.1 ?_ |>.imp id id
    have h₈ : |ξ.lam h u c y₀| = 1 := by rcases h₆ with h | h <;> rw [h] <;> simp
    rw [abs_mul, abs_mul, h₈, abs_inv, abs_inv, abs_pow, one_mul, ← mul_inv, h₄, abs_one, inv_one]
  · rw [h₇, inv_mul_cancel_right₀ (pow_ne_zero _ thomScale_ne_zero)]

end OrBundle

/-- The integral for a multiple of a generator. -/
theorem integ_smul_left {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} {A : Set X}
    {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hA : IsBounded A) {s : ℝ} (hs : s ≠ 0)
    (y : PairH ℝ X Aᶜ n) : integ (s • u) A y = s⁻¹ * integ u A y := by
  obtain ⟨Q, hQA, h₀, hQ, hQb, e⟩ := hasIntegral_integ hu hA y
  exact HasIntegral.integ_eq ⟨hu.1, hu.2, hu.3, smul_ne_zero hs hu.4⟩ hA
    ⟨Q, hQA, h₀, hQ, hQb, by rw [e, map_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hs,
      one_mul]⟩

/-- **The value of a tube on `y ⌣ Φ`.** Let `C` be a closed connected oriented manifold of positive
even dimension `d`, smoothly embedded by `φ` in the vector space `X` of dimension `n + 1`, with a
smooth retraction `ρ` of a neighbourhood `O`, and let `c` be the cycle of a section `S` of a bundle
`P` over `C` with the zero set `φ(C)`, transverse to zero. Let `Φ` be a class of the total space of
`P`, relative to the nonzero vectors, whose restriction to each fibre has the values `± 1` on the
local orientations of the fibre at `0`, and `u` a class of `(X, X ∖ 0)` with the value `± 1` on a
local orientation. Then the value of the class `c^*(y ⌣ Φ)` is `± ⟨y, [C]⟩` for all `y ∈ Hᵈ(C; ℝ)`,
with one sign. -/
theorem exists_integ_thomPull_eq_topEval {X E F C : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace F C] [IsManifold 𝓘(ℝ, F) ∞ C]
    {P : C(C, E →L[ℝ] E)} (hP : ∀ x, IsIdempotentElem (P x)) {O : Set X}
    {g : C(O, C)} {Q : X → E →L[ℝ] E} {S : X → E} {φ : C(C, X)} {ρ : X → C} {d r n : ℕ}
    (H : IsTransverseZeroSet P O g Q S (range φ)) {c : C(X, ThomSpace P)}
    (hA : zeroSet c = range φ) (hO : finiteSet c ⊆ O) (hb : IsBounded (finiteSet c))
    (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x) (hφ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, X) ∞ φ)
    (hρ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, F) ∞ ρ O) (hg : ∀ x : O, g x = ρ x) (hρφ : ∀ y, ρ (φ y) = y)
    (o : HomologicalOrientation C F d) (hd : finrank ℝ F = d) (hd₀ : d ≠ 0) (he : Even d)
    (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r + 1) (hr' : Even (r + 1))
    (hn : finrank ℝ X = n + 1) (h : d + (r + 1) = n + 1)
    {Φ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (r + 1)}
    (hΦ : ∀ x, ∃ z : PairHomology (P x : E →ₗ[ℝ] E).range {0}ᶜ (r + 1),
      IsLocalOrientation (0 : (P x : E →ₗ[ℝ] E).range) (r + 1) z ∧
        |pairEval z (fibreClass hP Φ x)| = 1)
    {u : PairH ℝ X {0}ᶜ (n + 1)} {z₀ : PairHomology X {0}ᶜ (n + 1)}
    (hz₀ : IsLocalOrientation (0 : X) (n + 1) z₀) (hu : |pairEval z₀ u| = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y : AbsH ℝ C d,
      integ u (zeroSet c) (thomPull c (cupPull {z : Tot P | z.vec ≠ 0} ⟨Tot.pt, Tot.continuous_pt⟩ h
        Φ y)) = ε * topEval (k := ℝ) o hd y := by
  have hσ (m : ℕ) : thomScale ^ m ≠ 0 := pow_ne_zero _ thomScale_ne_zero
  have hne : Even (n + 1) := h ▸ he.add hr'
  let u₀ : PairH ℝ X {0}ᶜ (n + 1) := (thomScale ^ ((n + 1) / 2))⁻¹ • u
  have hu₀ : IsUnitClass u₀ := isUnitClass_smul hne hn hz₀ hu
  have hu₁ : u = thomScale ^ ((n + 1) / 2) • u₀ := (smul_inv_smul₀ (hσ _) u).symm
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (f := P) P.continuous.continuousOn
  let ξ : OrBundle C :=
    { E := E
      P := P
      idem := hP
      exists_bound := ⟨K, fun x ↦ hK x (mem_univ x)⟩
      rk := r + 1
      Θ := (thomScale ^ ((r + 1) / 2))⁻¹ • Φ
      unit := fun x ↦ by
        obtain ⟨z, hz, hz'⟩ := hΦ x
        refine (congrArg IsUnitClass ?_).mpr (isUnitClass_smul hr' (hr x) hz hz')
        exact map_smul (pairPull (fibreIncl hP x) (mapsTo_fibreIncl hP x) (r + 1)) _ Φ }
  obtain ⟨ε, hε, h₃⟩ := OrBundle.exists_lam_eq_topEval (ξ := ξ) H hA hO hb t ht h₁ h₂ hφ hρ hg hρφ
    o hd hd₀ he h hu₀
  refine ⟨ε, hε, fun y ↦ ?_⟩
  have h₄ : ξ.thomMap h y = (thomScale ^ ((r + 1) / 2))⁻¹ •
      cupPull {z : Tot P | z.vec ≠ 0} ⟨Tot.pt, Tot.continuous_pt⟩ h Φ y :=
    LinearMap.map_smul₂ (cupPull {z : Tot P | z.vec ≠ 0} ⟨Tot.pt, Tot.continuous_pt⟩ h) _ Φ y
  have h₅ := h₃ y
  have h₆ : thomPull c (ξ.thomMap h y) = (thomScale ^ ((r + 1) / 2))⁻¹ •
      thomPull c (cupPull {z : Tot P | z.vec ≠ 0} ⟨Tot.pt, Tot.continuous_pt⟩ h Φ y) :=
    (congrArg _ h₄).trans (map_smul (thomPullₗ c (n + 1)) _ _)
  rw [OrBundle.lam_apply, h₆, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (hσ _)] at h₅
  rw [hu₁, integ_smul_left hu₀.gen (hb.subset (zeroSet_subset c)) (hσ _), h₅,
    inv_mul_eq_iff_eq_mul₀ (hσ _)]
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb'⟩ := hr'
  have h₇ : (n + 1) / 2 = (r + 1) / 2 + d / 2 := by omega
  rw [h₇, pow_add]
  ring

end TopComb.IndexClasses

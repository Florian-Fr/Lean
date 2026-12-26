module

public import TopComb.InvolutionSignature.DoubleThom
public import TopComb.InvolutionSignature.FundamentalFunctional

@[expose] public section

/-!
# Duality on the base of a tube

Let `N` be the tube of `ν ⊕ ν` over a Hausdorff space `Y`, and suppose that `N` is an oriented
manifold. Neither `Y` nor `ν` is assumed to be a manifold or to be orientable, but `ν` has a class
`Θ` that is not zero on the fibres. If a class `κ` of `Y` satisfies
`⟨π^*(κ ⌣ a) ⌣ Θ_u ⌣ Θ_w, [N]⟩ = 0` for all classes `a` with compact support, then `κ = 0`
(`TopComb.InvolutionSignature.eq_zero_of_forall_tube`). This is Poincaré duality in `N` for the
class `π^*κ`: by the Thom isomorphism over a pair, the classes `π^*a ⌣ Θ_u ⌣ Θ_w` are all classes
of `N` whose support is compact.
-/

noncomputable section

open Set Topology TauCeti Module Function TopologicalSpace
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature

variable {Y V : Type} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : C(Y, V →L[ℝ] V)} {ρ R : ℝ}

/-- The complement of the zero section over `K`. -/
def tubeOver (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) (K : Set Y) : Set (doubleTube Q ρ) :=
  tubeProj Q ρ ⁻¹' Kᶜ ∪ tubeCompl Q ρ

theorem isCompact_compl_tubeOver {K : Set Y} (hK : IsCompact K) (hρ : 0 < ρ) :
    IsCompact (tubeOver Q ρ K)ᶜ := by
  let s : C(Y, doubleTube Q ρ) := (tubeEquiv Q hρ).invFun
  convert hK.image s.continuous using 1
  ext z
  refine ⟨fun hz ↦ ⟨z.1.1, by_contra fun h ↦ hz (.inl h),
    Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))⟩, ?_⟩
  · exact (by_contra fun h ↦ hz (.inr (.inl (Ne.symm h))) : (0 : V) = z.1.2.1)
  · exact (by_contra fun h ↦ hz (.inr (.inr (Ne.symm h))) : (0 : V) = z.1.2.2)
  · rintro ⟨y, hy, rfl⟩ (h | h | h)
    exacts [h hy, h rfl, h rfl]

theorem isCompact_compl_tubeFar [FiniteDimensional ℝ V] {K : Set Y} (hK : IsCompact K)
    (hR : 0 ≤ R) (hRρ : R < ρ) : IsCompact (tubeProj Q ρ ⁻¹' Kᶜ ∪ tubeFar Q ρ R)ᶜ := by
  rw [Subtype.isCompact_iff]
  have hc : IsClosed {z : Y × V × V | Q z.1 z.2.1 = z.2.1 ∧ Q z.1 z.2.2 = z.2.2 ∧
      ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2 ≤ R ^ 2} := by
    refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hk := (hK.prod ((isCompact_closedBall (0 : V) R).prod
    (isCompact_closedBall (0 : V) R))).inter_right hc
  convert hk using 1
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h₁ : z.1.1 ∈ K := by_contra fun h ↦ hz (.inl h)
    have h₂ : ‖z.1.2.1‖ ^ 2 + ‖z.1.2.2‖ ^ 2 ≤ R ^ 2 := not_lt.1 fun h ↦ hz (.inr h)
    refine ⟨⟨h₁, ?_, ?_⟩, z.2.1, z.2.2.1, h₂⟩
    · rw [mem_closedBall_zero_iff]
      exact (sq_le_sq₀ (norm_nonneg _) hR).1 ((le_add_of_nonneg_right (sq_nonneg _)).trans h₂)
    · rw [mem_closedBall_zero_iff]
      exact (sq_le_sq₀ (norm_nonneg _) hR).1 ((le_add_of_nonneg_left (sq_nonneg _)).trans h₂)
  · rintro ⟨⟨h₁, -⟩, h₂, h₃, h₄⟩
    refine ⟨⟨z, h₂, h₃, h₄.trans_lt (pow_lt_pow_left₀ hRρ hR two_ne_zero)⟩, ?_, rfl⟩
    rintro (h | h)
    exacts [h h₁, absurd h (not_lt.2 h₄)]

/-- A compact subset of the tube lies in a smaller tube. -/
theorem exists_radius_of_isCompact (hρ : 0 < ρ) {L : Set (doubleTube Q ρ)} (hL : IsCompact L) :
    ∃ R, 0 ≤ R ∧ R < ρ ∧ ∀ z ∈ L, z ∉ tubeFar Q ρ R := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, hρ, by simp⟩
  obtain ⟨z₀, -, hz₀⟩ := hL.exists_isMaxOn hne
    (f := fun z : doubleTube Q ρ ↦ norm₂ z.1.2) (continuous_norm₂.comp (by fun_prop)).continuousOn
  refine ⟨norm₂ z₀.1.2, norm₂_nonneg _, lt_of_pow_lt_pow_left₀ 2 hρ.le ?_, fun z hz h ↦ ?_⟩
  · rw [norm₂_sq]
    exact z₀.2.2.2
  · have h₁ : norm₂ z₀.1.2 ^ 2 < ‖z.1.2.1‖ ^ 2 + ‖z.1.2.2‖ ^ 2 := h
    rw [← norm₂_sq] at h₁
    exact absurd (hz₀ hz) (not_le.2 (lt_of_pow_lt_pow_left₀ 2 (norm₂_nonneg _) h₁))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space Y] [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)] {n i q s : ℕ}
  (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)

/-- **The value of a class `a` of `(Y, Kᶜ)`**, `K` compact: `⟨π^*a ⌣ Ω, [N]⟩`. -/
def compactValue (hρ : 0 < ρ) (K : Compacts Y) {t : ℕ} (h : s + t = n + 1)
    (Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t) : PairH ℝ Y (K : Set Y)ᶜ s →ₗ[ℝ] ℝ :=
  endFunctional o hn (isCompact_compl_tubeOver K.isCompact hρ) ∘ₗ
    (unionCup (K.isCompact.isClosed.isOpen_compl.preimage (tubeProj Q ρ).continuous)
      isOpen_tubeCompl h).flip Ω ∘ₗ pairPull (tubeProj Q ρ) (mapsTo_preimage' _ _) s

/-- **Duality on the base of a tube.** -/
theorem eq_zero_of_forall_tube [FiniteDimensional ℝ V] (hρ : 0 < ρ)
    (hQ : ∀ y, IsIdempotentElem (Q y)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : 2 ≤ finrank ℝ F) (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
    {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F)} (hΘ : IsNonzeroOnFibres F Θ)
    (hs : q + (i + 1) = s) (h : s + (finrank ℝ F + finrank ℝ F) = n + 1) (κ : AbsH ℝ Y q)
    (hκ : ∀ (K : Compacts Y) (a : PairH ℝ Y (K : Set Y)ᶜ (i + 1)),
      compactValue o hn hρ K h (tubeClass ρ Θ)
        (cupPull (K : Set Y)ᶜ (ContinuousMap.id Y) hs a κ) = 0) : κ = 0 := by
  have hinj := (bijective_absPull_of_homotopyEquiv (k := ℝ) (tubeEquiv Q hρ) q).1
  refine hinj (Eq.trans ?_ (map_zero _).symm)
  change absPull (tubeProj Q ρ) q κ = 0
  obtain ⟨l, hl⟩ : ∃ l, i + 1 + (finrank ℝ F + finrank ℝ F) = l + 1 :=
    ⟨i + (finrank ℝ F + finrank ℝ F), by omega⟩
  have h₁ : l + 1 + q = n + 1 := by omega
  have h₁' : q + (l + 1) = n + 1 := by omega
  refine eq_zero_of_forall_compact o hn h₁ _ fun L b ↦ ?_
  refine (congrArg _ (leftCup_eq_cupPull h₁ h₁' b _)).trans ((map_zsmul _ _ _).trans ?_)
  refine (congrArg _ ?_).trans (smul_zero _)
  obtain ⟨R, hR, hRρ, hLR⟩ := exists_radius_of_isCompact hρ L.isCompact
  let K : Compacts Y := ⟨tubeProj Q ρ '' L, L.isCompact.image (tubeProj Q ρ).continuous⟩
  have hKo : IsOpen (K : Set Y)ᶜ := K.isCompact.isClosed.isOpen_compl
  have hFL : tubeProj Q ρ ⁻¹' (K : Set Y)ᶜ ∪ tubeFar Q ρ R ⊆ (L : Set (doubleTube Q ρ))ᶜ := by
    rintro z (hz | hz) hzL
    exacts [hz ⟨z, hzL, rfl⟩, hLR z hzL hz]
  obtain ⟨a, ha⟩ := (bijective_unionCup_far hQ hF hr hΘ hR hRρ hKo hl).2 (res hFL (l + 1) b)
  let x := cupPull (K : Set Y)ᶜ (ContinuousMap.id Y) hs a κ
  have hx : pairPull (tubeProj Q ρ) (mapsTo_preimage' _ (K : Set Y)ᶜ) s x =
      cupPull (tubeProj Q ρ ⁻¹' (K : Set Y)ᶜ) (ContinuousMap.id _) hs
        (pairPull (tubeProj Q ρ) (mapsTo_preimage' _ _) (i + 1) a)
          (absPull (tubeProj Q ρ) q κ) :=
    (pairPull_cupPull _ _ _ hs a κ).trans (cupPull_comp (ContinuousMap.id _) (tubeProj Q ρ) hs _ κ)
  have hsub : tubeProj Q ρ ⁻¹' (K : Set Y)ᶜ ∪ tubeFar Q ρ R ⊆ tubeOver Q ρ K :=
    union_subset_union subset_rfl tubeFar_subset
  have h₂ : res hFL (n + 1) (cupPull (L : Set (doubleTube Q ρ))ᶜ (ContinuousMap.id _) h₁' b
      (absPull (tubeProj Q ρ) q κ)) = res hsub (n + 1)
        (unionCup (hKo.preimage (tubeProj Q ρ).continuous) isOpen_tubeCompl h
          (pairPull (tubeProj Q ρ) (mapsTo_preimage' _ _) s x) (tubeClass ρ Θ)) := by
    refine (res_cupPull hFL h₁' b _).trans ?_
    rw [← ha, hx]
    have h₃ := unionCup_res (hKo.preimage (tubeProj Q ρ).continuous) (isOpen_tubeFar (R := R))
      (hKo.preimage (tubeProj Q ρ).continuous) isOpen_tubeCompl h subset_rfl tubeFar_subset
      (cupPull (tubeProj Q ρ ⁻¹' (K : Set Y)ᶜ) (ContinuousMap.id _) hs
        (pairPull (tubeProj Q ρ) (mapsTo_preimage' _ _) (i + 1) a)
          (absPull (tubeProj Q ρ) q κ)) (tubeClass ρ Θ)
    rw [res_self] at h₃
    refine Eq.trans ?_ h₃
    exact (unionCup_cupPull_left _ _ hs h hl h₁' _ _ _).symm
  rw [← endFunctional_res o hn (isCompact_compl_tubeFar K.isCompact hR hRρ) L.isCompact hFL, h₂]
  exact (endFunctional_res_of_subset o hn _ (isCompact_compl_tubeOver K.isCompact hρ) hsub _).trans
    (hκ K a)

end TopComb.InvolutionSignature

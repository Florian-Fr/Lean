module

public import TopComb.Cech.UnitSpheres
public import TopComb.FramedManifolds.TopClass
public import TopComb.InvolutionInfiniteOrder.EndForm
public import TopComb.InvolutionInfiniteOrder.PositiveEnds

@[expose] public section

/-!
# The index of an end with a positive pairing

Let `T` be a smooth involution of a homotopy sphere `S` of dimension `2m + 1` that is the end of an
involution of `ℝ²ᵐ⁺²`, with a smooth odd function `f` on `S` that is regular at its zeros and has a
positive pairing (`TopComb.IsPositiveEnd`). For small `δ > 0` the form
`(x, y) ↦ ev(δ(x ∪ T^* y))` on `Hᵐ({f < δ}; ℝ)` has an index that is not zero, for every linear
functional `ev ≠ 0` on `H²ᵐ⁺¹(S; ℝ)` (`TopComb.IsPositiveEnd.exists_quadIndex_ne_zero`).
-/

noncomputable section

open Module Set Topology Metric Filter
open TopComb.TopObstruction TopComb.FramedManifolds TopComb.Cech

open scoped Manifold ContDiff unitInterval

namespace TopComb.InvolutionInfiniteOrder

section Push

variable {n : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (Euc n) S] {f : S → ℝ}

/-- **Pushing a sublevel set**: if `f` is regular at its zeros, there are `δ₀ > 0` and a homotopy of
the identity of `S` along which `f` does not increase and that moves `{f < δ₀}` into `{f ≤ 0}`. -/
theorem exists_sublevel_push (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) :
    ∃ δ₀ > 0, ∃ P : C(S × I, S), (∀ z, P (z, 0) = z) ∧ (∀ z u, f (P (z, u)) ≤ f z) ∧
      ∀ z, f z < δ₀ → f (P (z, 1)) ≤ 0 := by
  have him : ((-1 : Circle) : ℂ).im = 0 := by simp
  obtain ⟨P, hP, hP1⟩ := exists_isPush_real hf.continuous him isOpen_univ isCompact_univ
    (subset_univ _) fun x _ hx => hasFlatChart_of_mfderiv_real hf (hr x hx)
  have hle (z u) : f (P (z, u)) ≤ f z := by
    obtain ⟨r, hr0, h, -⟩ := hP.exists_eq z u
    have h1 := congrArg Complex.re h
    simp at h1
    linarith
  have hneg (z) (hz : f z ≤ 0) : f (P (z, 1)) < 0 := by
    rcases hz.lt_or_eq with h | h
    · exact (hle z 1).trans_lt h
    · obtain ⟨r, hr0, h1⟩ := hP1 z (mem_univ z) (by exact_mod_cast h)
      have h2 := congrArg Complex.re h1
      simp at h2
      linarith
  have hC : IsCompact {z | 0 ≤ f (P (z, 1))} :=
    (isClosed_le continuous_const (hf.continuous.comp (by fun_prop))).isCompact
  rcases {z | 0 ≤ f (P (z, 1))}.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, P, hP.zero, hle, fun z _ => (not_le.1 fun h =>
      (h0 ▸ h : z ∈ (∅ : Set S))).le⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hC.exists_isMinOn h0 hf.continuous.continuousOn
    exact ⟨f z₀, not_le.1 fun h => (hneg z₀ h).not_ge hz₀, P, hP.zero, hle, fun z hz =>
      (not_le.1 fun h => (hmin h).not_gt hz).le⟩

variable (n) in
include n in
/-- Čech and singular cohomology agree on the open subsets of a closed manifold. -/
theorem bijective_toSingular {W : Set S} (hW : IsOpen W) (q : ℕ) :
    Function.Bijective (toSingular ℚ W q) := by
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact (Euc n) S
  have := isIso_cechToSingular_of_chartedSpace_of_isOpen ℚ (ModuleCat.of ℚ ℚ) (Euc n) (X := S) hW q
  exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).1 this

variable {δ₀ δ : ℝ} {P : C(S × I, S)}

variable (n) in
include n in
/-- **Sublevel sets**: for `0 < δ ≤ δ₀` the group `Ȟ^q({f < δ}; ℚ)` has finite dimension, and
`Ȟ^q({f < δ}; ℚ) → Ȟ^q({f ≤ 0}; ℚ)` is bijective. -/
theorem finiteDimensional_sublevel (hf : Continuous f) (h0 : ∀ z, P (z, 0) = z)
    (hle : ∀ z u, f (P (z, u)) ≤ f z) (h1 : ∀ z, f z < δ₀ → f (P (z, 1)) ≤ 0) (hδ : 0 < δ)
    (hδ₀ : δ ≤ δ₀) (q : ℕ) (hAU : {s | f s ≤ 0} ⊆ {s | f s < δ}) :
    FiniteDimensional ℚ (FieldCohomology ℚ q {s | f s < δ}) ∧
      Function.Bijective (fieldRestrict ℚ q hAU) := by
  have hU : IsOpen {s | f s < δ} := isOpen_lt hf continuous_const
  have hA : IsClosed {s | f s ≤ 0} := isClosed_le hf continuous_const
  have : CompactSpace {s | f s ≤ 0} := isCompact_iff_compactSpace.1 hA.isCompact
  let p : C({s | f s < δ}, {s | f s ≤ 0}) :=
    ⟨fun z => ⟨P (z.1, 1), h1 _ (z.2.trans_le hδ₀)⟩, by fun_prop⟩
  let i : C({s | f s ≤ 0}, {s | f s < δ}) := ContinuousMap.inclusion hAU
  have H₁ : (ContinuousMap.id _).Homotopic (p.comp i) :=
    ⟨{ toFun := fun z => ⟨P (z.2.1, z.1), (hle _ _).trans z.2.2⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun z => Subtype.ext (h0 _)
       map_one_left := fun z => rfl }⟩
  let H₂ : (ContinuousMap.id _).Homotopy (i.comp p) :=
     { toFun := fun z => ⟨P (z.2.1, z.1), (hle _ _).trans_lt z.2.2⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun z => Subtype.ext (h0 _)
       map_one_left := fun z => rfl }
  have hinj : Function.Injective (fieldRestrict ℚ q hAU) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    refine (bijective_toSingular n hU q).1 ?_
    have h2 := LinearMap.congr_fun (absPull_eq_of_homotopy (k := ℚ) H₂ q) (toSingular ℚ _ q x)
    rw [absPull_id] at h2
    rw [h2, ← absPull_absPull, ← toSingular_pullClass]
    refine (congrArg (fun w => absPull p q (toSingular ℚ _ q w)) hx).trans ?_
    rw [map_zero, map_zero, map_zero]
  have hK : {s | f s ≤ 0} ⊆ interior {s | f s ≤ δ / 2} :=
    (show {s | f s ≤ 0} ⊆ {s | f s < δ / 2} from fun s (hs : f s ≤ 0) =>
      show f s < δ / 2 by linarith).trans
      (interior_maximal (fun s (hs : f s < δ / 2) => hs.le) (isOpen_lt hf continuous_const))
  have hS : IsLocallyEuclidean n S := by
    have := isLocallyEuclidean_iff.2 fun x : S => isLocallyEuclideanAt_of_chartedSpace
      (E := Euc n) x
    rwa [finrank_euclideanSpace_fin] at this
  have hfg := hasFiniteImages_of_isCompact (A := (∅ : Set S)) (M := ModuleCat.of ℚ ℚ)
    isClosed_empty hA.isCompact
    (fun x _ => let ⟨U, hU, hxU⟩ := hS x; ⟨U, hU, disjoint_empty _, hxU⟩)
    {s | f s ≤ δ / 2} (isClosed_le hf continuous_const).isCompact hK q
  have hfg' : (LinearMap.range (fieldRestrict ℚ q hAU)).FG := by
    have hKU : {s | f s ≤ δ / 2} ⊆ {s | f s < δ} := fun s (hs : f s ≤ δ / 2) =>
      show f s < δ by linarith
    refine fg_of_le_fg ?_ hfg
    rintro _ ⟨x, rfl⟩
    exact ⟨fieldRestrict ℚ q hKU x,
      pullClass_pullClass (f := ContinuousMap.inclusion (hK.trans interior_subset))
        (g := ContinuousMap.inclusion hKU) (h := i) (fun _ => rfl) x⟩
  refine ⟨?_, hinj, fun x => ⟨pullClass ℚ q p x, ?_⟩⟩
  · have : FiniteDimensional ℚ (LinearMap.range (fieldRestrict ℚ q hAU)) :=
      Module.Finite.iff_fg.2 hfg'
    exact Module.Finite.of_injective (fieldRestrict ℚ q hAU).rangeRestrict
      ((fieldRestrict ℚ q hAU).injective_rangeRestrict_iff.2 hinj)
  · refine (pullClass_pullClass (f := i) (g := p) (h := p.comp i) (fun _ => rfl) x).trans ?_
    rw [← pullClass_eq_of_homotopic H₁, pullClass_eq_self fun _ => rfl]

end Push

section Top

variable {S : Type} [TopologicalSpace S] {n : ℕ}

/-- A nonzero linear functional on a vector space of dimension one is injective. -/
theorem injective_of_equiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] K)
    {ev : V →ₗ[K] K} (hev : ev ≠ 0) : Function.Injective ev := by
  have h (x : V) : ev x = e x * ev (e.symm 1) := by
    conv_lhs => rw [← e.symm_apply_apply x, ← mul_one (e x), ← smul_eq_mul, map_smul, map_smul,
      smul_eq_mul]
  have h0 : ev (e.symm 1) ≠ 0 := fun h0 => hev (LinearMap.ext fun x => by rw [h, h0, mul_zero]; rfl)
  refine (injective_iff_map_eq_zero ev).2 fun x hx => ?_
  rw [h] at hx
  exact (LinearEquiv.map_eq_zero_iff e).1 ((mul_eq_zero.1 hx).resolve_right h0)

/-- **The cohomology of a sphere in the top degree**, in Čech and in singular cohomology. -/
theorem nonempty_top_equiv (K : Type) [Field K] (hn : n ≠ 0) (h : S ≃ₜ USph n) :
    Nonempty (FieldCohomology K n S ≃ₗ[K] K) ∧ Nonempty (AbsH K S n ≃ₗ[K] K) := by
  have : Fact (finrank ℝ (Euc (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (Euc (n + 1)) zero_le_one
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨e⟩ : Nonempty (FieldCohomology K n (USph n) ≃ₗ[K] K) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine ⟨?_⟩
    exact ((cohomologyIsoOfHomeomorph .rel (ModuleCat.of K K) (j + 1)
      (onePointHyperplaneHomeoUnitSphere hv).symm preimage_empty).toLinearEquiv.symm.trans
        (LinearEquiv.ofBijective _ (bijective_restrictMap_singleton (ModuleCat.of K K)
          (OnePoint.infty : OnePoint (Submodule.span ℝ {v})ᗮ) j)).symm).trans
      (onePointSphereEquiv (ModuleCat.of K K) (Submodule.finrank_orthogonal_span_singleton hv0))
  have h1 := isIso_cechToSingular_of_chartedSpace K (ModuleCat.of K K) (Euc n) (X := USph n) n
  let e₁ : AbsH K (USph n) n ≃ₗ[K] K :=
    (LinearEquiv.ofBijective _ ((CategoryTheory.ConcreteCategory.isIso_iff_bijective
      (cechToSingular (TopCat.of (USph n)) K (ModuleCat.of K K) n)).1 h1)).symm.trans e
  refine ⟨⟨(cohomologyIsoOfHomeomorph .rel (ModuleCat.of K K) n h
    preimage_empty).toLinearEquiv.symm.trans e⟩, ⟨(LinearEquiv.ofBijective _
    (bijective_absPull_homeomorph h n)).symm.trans e₁⟩⟩

end Top

end TopComb.InvolutionInfiniteOrder

namespace TopComb

open InvolutionInfiniteOrder

variable {n m : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (Euc n) S] {T : C(S, S)} {h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n}
  {J : Euc (n + 1) → Euc (n + 1)} {f : S → ℝ}

/-- **The index of an end with a positive pairing**: for small `δ > 0` the space `Hᵐ({f < δ}; ℝ)`
has finite dimension, and the index of the form `(x, y) ↦ ev(δ(x ∪ T^* y))` on it is not zero, for
every linear functional `ev ≠ 0` on `H²ᵐ⁺¹(S; ℝ)`. -/
theorem IsPositiveEnd.exists_quadIndex_ne_zero (H : IsPositiveEnd m T h J f) (hm : m ≠ 0)
    (hn : n = m + m + 1) : ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (hU : IsOpen {s | f s < δ}) (hUT : {s | f s < δ} ∪ T ⁻¹' {s | f s < δ} = univ)
        (ev : AbsH ℝ S (m + m + 1) →ₗ[ℝ] ℝ), ev ≠ 0 →
        FiniteDimensional ℝ (AbsH ℝ {s | f s < δ} m) ∧
          quadIndex (LinearMap.BilinMap.toQuadraticMap (endForm T hU hUT rfl ev)) ≠ 0 := by
  subst hn
  obtain ⟨-, -, -, hf, hr, hfT, ev, D⟩ := H
  obtain ⟨δ₀, hδ₀, P, h0, hle, h1⟩ := exists_sublevel_push hf hr
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ hU hUT ev' hev' => ?_⟩
  have hAU : {s | f s ≤ 0} ⊆ {s | f s < δ} := fun s (hs : f s ≤ 0) => hs.trans_lt hδ
  obtain ⟨hfin, hbij⟩ := finiteDimensional_sublevel (m + m + 1) hf.continuous h0 hle h1 hδ hδδ₀ m
    hAU
  have hev : ev ≠ 0 := by
    rintro rfl
    obtain ⟨hA, hB, hAB, hBA, hnt, hpos⟩ := D
    obtain ⟨y, hy⟩ := exists_ne (0 : FieldCohomology ℚ m {s | f s ≤ 0})
    exact lt_irrefl _ (hpos y hy)
  obtain ⟨e⟩ := (nonempty_top_equiv ℚ (Nat.succ_ne_zero _) h.toHomeomorph).1
  obtain ⟨e'⟩ := (nonempty_top_equiv ℝ (Nat.succ_ne_zero _) h.toHomeomorph).2
  exact quadIndex_endForm_ne_zero_of_injective hm D (injective_of_equiv e hev) hU hAU hUT
    (fun W hW q => bijective_toSingular (m + m + 1) hW q) hbij.2 (injective_of_equiv e' hev')

end TopComb

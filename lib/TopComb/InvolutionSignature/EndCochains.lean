module

public import TopComb.InvolutionSignature.LocalCochains

@[expose] public section

/-!
# Relative classes of a cylindrical end

Let `M` be a space, `R₀ < R₁ < R`, and let `L` be an open subset of `M`. The cohomology of the end
`M × (R₀, ∞)` relative to the union of `L × (R₀, R₁)` and `M × (R, ∞)`
(`TopComb.InvolutionSignature.endLow`) is the cohomology of `L` with the degree lowered by one: a
cochain `ξ` of `M` that is a cocycle on `L` is multiplied with the function that is `1` on
`M × (R₀, R₁)` and zero elsewhere (`TopComb.InvolutionSignature.cutOff`), and the coboundary of the
product is a relative cocycle. This gives the isomorphism
`TopComb.InvolutionSignature.endLift : Hʲ(L) ≃ Hʲ⁺¹(M × (R₀, ∞), endLow)`, for `j ≥ 1`.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Opposite Simplicial
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M] {L L' : Set M} {R₀ R₁ R : ℝ}
  {n : ℕ}

/-- **The lower set of the end**: the union of `L × (R₀, R₁)` and `M × (R, ∞)`. -/
def endLow (R₀ : ℝ) (L : Set M) (R₁ R : ℝ) : Set (M × Ioi R₀) :=
  {z | z.1 ∈ L ∧ (z.2 : ℝ) < R₁ ∨ R < z.2}

theorem isOpen_endLow (hL : IsOpen L) : IsOpen (endLow R₀ L R₁ R) := by
  have h : Continuous fun z : M × Ioi R₀ ↦ (z.2 : ℝ) := by fun_prop
  exact ((hL.preimage continuous_fst).inter (isOpen_lt h continuous_const)).union
    (isOpen_lt continuous_const h)

omit [TopologicalSpace M] in
theorem endLow_union : endLow R₀ L R₁ R ∪ endLow R₀ L' R₁ R = endLow R₀ (L ∪ L') R₁ R := by
  ext z
  simp only [endLow, mem_union, mem_ofPred_eq]
  tauto

/-- The projection of the end. -/
abbrev endProj (M : Type) [TopologicalSpace M] (R₀ : ℝ) : C(M × Ioi R₀, M) := ContinuousMap.fst

/-- The part of the end below `R₁`. -/
def below (M : Type) (R₀ R₁ : ℝ) : Set (M × Ioi R₀) := {z | (z.2 : ℝ) < R₁}

/-- The part of the end above `R`. -/
def above (M : Type) (R₀ R : ℝ) : Set (M × Ioi R₀) := {z | R < z.2}

/-- The product of a cochain of `M` with the function that is `1` below `R₁` and zero elsewhere. -/
def cutOff (R₀ R₁ : ℝ) (ξ : Sing (TopCat.of M) n → k) (σ : Sing (TopCat.of (M × Ioi R₀)) n) : k :=
  open Classical in
  if Inside (below M R₀ R₁) σ then ξ (push (TopCat.ofHom (endProj M R₀)) σ) else 0

theorem cutOff_below (ξ : Sing (TopCat.of M) n → k) {σ : Sing (TopCat.of (M × Ioi R₀)) n}
    (h : Inside (below M R₀ R₁) σ) :
    cutOff R₀ R₁ ξ σ = ξ (push (TopCat.ofHom (endProj M R₀)) σ) := ite_eq_left h

theorem cutOff_above (h₁ : R₁ < R) (ξ : Sing (TopCat.of M) n → k)
    {σ : Sing (TopCat.of (M × Ioi R₀)) n} (h : Inside (above M R₀ R) σ) : cutOff R₀ R₁ ξ σ = 0 :=
  ite_eq_right fun h' ↦ by
    have t : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
    exact lt_asymm h₁ ((h t).trans (h' t))

theorem cutOff_add (ξ η : Sing (TopCat.of M) n → k) :
    cutOff R₀ R₁ (ξ + η) = cutOff R₀ R₁ ξ + cutOff R₀ R₁ η := by
  funext σ
  by_cases h : Inside (below M R₀ R₁) σ
  · exact (cutOff_below _ h).trans (congrArg₂ (· + ·) (cutOff_below ξ h) (cutOff_below η h)).symm
  · exact (ite_eq_right h).trans ((congrArg₂ (· + ·) (ite_eq_right h) (ite_eq_right h)).trans
      (add_zero (0 : k))).symm

theorem cutOff_smul (c : k) (ξ : Sing (TopCat.of M) n → k) :
    cutOff R₀ R₁ (c • ξ) = c • cutOff R₀ R₁ ξ := by
  funext σ
  by_cases h : Inside (below M R₀ R₁) σ
  · exact (cutOff_below _ h).trans (congrArg (c • ·) (cutOff_below ξ h)).symm
  · exact (ite_eq_right h).trans ((congrArg (c • ·) (ite_eq_right h)).trans (smul_zero c)).symm

theorem Inside.push_endProj {σ : Sing (TopCat.of (M × Ioi R₀)) n}
    (h : Inside (endProj M R₀ ⁻¹' L) σ) : Inside L (push (TopCat.ofHom (endProj M R₀)) σ) := h

theorem coboundary_cutOff_below (ξ : Sing (TopCat.of M) n → k)
    {σ : Sing (TopCat.of (M × Ioi R₀)) (n + 1)} (h : Inside (below M R₀ R₁) σ) :
    coboundary (cutOff R₀ R₁ ξ) σ = coboundary ξ (push (TopCat.ofHom (endProj M R₀)) σ) :=
  (coboundary_congr (fun _ hτ ↦ cutOff_below ξ hτ) h).trans (coboundary_push _ ξ σ)

theorem coboundary_cutOff_above (h₁ : R₁ < R) (ξ : Sing (TopCat.of M) n → k)
    {σ : Sing (TopCat.of (M × Ioi R₀)) (n + 1)} (h : Inside (above M R₀ R) σ) :
    coboundary (cutOff R₀ R₁ ξ) σ = 0 :=
  coboundary_eq_zero (fun _ hτ ↦ cutOff_above h₁ ξ hτ) h

/-- A simplex of the lower set lies in `L × (R₀, R₁)` or in `M × (R, ∞)`. -/
theorem Inside.endLow_cases (h₁ : R₁ < R) {σ : Sing (TopCat.of (M × Ioi R₀)) n}
    (h : Inside (endLow R₀ L R₁ R) σ) :
    (Inside (below M R₀ R₁) σ ∧ Inside L (push (TopCat.ofHom (endProj M R₀)) σ)) ∨
      Inside (above M R₀ R) σ := by
  have hb : IsOpen (below M R₀ R₁) := isOpen_lt (by fun_prop) continuous_const
  have ha : IsOpen (above M R₀ R) := isOpen_lt continuous_const (by fun_prop)
  have hd : Disjoint (below M R₀ R₁) (above M R₀ R) :=
    disjoint_left.2 fun z hz hz' ↦ lt_asymm h₁ (lt_trans hz' hz)
  have hs : (univ : Set (Convexity.StdSimplex ℝ (Fin (n + 1)))) ⊆
      simplexMap σ ⁻¹' below M R₀ R₁ ∪ simplexMap σ ⁻¹' above M R₀ R := fun t _ ↦
    (h t).imp (fun h ↦ h.2) id
  refine (isPreconnected_univ.subset_or_subset (hb.preimage (simplexMap σ).continuous)
    (ha.preimage (simplexMap σ).continuous) (hd.preimage _) hs).imp (fun h' ↦ ?_)
      fun h' t ↦ h' (mem_univ t)
  refine ⟨fun t ↦ h' (mem_univ t), fun t ↦ ((h t).resolve_right fun h'' ↦ ?_).1⟩
  exact disjoint_left.1 hd (h' (mem_univ t)) h''

/-- A cochain vanishes on the lower set if it vanishes on the simplices of the two parts. -/
theorem vanishesOn_endLow (h₁ : R₁ < R) {φ : Sing (TopCat.of (M × Ioi R₀)) n → k}
    (hb : ∀ σ, Inside (below M R₀ R₁) σ → Inside L (push (TopCat.ofHom (endProj M R₀)) σ) →
      φ σ = 0) (ha : ∀ σ, Inside (above M R₀ R) σ → φ σ = 0) :
    VanishesOn (X := TopCat.of (M × Ioi R₀)) (endLow R₀ L R₁ R) φ :=
  (vanishesOn_iff (A := endLow R₀ L R₁ R) φ).2 fun σ hσ ↦
    (Inside.endLow_cases h₁ hσ).elim (fun h ↦ hb σ h.1 h.2) (ha σ)

theorem vanishesOn_coboundary_cutOff (h₁ : R₁ < R) {ξ : Sing (TopCat.of M) n → k}
    (hξ : ∀ σ, Inside L σ → coboundary ξ σ = 0) :
    VanishesOn (X := TopCat.of (M × Ioi R₀)) (endLow R₀ L R₁ R)
      (coboundary (cutOff R₀ R₁ ξ)) :=
  vanishesOn_endLow h₁ (fun _ hb hL ↦ (coboundary_cutOff_below ξ hb).trans (hξ _ hL))
    fun _ ha ↦ coboundary_cutOff_above h₁ ξ ha

end TopComb.InvolutionSignature

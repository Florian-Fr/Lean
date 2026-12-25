module

public import TopComb.CircleBoundaryIndex.GluedIndex

@[expose] public section

/-!
# The boundary value of a functional

Let `ν` be a functional on `Hⁿ⁺¹(W, A; k)` and let `i : S → A` be a map with a retraction that is
injective in cohomology. Then `ν(δγ)` depends only on the restriction of `γ` to `S`, so that `ν` has
a boundary value along `i` (`TopComb.FramedManifolds.exists_boundaryValue`). It is additive on the
cohomology classes.
-/

noncomputable section

open Set Function CategoryTheory
open TauCeti TopComb.SimplexCochains

namespace TopComb.FramedManifolds

variable {k : Type} [CommRing k] {W S : Type} [TopologicalSpace W] [TopologicalSpace S] {n : ℕ}
  {A : Set W}

/-- Each function on the simplices of a subspace has an extension. -/
theorem exists_extension_cochain (β : Sing (TopCat.of A) n → k) :
    ∃ γ : Sing (TopCat.of W) n → k,
      ∀ σ, γ (push (inclusionOf (X := TopCat.of W) A) σ) = β σ := by
  obtain ⟨b, rfl⟩ := (cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of A)) n).surjective β
  obtain ⟨ψ, rfl⟩ := (shortExact_eval (X := TopCat.of W) (k := k) (M := ModuleCat.of k k)
    A n).moduleCat_surjective_g b
  exact ⟨_, fun σ ↦ (values_restrict ψ σ).symm⟩

/-- If the restriction of `γ` to `S` is a coboundary, then the class of `δγ` in `Hⁿ⁺¹(W, A)` is
zero. -/
theorem eq_zero_of_restrict (i : C(S, A)) (hi : Injective (absPull (k := k) i (n + 1)))
    {γ : Sing (TopCat.of W) (n + 1) → k} {a : PairH k W A (n + 2)}
    (h : RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary γ) a)
    {b : AbsH k S (n + 1)} (hb : Represents (k := k) (M := ModuleCat.of k k) (fun σ ↦
      γ (push (TopCat.ofHom ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, W)).comp i)) σ)) b)
    (hb₀ : b = 0) : a = 0 := by
  have h1 : IsCocycle fun σ : Sing (TopCat.of A) (n + 1) ↦
      γ (push (inclusionOf (X := TopCat.of W) A) σ) := fun σ ↦
    (coboundary_push (inclusionOf (X := TopCat.of W) A) γ σ).trans (h.vanishesOn σ)
  obtain ⟨c, hc⟩ := h1.exists_represents (k := k) (M := ModuleCat.of k k)
  have h2 : absPull i (n + 1) c = b := (hc.push (TopCat.ofHom i)).unique hb
  have h3 : c = 0 := hi (by rw [h2, hb₀, map_zero])
  obtain ⟨β, hβ⟩ := hc.eq_zero_iff.1 h3
  obtain ⟨β', hβ'⟩ := exists_extension_cochain (W := W) β
  have h4 : VanishesOn A (γ - coboundary β') := fun σ ↦ by
    have h5 : (coboundary fun τ : Sing (TopCat.of A) n ↦
        β' (push (inclusionOf (X := TopCat.of W) A) τ)) = coboundary β :=
      congrArg coboundary (funext hβ')
    have h6 := (coboundary_push (inclusionOf (X := TopCat.of W) A) β' σ).symm.trans
      ((congrFun h5 σ).trans (congrFun hβ σ))
    exact sub_eq_zero.2 h6.symm
  refine h.eq_zero_iff.2 ⟨_, h4, ?_⟩
  rw [sub_eq_add_neg, ← neg_one_zsmul (coboundary β'), coboundary_add, coboundary_zsmul,
    coboundary_coboundary, smul_zero, add_zero]

/-- **Boundary values exist.** Let `i : S → A` be a map with a left inverse `r` which is injective
in cohomology, and let `θ : S → S` be a map that acts by `-1` on `Hⁿ(S; k)`. Each functional on
`Hⁿ⁺¹(W, A; k)` has a boundary value `v` along `i`, and `v(φ) + v(φ ∘ θ) = 0` for each
cocycle `φ`. -/
theorem exists_boundaryValue (ν : PairH k W A (n + 2) →ₗ[k] k) (i : C(S, A)) (r : C(A, S))
    (hr : r.comp i = .id S) (hi : Injective (absPull (k := k) i (n + 1))) (θ : C(S, S))
    (hθ : ∀ b : AbsH k S (n + 1), b + absPull θ (n + 1) b = 0) :
    ∃ v : (Sing (TopCat.of S) (n + 1) → k) → k,
      HasBoundaryValue ν ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, W)).comp i) v ∧
      ∀ φ, IsCocycle φ → v φ + v (fun σ ↦ φ (push (TopCat.ofHom θ) σ)) = 0 := by
  classical
  let q : C(S, W) := (⟨Subtype.val, continuous_subtype_val⟩ : C(A, W)).comp i
  let P : (Sing (TopCat.of S) (n + 1) → k) → PairH k W A (n + 2) → Prop := fun φ a ↦
    ∃ γ : Sing (TopCat.of W) (n + 1) → k,
      RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary γ) a ∧
        ∀ σ, γ (push (TopCat.ofHom q) σ) = φ σ
  -- the class is determined by the restriction to `S`
  have hP : ∀ φ φ' a a', P φ a → P φ' a' → ∀ {b : AbsH k S (n + 1)},
      Represents (k := k) (M := ModuleCat.of k k) (φ + φ') b → b = 0 → a + a' = 0 := by
    rintro φ φ' a a' ⟨γ, h, hγ⟩ ⟨γ', h', hγ'⟩ b hb hb₀
    have h1 := h.add h'
    rw [← coboundary_add] at h1
    refine eq_zero_of_restrict i hi h1 (b := b) ?_ hb₀
    have h2 : (fun σ ↦ (γ + γ') (push (TopCat.ofHom q) σ)) = φ + φ' :=
      funext fun σ ↦ congrArg₂ (· + ·) (hγ σ) (hγ' σ)
    exact h2 ▸ hb
  have hPn : ∀ φ a, P φ a → P (-φ) (-a) := by
    rintro φ a ⟨γ, h, hγ⟩
    refine ⟨-γ, ?_, fun σ ↦ congrArg Neg.neg (hγ σ)⟩
    have h1 := h.smul (-1 : k)
    rw [neg_one_smul, neg_one_smul] at h1
    have h2 : coboundary (-γ) = -coboundary γ := by
      rw [← neg_one_zsmul, coboundary_zsmul, neg_one_zsmul]
    exact h2 ▸ h1
  have hPu : ∀ φ a a', P φ a → P φ a' → a = a' := fun φ a a' h h' ↦ by
    have h1 : Represents (k := k) (M := ModuleCat.of k k) (φ + -φ) (0 : AbsH k S (n + 1)) := by
      obtain ⟨x, hx⟩ := IsCocycle.exists_represents (X := TopCat.of S) (n := n + 1) (k := k)
        (M := ModuleCat.of k k) (φ := 0) fun σ ↦ by simp [coboundary]
      rw [add_neg_cancel]
      rwa [hx.eq_zero_iff.2 ⟨0, funext fun σ ↦ by simp [coboundary]⟩] at hx
    exact eq_of_sub_eq_zero ((sub_eq_add_neg a a').trans (hP _ _ _ _ h (hPn _ _ h') h1 rfl))
  -- the cocycles of `S` have extensions
  have hPe : ∀ φ, IsCocycle φ → ∃ a, P φ a := fun φ hφ ↦ by
    obtain ⟨γ, hγ⟩ := exists_extension_cochain (W := W) (A := A)
      fun σ ↦ φ (push (TopCat.ofHom r) σ)
    have h1 : VanishesOn A (coboundary γ) := fun σ ↦ by
      refine (coboundary_push (inclusionOf (X := TopCat.of W) A) γ σ).symm.trans ?_
      refine (congrFun (congrArg coboundary (funext hγ)) σ).trans ?_
      exact (coboundary_push (TopCat.ofHom r) φ σ).trans (hφ _)
    obtain ⟨a, ha⟩ := IsCocycle.exists_relRepresents (k := k) (M := ModuleCat.of k k)
      (fun σ ↦ congrFun (coboundary_coboundary γ) σ) h1
    refine ⟨a, γ, ha, fun σ ↦ (hγ (push (TopCat.ofHom i) σ)).trans (congrArg φ ?_)⟩
    have h2 : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 _ := congrArg TopCat.ofHom hr
    have h3 : push (TopCat.ofHom i ≫ TopCat.ofHom r) σ = σ := by
      rw [h2]
      rfl
    exact h3
  let v : (Sing (TopCat.of S) (n + 1) → k) → k := fun φ ↦
    if h : ∃ a, P φ a then ν h.choose else 0
  have hv : ∀ φ a, P φ a → v φ = ν a := fun φ a h ↦ by
    have h1 : ∃ a, P φ a := ⟨a, h⟩
    exact (dite_eq_left h1).trans (congrArg ν (hPu φ _ _ h1.choose_spec h))
  refine ⟨v, fun γ a h ↦ (hv _ a ⟨γ, h, fun _ ↦ rfl⟩).symm, fun φ hφ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hPe φ hφ
  obtain ⟨b, hb⟩ := hφ.exists_represents (k := k) (M := ModuleCat.of k k)
  have h1 := hb.push (TopCat.ofHom θ)
  obtain ⟨a', ha'⟩ := hPe _ h1.isCocycle
  rw [hv φ a ha, hv _ a' ha', ← map_add, hP _ _ _ _ ha ha' (hb.add h1) (hθ b), map_zero]

end TopComb.FramedManifolds

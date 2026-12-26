module

public import TopComb.InvolutionSignature.FundamentalFunctional

@[expose] public section

/-!
# Relative classes on a disjoint union of open sets
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {X U V : Type} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace V] {n : ℕ} {ι : C(U, X)} {κ : C(V, X)}

/-- The points of a singular simplex. -/
def simplexMap (σ : Sing (TopCat.of X) n) : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) :=
  (TopCat.of X).toSSetObjEquiv _ σ

theorem simplexMap_push (f : C(U, X)) (τ : Sing (TopCat.of U) n) (t) :
    simplexMap (push (TopCat.ofHom f) τ) t = f (simplexMap τ t) := rfl

/-- A singular simplex with values in a subspace is a simplex of this subspace. -/
theorem exists_push_of_mem (hι : IsEmbedding ι) (σ : Sing (TopCat.of X) n)
    (h : ∀ t, simplexMap σ t ∈ range ι) :
    ∃ τ : Sing (TopCat.of U) n, push (TopCat.ofHom ι) τ = σ := by
  let e := hι.toHomeomorph
  let g' : C(Convexity.StdSimplex ℝ (Fin (n + 1)), U) :=
    ⟨fun t ↦ e.symm ⟨simplexMap σ t, h t⟩, by fun_prop⟩
  refine ⟨((TopCat.of U).toSSetObjEquiv _).symm g', ((TopCat.of X).toSSetObjEquiv _).injective ?_⟩
  refine ContinuousMap.ext fun t ↦ ?_
  exact congrArg Subtype.val (e.apply_symm_apply ⟨simplexMap σ t, h t⟩)

/-- A cochain that vanishes on a subspace is zero on the simplices with values in it. -/
theorem vanishesOn_iff {A : Set X} (φ : Sing (TopCat.of X) n → k) :
    VanishesOn (X := TopCat.of X) A φ ↔ ∀ σ, (∀ t, simplexMap σ t ∈ A) → φ σ = 0 := by
  refine ⟨fun h σ hσ ↦ ?_, fun h σ ↦ h _ fun t ↦ (simplexMap σ t).2⟩
  obtain ⟨τ, rfl⟩ := exists_push_of_mem (ι := ⟨Subtype.val, continuous_subtype_val⟩)
    (IsEmbedding.subtypeVal (p := (· ∈ A))) σ fun t ↦ ⟨⟨_, hσ t⟩, rfl⟩
  exact h τ

/-- A singular simplex of the union of two disjoint open sets lies in one of them. -/
theorem exists_push_or (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hd : Disjoint (range ι) (range κ)) (hc : range ι ∪ range κ = univ)
    (σ : Sing (TopCat.of X) n) :
    (∃ τ : Sing (TopCat.of U) n, push (TopCat.ofHom ι) τ = σ) ∨
      ∃ τ : Sing (TopCat.of V) n, push (TopCat.ofHom κ) τ = σ := by
  have h := isPreconnected_univ.subset_or_subset
    (hι.isOpen_range.preimage (simplexMap σ).continuous)
    (hκ.isOpen_range.preimage (simplexMap σ).continuous)
    (hd.preimage _) (by rw [← preimage_union, hc, preimage_univ])
  exact h.imp (fun h ↦ exists_push_of_mem hι.isEmbedding σ fun t ↦ h (mem_univ t))
    fun h ↦ exists_push_of_mem hκ.isEmbedding σ fun t ↦ h (mem_univ t)

theorem push_ne_push (hd : Disjoint (range ι) (range κ)) (τ : Sing (TopCat.of U) n)
    (τ' : Sing (TopCat.of V) n) : push (TopCat.ofHom κ) τ' ≠ push (TopCat.ofHom ι) τ := by
  intro h
  let t : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
  refine disjoint_left.1 hd (mem_range_self (simplexMap τ t)) ⟨simplexMap τ' t, ?_⟩
  exact congrArg (fun σ ↦ simplexMap (X := X) σ t) h

theorem extendZero_of_ne {Y Z : TopCat.{0}} (f : Y ⟶ Z) (χ : Sing Y n → k) (σ : Sing Z n)
    (h : ∀ τ, push f τ ≠ σ) : extendZero f χ σ = 0 :=
  dite_eq_right fun ⟨τ, hτ⟩ ↦ h τ hτ

/-- **Relative classes on a disjoint union**: a class that vanishes on two disjoint open sets with
union `X` is zero. -/
theorem eq_zero_of_pairPull_eq_zero (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hd : Disjoint (range ι) (range κ)) (hc : range ι ∪ range κ = univ) {A : Set X}
    {A₁ : Set U} {A₂ : Set V} (h₁ : MapsTo ι A₁ A) (h₂ : MapsTo κ A₂ A) (h₁' : ι ⁻¹' A ⊆ A₁)
    (h₂' : κ ⁻¹' A ⊆ A₂) (a : PairH k X A (n + 1)) (ha₁ : pairPull ι h₁ (n + 1) a = 0)
    (ha₂ : pairPull κ h₂ (n + 1) a = 0) : a = 0 := by
  have : Mono (TopCat.ofHom ι) := (TopCat.mono_iff_injective _).2 hι.injective
  have : Mono (TopCat.ofHom κ) := (TopCat.mono_iff_injective _).2 hκ.injective
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) a
  obtain ⟨ψ₁, hv₁, hψ₁⟩ := (hφ.push (TopCat.ofHom ι) h₁).eq_zero_iff.1 ha₁
  obtain ⟨ψ₂, hv₂, hψ₂⟩ := (hφ.push (TopCat.ofHom κ) h₂).eq_zero_iff.1 ha₂
  let ψ : Sing (TopCat.of X) n → k :=
    extendZero (TopCat.ofHom ι) ψ₁ + extendZero (TopCat.ofHom κ) ψ₂
  have e₁ (τ) : ψ (push (TopCat.ofHom ι) τ) = ψ₁ τ := by
    change extendZero _ ψ₁ _ + extendZero _ ψ₂ _ = _
    rw [extendZero_push, extendZero_of_ne _ _ _ (push_ne_push hd τ), add_zero]
  have e₂ (τ) : ψ (push (TopCat.ofHom κ) τ) = ψ₂ τ := by
    change extendZero _ ψ₁ _ + extendZero _ ψ₂ _ = _
    rw [extendZero_push, extendZero_of_ne _ _ _ (push_ne_push hd.symm τ), zero_add]
  refine hφ.eq_zero_iff.2 ⟨ψ, (vanishesOn_iff (A := A) ψ).2 fun σ hσ ↦ ?_, funext fun σ ↦ ?_⟩
  · obtain ⟨τ, rfl⟩ | ⟨τ, rfl⟩ := exists_push_or hι hκ hd hc σ
    · exact (e₁ τ).trans ((vanishesOn_iff (A := A₁) ψ₁).1 hv₁ τ fun t ↦ h₁' (hσ t))
    · exact (e₂ τ).trans ((vanishesOn_iff (A := A₂) ψ₂).1 hv₂ τ fun t ↦ h₂' (hσ t))
  · obtain ⟨τ, rfl⟩ | ⟨τ, rfl⟩ := exists_push_or hι hκ hd hc σ
    · have h := coboundary_push (TopCat.ofHom ι) ψ τ
      rw [funext e₁, hψ₁] at h
      exact h.symm
    · have h := coboundary_push (TopCat.ofHom κ) ψ τ
      rw [funext e₂, hψ₂] at h
      exact h.symm

end TopComb.InvolutionSignature

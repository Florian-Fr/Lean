module

public import TopComb.CircleBoundaryIndex.PairEvaluation
public import TopComb.InvolutionSignature.LocalFunctional

@[expose] public section

/-!
# Gluing relative classes

Let `E ⊆ A ⊆ O` be subsets of a space `X`. A class of `(X, E)` and a class of `(O, A)` with the same
image in the cohomology of `O` come from one class of `(X, A)`, up to the kernel of
`Hⁿ(X, E) → Hⁿ(X)` (`TopComb.InvolutionSignature.exists_glue`). The proof extends a cochain of `O`
by zero (`TopComb.InvolutionSignature.extendZero`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {n : ℕ}

/-- Functoriality of the images of singular simplices. -/
theorem push_push' {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (σ : Sing X n) :
    push g (push f σ) = push (f ≫ g) σ :=
  (ConcreteCategory.congr_hom (congrArg (fun F : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Z ↦
    F.app (Opposite.op (SimplexCategory.mk n)))
    (TopCat.toSSet.map_comp f g)) σ).symm

/-- An injective map is injective on singular simplices. -/
theorem push_injective {X Y : TopCat.{0}} (f : X ⟶ Y) [Mono f] :
    Function.Injective (push f : Sing X n → Sing Y n) := by
  have h : Mono (TopCat.toSSet.map f) := inferInstance
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 h _)

/-- The extension of a cochain by zero. -/
def extendZero {X Y : TopCat.{0}} (f : X ⟶ Y) (χ : Sing X n → k) (σ : Sing Y n) : k :=
  open Classical in if h : ∃ τ, push f τ = σ then χ h.choose else 0

/-- The extension by zero restricts to the given cochain. -/
theorem extendZero_push {X Y : TopCat.{0}} (f : X ⟶ Y) [Mono f] (χ : Sing X n → k)
    (τ : Sing X n) : extendZero f χ (push f τ) = χ τ := by
  have h : ∃ τ', push f τ' = push f τ := ⟨τ, rfl⟩
  rw [extendZero, dite_eq_left h, push_injective f h.choose_spec]

variable {X : Type} [TopologicalSpace X] {E A O : Set X} {j : ℕ}

/-- A relative cocycle represents one class. -/
theorem relRepresents_unique {φ : Sing (TopCat.of X) (n + 1) → k} {a b : PairH k X A (n + 1)}
    (ha : RelRepresents (k := k) (M := ModuleCat.of k k) φ a)
    (hb : RelRepresents (k := k) (M := ModuleCat.of k k) φ b) : a = b := by
  have h := ha.add (hb.smul (-1 : k))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  refine sub_eq_zero.1 (h.eq_zero_iff.2 ⟨0, fun _ ↦ rfl, ?_⟩)
  rw [sub_self]
  exact funext fun σ ↦ by simp [coboundary]

/-- **Gluing**: let `E ⊆ A ⊆ O` be subsets of `X`. If a class `x` of `(X, E)` and a class `v` of
`(O, A)` have the same image in the cohomology of `O`, there is a class of `(X, A)` that restricts
to `v` on `O` and has the same image as `x` in the cohomology of `X`. -/
theorem exists_glue (hEA : E ⊆ A) (hAO : A ⊆ O) (x : PairH k X E (j + 1))
    (v : PairH k O (trace O A) (j + 1))
    (h : toAbs _ _ (toOpen O E (j + 1) x) = toAbs _ _ v) :
    ∃ z : PairH k X A (j + 1), toOpen O A (j + 1) z = v ∧
      toAbs E (j + 1) (res hEA (j + 1) z) = toAbs E (j + 1) x := by
  let ι : TopCat.of O ⟶ TopCat.of X := TopCat.ofHom (inclMap O)
  have hι : Mono ι := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) x
  obtain ⟨ψ, hψ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of O) v
  have h₁ := (hφ.push ι (mapsTo_inclMap O E)).represents.add (hψ.smul (-1 : k)).represents
  have h₀ : toAbs (k := k) _ _ (toOpen O E (j + 1) x) + toAbs _ _ ((-1 : k) • v) = 0 := by
    rw [map_smul, h, neg_one_smul, add_neg_cancel]
  obtain ⟨χ, hχ⟩ := h₁.eq_zero_iff.1 h₀
  let χ' : Sing (TopCat.of X) j → k := extendZero ι χ
  let ω : Sing (TopCat.of X) (j + 1) → k := φ + (-1 : ℤ) • coboundary χ'
  have hω (τ : Sing (TopCat.of O) (j + 1)) : ω (push ι τ) = ψ τ := by
    have e₁ := coboundary_push ι χ' τ
    have e₂ : (fun σ ↦ χ' (push ι σ)) = χ := funext (extendZero_push ι χ)
    rw [e₂, hχ] at e₁
    change φ (push ι τ) + (-1 : ℤ) • coboundary χ' (push ι τ) = ψ τ
    rw [← e₁]
    change φ (push ι τ) + (-1 : ℤ) • (φ (push ι τ) + (-1 : k) • ψ τ) = ψ τ
    rw [neg_one_smul, neg_one_smul, neg_add_rev, neg_neg]
    abel
  have hA : VanishesOn (X := TopCat.of X) A ω := by
    intro σ
    let i : TopCat.of A ⟶ TopCat.of (trace O A) :=
      TopCat.ofHom ⟨fun a ↦ ⟨⟨a.1, hAO a.2⟩, a.2⟩, by fun_prop⟩
    refine Eq.trans ?_ (hψ.vanishesOn (push i σ))
    rw [← hω, push_push', push_push']
    rfl
  have hc : IsCocycle ω := by
    refine congrFun ?_
    rw [coboundary_add, coboundary_zsmul, coboundary_coboundary, smul_zero, add_zero]
    exact funext hφ.isCocycle
  obtain ⟨z, hz⟩ := hc.exists_relRepresents (k := k) (M := ModuleCat.of k k) hA
  refine ⟨z, ?_, ?_⟩
  · refine relRepresents_unique (hz.push ι (mapsTo_inclMap O A)) ?_
    rwa [funext hω]
  · rw [toAbs_res]
    have h₂ := hz.represents.add (hφ.smul (-1 : k)).represents
    have h₃ : toAbs (k := k) A (j + 1) z + toAbs E (j + 1) ((-1 : k) • x) = 0 := by
      refine h₂.eq_zero_iff.2 ⟨(-1 : ℤ) • χ', ?_⟩
      rw [coboundary_zsmul, neg_one_smul k]
      exact (add_neg_cancel_comm φ _).symm
    rw [map_smul, neg_one_smul, ← sub_eq_add_neg] at h₃
    exact sub_eq_zero.1 h₃

end TopComb.InvolutionSignature

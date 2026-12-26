module

public import TopComb.InvolutionSignature.ConnectingCochains

@[expose] public section

/-!
# The product with a coboundary and the connecting homomorphism

Let the open sets `U` and `V` cover `X`, let `ξ` be a cochain of `X` of degree `j` that is a cocycle
on the simplices of `U`, and let `η` be a cochain of degree `j` that is a cocycle on the simplices
of `V`. The product `ξ ⌣ η` represents a class `y ∈ H²ʲ(U ∩ V; k)`, and there is a cocycle `ζ` that
represents the image `δ y` of `y` under the connecting homomorphism of the Mayer–Vietoris sequence
such that `ξ ⌣ δη - (-1)ʲ ζ` is a coboundary on the simplices that lie in `U` or in `V`
(`TopComb.InvolutionSignature.exists_prod_coboundary_sub`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Opposite Simplicial
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] {S S' U V : Set X} {n p q : ℕ}

/-- A singular simplex with values in a subset. -/
def Inside (S : Set X) (σ : Sing (TopCat.of X) n) : Prop := ∀ t, simplexMap σ t ∈ S

theorem Inside.map {σ : Sing (TopCat.of X) n} (h : Inside S σ) (f : ⦋p⦌ ⟶ ⦋n⦌) :
    Inside S ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) := fun t ↦ by
  have := TopCat.toSSetObjEquiv_naturality_apply f σ t
  exact this ▸ h _

theorem Inside.δ {σ : Sing (TopCat.of X) (n + 1)} (h : Inside S σ) (i : Fin (n + 2)) :
    Inside S ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := h.map _

theorem Inside.face {σ : Sing (TopCat.of X) n} (h : Inside S σ) (i l : ℕ) (hi : i + l ≤ n) :
    Inside S (SimplexCochains.face i l hi σ) := h.map _

theorem Inside.exists_push {σ : Sing (TopCat.of X) n} (h : Inside S σ) :
    ∃ τ : Sing (TopCat.of S) n, push (inclusionOf (X := TopCat.of X) S) τ = σ :=
  exists_push_of_mem (ι := ⟨Subtype.val, continuous_subtype_val⟩)
    (IsEmbedding.subtypeVal (p := (· ∈ S))) σ fun t ↦ ⟨⟨_, h t⟩, rfl⟩

theorem inside_push (τ : Sing (TopCat.of S) n) :
    Inside S (push (inclusionOf (X := TopCat.of X) S) τ) := fun t ↦ (simplexMap τ t).2

/-- The coboundary on a simplex of `S` depends only on the values on the simplices of `S`. -/
theorem coboundary_congr {φ ψ : Sing (TopCat.of X) n → k} (h : ∀ τ, Inside S τ → φ τ = ψ τ)
    {σ : Sing (TopCat.of X) (n + 1)} (hσ : Inside S σ) : coboundary φ σ = coboundary ψ σ :=
  Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) (h _ (hσ.δ i))

theorem coboundary_eq_zero {φ : Sing (TopCat.of X) n → k} (h : ∀ τ, Inside S τ → φ τ = 0)
    {σ : Sing (TopCat.of X) (n + 1)} (hσ : Inside S σ) : coboundary φ σ = 0 :=
  (coboundary_congr (ψ := 0) h hσ).trans (by simp [coboundary])

theorem prod_mul_apply (h : p + q = n) (φ : Sing (TopCat.of X) p → k)
    (ψ : Sing (TopCat.of X) q → k) (σ : Sing (TopCat.of X) n) :
    prod (AddMonoidHom.mul (R := k)) h φ ψ σ = φ (SimplexCochains.face 0 p (by omega) σ) *
      ψ (SimplexCochains.face p q (by omega) σ) := rfl

/-- The extension by zero of a cochain of a subspace, on the simplices of the subspace. -/
theorem extendZero_inclusionOf (φ : Sing (TopCat.of S) n → k) (τ : Sing (TopCat.of S) n) :
    extendZero (inclusionOf (X := TopCat.of X) S) φ (push (inclusionOf (X := TopCat.of X) S) τ) =
      φ τ := by
  have : Mono (inclusionOf (X := TopCat.of X) S) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  exact extendZero_push _ φ τ

theorem coboundary_extendZero (φ : Sing (TopCat.of S) n → k) (τ : Sing (TopCat.of S) (n + 1)) :
    coboundary (extendZero (inclusionOf (X := TopCat.of X) S) φ)
      (push (inclusionOf (X := TopCat.of X) S) τ) = coboundary φ τ :=
  (coboundary_push _ _ τ).symm.trans
    (congrArg (fun ψ ↦ coboundary ψ τ) (funext (extendZero_inclusionOf φ)))

/-- The product of a cocycle on `U` with a coboundary. -/
theorem coboundary_prod_of_cocycle {j : ℕ} {ξ η : Sing (TopCat.of X) j → k}
    (hξ : ∀ σ, Inside U σ → coboundary ξ σ = 0) (h : j + j = n)
    (h' : j + (j + 1) = n + 1) {σ : Sing (TopCat.of X) (n + 1)} (hσ : Inside U σ) :
    coboundary (prod (AddMonoidHom.mul (R := k)) h ξ η) σ =
      (-1 : ℤ) ^ j • prod (AddMonoidHom.mul (R := k)) h' ξ (coboundary η) σ := by
  rw [coboundary_prod]
  refine (congrArg (· + _) (?_ : _ = (0 : k))).trans (zero_add _)
  refine (congrArg (· * _) (hξ _ (hσ.face _ _ _))).trans (zero_mul _)

/-- **The product with a coboundary and the connecting homomorphism.** -/
theorem exists_prod_coboundary_sub (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {j : ℕ}
    {ξ η : Sing (TopCat.of X) (j + 1) → k} (hξ : ∀ σ, Inside U σ → coboundary ξ σ = 0)
    (hη : ∀ σ, Inside V σ → coboundary η σ = 0) (h : (j + 1) + (j + 1) = n)
    (h' : (j + 1) + (j + 1 + 1) = n + 1) {y : AbsH k (U ∩ V : Set X) n}
    (hy : Represents (k := k) (M := ModuleCat.of k k) (fun σ : Sing (TopCat.of (U ∩ V : Set X)) n ↦
      prod (AddMonoidHom.mul (R := k)) h ξ η (push (inclusionOf (X := TopCat.of X) (U ∩ V)) σ)) y) :
    ∃ (ζ : Sing (TopCat.of X) (n + 1) → k) (κ : Sing (TopCat.of X) n → k),
      Represents (k := k) (M := ModuleCat.of k k) ζ
        (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of X) (ModuleCat.of k k) k
          (ModuleCat.of k k) hU hV hUV n (n + 1) rfl y) ∧
      ∀ σ, Inside U σ ∨ Inside V σ →
        prod (AddMonoidHom.mul (R := k)) h' ξ (coboundary η) σ - (-1 : ℤ) ^ (j + 1) • ζ σ =
          coboundary κ σ := by
  classical
  obtain ⟨ζ, a, b, hζ, ha, hb, hab⟩ :=
    exists_represents_mayerVietorisδ (X := TopCat.of X) hU hV hUV y
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, coboundary τ = _ := hab.isCoboundary_sub hy
  let i₁ : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)
  let i₂ : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)
  have : Mono i₁ := (TopCat.mono_iff_injective _).2 (inclusion_injective inter_subset_left)
  let a' := a + coboundary (extendZero i₁ τ)
  have ha' (σ) : coboundary a' σ = ζ (push (inclusionOf (X := TopCat.of X) U) σ) := by
    rw [coboundary_add, coboundary_coboundary, add_zero, ha]
  have hab' (σ : Sing (TopCat.of (U ∩ V : Set X)) (l + 1)) : a' (push i₁ σ) - b (push i₂ σ) =
      prod (AddMonoidHom.mul (R := k)) h ξ η
        (push (inclusionOf (X := TopCat.of X) (U ∩ V)) σ) := by
    have h₁ : coboundary (extendZero i₁ τ) (push i₁ σ) = coboundary τ σ :=
      (coboundary_push _ _ σ).symm.trans
        (congrArg (fun ψ ↦ coboundary ψ σ) (funext (extendZero_push i₁ τ)))
    have h₂ := congrFun hτ σ
    change a (push i₁ σ) + coboundary (extendZero i₁ τ) (push i₁ σ) - b (push i₂ σ) = _
    rw [h₁, h₂]
    change a (push i₁ σ) + (_ - (a (push i₁ σ) - b (push i₂ σ))) - b (push i₂ σ) = _
    abel
  let A := extendZero (inclusionOf (X := TopCat.of X) U) a'
  let B := extendZero (inclusionOf (X := TopCat.of X) V) b
  let ε : ℤ := (-1) ^ (j + 1)
  have hε : ε * ε = 1 := by rw [← mul_pow]; norm_num
  let P := prod (AddMonoidHom.mul (R := k)) h ξ η
  let κ : Sing (TopCat.of X) (l + 1) → k := fun σ ↦ if Inside U σ then ε • (P σ - A σ) else -ε • B σ
  refine ⟨ζ, κ, hζ, fun σ hσ ↦ ?_⟩
  by_cases hU' : Inside U σ
  · have h₁ : coboundary κ σ = coboundary (ε • (P + (-1 : ℤ) • A)) σ :=
      coboundary_congr (S := U) (fun τ hτ ↦ (ite_eq_left hτ).trans (by simp [sub_eq_add_neg])) hU'
    obtain ⟨τ, rfl⟩ := hU'.exists_push
    have h₂ : coboundary A (push (inclusionOf (X := TopCat.of X) U) τ) = _ :=
      (coboundary_extendZero a' τ).trans (ha' τ)
    have h₃ := coboundary_prod_of_cocycle hξ h h' (η := η) hU'
    rw [h₁, coboundary_zsmul, coboundary_add, coboundary_zsmul]
    change _ = ε • (coboundary P _ + (-1 : ℤ) • coboundary A _)
    rw [h₂, h₃, smul_add, smul_smul, smul_smul, hε, one_smul, mul_neg_one, neg_smul,
      sub_eq_add_neg]
  · have hV' : Inside V σ := hσ.resolve_left hU'
    have h₁ : coboundary κ σ = coboundary (-ε • B) σ := by
      refine coboundary_congr (S := V) (fun τ hτ ↦ ?_) hV'
      by_cases hτU : Inside U τ
      · refine (ite_eq_left hτU).trans ?_
        obtain ⟨ρ, rfl⟩ : ∃ ρ, push (inclusionOf (X := TopCat.of X) (U ∩ V)) ρ = τ :=
          Inside.exists_push fun t ↦ ⟨hτU t, hτ t⟩
        have h₂ : A (push (inclusionOf (X := TopCat.of X) (U ∩ V)) ρ) = a' (push i₁ ρ) :=
          extendZero_inclusionOf a' (push i₁ ρ)
        have h₃ : B (push (inclusionOf (X := TopCat.of X) (U ∩ V)) ρ) = b (push i₂ ρ) :=
          extendZero_inclusionOf b (push i₂ ρ)
        change ε • (P _ - _) = -ε • B _
        have h₄ : P (push (inclusionOf (X := TopCat.of X) (U ∩ V)) ρ) = _ := (hab' ρ).symm
        rw [h₂, h₃, h₄, neg_smul, ← smul_neg]
        congr 1
        abel
      · exact ite_eq_right hτU
    obtain ⟨τ, rfl⟩ := hV'.exists_push
    have h₂ : coboundary B (push (inclusionOf (X := TopCat.of X) V) τ) = _ :=
      (coboundary_extendZero b τ).trans (hb τ)
    have h₃ : prod (AddMonoidHom.mul (R := k)) h' ξ (coboundary η)
        (push (inclusionOf (X := TopCat.of X) V) τ) = 0 :=
      (congrArg (_ * ·) (hη _ (hV'.face _ _ _))).trans (mul_zero _)
    rw [h₁, coboundary_zsmul, h₃, zero_sub]
    change _ = -ε • coboundary B _
    rw [h₂, neg_smul]

end TopComb.InvolutionSignature

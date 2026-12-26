module

public import TopComb.FramedManifolds.Transfer
public import TopComb.FramedManifolds.Index
public import TopComb.Mackey.RelativeThom.CupRestriction

@[expose] public section

/-!
# Products of classes of two pairs along two maps

For maps `f₁ : X → N` and `f₂ : X → M`, open sets `A₁ ⊆ N`, `A₂ ⊆ M` and a set `Z ⊆ X` that is
contained in `f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)` there is a product `f₁^*a ⌣ f₂^*b ∈ Hⁿ(X, Z)` for
`a ∈ Hᵖ(N, A₁)`, `b ∈ H^q(M, A₂)`, `TopComb.BaseBordism.relCup`. The file contains the rules for it:
naturality, homotopy invariance, and the comparison with the product of an absolute and a relative
class.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Topology TauCeti
open TopComb.FramedManifolds

namespace TopComb.BaseBordism

variable {k : Type} [CommRing k] {X X' N M M' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M'] {p q n : ℕ}

/-- **The product** `f₁^*a ⌣ f₂^*b ∈ Hⁿ(X, Z)` of `a ∈ Hᵖ(N, A₁)` and `b ∈ H^q(M, A₂)`. -/
def relCup (f₁ : C(X, N)) (f₂ : C(X, M)) {A₁ : Set N} {A₂ : Set M} (h₁ : IsOpen A₁)
    (h₂ : IsOpen A₂) {Z : Set X} (hZ : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂) (h : p + q = n) :
    PairH k N A₁ p →ₗ[k] PairH k M A₂ q →ₗ[k] PairH k X Z n :=
  TopCat.singularRelativeCupPullback k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom f₁) (TopCat.ofHom f₂) h₁ h₂ (Z := Z) hZ p q n h

variable {f₁ : C(X, N)} {f₂ : C(X, M)} {A₁ : Set N} {A₂ : Set M} (h₁ : IsOpen A₁) (h₂ : IsOpen A₂)
  {Z : Set X} (hZ : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂) (h : p + q = n) (a : PairH k N A₁ p)

/-- Naturality in the space. -/
theorem pairPull_relCup (g : C(X', X)) {Z' : Set X'} (hg : MapsTo g Z' Z) (b : PairH k M A₂ q) :
    pairPull g hg n (relCup f₁ f₂ h₁ h₂ hZ h a b) =
      relCup (f₁.comp g) (f₂.comp g) h₁ h₂ (fun _ hx => hZ _ (hg hx)) h a b :=
  TopCat.singularCohomologyMap_singularRelativeCupPullback k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom f₁) (TopCat.ofHom f₂) h₁ h₂ (Z := Z) hZ
    (TopCat.ofHom g) hg (fun _ hx => hZ _ (hg hx)) p q n h a b

/-- Naturality in the second class. -/
theorem relCup_pairPull {f₂ : C(X, M')} {A₂' : Set M'} (h₂' : IsOpen A₂') (g : C(M', M))
    (hg : MapsTo g A₂' A₂) (hZ' : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂') (b : PairH k M A₂ q) :
    relCup f₁ f₂ h₁ h₂' hZ' h a (pairPull g hg q b) =
      relCup f₁ (g.comp f₂) h₁ h₂ (fun x hx => (hZ' x hx).imp_right fun h => hg h) h a b := by
  have h₃ := TopCat.singularRelativeCupPullback_singularCohomologyMap k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom f₁)
    (TopCat.ofHom f₂) (TopCat.ofHom (ContinuousMap.id N)) (TopCat.ofHom g) h₁ h₂ h₁ h₂'
    (fun _ hx => hx) hg (Z := Z) hZ' (fun x hx => (hZ' x hx).imp_right fun h => hg h) p q n h a b
  have h₄ := pairPull_id (k := k) (A := A₁) (fun _ hx => hx) p a
  refine Eq.trans ?_ h₃
  exact congrArg (fun a' => relCup f₁ f₂ h₁ h₂' hZ' h a' (pairPull g hg q b)) h₄.symm

/-- **Homotopy invariance** of the product: `(f₁, f₂)` and `(g₁, g₂)` give the same product if they
are homotopic through pairs of maps with `Z ⊆ f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)`. -/
theorem relCup_eq_of_homotopy {g₁ : C(X, N)} {g₂ : C(X, M)} (H₁ : f₁.Homotopy g₁)
    (H₂ : f₂.Homotopy g₂) (hH : ∀ t, ∀ x ∈ Z, H₁ (t, x) ∈ A₁ ∨ H₂ (t, x) ∈ A₂)
    (hZ' : ∀ x ∈ Z, g₁ x ∈ A₁ ∨ g₂ x ∈ A₂) (b : PairH k M A₂ q) :
    relCup f₁ f₂ h₁ h₂ hZ h a b = relCup g₁ g₂ h₁ h₂ hZ' h a b := by
  let D : Set (N × M) := {z | z.1 ∈ A₁ ∨ z.2 ∈ A₂}
  let w : PairH k (N × M) D n := relCup ContinuousMap.fst ContinuousMap.snd h₁ h₂
    (fun _ hz => hz) h a b
  have h₃ : MapsTo (f₁.prodMk f₂) Z D := hZ
  have h₄ : MapsTo (g₁.prodMk g₂) Z D := hZ'
  have h₅ := LinearMap.congr_fun (pairPull_eq_of_homotopy (k := k) h₃ h₄ (H₁.prodMk H₂) hH n) w
  exact (pairPull_relCup h₁ h₂ _ h a _ h₃ b).symm.trans
    (h₅.trans (pairPull_relCup h₁ h₂ _ h a _ h₄ b))

/-- **Comparison with the product of an absolute class and a class of a pair.** -/
theorem relCup_eq_cupPull {A : Set X} (hA : IsOpen A) (b : PairH k X A q) :
    relCup f₁ (ContinuousMap.id X) h₁ hA (Z := A) (fun _ hx => .inr hx) h a b =
      cupPull A f₁ h b (toAbs A₁ p a) := by
  have hid : MapsTo (ContinuousMap.id X) A A := fun _ hx => hx
  have h₃ := TopCat.restrict_singularRelativeCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (X := TopCat.of X) (f₁ ⁻¹' A₁) A
    ((h₁.preimage f₁.continuous).preimage continuous_subtype_val)
    (hA.preimage continuous_subtype_val) (fun _ hx => .inr hx) p q n h
    (pairPull f₁ (mapsTo_preimage f₁ A₁) p a) (pairPull (ContinuousMap.id X) hid q b)
  have h₄ : pairPull (ContinuousMap.id X) hid q b = b := pairPull_id _ q b
  have h₅ : toAbs (f₁ ⁻¹' A₁) p (pairPull f₁ (mapsTo_preimage f₁ A₁) p a) =
      absPull f₁ p (toAbs A₁ p a) := toAbs_pairPull f₁ _ p a
  refine (TopCat.singularRelativeCupPullback_apply k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom f₁) (TopCat.ofHom (ContinuousMap.id X)) h₁ hA
    (Z := A) (fun _ hx => .inr hx) p q n h a b).trans (h₃.trans ?_)
  refine Eq.trans ?_ (TopPair.pullbackCup_apply (TopPair.ofSubset (X := TopCat.of X) A)
    (TopCat.ofHom f₁) h b (toAbs A₁ p a)).symm
  exact congrArg₂ (fun x y => (TopPair.ofSubset (X := TopCat.of X) A).singularCup k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h x y) h₅ h₄

end TopComb.BaseBordism

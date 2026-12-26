module

public import TopComb.BorelGeneralGroups.ExcisiveProducts
public import TopComb.FramedManifolds.Index

@[expose] public section

/-!
# Relative cup products for open subsets

For open subsets `A`, `B` of a space `X` and `Z ⊆ A ∪ B` there is a product

`Hᵖ(X, A; k) × H^q(X, B; k) → Hⁿ(X, Z; k)`, `p + q = n`.

* `TopComb.InvolutionSignature.relCup`: the product;
* `TopComb.InvolutionSignature.pairPull_relCup`: naturality;
* `TopComb.InvolutionSignature.relCup_eq_cupPull`: for `Z ⊆ B` the product depends only on the
  image of the first class in the cohomology of `X`;
* `TopComb.InvolutionSignature.relCup_comm`: graded commutativity.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology TauCeti
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B Z : Set X} {A' B' Z' : Set Y} {n p q : ℕ}

/-- Two open sets are excisive for their union. -/
theorem isExcisiveFamily_union (hA : IsOpen A) (hB : IsOpen B) :
    IsExcisiveFamily (X := TopCat.of X) (ModuleCat.of k k) ![A, B] (A ∪ B) := by
  refine isExcisiveFamily_of_isOpen (X := TopCat.of X) _ _ ?_
    (Fin.forall_fin_two.2 ⟨hA.preimage continuous_subtype_val,
      hB.preimage continuous_subtype_val⟩)
  ext x
  simp

section Restriction

theorem mapsTo_id_of_subset (h : A ⊆ B) : MapsTo (ContinuousMap.id X) A B := h

/-- The restriction `Hⁿ(X, B; k) → Hⁿ(X, A; k)` for `A ⊆ B`. -/
def res (h : A ⊆ B) (n : ℕ) : PairH k X B n →ₗ[k] PairH k X A n :=
  pairPull (ContinuousMap.id X) (mapsTo_id_of_subset h) n

/-- Restriction in two steps. -/
theorem res_res (h : A ⊆ B) (h' : B ⊆ Z) (n : ℕ) (a : PairH k X Z n) :
    res h n (res h' n a) = res (h.trans h') n a :=
  pairPull_pairPull _ _ _ _ _ _

theorem res_self (h : A ⊆ A) (n : ℕ) (a : PairH k X A n) : res h n a = a :=
  pairPull_id _ n a

theorem res_pairPull (f : C(X, Y)) (hf : MapsTo f B B') (h : A ⊆ B) (n : ℕ) (a : PairH k Y B' n) :
    res h n (pairPull f hf n a) = pairPull f (hf.mono_left h) n a :=
  pairPull_pairPull _ _ _ _ _ _

theorem pairPull_res (f : C(X, Y)) (hf : MapsTo f A A') (h : A' ⊆ B') (n : ℕ) (a : PairH k Y B' n) :
    pairPull f hf n (res h n a) = pairPull f (hf.mono_right h) n a :=
  pairPull_pairPull _ _ _ _ _ _

/-- The restriction does not change the absolute class. -/
theorem toAbs_res (h : A ⊆ B) (n : ℕ) (a : PairH k X B n) : toAbs A n (res h n a) = toAbs B n a :=
  (toAbs_pairPull _ _ n a).trans (absPull_id n _)

end Restriction

/-- The product with values in the cohomology of `(X, A ∪ B)`. -/
def unionCup (hA : IsOpen A) (hB : IsOpen B) (h : p + q = n) :
    PairH k X A p →ₗ[k] PairH k X B q →ₗ[k] PairH k X (A ∪ B) n :=
  excisiveCup (X := TopCat.of X) k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (isExcisiveFamily_union hA hB) p q n h

/-- **Naturality** of the product. -/
theorem pairPull_unionCup (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A')
    (hB' : IsOpen B') (h : p + q = n) (f : C(X, Y)) (hf : MapsTo f A A')
    (hg : MapsTo f B B') (a : PairH k Y A' p) (b : PairH k Y B' q) :
    pairPull f (hf.union_union hg) n (unionCup hA' hB' h a b) =
      unionCup hA hB h (pairPull f hf p a) (pairPull f hg q b) :=
  (excisiveCup_naturality k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (isExcisiveFamily_union (k := k) hA hB)
    (isExcisiveFamily_union hA' hB') (TopCat.ofHom f) hf hg (hf.union_union hg) p q n h a b).symm

/-- In the cohomology of `(X, B)` the product is the product with the absolute class of the first
factor. -/
theorem res_unionCup (hA : IsOpen A) (hB : IsOpen B) (h : p + q = n) (a : PairH k X A p)
    (b : PairH k X B q) : res subset_union_right n (unionCup hA hB h a b) =
      cupPull B (ContinuousMap.id X) h b (toAbs A p a) := by
  have h₂ := singularCohomologyMap_excisiveCup_eq_singularCup (X := TopCat.of X) k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom
    (isExcisiveFamily_union hA hB) (mapsTo_id_of_subset subset_union_right) p q n h a b
  have h₃ := TopPair.pullbackCup_apply (M := ModuleCat.of k k)
    (TopPair.ofSubset (X := TopCat.of X) B) (TopCat.ofHom (ContinuousMap.id X)) h b (toAbs A p a)
  have h₀ : absPull (ContinuousMap.id X) p (toAbs A p a) = toAbs A p a := absPull_id p _
  refine h₂.trans (Eq.trans ?_ h₃.symm)
  exact congrArg (fun x ↦ (TopPair.ofSubset (X := TopCat.of X) B).singularCup k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h x b) h₀.symm

/-- **Graded commutativity** of the product with values in the cohomology of `(X, A ∪ B)`. -/
theorem unionCup_comm (hA : IsOpen A) (hB : IsOpen B) (h : p + q = n) (h' : q + p = n)
    (a : PairH k X A p) (b : PairH k X B q) :
    unionCup hB hA h' b a =
      ((-1 : ℤ) ^ (p * q)) • res (union_comm B A).subset n (unionCup hA hB h a b) := by
  have hu : (λ_ (𝟙_ (ModuleCat.{0} k))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} k)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} k))).inv := (leftUnitor_inv_braiding _).trans unitors_inv_equal.symm
  have hμ : (β_ (𝟙_ (ModuleCat.{0} k)) (𝟙_ _)).hom ≫ (ρ_ (𝟙_ (ModuleCat.{0} k))).hom =
      (ρ_ (𝟙_ (ModuleCat.{0} k))).hom := (braiding_rightUnitor _).trans unitors_equal
  have key (Z : Set X) (hZ : A ∪ B = Z) (h₁ : IsExcisiveFamily (X := TopCat.of X) (ModuleCat.of k k)
      ![A, B] (A ∪ B)) (h₂ : IsExcisiveFamily (X := TopCat.of X) (ModuleCat.of k k) ![B, A] Z) :
      (excisiveCup (X := TopCat.of X) k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} k))).hom h₂ q p n h' b a : PairH k X Z n) =
      ((-1 : ℤ) ^ (p * q)) • res hZ.symm.subset n (excisiveCup (X := TopCat.of X) k
        (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom h₁ p q n h a b) := by
    subst hZ
    rw [res_self]
    exact excisiveCup_gradedComm k hu hμ h₁ h₂ h h' a b
  exact key _ (union_comm A B) _ _

/-- **The product** `Hᵖ(X, A; k) × H^q(X, B; k) → Hⁿ(X, Z; k)`, `p + q = n`, for open sets `A` and
`B` and `Z ⊆ A ∪ B`. -/
def relCup (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (h : p + q = n) :
    PairH k X A p →ₗ[k] PairH k X B q →ₗ[k] PairH k X Z n :=
  (unionCup hA hB h).compr₂ (res hZ n)

theorem relCup_apply (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (h : p + q = n)
    (a : PairH k X A p) (b : PairH k X B q) :
    relCup hA hB hZ h a b = res hZ n (unionCup hA hB h a b) := rfl

/-- **Naturality** of the relative product. -/
theorem pairPull_relCup (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (hA' : IsOpen A')
    (hB' : IsOpen B') (hZ' : Z' ⊆ A' ∪ B') (h : p + q = n) (f : C(X, Y)) (hf : MapsTo f A A')
    (hg : MapsTo f B B') (hz : MapsTo f Z Z') (a : PairH k Y A' p) (b : PairH k Y B' q) :
    pairPull f hz n (relCup hA' hB' hZ' h a b) =
      relCup hA hB hZ h (pairPull f hf p a) (pairPull f hg q b) := by
  rw [relCup_apply, relCup_apply, ← pairPull_unionCup hA hB hA' hB' h f hf hg, pairPull_res,
    res_pairPull]

/-- The product is compatible with the restriction to smaller subsets. -/
theorem res_relCup {A₀ B₀ Z₀ : Set X} (hA₀ : IsOpen A₀) (hB₀ : IsOpen B₀) (hZ₀ : Z₀ ⊆ A₀ ∪ B₀)
    (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (h : p + q = n) (hf : A₀ ⊆ A)
    (hg : B₀ ⊆ B) (hz : Z₀ ⊆ Z) (a : PairH k X A p) (b : PairH k X B q) :
    res hz n (relCup hA hB hZ h a b) = relCup hA₀ hB₀ hZ₀ h (res hf p a) (res hg q b) :=
  pairPull_relCup hA₀ hB₀ hZ₀ hA hB hZ h _ _ _ _ a b

/-- The product restricts to the product. -/
theorem res_relCup_self (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (h : p + q = n)
    {Z₀ : Set X} (hz : Z₀ ⊆ Z) (a : PairH k X A p) (b : PairH k X B q) :
    res hz n (relCup hA hB hZ h a b) = relCup hA hB (hz.trans hZ) h a b := by
  rw [relCup_apply, relCup_apply, res_res]

/-- The product with an absolute class commutes with the change of the subset. -/
theorem res_cupPull (hZB : Z ⊆ B) (h : p + q = n) (b : PairH k X B q) (y : AbsH k X p) :
    res hZB n (cupPull B (ContinuousMap.id X) h b y) =
      cupPull Z (ContinuousMap.id X) h (res hZB q b) y :=
  pairPull_cupPull _ _ _ h b y

/-- For `Z ⊆ B` the product with a class of `(X, B)` depends only on the image of the first factor
in the cohomology of `X`. -/
theorem relCup_eq_cupPull (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (hZB : Z ⊆ B)
    (h : p + q = n) (a : PairH k X A p) (b : PairH k X B q) :
    relCup hA hB hZ h a b = res hZB n (cupPull B (ContinuousMap.id X) h b (toAbs A p a)) := by
  rw [relCup_apply, ← res_unionCup hA hB, res_res]

/-- The product of two classes of the same pair. -/
theorem relCup_self (hA : IsOpen A) (hZ : A ⊆ A ∪ A) (h : p + q = n) (a : PairH k X A p)
    (b : PairH k X A q) : relCup hA hA hZ h a b = pairCup A h a b := by
  rw [relCup_eq_cupPull hA hA hZ subset_rfl, res_self]
  rfl

/-- **Graded commutativity.** -/
theorem relCup_comm (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (hZ' : Z ⊆ B ∪ A)
    (h : p + q = n) (h' : q + p = n) (a : PairH k X A p) (b : PairH k X B q) :
    relCup hB hA hZ' h' b a = ((-1 : ℤ) ^ (p * q)) • relCup hA hB hZ h a b := by
  rw [relCup_apply, relCup_apply, unionCup_comm hA hB h h', map_zsmul, res_res]

end TopComb.InvolutionSignature

module

public import TopComb.Cohomology.PeriodicExtensions.CocycleClass
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology

/-!
# Cup products of equivariant singular cochains

Let `G` act on a space `E`. For equivariant singular cochains `φ : Sₚ(E) → ℤ` and `ψ : S_q(E) → M`,
where `M` is a representation of `G`, the Alexander–Whitney product `φ ∪ ψ : Sₚ₊q(E) → M` is
equivariant. We record the Leibniz rule and the behaviour under maps of coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti

namespace TopComb.PeriodicCup

attribute [local instance 2000] ModuleCat.instLinear

local notation "A" => ModuleCat.of ℤ ℤ

/-- The diagonal of the singular chains with integral coefficients. -/
abbrev diagonal (X : TopCat.{0}) :
    (singularChains ℤ).obj X ⟶ (singularChains ℤ).obj X ⊗ (singularChains ℤ).obj X :=
  X.alexanderWhitneyDiagonal (T := A) (R := A) (S := A) (λ_ A).inv

/-- The product of an integral cochain with a cochain with values in a module. -/
abbrev cochainCup (X : TopCat.{0}) (M : ModuleCat.{0} ℤ) {p q n : ℕ} (h : p + q = n)
    (x : ((singularChains ℤ).obj X).X p ⟶ A) (y : ((singularChains ℤ).obj X).X q ⟶ M) :
    ((singularChains ℤ).obj X).X n ⟶ M :=
  TauCeti.ChainComplex.cupCochain (M := A) ℤ (diagonal X) (λ_ M).hom p q n h x y

variable {E : TopCat.{0}} {G : Type} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  {M N : Rep.{0} ℤ G} {p q n : ℕ}

/-- The cochain underlying an equivariant cochain. -/
def under (φ : (singularChainsRep ℤ E G).X p ⟶ M) :
    ((singularChains ℤ).obj E).X p ⟶ ModuleCat.of ℤ M.V :=
  ModuleCat.ofHom φ.hom.toLinearMap

/-- The translation by `g`. -/
def shift (E : TopCat.{0}) {G : Type} [Group G] [MulAction G E] [ContinuousConstSMul G E] (g : G) :
    E ⟶ E :=
  TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩

/-- The action on the underlying module. -/
def act (M : Rep.{0} ℤ G) (g : G) : ModuleCat.of ℤ M.V ⟶ ModuleCat.of ℤ M.V :=
  ModuleCat.ofHom (M.ρ g)

theorem under_apply (φ : (singularChainsRep ℤ E G).X p ⟶ M) (x : ((singularChains ℤ).obj E).X p) :
    under φ x = φ.hom x :=
  rfl

theorem shift_apply (g : G) (x : ((singularChains ℤ).obj E).X p) :
    (((singularChains ℤ).map (shift E g)).f p) x = ((singularChainsRep ℤ E G).X p).ρ g x :=
  (LinearMap.congr_fun (singularChainsRepresentation_apply (k := ℤ) (E := E) p g) x).symm

theorem shift_under (φ : (singularChainsRep ℤ E G).X p ⟶ M) (g : G) :
    ((singularChains ℤ).map (shift E g)).f p ≫ under φ = under φ ≫ act M g := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [ConcreteCategory.comp_apply, shift_apply]
  exact Rep.hom_comm_apply φ g x

theorem shift_under_trivial (φ : (singularChainsRep ℤ E G).X p ⟶ Rep.trivial ℤ G ℤ) (g : G) :
    ((singularChains ℤ).map (shift E g)).f p ≫ under φ = under φ := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [ConcreteCategory.comp_apply, shift_apply]
  exact Rep.hom_comm_apply φ g x

/-- A map of the second coefficients. -/
theorem cochainCup_comp (X : TopCat.{0}) {M N : ModuleCat.{0} ℤ} (h : p + q = n)
    (x : ((singularChains ℤ).obj X).X p ⟶ A) (y : ((singularChains ℤ).obj X).X q ⟶ M) (f : M ⟶ N) :
    cochainCup X N h x (y ≫ f) = cochainCup X M h x y ≫ f := by
  have h₁ := TauCeti.ChainComplex.tensorCochain_whiskerLeft_comp (M := A) f (λ_ N).hom x y n
  have h₂ := TauCeti.ChainComplex.tensorCochain_comp (M := A) (λ_ M).hom f x y n
  have h₃ : A ◁ f ≫ (λ_ N).hom = (λ_ M).hom ≫ f := MonoidalCategory.leftUnitor_naturality f
  rw [h₃] at h₁
  have h₄ : cochainCup X N h x (y ≫ f) = (diagonal X).f n ≫
      TauCeti.ChainComplex.tensorCochain (M := A) (λ_ N).hom x (y ≫ f) n :=
    TauCeti.ChainComplex.cupCochain_apply ..
  have h₅ : cochainCup X M h x y = (diagonal X).f n ≫
      TauCeti.ChainComplex.tensorCochain (M := A) (λ_ M).hom x y n :=
    TauCeti.ChainComplex.cupCochain_apply ..
  rw [h₄, h₅, Category.assoc]
  exact congrArg _ (h₁.symm.trans h₂.symm)

/-- The product is natural in the space. -/
theorem cochainCup_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (M : ModuleCat.{0} ℤ) (h : p + q = n)
    (x : ((singularChains ℤ).obj Y).X p ⟶ A) (y : ((singularChains ℤ).obj Y).X q ⟶ M) :
    cochainCup X M h (((singularChains ℤ).map f).f p ≫ x) (((singularChains ℤ).map f).f q ≫ y) =
      ((singularChains ℤ).map f).f n ≫ cochainCup Y M h x y :=
  TauCeti.ChainComplex.cupCochain_naturality (M := A) (diagonal Y) (λ_ M).hom (diagonal X)
    ((singularChains ℤ).map f) ((singularChains ℤ).map f) ((singularChains ℤ).map f)
    (TopCat.alexanderWhitneyDiagonal_naturality f _) p q n h x y

/-- The product of equivariant cochains. -/
def cup (h : p + q = n) (φ : (singularChainsRep ℤ E G).X p ⟶ Rep.trivial ℤ G ℤ)
    (ψ : (singularChainsRep ℤ E G).X q ⟶ M) : (singularChainsRep ℤ E G).X n ⟶ M :=
  Rep.ofHom (X := (singularChainsRep ℤ E G).X n) (Y := M)
    { toLinearMap := (cochainCup E (ModuleCat.of ℤ M.V) h (under φ) (under ψ)).hom
      isIntertwining' g := by
        have h₁ := cochainCup_naturality (shift E g) (ModuleCat.of ℤ M.V) h (under φ) (under ψ)
        rw [shift_under_trivial φ, shift_under ψ, cochainCup_comp] at h₁
        refine LinearMap.ext fun x ↦ ?_
        refine (congrArg (cochainCup E (ModuleCat.of ℤ M.V) h (under φ) (under ψ))
          (shift_apply g x).symm).trans ?_
        exact ConcreteCategory.congr_hom h₁.symm x }

theorem under_cup (h : p + q = n) (φ : (singularChainsRep ℤ E G).X p ⟶ Rep.trivial ℤ G ℤ)
    (ψ : (singularChainsRep ℤ E G).X q ⟶ M) :
    under (cup h φ ψ) = cochainCup E (ModuleCat.of ℤ M.V) h (under φ) (under ψ) :=
  rfl

theorem under_injective {φ ψ : (singularChainsRep ℤ E G).X p ⟶ M} (h : under φ = under ψ) :
    φ = ψ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (congrArg ModuleCat.Hom.hom h))

theorem under_comp (φ : (singularChainsRep ℤ E G).X p ⟶ M) (f : M ⟶ N) :
    under (φ ≫ f) = under φ ≫ (forget₂ (Rep ℤ G) (ModuleCat ℤ)).map f :=
  rfl

theorem under_d (φ : (singularChainsRep ℤ E G).X p ⟶ M) :
    under ((singularChainsRep ℤ E G).d (p + 1) p ≫ φ) =
      ((singularChains ℤ).obj E).d (p + 1) p ≫ under φ := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [singularChainsRep_d]
  exact congrArg φ.hom (singularChainsRepDifferential_hom_apply ℤ E G p x)

theorem cup_comp (h : p + q = n) (φ : (singularChainsRep ℤ E G).X p ⟶ Rep.trivial ℤ G ℤ)
    (ψ : (singularChainsRep ℤ E G).X q ⟶ M) (f : M ⟶ N) :
    cup h φ (ψ ≫ f) = cup h φ ψ ≫ f :=
  under_injective (cochainCup_comp E h (under φ) (under ψ)
    ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).map f))

/-- The Leibniz rule for a cocycle on the left. -/
theorem d_cup (h : p + q = n) (φ : (singularChainsRep ℤ E G).X p ⟶ Rep.trivial ℤ G ℤ)
    (hφ : (singularChainsRep ℤ E G).d (p + 1) p ≫ φ = 0)
    (ψ : (singularChainsRep ℤ E G).X q ⟶ M) :
    (singularChainsRep ℤ E G).d (n + 1) n ≫ cup h φ ψ =
      ((-1 : ℤ) ^ p) • cup (n := n + 1) (by lia) φ ((singularChainsRep ℤ E G).d (q + 1) q ≫ ψ) := by
  apply under_injective
  have h₁ := TauCeti.ChainComplex.d_comp_cupCochain (k := ℤ) (M := A) (diagonal E)
    (λ_ (ModuleCat.of ℤ M.V)).hom p q n h (under φ) (under ψ)
  have h₂ : ((singularChains ℤ).obj E).d (p + 1) p ≫ under φ = 0 := by
    rw [← under_d, hφ]
    rfl
  rw [under_d, under_cup]
  refine h₁.trans ?_
  have h₃ : cochainCup E (ModuleCat.of ℤ M.V) (p := p + 1) (n := n + 1) (by lia) 0 (under ψ) =
      0 := by
    have h₄ := TauCeti.ChainComplex.tensorCochain_add_left (M := A) (λ_ (ModuleCat.of ℤ M.V)).hom
      (0 : ((singularChains ℤ).obj E).X (p + 1) ⟶ A) 0 (under ψ) (n + 1)
    rw [add_zero, left_eq_add] at h₄
    exact (TauCeti.ChainComplex.cupCochain_apply ..).trans
      ((congrArg ((diagonal E).f (n + 1) ≫ ·) h₄).trans comp_zero)
  rw [h₂]
  refine (congrArg (· + _) h₃).trans ((zero_add _).trans ?_)
  rw [← under_d]
  rfl

/-- The augmentation of the singular chains is a right unit. -/
theorem cup_augment (φ : (singularChainsRep ℤ E G).X p ⟶ Rep.trivial ℤ G ℤ) :
    cup (add_zero p) φ (singularAugmentRep ℤ E G) = φ := by
  apply under_injective
  have h₁ : under (singularAugmentRep ℤ E G) = (TopCat.toSSet.obj E).constCochain (𝟙 A) := by
    refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ ↦ ?_)
    refine (LinearMap.congr_fun (singularAugmentRep_hom_toLinearMap ℤ E G) _).trans ?_
    exact (singularAugment_simplexChain E σ (1 : ℤ)).trans
      (ConcreteCategory.congr_hom ((TopCat.toSSet.obj E).ιChainComplex_constCochain (𝟙 A) σ)
        (1 : ℤ)).symm
  have h₂ := TopCat.cupCochain_constCochain_right (k := ℤ) (M := A) (N := A) E (u := (λ_ A).inv)
    (μ := (λ_ A).hom) (e := 𝟙 A) (η := 𝟙 A)
    (congrArg (· ≫ A ◁ 𝟙 A) unitors_inv_equal)
    ((congrArg (· ≫ (λ_ A).hom) (MonoidalCategory.whiskerLeft_id A A)).trans
      ((Category.id_comp _).trans unitors_equal)) (add_zero p) (under φ)
  rw [← h₁] at h₂
  exact h₂

end TopComb.PeriodicCup

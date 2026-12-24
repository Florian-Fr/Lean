module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Singular cochains as functions on simplices, with products

A singular cochain of `X` with values in an abelian group `A` is a function on the singular
simplices of `X`. We define the coboundary and the product of such functions along a biadditive
map `μ : A × B → C` by front and back faces, and prove the product rule and an associative law. No
ring is fixed, so that cochains with coefficients in a module over a ring `k` can be multiplied by
cochains with values in groups of additive maps.

* `TopComb.SimplexCochains.coboundary`, `TopComb.SimplexCochains.prod`: the operations.
* `TopComb.SimplexCochains.coboundary_prod`: the product rule.
* `TopComb.SimplexCochains.values_cupCochain`: comparison with the cup product of the singular
  cochain complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial TauCeti

namespace TopComb.SimplexCochains

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- The singular simplices of `X` of dimension `n`. -/
abbrev Sing (X : TopCat.{0}) (n : ℕ) : Type := (TopCat.toSSet.obj X) _⦋n⦌

variable {X Y : TopCat.{0}} {p q r n : ℕ}

/-- The face of `σ` with the vertices `i, …, i + l`. -/
def face (i l : ℕ) (h : i + l ≤ n) (σ : Sing X n) : Sing X l :=
  (TopCat.toSSet.obj X).map (SimplexCategory.subinterval i l h).op σ

/-- The simplex `f ∘ σ`. -/
def push (f : X ⟶ Y) (σ : Sing X n) : Sing Y n := (TopCat.toSSet.map f).app _ σ

theorem push_face (f : X ⟶ Y) (i l : ℕ) (h : i + l ≤ n) (σ : Sing X n) :
    push f (face i l h σ) = face i l h (push f σ) :=
  ConcreteCategory.congr_hom
    ((TopCat.toSSet.map f).naturality (SimplexCategory.subinterval i l h).op) σ

theorem face_face {m : ℕ} (i l j j' : ℕ) (h : i + l ≤ m) (h' : j + m ≤ n) (hj : j + i = j')
    (σ : Sing X n) : face i l h (face j m h' σ) = face j' l (by omega) σ := by
  unfold face
  rw [← Functor.map_comp_apply, ← op_comp,
    TauCeti.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ hj]

theorem face_self (h : 0 + n ≤ n) (σ : Sing X n) : face 0 n h σ = σ := by
  unfold face
  rw [TauCeti.SimplexCategory.subinterval_zero_eq_id]
  exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_id _) σ

/-- The coboundary, the alternating sum of the values on the faces. -/
def coboundary (φ : Sing X n → A) (σ : Sing X (n + 1)) : A :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • φ ((TopCat.toSSet.obj X).δ i σ)

/-- The product of two cochains along a biadditive map, by front and back faces. -/
def prod (μ : A →+ B →+ C) (h : p + q = n) (a : Sing X p → A) (b : Sing X q → B)
    (σ : Sing X n) : C :=
  μ (a (face 0 p (by omega) σ)) (b (face p q (by omega) σ))

/-- A cochain is a cocycle. -/
def IsCocycle (φ : Sing X n → A) : Prop := ∀ σ, coboundary φ σ = 0

/-- A cochain is a coboundary; in degree zero it is zero. -/
def IsCoboundary (φ : Sing X n → A) : Prop :=
  match n with
  | 0 => φ = 0
  | n + 1 => ∃ θ : Sing X n → A, coboundary θ = φ

theorem coboundary_map (g : A →+ B) (φ : Sing X n → A) (σ : Sing X (n + 1)) :
    coboundary (fun τ ↦ g (φ τ)) σ = g (coboundary φ σ) := by
  simp [coboundary, map_sum]

theorem coboundary_push (f : X ⟶ Y) (φ : Sing Y n → A) (σ : Sing X (n + 1)) :
    coboundary (fun τ ↦ φ (push f τ)) σ = coboundary φ (push f σ) := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ _ • φ z) ?_
  exact ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality (SimplexCategory.δ i).op) σ

theorem coboundary_add (φ ψ : Sing X n → A) : coboundary (φ + ψ) = coboundary φ + coboundary ψ := by
  ext σ
  simp [coboundary, Finset.sum_add_distrib]

theorem coboundary_zsmul (m : ℤ) (φ : Sing X n → A) :
    coboundary (m • φ) = m • coboundary φ := by
  ext σ
  simp [coboundary, Finset.smul_sum, smul_comm m]

theorem IsCoboundary.add {φ ψ : Sing X n → A} (h : IsCoboundary φ) (h' : IsCoboundary ψ) :
    IsCoboundary (φ + ψ) := by
  cases n with
  | zero =>
    rw [show φ = 0 from h, show ψ = 0 from h']
    exact add_zero _
  | succ n =>
    obtain ⟨θ, h⟩ := h
    obtain ⟨θ', h'⟩ := h'
    exact ⟨θ + θ', by rw [coboundary_add, h, h']⟩

theorem IsCoboundary.map (g : A →+ B) {φ : Sing X n → A} (h : IsCoboundary φ) :
    IsCoboundary fun σ ↦ g (φ σ) := by
  cases n with
  | zero =>
    rw [show φ = 0 from h]
    exact funext fun _ ↦ map_zero g
  | succ n =>
    obtain ⟨θ, rfl⟩ := h
    exact ⟨fun σ ↦ g (θ σ), funext fun σ ↦ coboundary_map g θ σ⟩

theorem IsCoboundary.zsmul (m : ℤ) {φ : Sing X n → A} (h : IsCoboundary φ) :
    IsCoboundary (m • φ) := by
  cases n with
  | zero =>
    rw [show φ = 0 from h]
    exact smul_zero m
  | succ n =>
    obtain ⟨θ, h⟩ := h
    exact ⟨m • θ, by rw [coboundary_zsmul, h]⟩

/-! ### Comparison with the singular chain complex -/

section Comparison

variable {k : Type} [CommRing k] {M N P : ModuleCat.{0} k}

/-- The values of the cup product of two singular cochains. -/
theorem values_cupCochain (μ : M ⊗ N ⟶ P) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ M)
    (ψ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X q ⟶ N) (σ : Sing X n) :
    cochainValuesEquiv k P (TopCat.toSSet.obj X) n
        (TauCeti.ChainComplex.cupCochain k
          (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv) μ p q n h φ ψ) σ =
      μ (cochainValuesEquiv k M (TopCat.toSSet.obj X) p φ (face 0 p (by omega) σ) ⊗ₜ[k]
        cochainValuesEquiv k N (TopCat.toSSet.obj X) q ψ (face p q (by omega) σ)) := by
  simp only [cochainValuesEquiv_apply]
  rw [← ModuleCat.comp_apply]
  erw [TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  rfl

/-- The coboundary of the singular cochain complex in terms of values. -/
theorem values_d (φ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X n ⟶ M) :
    cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1)
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ φ) =
      coboundary (cochainValuesEquiv k M (TopCat.toSSet.obj X) n φ) :=
  funext fun σ ↦ cochainValuesEquiv_d k M _ n φ σ

theorem coboundary_prod_linear (μ : M ⊗ N ⟶ P) (ν : M →+ N →+ P) (hμ : ∀ x y, μ (x ⊗ₜ[k] y) = ν x y)
    (h : p + q = n) (a : Sing X p → M) (b : Sing X q → N) :
    coboundary (prod ν h a b) = prod ν (by omega) (coboundary a) b +
      (-1 : ℤ) ^ p • prod ν (by omega) a (coboundary b) := by
  let E {R : ModuleCat.{0} k} (j : ℕ) := cochainValuesEquiv k R (TopCat.toSSet.obj X) j
  have hv {i j l : ℕ} (hl : i + j = l) (x : Sing X i → M) (y : Sing X j → N) :
      E (R := P) l (TauCeti.ChainComplex.cupCochain k
        (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv) μ i j l hl
        ((E (R := M) i).symm x) ((E (R := N) j).symm y)) = prod ν hl x y := by
    ext σ
    refine (values_cupCochain μ hl _ _ σ).trans ?_
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hμ _ _
  have hd {R : ModuleCat.{0} k} {i : ℕ} (x : Sing X i → R) :
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).d (i + 1) i ≫
        (E (R := R) i).symm x = (E (R := R) (i + 1)).symm (coboundary x) := by
    rw [LinearEquiv.eq_symm_apply]
    exact (values_d _).trans (by rw [LinearEquiv.apply_symm_apply])
  have key := congrArg (E (R := P) (n + 1)) (TauCeti.ChainComplex.d_comp_cupCochain (k := k)
    (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv) μ p q n h
    ((E (R := M) p).symm a) ((E (R := N) q).symm b))
  erw [hd, hd] at key
  rw [map_add, map_zsmul, hv, hv] at key
  rw [← key]
  refine Eq.trans ?_ (values_d _).symm
  rw [hv]

end Comparison

/-- **The product rule**: `δ(a b) = δa b + (-1)^p a δb`. -/
theorem coboundary_prod (μ : A →+ B →+ C) (h : p + q = n) (a : Sing X p → A) (b : Sing X q → B) :
    coboundary (prod μ h a b) = prod μ (by omega) (coboundary a) b +
      (-1 : ℤ) ^ p • prod μ (by omega) a (coboundary b) := by
  exact coboundary_prod_linear (k := ℤ) (M := ModuleCat.of ℤ A) (N := ModuleCat.of ℤ B)
    (P := ModuleCat.of ℤ C) (ModuleCat.ofHom (TensorProduct.lift
      (LinearMap.mk₂ ℤ (fun (x : A) (y : B) ↦ μ x y) (by simp) (by simp) (by simp) (by simp))))
    μ (fun _ _ ↦ rfl) h a b

end TopComb.SimplexCochains

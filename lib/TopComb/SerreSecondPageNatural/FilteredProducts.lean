module

public import TopComb.SerreSecondPageNatural.FilteredMaps
public import TopComb.SerreSecondPageNatural.ShuffleProducts

/-!
# Products on the pages of the simplicial Leray–Serre spectral sequence

Let `(E₁, Z₁)`, `(E₂, Z₂)`, `(E₃, Z₃)` be pairs of simplicial sets over `B` and `g₁ : E₃ → E₁`,
`g₂ : E₃ → E₂` maps over `B` such that every simplex of `Z₃` is mapped to `Z₁` by `g₁` or to `Z₂` by
`g₂` (`TopComb.PairProduct`). For cochains `x` of `(E₁, Z₁)` and `y` of `(E₂, Z₂)` let
`x · y = g₁^* x ⌣ g₂^* y`, the product by front and back faces. Then `F^p · F^{p'} ⊆ F^{p + p'}`
(`TopComb.PairProduct.vanishesOn_cochain_stageSub`), and the products of the cochains induce

* the products in cohomology `Hᵖ(E₁, Z₁) × H^q(E₂, Z₂) → H^{p + q}(E₃, Z₃)`
  (`TopComb.PairProduct.relProduct`);
* the products `E_r^{p,q}(E₁, Z₁) × E_r^{p',q'}(E₂, Z₂) → E_r^{p + p',q + q'}(E₃, Z₃)` for all
  `r ≥ 1` (`TopComb.PairProduct.pageProduct`), for which the differentials satisfy
  `d_r (u · v) = d_r u · v + (-1)^{p + q} u · d_r v` (`TopComb.PairProduct.page_d_pageProduct`).

For `g₁ = g₂ = id` these are the cup products; for the projections of a fibre product they are the
external products.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

/-! ### Bilinear maps on quotients -/

section Bilinear

variable {M M' N N' L : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N'] [AddCommGroup L] [Module k L]

theorem bilinear_congr {f : M →ₗ[k] M'} {g : N →ₗ[k] N'} {β : M →ₗ[k] N →ₗ[k] L}
    (h₁ : ∀ x y, f x = 0 → β x y = 0) (h₂ : ∀ x y, g y = 0 → β x y = 0) {x x' : M} {y y' : N}
    (hx : f x = f x') (hy : g y = g y') : β x y = β x' y' := by
  have e₁ := h₁ (x - x') y (by rw [map_sub, hx, sub_self])
  have e₂ := h₂ x' (y - y') (by rw [map_sub, hy, sub_self])
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e₁
  rw [map_sub, sub_eq_zero] at e₂
  exact e₁.trans e₂

/-- The bilinear map on the images of two surjective homomorphisms that is induced by a bilinear map
vanishing on the kernels. -/
def bilinearDesc (f : M →ₗ[k] M') (hf : Function.Surjective f) (g : N →ₗ[k] N')
    (hg : Function.Surjective g) (β : M →ₗ[k] N →ₗ[k] L) (h₁ : ∀ x y, f x = 0 → β x y = 0)
    (h₂ : ∀ x y, g y = 0 → β x y = 0) : M' →ₗ[k] N' →ₗ[k] L :=
  LinearMap.mk₂ k (fun u v ↦ β (Function.surjInv hf u) (Function.surjInv hg v))
    (fun u u' v ↦ by
      rw [← LinearMap.add_apply, ← map_add]
      exact bilinear_congr h₁ h₂ (by simp only [map_add, Function.surjInv_eq]) rfl)
    (fun a u v ↦ by
      rw [← LinearMap.smul_apply, ← map_smul]
      exact bilinear_congr h₁ h₂ (by simp only [map_smul, Function.surjInv_eq]) rfl)
    (fun u v v' ↦ by
      rw [← map_add]
      exact bilinear_congr h₁ h₂ rfl (by simp only [map_add, Function.surjInv_eq]))
    (fun a u v ↦ by
      rw [← map_smul]
      exact bilinear_congr h₁ h₂ rfl (by simp only [map_smul, Function.surjInv_eq]))

theorem bilinearDesc_apply {f : M →ₗ[k] M'} {hf : Function.Surjective f} {g : N →ₗ[k] N'}
    {hg : Function.Surjective g} {β : M →ₗ[k] N →ₗ[k] L} {h₁ : ∀ x y, f x = 0 → β x y = 0}
    {h₂ : ∀ x y, g y = 0 → β x y = 0} (x : M) (y : N) :
    bilinearDesc f hf g hg β h₁ h₂ (f x) (g y) = β x y :=
  bilinear_congr h₁ h₂ (Function.surjInv_eq hf _) (Function.surjInv_eq hg _)

end Bilinear

/-! ### Simplices with few vertices -/

section Skeleton

variable {B : SSet.{0}}

/-- A simplex of `Δ[R]` with at most `p` vertices belongs to the `(p - 1)`-skeleton. -/
theorem mem_skeleton_of_vertexCount_le {R n p : ℕ} {x : (Δ[R] : SSet.{0}) _⦋n⦌}
    (h : vertexCount x ≤ p) : x ∈ ((Δ[R] : SSet.{0}).skeleton p).obj (op ⦋n⦌) := by
  obtain ⟨m, f, hf, τ, rfl⟩ := (Δ[R] : SSet.{0}).exists_nonDegenerate x
  refine ((Δ[R] : SSet.{0}).skeleton p).map f.op ((Δ[R] : SSet.{0}).mem_skeleton τ.1 ?_)
  have h₁ : StrictMono (τ.1 : Fin (m + 1) → Fin (R + 1)) :=
    (stdSimplex.mem_nonDegenerate_iff_strictMono τ.1).1 τ.2
  have h₂ : (Finset.univ.image fun i : Fin (m + 1) ↦ τ.1 i).card = m + 1 :=
    (Finset.card_image_of_injective _ h₁.injective).trans (Finset.card_fin _)
  have h₃ : (Finset.univ.image fun i : Fin (m + 1) ↦ τ.1 i) ⊆
      Finset.univ.image fun i : Fin (n + 1) ↦ (Δ[R] : SSet.{0}).map f.op τ.1 i := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨l, rfl⟩ := SimplexCategory.epi_iff_surjective.1 hf i
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
  have h₄ := Finset.card_le_card h₃
  rw [h₂] at h₄
  exact h₄.trans h

theorem skeleton_app {K L : SSet.{0}} (f : K ⟶ L) {n p : ℕ} {x : K _⦋n⦌}
    (h : x ∈ (K.skeleton p).obj (op ⦋n⦌)) : f.app _ x ∈ (L.skeleton p).obj (op ⦋n⦌) := by
  obtain ⟨m, u, hu, τ, rfl⟩ := K.exists_nonDegenerate x
  have hm := (K.mem_skeleton_obj_iff_of_nonDegenerate τ p).1 (mem_of_map_epi u h)
  rw [NatTrans.naturality_apply]
  exact (L.skeleton p).map u.op (L.mem_skeleton _ hm)

theorem vertexCount_le_card {R n : ℕ} {x : (Δ[R] : SSet.{0}) _⦋n⦌} {S : Finset ℕ}
    (h : ∀ i, (x i : ℕ) ∈ S) : vertexCount x ≤ S.card :=
  Finset.card_le_card_of_injOn (fun j : Fin (R + 1) ↦ (j : ℕ))
    (fun j hj ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact h i)
    Fin.val_injective.injOn

/-- The image of a simplex with at most `p` vertices under an operator applied to a simplex `σ`. -/
theorem yonedaEquiv_symm_mem_skeleton {R n p : ℕ} (σ : B _⦋R⦌) {x : (Δ[R] : SSet.{0}) _⦋n⦌}
    (h : vertexCount x ≤ p) :
    (SSet.yonedaEquiv.symm σ).app _ x ∈ (B.skeleton p).obj (op ⦋n⦌) :=
  skeleton_app _ (mem_skeleton_of_vertexCount_le h)

/-- **Front and back faces and the skeleta.** For a simplex of the `(p + p' - 1)`-skeleton the front
face lies in the `(p - 1)`-skeleton or the complementary back face lies in the
`(p' - 1)`-skeleton. -/
theorem simplexFront_or_simplexBack_mem_skeleton {p p' R n n' N : ℕ} (hR : R ≤ p + p')
    (h : n + n' = N) {σ : B _⦋N⦌} (hσ : σ ∈ (B.skeleton R).obj (op ⦋N⦌)) :
    simplexFront n (by omega) σ ∈ (B.skeleton p).obj (op ⦋n⦌) ∨
      simplexBack n n' h.le σ ∈ (B.skeleton p').obj (op ⦋n'⦌) := by
  obtain ⟨m, f, hf, τ, rfl⟩ := B.exists_nonDegenerate σ
  have hm := (B.mem_skeleton_obj_iff_of_nonDegenerate τ R).1 (mem_of_map_epi f hσ)
  let φ : Fin (N + 1) →o Fin (m + 1) := f.toOrderHom
  let j : Fin (N + 1) := ⟨n, by omega⟩
  by_cases hj : (φ j : ℕ) < p
  · left
    let x : (Δ[m] : SSet.{0}) _⦋n⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.subinterval 0 n (by omega) ≫ f)
    have hx : vertexCount x ≤ p := by
      refine (vertexCount_le_card (S := Finset.range p) fun i ↦ Finset.mem_range.2 ?_).trans
        (Finset.card_range p).le
      refine lt_of_le_of_lt (Fin.le_def.1 (φ.monotone (Fin.le_def.2 ?_))) hj
      exact (SimplexCategory.val_subinterval_toOrderHom_apply 0 n (by omega) i).trans_le
        (Nat.lt_succ_iff.1 i.2)
    refine (congrArg (· ∈ (B.skeleton p).obj (op ⦋n⦌)) ?_).mp
      (yonedaEquiv_symm_mem_skeleton τ.1 hx)
    rw [simplexFront, ← Functor.map_comp_apply, ← op_comp, yonedaEquiv_symm_app_eq]
    rfl
  · right
    let x : (Δ[m] : SSet.{0}) _⦋n'⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.subinterval n n' h.le ≫ f)
    have h₁ (i : Fin (n' + 1)) : (x i : ℕ) ∈ Finset.Ico p (m + 1) := by
      refine Finset.mem_Ico.2 ⟨(not_lt.1 hj).trans (Fin.le_def.1 (φ.monotone (Fin.le_def.2 ?_))),
        Fin.is_lt _⟩
      refine Nat.le_trans ?_ (SimplexCategory.val_subinterval_toOrderHom_apply n n' h.le i).ge
      exact Nat.le_add_left n i
    have hx : vertexCount x ≤ p' := (vertexCount_le_card h₁).trans
      ((Nat.card_Ico p (m + 1)).trans_le (by omega))
    refine (congrArg (· ∈ (B.skeleton p').obj (op ⦋n'⦌)) ?_).mp
      (yonedaEquiv_symm_mem_skeleton τ.1 hx)
    rw [simplexBack, ← Functor.map_comp_apply, ← op_comp, yonedaEquiv_symm_app_eq]
    rfl

end Skeleton

/-! ### Products of cochains -/

/-- Two maps `g₁ : E₃ → E₁` and `g₂ : E₃ → E₂` for pairs `(E₁, Z₁)`, `(E₂, Z₂)`, `(E₃, Z₃)` of
simplicial sets, such that every simplex of `Z₃` is mapped to `Z₁` by `g₁` or to `Z₂` by `g₂`. -/
structure PairProduct (P₁ P₂ P₃ : SSetPair.{0}) where
  /-- The map `g₁ : E₃ → E₁`. -/
  fst : P₃.right ⟶ P₁.right
  /-- The map `g₂ : E₃ → E₂`. -/
  snd : P₃.right ⟶ P₂.right
  mem : ∀ {n : ℕ} (ρ : P₃.right _⦋n⦌), ρ ∈ (pairSub P₃).obj (op ⦋n⦌) →
    fst.app _ ρ ∈ (pairSub P₁).obj (op ⦋n⦌) ∨ snd.app _ ρ ∈ (pairSub P₂).obj (op ⦋n⦌)

namespace PairProduct

variable {P₁ P₂ P₃ : SSetPair.{0}} (m : PairProduct P₁ P₂ P₃)

/-- **The product of cochains** `g₁^* x ⌣ g₂^* y` by front and back faces. -/
def cochain {p q n : ℕ} (h : p + q = n) :
    (P₁.right _⦋p⦌ → k) →ₗ[k] (P₂.right _⦋q⦌ → k) →ₗ[k] (P₃.right _⦋n⦌ → k) :=
  LinearMap.mk₂ k
    (fun x y ↦ faceProduct p q n h (x ∘ m.fst.app (op ⦋p⦌)) (y ∘ m.snd.app (op ⦋q⦌)))
    (fun _ _ _ ↦ funext fun _ ↦ add_mul _ _ _) (fun _ _ _ ↦ funext fun _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_add _ _ _) (fun _ _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _)

theorem cochain_apply {p q n : ℕ} (h : p + q = n) (x : P₁.right _⦋p⦌ → k) (y : P₂.right _⦋q⦌ → k)
    (ρ : P₃.right _⦋n⦌) : m.cochain h x y ρ =
      x (simplexFront p (by omega) (m.fst.app _ ρ)) *
        y (simplexBack p q h.le (m.snd.app _ ρ)) := by
  refine congrArg₂ (fun a b ↦ x a * y b) (simplexFront_app _ _ _ _).symm ?_
  exact NatTrans.naturality_apply m.snd (SimplexCategory.subinterval p q h.le).op ρ

/-- **The Leibniz rule** for the products of cochains. -/
theorem cobd_cochain {p q n : ℕ} (h : p + q = n) (x : P₁.right _⦋p⦌ → k)
    (y : P₂.right _⦋q⦌ → k) : simplexCobd _ n (m.cochain h x y) =
      m.cochain (by omega : p + 1 + q = n + 1) (simplexCobd _ p x) y +
        (-1 : ℤ) ^ p • m.cochain (by omega : p + (q + 1) = n + 1) x (simplexCobd _ q y) := by
  refine (simplexCobd_faceProduct h _ _).trans ?_
  rw [simplexCobd_comp, simplexCobd_comp]
  rfl

theorem vanishesOn_cochain {p q n : ℕ} (h : p + q = n) {x : P₁.right _⦋p⦌ → k}
    (hx : VanishesOn (pairSub P₁) x) {y : P₂.right _⦋q⦌ → k} (hy : VanishesOn (pairSub P₂) y) :
    VanishesOn (pairSub P₃) (m.cochain h x y) := by
  intro ρ hρ
  rw [cochain_apply]
  rcases m.mem ρ hρ with h' | h'
  · exact (congrArg (· * _) (hx _ ((pairSub P₁).map _ h'))).trans (zero_mul _)
  · exact (congrArg (_ * ·) (hy _ ((pairSub P₂).map _ h'))).trans (mul_zero _)

theorem cochain_mem_relCocycles {p q n : ℕ} (h : p + q = n) {x : P₁.right _⦋p⦌ → k}
    (hx : x ∈ relCocycles k P₁ p) {y : P₂.right _⦋q⦌ → k} (hy : y ∈ relCocycles k P₂ q) :
    m.cochain h x y ∈ relCocycles k P₃ n := by
  refine ⟨m.vanishesOn_cochain h hx.1 hy.1, ?_⟩
  rw [cobd_cochain, hx.2, hy.2, map_zero, map_zero, smul_zero, add_zero]
  rfl

theorem isRelCobd_cochain_left {p q n : ℕ} (h : p + q = n) {x : P₁.right _⦋p⦌ → k}
    (hx : IsRelCobd (pairSub P₁) x) {y : P₂.right _⦋q⦌ → k} (hy : y ∈ relCocycles k P₂ q) :
    IsRelCobd (pairSub P₃) (m.cochain h x y) := by
  cases p with
  | zero =>
    rw [show x = 0 from hx, map_zero]
    exact isRelCobd_zero _
  | succ p =>
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨p + q, by omega⟩
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨m.cochain (by omega) w y, m.vanishesOn_cochain _ hw hy.1, ?_⟩
    rw [cobd_cochain, hy.2, map_zero, smul_zero, add_zero]

theorem isRelCobd_cochain_right {p q n : ℕ} (h : p + q = n) {x : P₁.right _⦋p⦌ → k}
    (hx : x ∈ relCocycles k P₁ p) {y : P₂.right _⦋q⦌ → k} (hy : IsRelCobd (pairSub P₂) y) :
    IsRelCobd (pairSub P₃) (m.cochain h x y) := by
  cases q with
  | zero =>
    rw [show y = 0 from hy, map_zero]
    exact isRelCobd_zero _
  | succ q =>
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨p + q, by omega⟩
    obtain ⟨w, hw, rfl⟩ := hy
    have h₁ : IsRelCobd (pairSub P₃) (simplexCobd _ n (m.cochain (by omega) x w)) :=
      ⟨_, m.vanishesOn_cochain (by omega) hx.1 hw, rfl⟩
    rw [cobd_cochain, hx.2, map_zero, LinearMap.zero_apply, zero_add] at h₁
    have h₂ := h₁.zsmul ((-1 : ℤ) ^ p)
    rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h₂

/-! ### Products in cohomology -/

/-- The products of cocycles, with values in the cohomology. -/
def cocycleProduct {p q n : ℕ} (h : p + q = n) :
    relCocycles k P₁ p →ₗ[k] relCocycles k P₂ q →ₗ[k] (relCochains k P₃).homology n :=
  LinearMap.mk₂ k (fun x y ↦ relClass k P₃ n ⟨_, m.cochain_mem_relCocycles h x.2 y.2⟩)
    (fun x x' y ↦ by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (LinearMap.map_add₂ (m.cochain h) x.1 x'.1 y.1)))
    (fun a x y ↦ by
      rw [← map_smul]
      exact congrArg _ (Subtype.ext (LinearMap.map_smul₂ (m.cochain h) a x.1 y.1)))
    (fun x y y' ↦ by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (map_add (m.cochain h x.1) y.1 y'.1)))
    (fun a x y ↦ by
      rw [← map_smul]
      exact congrArg _ (Subtype.ext (map_smul (m.cochain h x.1) a y.1)))

/-- **The product in cohomology** `Hᵖ(E₁, Z₁) × H^q(E₂, Z₂) → Hⁿ(E₃, Z₃)`, `n = p + q`: the product
of the classes of the cocycles `x` and `y` is the class of `g₁^* x ⌣ g₂^* y`. -/
def relProduct {p q n : ℕ} (h : p + q = n) : (relCochains k P₁).homology p →ₗ[k]
    (relCochains k P₂).homology q →ₗ[k] (relCochains k P₃).homology n :=
  bilinearDesc (relClass k P₁ p) surjective_relClass (relClass k P₂ q) surjective_relClass
    (m.cocycleProduct h)
    (fun x y hx ↦ (relClass_eq_zero_iff _).2
      (m.isRelCobd_cochain_left h ((relClass_eq_zero_iff x).1 hx) y.2))
    (fun x y hy ↦ (relClass_eq_zero_iff _).2
      (m.isRelCobd_cochain_right h x.2 ((relClass_eq_zero_iff y).1 hy)))

theorem relProduct_relClass {p q n : ℕ} (h : p + q = n) (x : relCocycles k P₁ p)
    (y : relCocycles k P₂ q) : m.relProduct h (relClass k P₁ p x) (relClass k P₂ q y) =
      relClass k P₃ n ⟨_, m.cochain_mem_relCocycles h x.2 y.2⟩ :=
  bilinearDesc_apply x y

/-! ### Products and the filtration -/

variable {B : SSet.{0}} {π₁ : P₁.right ⟶ B} {π₂ : P₂.right ⟶ B} {π₃ : P₃.right ⟶ B}

/-- The two maps are maps over the base. -/
structure IsOver (π₁ : P₁.right ⟶ B) (π₂ : P₂.right ⟶ B) (π₃ : P₃.right ⟶ B) : Prop where
  fst_comp : m.fst ≫ π₁ = π₃
  snd_comp : m.snd ≫ π₂ = π₃

variable {m} (hm : m.IsOver π₁ π₂ π₃)

include hm

/-- **Products and the filtration**: `F^p · F^{p'} ⊆ F^{p + p'}`. -/
theorem vanishesOn_cochain_stageSub {p p' R n n' N : ℕ} (hR : R ≤ p + p') (h : n + n' = N)
    {x : P₁.right _⦋n⦌ → k} (hx : VanishesOn (stageSub π₁ p) x) {y : P₂.right _⦋n'⦌ → k}
    (hy : VanishesOn (stageSub π₂ p') y) : VanishesOn (stageSub π₃ R) (m.cochain h x y) := by
  intro ρ hρ
  rcases mem_stageSub.1 hρ with h' | h'
  · rw [cochain_apply]
    rcases simplexFront_or_simplexBack_mem_skeleton hR h h' with h₁ | h₁
    · refine (congrArg (· * _) (hx _ (mem_stageSub.2 (Or.inl ?_)))).trans (zero_mul _)
      rw [← simplexFront_app, ← NatTrans.comp_app_apply, hm.fst_comp]
      exact h₁
    · refine (congrArg (_ * ·) (hy _ (mem_stageSub.2 (Or.inl ?_)))).trans (mul_zero _)
      refine (congrArg (· ∈ (B.skeleton p').obj (op ⦋n'⦌)) ?_).mp h₁
      rw [← hm.snd_comp]
      exact (NatTrans.naturality_apply π₂ (SimplexCategory.subinterval n n' h.le).op _).symm
  · exact m.vanishesOn_cochain h (hx.mono le_sup_right) (hy.mono le_sup_right) ρ h'

/-- The product of `x ∈ F^p` with `d x ∈ F^{p + r}` and `y ∈ F^{p'}` with `d y ∈ F^{p' + r}` lies in
`F^{p + p'}` and has its coboundary in `F^{p + p' + r}`. -/
theorem cochain_mem_filteredCochains {r p p' R n n' N : ℕ} (hR : p + p' = R) (h : n + n' = N)
    {x : P₁.right _⦋n⦌ → k} (hx : x ∈ filteredCochains k π₁ r p n) {y : P₂.right _⦋n'⦌ → k}
    (hy : y ∈ filteredCochains k π₂ r p' n') :
    m.cochain h x y ∈ filteredCochains k π₃ r R N := by
  refine ⟨vanishesOn_cochain_stageSub hm hR.ge h hx.1 hy.1, ?_⟩
  rw [cobd_cochain]
  refine (vanishesOn_cochain_stageSub hm (by omega) _ hx.2 hy.1).add ?_
  rw [← Int.cast_smul_eq_zsmul k]
  exact (vanishesOn_cochain_stageSub hm (by omega) _ hx.1 hy.2).smul _

/-- The products of the cochains of the filtration. -/
def filteredProduct (r : ℕ) {p p' R n n' N : ℕ} (hR : p + p' = R) (h : n + n' = N) :
    filteredCochains k π₁ r p n →ₗ[k] filteredCochains k π₂ r p' n' →ₗ[k]
      filteredCochains k π₃ r R N :=
  LinearMap.mk₂ k (fun x y ↦ ⟨m.cochain h x.1 y.1, cochain_mem_filteredCochains hm hR h x.2 y.2⟩)
    (fun x x' y ↦ Subtype.ext (LinearMap.map_add₂ (m.cochain h) x.1 x'.1 y.1))
    (fun a x y ↦ Subtype.ext (LinearMap.map_smul₂ (m.cochain h) a x.1 y.1))
    (fun x y y' ↦ Subtype.ext (map_add (m.cochain h x.1) y.1 y'.1))
    (fun a x y ↦ Subtype.ext (map_smul (m.cochain h x.1) a y.1))

theorem filteredProduct_coe (r : ℕ) {p p' R n n' N : ℕ} (hR : p + p' = R) (h : n + n' = N)
    (x : filteredCochains k π₁ r p n) (y : filteredCochains k π₂ r p' n') :
    (filteredProduct hm r hR h x y).1 = m.cochain h x.1 y.1 := rfl

/-! ### Products on the pages -/

theorem filteredPageClass_filteredProduct_eq_zero_left {r : ℕ} (hr : 1 ≤ r)
    {p q p' n n' R Q N : ℕ} (h : p + q = n) (hR : p + p' = R) (hN : n + n' = N)
    (hQ : R + Q = N) (x : filteredCochains k π₁ r p n) (y : filteredCochains k π₂ r p' n')
    (hx : filteredPageClass k π₁ r hr p q n h x = 0) :
    filteredPageClass k π₃ r hr R Q N hQ (filteredProduct hm r hR hN x y) = 0 := by
  obtain ⟨x₁, hx₁, hx₂⟩ := (filteredPageClass_eq_zero_iff k π₁ r hr p q n h x).1 hx
  refine (filteredPageClass_eq_zero_iff k π₃ r hr R Q N hQ _).2 ?_
  have e : m.cochain hN x.1 y.1 = m.cochain hN x₁ y.1 + m.cochain hN (x.1 - x₁) y.1 := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
  have h₁ : VanishesOn (stageSub π₃ (R + 1)) (m.cochain hN x₁ y.1) :=
    vanishesOn_cochain_stageSub hm (by omega) hN hx₁ y.2.1
  cases n with
  | zero =>
    refine ⟨_, h₁, ?_⟩
    rw [filteredProduct_coe, e, add_sub_cancel_left, show x.1 - x₁ = 0 from hx₂, map_zero]
    exact isRelCobd_zero _
  | succ n =>
    obtain ⟨N, rfl⟩ : ∃ l, N = l + 1 := ⟨n + n', by omega⟩
    obtain ⟨w, hw, hdw⟩ := hx₂
    refine ⟨m.cochain hN x₁ y.1 - (-1 : ℤ) ^ n • m.cochain (by omega) w (simplexCobd _ n' y.1),
      h₁.sub ?_, m.cochain (by omega : n + n' = N) w y.1,
      vanishesOn_cochain_stageSub hm (by omega) _ hw y.2.1, ?_⟩
    · rw [← Int.cast_smul_eq_zsmul k]
      exact (vanishesOn_cochain_stageSub hm (by omega) _ hw y.2.2).smul _
    · rw [filteredProduct_coe, e, cobd_cochain, hdw]
      abel

theorem filteredPageClass_filteredProduct_eq_zero_right {r : ℕ} (hr : 1 ≤ r)
    {p p' q' n n' R Q N : ℕ} (h' : p' + q' = n') (hR : p + p' = R) (hN : n + n' = N)
    (hQ : R + Q = N) (x : filteredCochains k π₁ r p n) (y : filteredCochains k π₂ r p' n')
    (hy : filteredPageClass k π₂ r hr p' q' n' h' y = 0) :
    filteredPageClass k π₃ r hr R Q N hQ (filteredProduct hm r hR hN x y) = 0 := by
  obtain ⟨y₁, hy₁, hy₂⟩ := (filteredPageClass_eq_zero_iff k π₂ r hr p' q' n' h' y).1 hy
  refine (filteredPageClass_eq_zero_iff k π₃ r hr R Q N hQ _).2 ?_
  have e : m.cochain hN x.1 y.1 = m.cochain hN x.1 y₁ + m.cochain hN x.1 (y.1 - y₁) := by
    rw [← map_add, add_sub_cancel]
  have h₁ : VanishesOn (stageSub π₃ (R + 1)) (m.cochain hN x.1 y₁) :=
    vanishesOn_cochain_stageSub hm (by omega) hN x.2.1 hy₁
  cases n' with
  | zero =>
    refine ⟨_, h₁, ?_⟩
    rw [filteredProduct_coe, e, add_sub_cancel_left, show y.1 - y₁ = 0 from hy₂, map_zero]
    exact isRelCobd_zero _
  | succ n' =>
    obtain ⟨N, rfl⟩ : ∃ l, N = l + 1 := ⟨n + n', by omega⟩
    obtain ⟨w, hw, hdw⟩ := hy₂
    have h₂ : VanishesOn (stageSub π₃ (R + 1 - r)) (m.cochain (by omega : n + n' = N) x.1 w) :=
      vanishesOn_cochain_stageSub hm (by omega) _ x.2.1 hw
    refine ⟨m.cochain hN x.1 y₁ -
      (-1 : ℤ) ^ n • m.cochain (by omega) (simplexCobd _ n x.1) w,
      h₁.sub ?_, (-1 : ℤ) ^ n • m.cochain (by omega : n + n' = N) x.1 w, ?_, ?_⟩
    · rw [← Int.cast_smul_eq_zsmul k]
      exact (vanishesOn_cochain_stageSub hm (by omega) _ x.2.2 hw).smul _
    · rw [← Int.cast_smul_eq_zsmul k]
      exact h₂.smul _
    · rw [filteredProduct_coe, e, map_zsmul, cobd_cochain, hdw, smul_add, smul_smul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul]
      abel

/-- **The products on the pages** `E_r^{p,q}(E₁, Z₁) × E_r^{p',q'}(E₂, Z₂) →
E_r^{p + p',q + q'}(E₃, Z₃)`, `r ≥ 1`: the product of the elements represented by `x` and `y` is
represented by `g₁^* x ⌣ g₂^* y`. -/
def pageProduct (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q) :
    ((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ))
      →ₗ[k] ((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).X
        ((p' : ℤ), (q' : ℤ)) →ₗ[k]
      ((skeletalTower k π₃).spectralSequence.page r (by exact_mod_cast hr)).X
        ((R : ℤ), (Q : ℤ)) :=
  bilinearDesc (filteredPageClass k π₁ r hr p q _ rfl)
    (surjective_filteredPageClass k π₁ r hr _ _ _ _)
    (filteredPageClass k π₂ r hr p' q' _ rfl) (surjective_filteredPageClass k π₂ r hr _ _ _ _)
    ((filteredProduct hm r hR rfl).compr₂ (filteredPageClass k π₃ r hr R Q _ (by omega)))
    (fun x y hx ↦ filteredPageClass_filteredProduct_eq_zero_left hm hr rfl hR rfl (by omega) x y hx)
    (fun x y hy ↦ filteredPageClass_filteredProduct_eq_zero_right hm hr rfl hR rfl (by omega)
      x y hy)

theorem pageProduct_filteredPageClass (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q n n' N : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (h : p + q = n) (h' : p' + q' = n') (hN : n + n' = N)
    (hN' : R + Q = N) (x : filteredCochains k π₁ r p n) (y : filteredCochains k π₂ r p' n') :
    pageProduct hm r hr hR hQ (filteredPageClass k π₁ r hr p q n h x)
        (filteredPageClass k π₂ r hr p' q' n' h' y) =
      filteredPageClass k π₃ r hr R Q N hN' (filteredProduct hm r hR hN x y) := by
  subst h h' hN
  exact bilinearDesc_apply x y

/-! ### The differentials -/

/-- **The differentials and the products.** For `u ∈ E_r^{p,q}` and `v ∈ E_r^{p',q'}` the
differential satisfies `d_r (u · v) = d_r u · v + (-1)^{p + q} u · d_r v`. -/
theorem page_d_pageProduct (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q p₁ q₁ p₁' q₁' R₁ Q₁ : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (hp₁ : p + r = p₁) (hq₁ : q₁ + r = q + 1)
    (hp₁' : p' + r = p₁') (hq₁' : q₁' + r = q' + 1) (hR₁ : R + r = R₁) (hQ₁ : Q₁ + r = Q + 1)
    (u : ((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((skeletalTower k π₃).spectralSequence.page r (by exact_mod_cast hr)).d ((R : ℤ), (Q : ℤ))
        ((R₁ : ℤ), (Q₁ : ℤ)) (pageProduct hm r hr hR hQ u v) =
      pageProduct hm r hr (by omega : p₁ + p' = R₁) (by omega : q₁ + q' = Q₁)
          (((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) v +
        (-1 : ℤ) ^ (p + q) • pageProduct hm r hr (by omega : p + p₁' = R₁)
          (by omega : q + q₁' = Q₁) u
          (((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p' : ℤ), (q' : ℤ)) ((p₁' : ℤ), (q₁' : ℤ)) v) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ r hr p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ r hr p' q' _ rfl v
  rw [pageProduct_filteredPageClass hm r hr hR hQ rfl rfl rfl (by omega),
    page_d_filteredPageClass k π₃ r hr R Q _ _ _ R₁ Q₁ hR₁ (by omega),
    page_d_filteredPageClass k π₁ r hr p q _ _ _ p₁ q₁ hp₁ (by omega),
    page_d_filteredPageClass k π₂ r hr p' q' _ _ _ p₁' q₁' hp₁' (by omega),
    pageProduct_filteredPageClass hm r hr (N := p + q + (p' + q') + 1) _ _ _ _ (by omega)
      (by omega),
    pageProduct_filteredPageClass hm r hr (N := p + q + (p' + q') + 1) _ _ _ _ (by omega)
      (by omega), ← map_zsmul, ← map_add]
  exact congrArg _ (Subtype.ext (cobd_cochain m _ _ _))

/-- The differential of a product, if the first factor lies in a row `q < r - 1`, where the
differentials vanish: `d_r (u · v) = (-1)^{p + q} u · d_r v`. -/
theorem page_d_pageProduct_of_lt_left (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q p₁' q₁' R₁ Q₁ : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (hq : q + 1 < r) (hp₁' : p' + r = p₁')
    (hq₁' : q₁' + r = q' + 1) (hR₁ : R + r = R₁) (hQ₁ : Q₁ + r = Q + 1)
    (u : ((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((skeletalTower k π₃).spectralSequence.page r (by exact_mod_cast hr)).d ((R : ℤ), (Q : ℤ))
        ((R₁ : ℤ), (Q₁ : ℤ)) (pageProduct hm r hr hR hQ u v) =
      (-1 : ℤ) ^ (p + q) • pageProduct hm r hr (by omega : p + p₁' = R₁)
        (by omega : q + q₁' = Q₁) u
        (((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).d
          ((p' : ℤ), (q' : ℤ)) ((p₁' : ℤ), (q₁' : ℤ)) v) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ r hr p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ r hr p' q' _ rfl v
  have hx : simplexCobd _ _ x.1 = 0 := eq_zero_of_vanishesOn_stageSub (by omega) x.2.2
  rw [pageProduct_filteredPageClass hm r hr hR hQ rfl rfl rfl (by omega),
    page_d_filteredPageClass k π₃ r hr R Q _ _ _ R₁ Q₁ hR₁ (by omega),
    page_d_filteredPageClass k π₂ r hr p' q' _ _ _ p₁' q₁' hp₁' (by omega),
    pageProduct_filteredPageClass hm r hr (N := p + q + (p' + q') + 1) _ _ _ _ (by omega)
      (by omega), ← map_zsmul]
  refine congrArg _ (Subtype.ext ((cobd_cochain m _ _ _).trans ?_))
  rw [hx, map_zero, LinearMap.zero_apply, zero_add]
  rfl

/-- The differential of a product, if the second factor lies in a row `q' < r - 1`, where the
differentials vanish: `d_r (u · v) = d_r u · v`. -/
theorem page_d_pageProduct_of_lt_right (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q p₁ q₁ R₁ Q₁ : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (hq : q' + 1 < r) (hp₁ : p + r = p₁)
    (hq₁ : q₁ + r = q + 1) (hR₁ : R + r = R₁) (hQ₁ : Q₁ + r = Q + 1)
    (u : ((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((skeletalTower k π₃).spectralSequence.page r (by exact_mod_cast hr)).d ((R : ℤ), (Q : ℤ))
        ((R₁ : ℤ), (Q₁ : ℤ)) (pageProduct hm r hr hR hQ u v) =
      pageProduct hm r hr (by omega : p₁ + p' = R₁) (by omega : q₁ + q' = Q₁)
        (((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).d
          ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) v := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ r hr p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ r hr p' q' _ rfl v
  have hy : simplexCobd _ _ y.1 = 0 := eq_zero_of_vanishesOn_stageSub (by omega) y.2.2
  rw [pageProduct_filteredPageClass hm r hr hR hQ rfl rfl rfl (by omega),
    page_d_filteredPageClass k π₃ r hr R Q _ _ _ R₁ Q₁ hR₁ (by omega),
    page_d_filteredPageClass k π₁ r hr p q _ _ _ p₁ q₁ hp₁ (by omega),
    pageProduct_filteredPageClass hm r hr (N := p + q + (p' + q') + 1) _ _ _ _ (by omega)
      (by omega)]
  refine congrArg _ (Subtype.ext ((cobd_cochain m _ _ _).trans ?_))
  rw [hy, map_zero, smul_zero, add_zero]
  rfl

omit hm

/-! ### Associativity -/

section Assoc

variable {P₁₂ P₂₃ P₄ : SSetPair.{0}} {m₁₂ : PairProduct P₁ P₂ P₁₂} {m₂₃ : PairProduct P₂ P₃ P₂₃}
  {l : PairProduct P₁₂ P₃ P₄} {l' : PairProduct P₁ P₂₃ P₄} (h₁ : l.fst ≫ m₁₂.fst = l'.fst)
  (h₂ : l.fst ≫ m₁₂.snd = l'.snd ≫ m₂₃.fst) (h₃ : l.snd = l'.snd ≫ m₂₃.snd)

include h₁ h₂ h₃

/-- **Associativity** of the products of cochains, for four pairs with compatible maps. -/
theorem cochain_assoc {p q s a b n : ℕ} (ha : p + q = a) (hb : q + s = b) (hn : a + s = n)
    (hn' : p + b = n) (x : P₁.right _⦋p⦌ → k) (y : P₂.right _⦋q⦌ → k) (z : P₃.right _⦋s⦌ → k) :
    l.cochain hn (m₁₂.cochain ha x y) z = l'.cochain hn' x (m₂₃.cochain hb y z) := by
  funext ρ
  rw [cochain_apply, cochain_apply, cochain_apply, cochain_apply, mul_assoc]
  have e₁ : simplexFront p (by omega) (m₁₂.fst.app _ (simplexFront a (by omega) (l.fst.app _ ρ))) =
      simplexFront p (by omega) (l'.fst.app _ ρ) := by
    rw [← h₁, ← simplexFront_app]
    exact map_map_eq_map (SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ rfl) _
  have e₂ : simplexBack p q ha.le (m₁₂.snd.app _ (simplexFront a (by omega) (l.fst.app _ ρ))) =
      simplexFront q (by omega) (m₂₃.fst.app _ (simplexBack p b hn'.le (l'.snd.app _ ρ))) := by
    have e₃ : m₂₃.fst.app _ (simplexBack p b hn'.le (l'.snd.app _ ρ)) =
        simplexBack p b hn'.le (m₁₂.snd.app _ (l.fst.app _ ρ)) := by
      refine (NatTrans.naturality_apply m₂₃.fst (SimplexCategory.subinterval p b hn'.le).op
        _).trans (congrArg (P₂.right.map _) ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋n⦌)) ρ).symm
    rw [e₃, ← simplexFront_app]
    refine map_map_eq ?_ _
    rw [SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ (rfl : 0 + p = 0 + p),
      SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ (by omega : p + 0 = 0 + p)]
  have e₄ : simplexBack a s hn.le (l.snd.app _ ρ) =
      simplexBack q s hb.le (m₂₃.snd.app _ (simplexBack p b hn'.le (l'.snd.app _ ρ))) := by
    rw [h₃]
    refine Eq.trans ?_ (congrArg (simplexBack q s hb.le) (NatTrans.naturality_apply m₂₃.snd
      (SimplexCategory.subinterval p b hn'.le).op _)).symm
    exact (map_map_eq_map (SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ ha) _).symm
  rw [e₁, e₂, e₄]

/-- **Associativity** of the products on the pages. -/
theorem pageProduct_assoc {π₁₂ : P₁₂.right ⟶ B} {π₂₃ : P₂₃.right ⟶ B} {π₄ : P₄.right ⟶ B}
    (hm₁₂ : m₁₂.IsOver π₁ π₂ π₁₂) (hm₂₃ : m₂₃.IsOver π₂ π₃ π₂₃) (hl : l.IsOver π₁₂ π₃ π₄)
    (hl' : l'.IsOver π₁ π₂₃ π₄) (r : ℕ) (hr : 1 ≤ r)
    {p q p' q' p'' q'' R₁ Q₁ R₂ Q₂ R Q : ℕ} (hR₁ : p + p' = R₁) (hQ₁ : q + q' = Q₁)
    (hR₂ : p' + p'' = R₂) (hQ₂ : q' + q'' = Q₂) (hR : R₁ + p'' = R) (hQ : Q₁ + q'' = Q)
    (u : ((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ)))
    (w : ((skeletalTower k π₃).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p'' : ℤ), (q'' : ℤ))) :
    pageProduct hl r hr hR hQ (pageProduct hm₁₂ r hr hR₁ hQ₁ u v) w =
      pageProduct hl' r hr (by omega : p + R₂ = R) (by omega : q + Q₂ = Q) u
        (pageProduct hm₂₃ r hr hR₂ hQ₂ v w) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ r hr p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ r hr p' q' _ rfl v
  obtain ⟨z, rfl⟩ := surjective_filteredPageClass k π₃ r hr p'' q'' _ rfl w
  rw [pageProduct_filteredPageClass hm₁₂ r hr hR₁ hQ₁ rfl rfl rfl (by omega),
    pageProduct_filteredPageClass hm₂₃ r hr hR₂ hQ₂ rfl rfl rfl (by omega),
    pageProduct_filteredPageClass hl r hr hR hQ _ rfl rfl (by omega),
    pageProduct_filteredPageClass hl' r hr (N := p + q + (p' + q') + (p'' + q'')) _ _ rfl _
      (by omega) (by omega)]
  exact congrArg _ (Subtype.ext (cochain_assoc h₁ h₂ h₃ _ _ _ _ _ _ _))

end Assoc

end PairProduct

end TopComb

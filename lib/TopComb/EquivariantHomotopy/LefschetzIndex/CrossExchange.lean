module

public import TopComb.EquivariantHomotopy.LefschetzIndex.RelativeCross

/-!
# Associativity and graded commutativity of cross products over a field

* `TopComb.PairHomology.absCross_assoc`, `TopComb.PairHomology.absCross_comm`: associativity and
  graded commutativity of the cross product `Hₚ(X; k) × H_q(Y; k) → Hₙ(X × Y; k)`, for elements;
* `TopComb.PairHomology.absCross_exchange`: the map `(x, y, z) ↦ (x, z, y)` sends `(a × b) × c` to
  `(-1)^{|b| |c|} (a × c) × b`;
* `TopComb.PairHomology.cross_exchange`: the same formula for `a ∈ Hₚ(X, A; k)`, if `X` is
  contractible and `A` is not empty.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology TauCeti Set
open HomologicalComplex TopCat

namespace TopComb.PairHomology

variable (k : Type) [Field k]

section Categorical

/-- The cross product with coefficients in the unit object, as a morphism. -/
def crossUnit (X Y : TopCat.{0}) (p q n : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{0} k) p).obj (𝟙_ _)).obj X ⊗
      ((singularHomologyFunctor (ModuleCat.{0} k) q).obj (𝟙_ _)).obj Y ⟶
        ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).obj (X ⊗ Y) :=
  singularHomologyCross X Y (𝟙_ _) (𝟙_ _) p q n h ≫ absCoeffMap k (X ⊗ Y) n

theorem crossUnit_assoc (X Y Z : TopCat.{0}) {p q r pq qr n : ℕ} (hpq : p + q = pq)
    (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n) :
    crossUnit k X Y p q pq hpq ▷ _ ≫ crossUnit k (X ⊗ Y) Z pq r n hn ≫
        ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ _ ◁ crossUnit k Y Z q r qr hqr ≫ crossUnit k X (Y ⊗ Z) p qr n hn' := by
  let T := 𝟙_ (ModuleCat.{0} k)
  have h1 := singularHomologyCross_coefficient_naturality (X ⊗ Y) Z (λ_ T).hom (𝟙 T) pq r n hn
  have h2 := singularHomologyCross_coefficient_naturality X (Y ⊗ Z) (𝟙 T) (λ_ T).hom p qr n hn'
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, tensorHom_id, id_tensorHom] at h1 h2
  have h3 : (λ_ T).hom ▷ T ≫ (λ_ T).hom = (α_ T T T).hom ≫ T ◁ (λ_ T).hom ≫ (λ_ T).hom := by
    rw [triangle_assoc, ← unitors_equal]
  have h4 := singularHomologyCross_assoc X Y Z T T T p q r pq qr n hpq hqr hn hn'
  unfold crossUnit
  rw [comp_whiskerRight, Category.assoc, Category.assoc, reassoc_of% h1, whiskerLeft_comp,
    Category.assoc, reassoc_of% h2, ← reassoc_of% h4]
  congr 2
  let F := singularHomologyFunctor (ModuleCat.{0} k) n
  have h5 := (F.map (T ◁ (λ_ T).hom)).naturality_assoc (α_ X Y Z).hom
    ((F.map (λ_ T).hom).app (X ⊗ Y ⊗ Z))
  have h6 := (F.map (λ_ T).hom).naturality (α_ X Y Z).hom
  refine Eq.trans ?_ (_ ≫= h5.symm)
  refine Eq.trans ?_ (_ ≫= _ ≫= h6.symm)
  have h7 := congrArg (fun φ ↦ (F.map φ).app ((X ⊗ Y) ⊗ Z)) h3
  simp only [Functor.map_comp, NatTrans.comp_app] at h7
  have h8 := h7 =≫ (F.obj T).map (α_ X Y Z).hom
  simpa only [Category.assoc] using h8

theorem crossUnit_comm (X Y : TopCat.{0}) {p q n : ℕ} (h : p + q = n) (h' : q + p = n) :
    crossUnit k X Y p q n h ≫
        ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).map (β_ X Y).hom =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫ crossUnit k Y X q p n h') :=
  (Category.assoc _ _ _).trans
    (singularHomologyCross_comp_map_leftUnitor_comp_map_braiding X Y p q n h)

end Categorical

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- The cross product `Hₚ(X; k) × H_q(Y; k) → Hₙ(X × Y; k)`. -/
abbrev absCross (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}
    (h : p + q = n) : Abs k X p →ₗ[k] Abs k Y q →ₗ[k] Abs k (X × Y) n :=
  singularHomologyCrossBilinear k (TopCat.of X) (TopCat.of Y) p q n h

theorem absCross_apply {p q n : ℕ} (h : p + q = n) (a : Abs k X p) (b : Abs k Y q) :
    absCross k X Y h a b =
      (crossUnit k (TopCat.of X) (TopCat.of Y) p q n h).hom (TensorProduct.tmul k a b) :=
  singularHomologyCrossBilinear_apply ..

theorem map_absCross {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] {p q n : ℕ}
    (h : p + q = n) (f : C(X, X')) (g : C(Y, Y')) (a : Abs k X p) (b : Abs k Y q) :
    ContinuousMap.singularHomologyMap k n (f.prodMap g) (absCross k X Y h a b) =
      absCross k X' Y' h (ContinuousMap.singularHomologyMap k p f a)
        (ContinuousMap.singularHomologyMap k q g b) :=
  singularHomologyCrossBilinear_naturality k (TopCat.ofHom f) (TopCat.ofHom g) p q n h a b

/-- **Associativity of the cross product**: `(a × b) × c` corresponds to `a × (b × c)`. -/
theorem absCross_assoc {p q r pq qr n : ℕ} (hpq : p + q = pq)
    (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n) (a : Abs k X p) (b : Abs k Y q)
    (c : Abs k Z r) :
    ContinuousMap.singularHomologyMap k n (Homeomorph.prodAssoc X Y Z : C((X × Y) × Z, X × Y × Z))
        (absCross k (X × Y) Z hn (absCross k X Y hpq a b) c) =
      absCross k X (Y × Z) hn' a (absCross k Y Z hqr b c) := by
  have h := crossUnit_assoc k (TopCat.of X) (TopCat.of Y) (TopCat.of Z) hpq hqr hn hn'
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
    (TensorProduct.tmul k (TensorProduct.tmul k a b) c)
  have e₁ := absCross_apply k hn (absCross k X Y hpq a b) c
  have e₂ := absCross_apply k hn' a (absCross k Y Z hqr b c)
  rw [e₁, e₂, absCross_apply k hpq, absCross_apply k hqr]
  exact h1

/-- **Graded commutativity of the cross product**. -/
theorem absCross_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (a : Abs k X p)
    (b : Abs k Y q) :
    ContinuousMap.singularHomologyMap k n (ContinuousMap.prodSwap : C(X × Y, Y × X))
        (absCross k X Y h a b) = ((-1 : ℤ) ^ (p * q)) • absCross k Y X h' b a := by
  have h := crossUnit_comm k (TopCat.of X) (TopCat.of Y) h h'
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (TensorProduct.tmul k a b)
  simp only [absCross_apply]
  exact h1

/-- The homeomorphism `(x, y, z) ↦ (x, z, y)`. -/
def exchangeMap (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    C((X × Y) × Z, (X × Z) × Y) :=
  ⟨fun p ↦ ((p.1.1, p.2), p.1.2), by fun_prop⟩

theorem exchangeMap_mem {A : Set X} :
    ∀ x ∈ (Prod.fst ⁻¹' (Prod.fst ⁻¹' A) : Set ((X × Y) × Z)),
      exchangeMap X Y Z x ∈ (Prod.fst ⁻¹' (Prod.fst ⁻¹' A) : Set ((X × Z) × Y)) :=
  fun _ h ↦ h

/-- The exchange of the last two factors of a triple cross product. -/
theorem absCross_exchange {p q r pq pr n : ℕ} (hpq : p + q = pq) (hpr : p + r = pr)
    (hn : pq + r = n) (hn' : pr + q = n) (a : Abs k X p) (b : Abs k Y q) (c : Abs k Z r) :
    ContinuousMap.singularHomologyMap k n (exchangeMap X Y Z)
        (absCross k (X × Y) Z hn (absCross k X Y hpq a b) c) =
      ((-1 : ℤ) ^ (q * r)) • absCross k (X × Z) Y hn' (absCross k X Z hpr a c) b := by
  have hqr : q + r = q + r := rfl
  have hrq : r + q = q + r := add_comm _ _
  have hs : p + (q + r) = n := by omega
  have h1 := absCross_assoc k hpq hqr hn hs a b c
  have h2 := absCross_assoc k hpr hrq hn' hs a c b
  have h3 := map_absCross k hs (ContinuousMap.id X) (ContinuousMap.prodSwap : C(Y × Z, Z × Y)) a
    (absCross k Y Z hqr b c)
  rw [absCross_comm k hqr hrq, ContinuousMap.singularHomologyMap_id, map_zsmul, ← h1, ← h2] at h3
  have h4 := congrArg (ContinuousMap.singularHomologyMap k n
    ((Homeomorph.prodAssoc X Z Y).symm : C(X × Z × Y, (X × Z) × Y))) h3
  rw [map_zsmul, ← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp,
    ← ContinuousMap.singularHomologyMap_comp] at h4
  have h5 : ((Homeomorph.prodAssoc X Z Y).symm : C(X × Z × Y, (X × Z) × Y)).comp
      (Homeomorph.prodAssoc X Z Y : C((X × Z) × Y, X × Z × Y)) = ContinuousMap.id _ := rfl
  rw [h5, ContinuousMap.singularHomologyMap_id] at h4
  exact h4

/-- If a self-map with values in `A` is homotopic to the identity, then `Hₙ(A) → Hₙ(X)` is
surjective. -/
theorem surjective_subtypeVal_of_homotopic {A : Set X} (g : C(X, X)) (hg : ∀ x, g x ∈ A)
    (H : g.Homotopic (ContinuousMap.id X)) (n : ℕ) :
    Function.Surjective
      (ContinuousMap.singularHomologyMap k n (ContinuousMap.subtypeVal A)) := fun y ↦ by
  refine ⟨ContinuousMap.singularHomologyMap k n (⟨fun x ↦ ⟨g x, hg x⟩, by fun_prop⟩ : C(X, A)) y,
    ?_⟩
  rw [← ContinuousMap.singularHomologyMap_comp]
  have h : (ContinuousMap.subtypeVal A).comp (⟨fun x ↦ ⟨g x, hg x⟩, by fun_prop⟩ : C(X, A)) = g :=
    rfl
  rw [h, ContinuousMap.singularHomologyMap_eq_of_homotopic k n H,
    ContinuousMap.singularHomologyMap_id]

theorem const_homotopic_id [ContractibleSpace X] (a : X) :
    (ContinuousMap.const X a).Homotopic (ContinuousMap.id X) := by
  obtain ⟨b, hb⟩ := id_nullhomotopic X
  refine ContinuousMap.Homotopic.trans ?_ hb.symm
  exact ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined a b)

/-- `H₀(X, A) = 0`, if `X` is contractible and `A` is not empty. -/
theorem subsingleton_rel_zero [ContractibleSpace X] {A : Set X} (hA : A.Nonempty) :
    Subsingleton (Rel k X A 0) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have h1 : Function.Surjective (ofAbs k A 0) :=
    (ModuleCat.epi_iff_surjective ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ
      (𝟙_ (ModuleCat.{0} k)) 0)).1 inferInstance
  have h2 := surjective_subtypeVal_of_homotopic k (A := A) (ContinuousMap.const X a₀)
    (fun _ ↦ ha₀) (const_homotopic_id a₀) 0
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := h1 x
  obtain ⟨z, rfl⟩ := h2 y
  exact ofAbs_singularHomologyMap_subtypeVal k _ z

/-- The boundary of the relative homology of `(X × Z, A × Z)` is injective, if `X` is
contractible and `A` is not empty. -/
theorem injective_boundary_preimage_fst [ContractibleSpace X] {A : Set X} (hA : A.Nonempty)
    (n : ℕ) : Function.Injective (boundary k (X × Z) (Prod.fst ⁻¹' A) n) := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine injective_boundary k n (surjective_subtypeVal_of_homotopic k
    ((ContinuousMap.const X a₀).prodMap (ContinuousMap.id Z)) (fun _ ↦ ha₀) ?_ _)
  exact (const_homotopic_id a₀).prodMap (ContinuousMap.Homotopic.refl _)

/-- **The exchange identity for relative cross products**: if `X` is contractible and `A` is not
empty, the map `(x, y, z) ↦ (x, z, y)` sends `(a × b) × c` to `(-1)^{|b| |c|} (a × c) × b`. -/
theorem cross_exchange [ContractibleSpace X] {A : Set X} (hA : A.Nonempty) {p q r pq pr n : ℕ}
    (hpq : p + q = pq) (hpr : p + r = pr) (hn : pq + r = n) (hn' : pr + q = n) (a : Rel k X A p)
    (b : Abs k Y q) (c : Abs k Z r) :
    map k (exchangeMap X Y Z) (exchangeMap_mem (A := A)) n
        (cross k (Prod.fst ⁻¹' A) Z hn (cross k A Y hpq a b) c) =
      ((-1 : ℤ) ^ (q * r)) • cross k (Prod.fst ⁻¹' A) Y hn' (cross k A Z hpr a c) b := by
  cases p with
  | zero =>
    have := subsingleton_rel_zero k hA
    rw [Subsingleton.elim a 0]
    simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | succ p =>
    obtain ⟨pq, rfl⟩ : ∃ m, pq = m + 1 := ⟨p + q, by omega⟩
    obtain ⟨pr, rfl⟩ : ∃ m, pr = m + 1 := ⟨p + r, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q + r, by omega⟩
    have hinj : Function.Injective
        (boundary k ((X × Z) × Y) (Prod.fst ⁻¹' (Prod.fst ⁻¹' A)) n) := by
      obtain ⟨a₀, ha₀⟩ := hA
      refine injective_boundary k n (surjective_subtypeVal_of_homotopic k
        (((ContinuousMap.const X a₀).prodMap (ContinuousMap.id Z)).prodMap (ContinuousMap.id Y))
        (fun _ ↦ ha₀) ?_ _)
      exact ((const_homotopic_id a₀).prodMap (ContinuousMap.Homotopic.refl _)).prodMap
        (ContinuousMap.Homotopic.refl _)
    refine hinj ?_
    have hpq' : p + q = pq := by omega
    have hpr' : p + r = pr := by omega
    have h1 : pq + r = n := by omega
    have h2 : pr + q = n := by omega
    rw [boundary_map, map_zsmul, boundary_cross k h1, boundary_cross k h2,
      boundary_cross k hpq', boundary_cross k hpr']
    have h3 := map_absCross k h1 (preimageFst A Y) (ContinuousMap.id Z)
      (absCross k A Y hpq' (boundary k X A p a) b) c
    have h4 := map_absCross k h2 (preimageFst A Z) (ContinuousMap.id Y)
      (absCross k A Z hpr' (boundary k X A p a) c) b
    rw [ContinuousMap.singularHomologyMap_id] at h3 h4
    rw [← h3, ← h4, ← ContinuousMap.singularHomologyMap_comp,
      ← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp,
      ← map_zsmul, ← absCross_exchange k hpq' hpr' h1 h2, ← ContinuousMap.singularHomologyMap_comp]
    rfl

end TopComb.PairHomology

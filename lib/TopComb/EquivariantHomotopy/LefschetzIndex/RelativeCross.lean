module

public import TopComb.EquivariantHomotopy.LefschetzIndex.PairHomology
public import TopComb.Homology.CrossOneFace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Relative cross products over a field

For a pair `(X, A)` and a space `Y` the cross product with coefficients in a field `k` is a
bilinear map `Hₚ(X, A; k) × H_q(Y; k) → Hₙ(X × Y, A × Y; k)`, `p + q = n`
(`TopComb.PairHomology.cross`).

* `TopComb.PairHomology.map_cross`: naturality;
* `TopComb.PairHomology.span_cross`: the cross products span `Hₙ(X × Y, A × Y; k)`;
* `TopComb.PairHomology.injective_cross`: `b ↦ a × b` is injective for `a ≠ 0`;
* `TopComb.PairHomology.boundary_cross`: `∂(a × b) = ∂a × b`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology TauCeti Set
open HomologicalComplex TensorProduct

namespace TopComb.PairHomology

variable (k : Type) [Field k]

/-- The change of coefficients `k ⊗ k ≅ k` in relative homology. -/
def coeffMap (P : TopPair.{0}) (n : ℕ) :
    P.singularHomology (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) n ⟶
      P.singularHomology (𝟙_ (ModuleCat.{0} k)) n :=
  homologyMap (((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom).app (TopPair.toSSetPair.obj P)) n

/-- The change of coefficients `k ⊗ k ≅ k` in absolute homology. -/
abbrev absCoeffMap (X : TopCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _ ⊗ 𝟙_ _)).obj X ⟶
      ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).obj X :=
  ((singularHomologyFunctor (ModuleCat.{0} k) n).map (λ_ (𝟙_ (ModuleCat.{0} k))).hom).app X

theorem coeffMap_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap f (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) n ≫
      coeffMap k Q n = coeffMap k P n ≫ TopPair.singularHomologyMap f (𝟙_ (ModuleCat.{0} k)) n := by
  have h := ((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom).naturality (TopPair.toSSetPair.map f)
  exact (homologyMap_comp _ _ n).symm.trans ((congrArg (homologyMap · n) h).trans
    (homologyMap_comp _ _ n))

instance isIso_coeffMap (P : TopPair.{0}) (n : ℕ) : IsIso (coeffMap k P n) :=
  inferInstanceAs (IsIso (homologyMap _ n))

theorem coeffMap_boundary (P : TopPair.{0}) (n : ℕ) :
    coeffMap k P (n + 1) ≫ P.singularHomologyδ (𝟙_ (ModuleCat.{0} k)) (n + 1) n rfl =
      P.singularHomologyδ (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) (n + 1) n rfl ≫
        absCoeffMap k P.snd n := by
  let φ := (λ_ (𝟙_ (ModuleCat.{0} k))).hom
  let S : P.singularChainComplexShortComplex (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) ⟶
      P.singularChainComplexShortComplex (𝟙_ (ModuleCat.{0} k)) :=
    { τ₁ := ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map φ).app _
      τ₂ := ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map φ).app _
      τ₃ := ((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map φ).app _
      comm₁₂ := (((SSet.chainComplexFunctor (ModuleCat.{0} k)).map φ).naturality
        (TopCat.toSSet.map P.map)).symm
      comm₂₃ := TopPair.singularChainComplexπ_coefficient_naturality P φ }
  exact (HomologySequence.δ_naturality S
    (P.shortExact_singularChainComplexShortComplex _)
    (P.shortExact_singularChainComplexShortComplex _) (n + 1) n rfl).symm

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {A : Set X} {A' : Set X'}

/-- **The relative cross product** `Hₚ(X, A; k) × H_q(Y; k) → Hₙ(X × Y, A × Y; k)`. -/
def cross (A : Set X) (Y : Type) [TopologicalSpace Y] {p q n : ℕ} (h : p + q = n) :
    Rel k X A p →ₗ[k] Abs k Y q →ₗ[k] Rel k (X × Y) (Prod.fst ⁻¹' A) n :=
  TensorProduct.curry (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) A
    (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) p q n h ≫ coeffMap k _ n).hom

theorem cross_apply {p q n : ℕ} (h : p + q = n) (a : Rel k X A p) (b : Abs k Y q) :
    cross k A Y h a b = coeffMap k (TopPair.ofSubset (X := TopCat.of X ⊗ TopCat.of Y)
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' A)) n
      (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) A
        (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) p q n h (a ⊗ₜ b)) :=
  rfl

theorem prodMap_mem (f : C(X, X')) (hf : ∀ x ∈ A, f x ∈ A') (g : C(Y, Y')) :
    ∀ z ∈ (Prod.fst ⁻¹' A : Set (X × Y)), f.prodMap g z ∈ (Prod.fst ⁻¹' A' : Set (X' × Y')) :=
  fun _ hz ↦ hf _ hz

/-- **Naturality of the relative cross product.** -/
theorem map_cross {p q n : ℕ} (h : p + q = n) (f : C(X, X')) (hf : ∀ x ∈ A, f x ∈ A') (g : C(Y, Y'))
    (a : Rel k X A p) (b : Abs k Y q) :
    map k (f.prodMap g) (prodMap_mem f hf g) n
        (cross k A Y h a b) =
      cross k A' Y' h (map k f hf p a) (ContinuousMap.singularHomologyMap k q g b) := by
  have h1 := TopCat.singularHomologyCrossRel_naturality (X := TopCat.of X) (Y := TopCat.of Y)
    (X' := TopCat.of X') (Y' := TopCat.of Y') A (𝟙_ (ModuleCat.{0} k))
    (𝟙_ (ModuleCat.{0} k)) p q n h (TopCat.ofHom f) hf (TopCat.ofHom g)
  have h2 := congrArg (· ≫ coeffMap k _ n) h1
  simp only [Category.assoc] at h2
  rw [coeffMap_naturality] at h2
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) (a ⊗ₜ[k] b)).symm

theorem isSplitMono_iCycles_of_field (K : ChainComplex (ModuleCat.{0} k) ℕ) (p : ℕ) :
    IsSplitMono (K.iCycles p) :=
  inferInstance

theorem isSplitEpi_homologyπ_of_field (K : ChainComplex (ModuleCat.{0} k) ℕ) (p : ℕ) :
    IsSplitEpi (K.homologyπ p) :=
  inferInstance

/-- **The relative cross products span the homology of the product** (Künneth theorem). -/
theorem span_cross (A : Set X) (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    Submodule.span k {z : Rel k (X × Y) (Prod.fst ⁻¹' A) n | ∃ (p q : ℕ) (h : p + q = n)
      (a : Rel k X A p) (b : Abs k Y q), z = cross k A Y h a b} = ⊤ := by
  set W := Submodule.span k {z : Rel k (X × Y) (Prod.fst ⁻¹' A) n | ∃ (p q : ℕ) (h : p + q = n)
      (a : Rel k X A p) (b : Abs k Y q), z = cross k A Y h a b} with hW
  let c := coeffMap k (TopPair.ofSubset (X := TopCat.of X ⊗ TopCat.of Y)
      (fst (TopCat.of X) (TopCat.of Y) ⁻¹' A)) n
  let K := TopCat.singularHomologyKunnethRel (TopCat.of X) (TopCat.of Y) A
      (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) n
  let π : Rel k (X × Y) (Prod.fst ⁻¹' A) n ⟶ ModuleCat.of k (_ ⧸ W) := ModuleCat.ofHom W.mkQ
  have h1 : K ≫ c ≫ π = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    rw [Limits.comp_zero, TopCat.ι_singularHomologyKunnethRel_assoc]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
    exact (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨p, q, h, a, b, rfl⟩)
  have hK : IsIso K := by
    have (p : ℕ) := isSplitMono_iCycles_of_field k
      ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (𝟙_ (ModuleCat.{0} k))) p
    have (p : ℕ) := isSplitEpi_homologyπ_of_field k
      ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (𝟙_ (ModuleCat.{0} k))) p
    have (p : ℕ) := isSplitMono_iCycles_of_field k
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} k))) p
    have (p : ℕ) := isSplitEpi_homologyπ_of_field k
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} k))) p
    exact TopCat.isIso_singularHomologyKunnethRel _ _ _ _ _ _
  have hc : IsIso c := inferInstance
  have h2 : π = 0 := (cancel_epi c).1 ((cancel_epi K).1 (h1.trans
    ((congrArg (K ≫ ·) Limits.comp_zero).trans Limits.comp_zero).symm))
  rw [← Submodule.ker_mkQ W]
  exact LinearMap.ker_eq_top.2 (congrArg ModuleCat.Hom.hom h2)

/-- For `a ≠ 0` the map `b ↦ a × b` is injective. -/
theorem injective_cross {p q n : ℕ} (h : p + q = n) {a : Rel k X A p} (ha : a ≠ 0) :
    Function.Injective (cross k A Y (q := q) h a) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ ?_
  have (p : ℕ) := isSplitMono_iCycles_of_field k
    ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (𝟙_ (ModuleCat.{0} k))) p
  have (p : ℕ) := isSplitMono_iCycles_of_field k
    ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} k))) p
  have h0 : Mono (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) A
      (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) p q n h) :=
    TopCat.mono_singularHomologyCrossRel _ _ _ _ _ _ _ _ _
  have h1 : Mono (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) A
      (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) p q n h ≫ coeffMap k _ n) :=
    mono_comp _ _
  have h2 := (ModuleCat.mono_iff_injective _).1 h1
  have h3 : a ⊗ₜ[k] b = 0 := h2 (hb.trans (map_zero _).symm)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k ha
  have h4 := congrArg (fun t ↦ TensorProduct.lid k _ (LinearMap.rTensor _ f t)) h3
  have h5 : f a • b = 0 := by simpa using h4
  exact (smul_eq_zero.1 h5).resolve_left hf

/-- The map `A × Y → {(x, y) | x ∈ A}`. -/
def preimageFst (A : Set X) (Y : Type) [TopologicalSpace Y] :
    C(A × Y, (Prod.fst ⁻¹' A : Set (X × Y))) :=
  ⟨fun z ↦ ⟨(z.1.1, z.2), z.1.2⟩, by fun_prop⟩

theorem eq_of_comp_retraction {C : Type*} [Category* C] {P Q R S S' M N : C} {c : P ⟶ Q}
    {σ : Q ⟶ R} {μ : R ⟶ S} {δ₁ : R ⟶ M} {δ₂ : S ⟶ N} {i : M ⟶ N} {r : N ⟶ M} {d : P ⟶ S'}
    {K : C} {x : S' ⟶ K} {l : K ⟶ N} {l' : K ⟶ M} (h₁ : δ₁ ≫ i = μ ≫ δ₂) (h₂ : i ≫ r = 𝟙 _)
    (h₃ : l ≫ r = l') (h : d ≫ x ≫ l = (c ≫ σ ≫ μ) ≫ δ₂) : (c ≫ σ) ≫ δ₁ = d ≫ x ≫ l' := by
  subst h₃
  have h4 := congrArg (· ≫ r) h
  simp only [Category.assoc] at h4 ⊢
  rw [h4, ← reassoc_of% h₁, h₂, Category.comp_id]

/-- The inverse of the inclusion `{(x, y) | x ∈ A} → {(x, y) | x ∈ A} ∪ {(x, y) | y ∈ ∅}`. -/
def emptyFace (A : Set X) (Y : Type) [TopologicalSpace Y] :
    (RelativeProduct.pair (X := TopCat.of X) (Y := TopCat.of Y) A ∅).snd ⟶
      TopCat.of (Prod.fst ⁻¹' A : Set (X × Y)) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1, z.2.resolve_right fun h ↦ h⟩, by fun_prop⟩

theorem snd_leftIncl_comp_emptyFace (A : Set X) (Y : Type) [TopologicalSpace Y] :
    TopPair.Hom.snd (RelativeProduct.leftIncl (X := TopCat.of X) (Y := TopCat.of Y) A ∅) ≫
      emptyFace A Y = 𝟙 _ := by
  refine TopCat.hom_ext (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
  have h := TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of X ⊗ TopCat.of Y))
    (B' := RelativeProduct.base (X := TopCat.of X) (Y := TopCat.of Y) A ∅)
    (fun _ h ↦ Or.inl h) z
  exact h

/-- The boundary of a cross product, before the change of coefficients. -/
theorem crossRel_comp_boundary (A : Set X) (p q : ℕ) :
    TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) A (𝟙_ (ModuleCat.{0} k))
        (𝟙_ (ModuleCat.{0} k)) (p + 1) q (p + q + 1) (by omega) ≫
      (TopPair.ofSubset (X := TopCat.of X ⊗ TopCat.of Y)
        (fst (TopCat.of X) (TopCat.of Y) ⁻¹' A)).singularHomologyδ
          (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) (p + q + 1) (p + q) rfl =
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ (𝟙_ (ModuleCat.{0} k)) (p + 1) p rfl
        ⊗ₘ 𝟙 (((TopCat.toSSet.obj (TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} k))).homology q)) ≫
      TopCat.singularHomologyCross (TopCat.of A) (TopCat.of Y) (𝟙_ (ModuleCat.{0} k))
        (𝟙_ (ModuleCat.{0} k)) p q (p + q) rfl ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (preimageFst A Y))) _ (p + q) := by
  have h1 := RelativeProduct.cross_boundary_first (X := TopCat.of X) (Y := TopCat.of Y) A ∅
    (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) p q
  have h2 := RelativeProduct.cross_projection (X := TopCat.of X) (Y := TopCat.of Y) A ∅
    (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) (p + 1) q (p + q + 1) (by omega)
  have h3 := TopPair.singularHomologyδ_naturality
    (f := RelativeProduct.leftIncl (X := TopCat.of X) (Y := TopCat.of Y) A ∅)
    (R := MonoidalCategory.tensorObj (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)))
    (p + q + 1) (p + q) rfl
  rw [id_tensorHom, ← Category.assoc, h2] at h1
  let F := (singularHomologyFunctor (ModuleCat.{0} k) (p + q)).obj
    (MonoidalCategory.tensorObj (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)))
  have h8 : F.map (TopPair.Hom.snd (RelativeProduct.leftIncl (X := TopCat.of X) (Y := TopCat.of Y)
      A ∅)) ≫ F.map (emptyFace A Y) = 𝟙 _ := by
    exact (F.map_comp _ _).symm.trans ((congrArg (fun φ ↦ F.map φ)
      (snd_leftIncl_comp_emptyFace A Y)).trans (F.map_id _))
  have h9 : F.map (RelativeProduct.leftFace (X := TopCat.of X) (Y := TopCat.of Y) A ∅) ≫
      F.map (emptyFace A Y) = F.map (TopCat.ofHom (preimageFst A Y)) := by
    rw [← Functor.map_comp]
    rfl
  rw [TopCat.singularHomologyCrossRel_def]
  refine eq_of_comp_retraction h3 h8 h9 (h1.symm.trans ?_)
  exact congrArg (fun φ ↦ (homologyCross _ _ _ _ _ _ ≫ φ) ≫ _) (homologyMap_comp _ _ _)

/-- **The boundary of a cross product** is `∂a × b`. -/
theorem boundary_cross {p q n : ℕ} (h : p + q = n) (a : Rel k X A (p + 1)) (b : Abs k Y q) :
    boundary k (X × Y) (Prod.fst ⁻¹' A) n (cross k A Y (show p + 1 + q = n + 1 by omega) a b) =
      ContinuousMap.singularHomologyMap k n (preimageFst A Y)
        (TopCat.singularHomologyCrossBilinear k (TopCat.of A) (TopCat.of Y) p q n h
          (boundary k X A p a) b) := by
  subst h
  have h1 := coeffMap_boundary k (TopPair.ofSubset (X := TopCat.of X ⊗ TopCat.of Y)
        (fst (TopCat.of X) (TopCat.of Y) ⁻¹' A)) (p + q)
  have h2 := TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) A (𝟙_ (ModuleCat.{0} k))
        (𝟙_ (ModuleCat.{0} k)) (p + 1) q (p + q + 1) (by omega) ≫= h1
  have h2' := (Category.assoc _ _ _).trans (h2.trans ((Category.assoc _ _ _).symm.trans
    ((crossRel_comp_boundary k A p q =≫ _).trans (Category.assoc _ _ _))))
  have h3 := (((singularHomologyFunctor (ModuleCat.{0} k) (p + q)).map
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom).naturality (TopCat.ofHom (preimageFst A Y)))
  have h4 := h2'.trans (_ ≫= ((Category.assoc _ _ _).trans (_ ≫= h3)))
  rw [TopCat.singularHomologyCrossBilinear_apply]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h4) (a ⊗ₜ[k] b))

end TopComb.PairHomology

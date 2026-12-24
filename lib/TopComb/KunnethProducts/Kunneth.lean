module

public import TopComb.BorelFreeModules.LerayHirschBasis
public import TopComb.KunnethProducts.ClassifyingProducts
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The Künneth map for finite products

For maps `f i : Y → X i`, `i < n`, the Künneth map is the linear map

`H*(X₀; K) ⊗ ⋯ ⊗ H*(Xₙ₋₁; K) → H*(Y; K)`, `x₀ ⊗ ⋯ ⊗ xₙ₋₁ ↦ f₀^* x₀ ⌣ ⋯ ⌣ fₙ₋₁^* xₙ₋₁`

(`TopComb.kunnethMap`). Over a field `K`, for the product `Y = ∏ X i` of spaces whose cohomology
groups are finite dimensional and the projections `f i`, it is bijective
(`TopComb.bijective_kunnethMap_pi`). For topological groups `G i` this gives the Künneth
isomorphism of the classifying spaces

`H*(BG₀; K) ⊗ ⋯ ⊗ H*(BGₙ₋₁; K) → H*(B(G₀ × ⋯ × Gₙ₋₁); K)`,
`x₀ ⊗ ⋯ ⊗ xₙ₋₁ ↦ (B pr₀)^* x₀ ⌣ ⋯ ⌣ (B prₙ₋₁)^* xₙ₋₁`

(`TopComb.bijective_kunnethMap_classifying`). For the circle groups the map is bijective for every
commutative ring `K` (`TopComb.bijective_kunnethMap_torus`), see T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, III.2, p. 184.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Module TopCat TensorProduct

namespace TopComb

/-! ### The Künneth map -/

section Map

variable {K : Type} [CommRing K] {n : ℕ} {Y Z : TopCat.{0}} {X : Fin n → TopCat.{0}}

/-- **The Künneth map** of maps `f i : Y → X i`, `i < n`: the linear map
`⨂ᵢ H*(X i; K) → H*(Y; K)`, `x₀ ⊗ ⋯ ⊗ xₙ₋₁ ↦ f₀^* x₀ ⌣ ⋯ ⌣ fₙ₋₁^* xₙ₋₁`. -/
def kunnethMap (f : ∀ i, Y ⟶ X i) :
    (⨂[K] i, CohomologyRing K (X i)) →ₗ[K] CohomologyRing K Y :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin K n (CohomologyRing K Y)).compLinearMap
    fun i ↦ (cohomologyRingMap (K := K) (f i)).toLinearMap)

/-- The Künneth map on a pure tensor is the ordered product of the pullbacks. -/
@[simp] theorem kunnethMap_tprod (f : ∀ i, Y ⟶ X i) (x : ∀ i, CohomologyRing K (X i)) :
    kunnethMap f (PiTensorProduct.tprod K x) =
      (List.ofFn fun i ↦ cohomologyRingMap (f i) (x i)).prod :=
  (PiTensorProduct.lift.tprod x).trans
    (MultilinearMap.mkPiAlgebraFin_apply (R := K) (A := CohomologyRing K Y) _)

/-- Naturality of the Künneth map in the source of the maps. -/
theorem cohomologyRingMap_kunnethMap (h : Z ⟶ Y) (f : ∀ i, Y ⟶ X i)
    (x : ⨂[K] i, CohomologyRing K (X i)) :
    cohomologyRingMap h (kunnethMap f x) = kunnethMap (fun i ↦ h ≫ f i) x := by
  have : (cohomologyRingMap (K := K) h).toLinearMap ∘ₗ kunnethMap f =
      kunnethMap fun i ↦ h ≫ f i := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun y ↦ ?_)
    change cohomologyRingMap h (kunnethMap f (PiTensorProduct.tprod K y)) =
      kunnethMap (fun i ↦ h ≫ f i) (PiTensorProduct.tprod K y)
    rw [kunnethMap_tprod, kunnethMap_tprod, map_list_prod, List.map_ofFn]
    exact congrArg (fun l ↦ List.prod (List.ofFn l))
      (funext fun i ↦ (cohomologyRingMap_comp h (f i) (y i)).symm)
  exact LinearMap.congr_fun this x

/-- The Künneth map is bijective if it maps a basis of pure tensors to a basis. -/
theorem bijective_kunnethMap_of_basis (f : ∀ i, Y ⟶ X i) {J : Fin n → Type*}
    (b : ∀ i, Basis (J i) K (CohomologyRing K (X i)))
    (b' : Basis (∀ i, J i) K (CohomologyRing K Y))
    (h : ∀ j, b' j = (List.ofFn fun i ↦ cohomologyRingMap (f i) (b i (j i))).prod) :
    Function.Bijective (kunnethMap (K := K) f) := by
  have he : kunnethMap (K := K) f = ((Basis.piTensorProduct b).equiv b' (Equiv.refl _) :
      (⨂[K] i, CohomologyRing K (X i)) →ₗ[K] CohomologyRing K Y) := by
    refine (Basis.piTensorProduct b).ext fun j ↦ ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.piTensorProduct_apply, kunnethMap_tprod]
    exact (h j).symm
  rw [he]
  exact LinearEquiv.bijective _

end Map

/-! ### Products of two spaces over a field -/

section Two

variable {K : Type} [Field K] {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]

/-- **Künneth, two factors.** Let the cohomology groups of `X` be finite dimensional. If `b` is a
basis of `H*(Z; K)` and `b'` is a basis of `H*(X; K)`, the products `pr₁^* (b i) ⌣ pr₂^* (b' j)`
form a basis of `H*(Z × X; K)`. -/
theorem exists_basis_cohomologyRing_prod
    (hX : ∀ p, Module.Finite K (CohomologyGroup K (TopCat.of X) p)) {I J : Type*}
    (b : Basis I K (CohomologyRing K (TopCat.of Z)))
    (b' : Basis J K (CohomologyRing K (TopCat.of X))) :
    ∃ B : Basis (I × J) K (CohomologyRing K (TopCat.of (Z × X))), ∀ i j, B (i, j) =
      cohomologyRingMap (TopCat.ofHom (ContinuousMap.fst : C(Z × X, Z))) (b i) *
        cohomologyRingMap (TopCat.ofHom (ContinuousMap.snd : C(Z × X, X))) (b' j) := by
  classical
  let pr₂ : TopCat.of (Z × X) ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  let pr₁ : TopCat.of (Z × X) ⟶ TopCat.of Z := TopCat.ofHom ContinuousMap.fst
  let ι : ℕ → Type := fun p ↦ Fin (finrank K (CohomologyGroup K (TopCat.of X) p))
  let β : ∀ p, Basis (ι p) K (CohomologyGroup K (TopCat.of X) p) := fun p ↦ finBasis K _
  let c : ∀ p, ι p → CohomologyGroup K (TopCat.of (Z × X)) p := fun p i ↦
    cohomologyMap pr₂ p (β p i)
  have h : ∀ m, Function.Bijective (absLerayHirsch (ModuleCat.of K K) (TopCat.of (Z × X)) pr₁
      c m) := by
    refine bijective_absLerayHirsch_prod (TopCat.of Z) (TopCat.of X) c hX fun x p ↦ ?_
    have he : (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.prodFiberInclusion (TopCat.of Z) (TopCat.of X) x) p (c p i)) = β p := by
      funext i
      refine (cohomologyMap_comp _ _ p (β p i)).symm.trans ?_
      refine Eq.trans ?_ (cohomologyMap_id p (β p i))
      exact congrArg (fun f ↦ cohomologyMap f p (β p i))
        (TopCat.prodFiberInclusion_snd (TopCat.of Z) (TopCat.of X) x)
    rw [he]
    exact ⟨(β p).linearIndependent, (β p).span_eq.ge⟩
  let B₀ : Basis (Σ p, ι p) K (CohomologyRing K (TopCat.of X)) := DFinsupp.basis β
  have hB₀ (s : Σ p, ι p) : B₀ s = cohomologyOf s.1 (β s.1 s.2) := by
    obtain ⟨p, i⟩ := s
    have h₁ : B₀ ⟨p, i⟩ = DFinsupp.mapRange.linearEquiv (fun p ↦ (β p).repr.symm)
        (sigmaFinsuppEquivDFinsupp (Finsupp.single ⟨p, i⟩ (1 : K))) := rfl
    rw [h₁, sigmaFinsuppEquivDFinsupp_single, DFinsupp.mapRange.linearEquiv_apply,
      DFinsupp.mapRange_single, Basis.repr_symm_single_one]
    rfl
  let e : CohomologyRing K (TopCat.of Z) ⊗[K] CohomologyRing K (TopCat.of X) ≃ₗ[K]
      CohomologyRing K (TopCat.of (Z × X)) :=
    (TensorProduct.equivFinsuppOfBasisRight B₀).trans
      (LinearEquiv.ofBijective _ (bijective_familyLerayHirsch pr₁ c h))
  have he (x : CohomologyRing K (TopCat.of Z)) (y : CohomologyRing K (TopCat.of X)) :
      e (x ⊗ₜ y) = cohomologyRingMap pr₁ x * cohomologyRingMap pr₂ y := by
    have h₁ : (e : _ →ₗ[K] _) ∘ₗ TensorProduct.mk K _ _ x =
        LinearMap.mulLeft K (cohomologyRingMap pr₁ x) ∘ₗ (cohomologyRingMap pr₂).toLinearMap := by
      refine B₀.ext fun s ↦ ?_
      change familyLerayHirsch pr₁ c (TensorProduct.equivFinsuppOfBasisRight B₀ (x ⊗ₜ B₀ s)) =
        cohomologyRingMap pr₁ x * cohomologyRingMap pr₂ (B₀ s)
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul, Basis.repr_self,
        Finsupp.mapRange_single, one_smul, familyLerayHirsch_single, hB₀, cohomologyRingMap_of]
    exact LinearMap.congr_fun h₁ y
  refine ⟨(b.tensorProduct b').map e, fun i j ↦ ?_⟩
  rw [Basis.map_apply, Basis.tensorProduct_apply, he]

end Two

/-! ### Finite products over a field -/

section Finite

variable {K : Type} [Field K]

/-- The homeomorphism `∏_{i ≤ n} X i ≅ (∏_{i < n} X i) × X n`. -/
def piSnocHomeomorph {n : ℕ} (X : Fin (n + 1) → Type) [∀ i, TopologicalSpace (X i)] :
    (∀ i, X i) ≃ₜ (∀ i : Fin n, X i.castSucc) × X (Fin.last n) where
  toEquiv := ((Equiv.prodComm _ _).trans (Fin.snocEquiv X)).symm
  continuous_toFun := (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last n))
  continuous_invFun := continuous_pi fun i ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · refine continuous_snd.congr fun x ↦ ?_
      exact (Fin.snoc_last (α := X) x.2 x.1).symm
    · refine ((continuous_apply i).comp continuous_fst).congr fun x ↦ ?_
      exact (Fin.snoc_castSucc (α := X) x.2 x.1 i).symm

/-- **Künneth, bases.** Let the cohomology groups of the spaces `X i`, `i < n`, be finite
dimensional and let `b i` be bases of `H*(X i; K)`. The ordered products of the pullbacks of the
elements of these bases form a basis of `H*(∏ X i; K)`. -/
theorem exists_basis_cohomologyRing_pi {n : ℕ} (X : Fin n → Type) [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i p, Module.Finite K (CohomologyGroup K (TopCat.of (X i)) p)) (J : Fin n → Type*)
    (b : ∀ i, Basis (J i) K (CohomologyRing K (TopCat.of (X i)))) :
    ∃ B : Basis (∀ i, J i) K (CohomologyRing K (TopCat.of (∀ i, X i))), ∀ j, B j =
      (List.ofFn fun i ↦ cohomologyRingMap
        (TopCat.ofHom (ContinuousMap.eval i : C(∀ i, X i, X i))) (b i (j i))).prod := by
  induction n with
  | zero =>
    refine ⟨(Basis.singleton (∀ i : Fin 0, J i) K).map (LinearEquiv.ofBijective
      (Algebra.linearMap K _) bijective_algebraMap_cohomologyRing), fun j ↦ ?_⟩
    rw [Basis.map_apply, Basis.singleton_apply, List.ofFn_zero, List.prod_nil]
    exact map_one (algebraMap K _)
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih (fun i ↦ X i.castSucc) (fun i ↦ hX i.castSucc) (fun i ↦ J i.castSucc)
      fun i ↦ b i.castSucc
    obtain ⟨B', hB'⟩ := exists_basis_cohomologyRing_prod (hX (Fin.last n)) B (b (Fin.last n))
    let h : C(∀ i, X i, (∀ i : Fin n, X i.castSucc) × X (Fin.last n)) := piSnocHomeomorph X
    let e : CohomologyRing K (TopCat.of ((∀ i : Fin n, X i.castSucc) × X (Fin.last n))) ≃ₐ[K]
        CohomologyRing K (TopCat.of (∀ i, X i)) :=
      cohomologyRingEquiv (TopCat.ofHom h) (bijective_cohomologyMap_homeomorph K _)
    refine ⟨(B'.map e.toLinearEquiv).reindex ((Equiv.prodComm _ _).trans (Fin.snocEquiv J)),
      fun j ↦ ?_⟩
    rw [Basis.reindex_apply, Basis.map_apply]
    have hj : ((Equiv.prodComm _ _).trans (Fin.snocEquiv J)).symm j =
      (fun i : Fin n ↦ j i.castSucc, j (Fin.last n)) := rfl
    rw [hj, hB', hB, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    refine (map_mul e _ _).trans ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (congrArg e (map_list_prod _ _)).trans ((map_list_prod e _).trans ?_)
      rw [List.map_ofFn, List.map_ofFn]
      refine congrArg (fun l ↦ List.prod (List.ofFn l)) (funext fun i ↦ ?_)
      change cohomologyRingMap _ (cohomologyRingMap _ (cohomologyRingMap _ _)) = _
      rw [← cohomologyRingMap_comp, ← cohomologyRingMap_comp]
      rfl
    · change cohomologyRingMap _ (cohomologyRingMap _ _) = _
      rw [← cohomologyRingMap_comp]
      rfl

/-- **The Künneth theorem for finite products.** Let `K` be a field and let the cohomology groups of
the spaces `X i`, `i < n`, be finite dimensional. The Künneth map
`⨂ᵢ H*(X i; K) → H*(∏ X i; K)` is bijective. -/
theorem bijective_kunnethMap_pi {n : ℕ} (X : Fin n → Type) [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i p, Module.Finite K (CohomologyGroup K (TopCat.of (X i)) p)) :
    Function.Bijective (kunnethMap (K := K) (X := fun i ↦ TopCat.of (X i))
      fun i ↦ TopCat.ofHom (ContinuousMap.eval i : C(∀ i, X i, X i))) := by
  let b := fun i ↦ Basis.ofVectorSpace K (CohomologyRing K (TopCat.of (X i)))
  obtain ⟨B, hB⟩ := exists_basis_cohomologyRing_pi X hX _ b
  exact bijective_kunnethMap_of_basis _ b B hB

end Finite

/-! ### Classifying spaces -/

section Classifying

variable {K : Type} [CommRing K] {n : ℕ} (G : Fin n → Type) [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- The Künneth map of the maps `B prᵢ : B(∏ G i) → B(G i)` is bijective if the Künneth map of the
product `∏ B(G i)` is. -/
theorem bijective_kunnethMap_classifying_iff :
    Function.Bijective (kunnethMap (K := K) (X := fun i ↦ TopCat.of (MilnorJoin.Base (G i)))
      fun i ↦ TopCat.ofHom (classifyingMap (piProj (G := G) i))) ↔
    Function.Bijective (kunnethMap (K := K) (X := fun i ↦ TopCat.of (MilnorJoin.Base (G i)))
      fun i ↦ TopCat.ofHom (ContinuousMap.eval i : C(∀ i, MilnorJoin.Base (G i), _))) := by
  let j : C(MilnorJoin.Base (∀ i, G i), ∀ i, MilnorJoin.Base (G i)) := (piClassifyingEquiv G).toFun
  have hj (m : ℕ) : Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom j) m) :=
    (homotopyPullback (piClassifyingEquiv G) (ModuleCat.of K K) m).bijective
  have hf : (fun i ↦ TopCat.ofHom (classifyingMap (piProj (G := G) i))) =
      fun i ↦ TopCat.ofHom j ≫
        TopCat.ofHom (ContinuousMap.eval i : C(∀ i, MilnorJoin.Base (G i), _)) :=
    funext fun i ↦ TopCat.ext fun x ↦ (piClassifyingEquiv_apply G x i).symm
  have h : ⇑(kunnethMap (K := K) (X := fun i ↦ TopCat.of (MilnorJoin.Base (G i)))
      fun i ↦ TopCat.ofHom (classifyingMap (piProj (G := G) i))) =
      cohomologyRingMap (TopCat.ofHom j) ∘ kunnethMap (K := K) fun i ↦
        TopCat.ofHom (ContinuousMap.eval i : C(∀ i, MilnorJoin.Base (G i), _)) := by
    rw [hf]
    exact funext fun x ↦ (cohomologyRingMap_kunnethMap _ _ x).symm
  rw [h]
  exact Function.Bijective.of_comp_iff' (bijective_cohomologyRingMap _ hj) _

/-- **The Künneth theorem for classifying spaces.** Let `K` be a field and let `G i`, `i < n`, be
topological groups such that the cohomology groups `Hᵖ(BG i; K)` are finite dimensional. The Künneth
map `⨂ᵢ H*(BG i; K) → H*(B(∏ G i); K)`, `x₀ ⊗ ⋯ ⊗ xₙ₋₁ ↦ (B pr₀)^* x₀ ⌣ ⋯ ⌣ (B prₙ₋₁)^* xₙ₋₁`, is
bijective. -/
theorem bijective_kunnethMap_classifying {K : Type} [Field K]
    (hG : ∀ i p, Module.Finite K (CohomologyGroup K (TopCat.of (MilnorJoin.Base (G i))) p)) :
    Function.Bijective (kunnethMap (K := K) (X := fun i ↦ TopCat.of (MilnorJoin.Base (G i)))
      fun i ↦ TopCat.ofHom (classifyingMap (piProj (G := G) i))) :=
  (bijective_kunnethMap_classifying_iff G).2 (bijective_kunnethMap_pi _ hG)

end Classifying

/-! ### The torus -/

section Torus

variable (K : Type) [CommRing K] (n : ℕ)

/-- **The Künneth isomorphism of the torus.** For every commutative ring `K` the Künneth map
`H*(BS¹; K) ⊗ ⋯ ⊗ H*(BS¹; K) → H*(BTⁿ; K)`, `x₁ ⊗ ⋯ ⊗ xₙ ↦ (B pr₁)^* x₁ ⌣ ⋯ ⌣ (B prₙ)^* xₙ`, is
bijective. -/
theorem bijective_kunnethMap_torus :
    Function.Bijective (kunnethMap (K := K)
      (X := fun _ : Fin n ↦ TopCat.of (MilnorJoin.Base Circle))
      fun i ↦ TopCat.ofHom (classifyingMap (torusProj i))) := by
  let b : Fin n → Basis ℕ K (CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))) :=
    fun _ ↦ (Polynomial.basisMonomials K).map (circleRingEquiv K).toLinearEquiv
  let b' : Basis (Fin n → ℕ) K (CohomologyRing K (TopCat.of (MilnorJoin.Base (Fin n → Circle)))) :=
    ((MvPolynomial.basisMonomials (Fin n) K).map (torusRingEquiv K n).toLinearEquiv).reindex
      Finsupp.equivFunOnFinite
  refine bijective_kunnethMap_of_basis _ b b' fun j ↦ ?_
  have h₁ (k : ℕ) (i : Fin n) : cohomologyRingMap (TopCat.ofHom (classifyingMap (torusProj i)))
      (b i k) = torusRingEquiv K n (MvPolynomial.X i ^ k) := by
    have : b i k = circleRingEquiv K Polynomial.X ^ k := by
      change circleRingEquiv K (Polynomial.basisMonomials K k) = _
      rw [Polynomial.coe_basisMonomials, ← map_pow, Polynomial.X_pow_eq_monomial]
    rw [this, map_pow, map_pow, circleRingEquiv_X, cohomologyRingMap_of, torusRingEquiv_X]
    rfl
  have h₂ : b' j = torusRingEquiv K n
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j) 1) := by
    rw [Basis.reindex_apply, Basis.map_apply, MvPolynomial.coe_basisMonomials]
    rfl
  rw [h₂, List.ofFn_congr rfl]
  simp only [h₁]
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    ← List.prod_ofFn, map_list_prod, List.map_ofFn]
  rfl

end Torus

end TopComb

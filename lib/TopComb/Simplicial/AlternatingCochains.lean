module

public import TopComb.Simplicial.ChainsFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Alternating cochains and the rank of maps in simplicial homology

* `IsAlternating F`: a function `F` of `n`-tuples of vertices is alternating if it vanishes on
  tuples with a repeated entry and a permutation of the entries multiplies it by the sign.
* `cochainPairing F`: the linear functional of an alternating function of `(n + 1)`-tuples on
  simplicial `n`-chains; its value on the chain of a tuple `w` is `F w`
  (`IsAlternating.cochainPairing_tupleChain`). It vanishes on boundaries if `F` is a cocycle
  (`IsAlternating.cochainPairing_boundary`).
* `isAlternating_det`, `sum_neg_one_pow_mul_det`: the function `w ↦ det (gᵢ (wⱼ))` is alternating,
  and it is a cocycle if the constant function `1` is a linear combination of the functions `gᵢ`.
* `SimplicialComplexCat.finrank_le_finrank_range_homology_map`: let `f : X → Y` be a simplicial map
  and `Z` a space of cycles of `X` such that only the zero element of `Z` is mapped to a boundary.
  Then the rank of `H(X) → H(Y)` is at least the dimension of `Z`.
* `SimplicialComplexCat.card_le_finrank_range_homology_map`: the rank of `H(X) → H(Y)` is at least
  `N` if there are `N` cycles of `X` and `N` alternating cocycles of `Y` with `φᵢ (f (zⱼ)) = δᵢⱼ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex
open AbstractSimplicialComplex (RealizationCell)

universe u v

namespace TopComb

variable {V : Type u} {n : ℕ} {R : Type v} [CommRing R]

/-- A function of tuples of vertices is alternating if it vanishes on the tuples with a repeated
entry and a permutation of the entries multiplies it by the sign. -/
structure IsAlternating (F : (Fin n → V) → R) : Prop where
  comp_perm (w : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    F (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : R) * F w
  eq_zero (w : Fin n → V) (h : ¬ Function.Injective w) : F w = 0

section Pairing

variable [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- The linear functional on simplicial `n`-chains of a function of `(n + 1)`-tuples of vertices. -/
def cochainPairing (F : (Fin (n + 1) → V) → R) : OrderedSimplicialChain K R n →ₗ[R] R :=
  Finsupp.linearCombination R fun c => F c.vertexEmbedding

theorem cochainPairing_single (F : (Fin (n + 1) → V) → R) (c : RealizationCell K n) (r : R) :
    cochainPairing F (Finsupp.single c r) = r * F c.vertexEmbedding :=
  Finsupp.linearCombination_single _ _ _

/-- The value of an alternating cochain on the chain of a tuple. -/
theorem IsAlternating.cochainPairing_tupleChain {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F)
    {w : Fin (n + 1) → V} (hw : Finset.univ.image w ∈ K) :
    cochainPairing F (OrderedSimplicialChain.tupleChain (K := K) R w) = F w := by
  by_cases h : Function.Injective w
  · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp h hw
    rw [OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, hF.comp_perm, Units.smul_def,
      map_zsmul, cochainPairing_single, one_mul, zsmul_eq_mul]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective h, map_zero, hF.eq_zero w h]

/-- An alternating cocycle vanishes on boundaries. -/
theorem IsAlternating.cochainPairing_boundary {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F)
    (h : ∀ w : Fin (n + 2) → V, Function.Injective w → Finset.univ.image w ∈ K →
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * F (w ∘ j.succAbove) = 0)
    (y : OrderedSimplicialChain K R (n + 1)) :
    cochainPairing F (OrderedSimplicialChain.boundary R n y) = 0 := by
  have : cochainPairing F ∘ₗ OrderedSimplicialChain.boundary (K := K) R n = 0 := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    have hc : Finset.univ.image c.vertexEmbedding ∈ K := c.image_vertexEmbedding ▸ c.1.2
    change cochainPairing F (OrderedSimplicialChain.boundary R n (Finsupp.single c 1)) = 0
    rw [← h _ c.vertexEmbedding.injective hc, ← OrderedSimplicialChain.tupleChain_vertexEmbedding,
      OrderedSimplicialChain.boundary_tupleChain hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hF.cochainPairing_tupleChain]
    refine (K.isRelLowerSet_faces hc).2 ?_ (Finset.univ_nonempty.image _)
    rw [← Finset.image_image]
    exact Finset.image_subset_image (Finset.subset_univ _)
  exact LinearMap.congr_fun this y

end Pairing

/-! ### Determinants -/

/-- The alternating function `w ↦ det (gᵢ (wⱼ))`. -/
theorem isAlternating_det (g : Fin n → V → R) :
    IsAlternating fun w : Fin n → V => (Matrix.of fun i j => g i (w j)).det where
  comp_perm w σ := (Matrix.det_permute' σ (Matrix.of fun i j => g i (w j)))
  eq_zero w h := by
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, hij, hne⟩ := h
    exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]

/-- The alternating function `w ↦ det (gᵢ (wⱼ))` is a cocycle if the constant function `1` is a
linear combination of the functions `gᵢ`. -/
theorem sum_neg_one_pow_mul_det (g : Fin n → V → R) (a : Fin n → R) (ha : ∀ v, ∑ i, a i * g i v = 1)
    (w : Fin (n + 1) → V) :
    ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) *
      (Matrix.of fun i k => g i ((w ∘ j.succAbove) k)).det = 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => (Fin.cons 1 fun i => g i (w j) : Fin (n + 1) → R) i
  have h₁ : A.det = ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) *
      (Matrix.of fun i k => g i ((w ∘ j.succAbove) k)).det := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₀ : A 0 j = 1 := rfl
    rw [h₀, mul_one]
    rfl
  rw [← h₁]
  -- the first row minus a combination of the other rows is zero
  have h₂ : Matrix.vecMul (Fin.cons 1 fun i => -a i : Fin (n + 1) → R) A = 0 := by
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    simp only [A, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
      ha, one_mul, add_neg_cancel, Pi.zero_apply]
  have h₃ := congrArg (fun v => Matrix.vecMul v A.adjugate 0) h₂
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul, Matrix.vecMul_smul,
    Matrix.vecMul_one, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h₃
  exact h₃

/-! ### The rank of maps in homology -/

namespace SimplicialComplexCat

attribute [local instance] vertexOrder

variable (k : Type v) [Field k]

instance (X : SimplicialComplexCat.{u}) [Finite X.carrier] (n : ℕ) :
    Module.Finite k ((chains k n).obj X) := by
  have : Finite (RealizationCell X.complex n) := Finite.of_injective
    (fun c => c.1.1) fun c d h => RealizationCell.ext h
  have : Module.Finite k (OrderedSimplicialChain X.complex k n) := inferInstance
  exact Module.Finite.equiv (chainsIso k n X).toLinearEquiv.symm

instance (X : SimplicialComplexCat.{u}) [Finite X.carrier] (n : ℕ) :
    Module.Finite k ((homology k n).obj X) := by
  let K := (chainComplex k).obj X
  have : Module.Finite k (K.X n) := inferInstanceAs (Module.Finite k ((chains k n).obj X))
  have h₁ : Module.Finite k (K.cycles n) := Module.Finite.of_injective (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

variable {k}

/-- **A lower bound for the rank of a map in homology.** Let `Z` be a space of cycles of `X` such
that only the zero element of `Z` is mapped to a boundary of `Y`. Then the rank of `H(X) → H(Y)` is
at least the dimension of `Z`. -/
theorem finrank_le_finrank_range_homology_map {X Y : SimplicialComplexCat.{u}} [Finite X.carrier]
    (f : X ⟶ Y) (n : ℕ) (Z : Submodule k (OrderedSimplicialChain X.complex k (n + 1)))
    (hZ : ∀ z ∈ Z, OrderedSimplicialChain.boundary k n z = 0)
    (h : ∀ z ∈ Z, ∀ y, OrderedSimplicialChain.boundary k (n + 1) y =
      OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) k f (n + 1) z → z = 0) :
    Module.finrank k Z ≤ Module.finrank k (LinearMap.range ((homology k (n + 1)).map f).hom) := by
  let K := (chainComplex k).obj X
  let L := (chainComplex k).obj Y
  let φ : K ⟶ L := (chainComplex k).map f
  let eX (m : ℕ) : K.X m ≅ ModuleCat.of k (OrderedSimplicialChain X.complex k m) := chainsIso k m X
  let eY (m : ℕ) : L.X m ≅ ModuleCat.of k (OrderedSimplicialChain Y.complex k m) := chainsIso k m Y
  let j : ModuleCat.of k Z ⟶ ModuleCat.of k (OrderedSimplicialChain X.complex k (n + 1)) :=
    ModuleCat.ofHom Z.subtype
  let ι : ModuleCat.of k Z ⟶ K.X (n + 1) := j ≫ (eX (n + 1)).inv
  have hι : ι ≫ K.d (n + 1) n = 0 := by
    have hd : K.d (n + 1) n = (eX (n + 1)).hom ≫ ModuleCat.ofHom
        (OrderedSimplicialChain.boundary (K := X.complex) k n) ≫ (eX n).inv :=
      orderedSimplicialChainComplex_d (K := X.complex) k n
    have : j ≫ ModuleCat.ofHom
        (OrderedSimplicialChain.boundary (K := X.complex) k n) = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      exact hZ z.1 z.2
    rw [hd, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% this, Limits.zero_comp]
  let c := K.liftCycles ι n ((ComplexShape.down ℕ).next_eq' rfl) hι
  let g : Z →ₗ[k] LinearMap.range ((homology k (n + 1)).map f).hom :=
    LinearMap.codRestrict _ (c ≫ K.homologyπ _ ≫ HomologicalComplex.homologyMap φ _).hom
      fun z => ⟨_, rfl⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h₁ : (L.homologyπ (n + 1)).hom ((c ≫ HomologicalComplex.cyclesMap φ (n + 1)).hom z) = 0 := by
    have := congrArg Subtype.val hz
    change ((c ≫ K.homologyπ _ ≫ HomologicalComplex.homologyMap φ _).hom z) = 0 at this
    rwa [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ModuleCat.hom_comp] at this
  have h₂ := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (L.toCycles (n + 2) (n + 1)) (L.homologyπ (n + 1)) (L.toCycles_comp_homologyπ
      _ _)) (L.homologyIsCokernel (n + 2) (n + 1)
    ((ComplexShape.down ℕ).prev_eq' rfl))
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 h₂ _ h₁
  have h₃ : (L.d (n + 2) (n + 1)).hom y = (φ.f (n + 1)).hom (ι.hom z) := by
    have h₄ := congrArg (L.iCycles (n + 1)).hom hy
    change (L.toCycles (n + 2) (n + 1) ≫ L.iCycles (n + 1)).hom y =
      ((c ≫ HomologicalComplex.cyclesMap φ (n + 1)) ≫ L.iCycles (n + 1)).hom z at h₄
    rw [L.toCycles_i, Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      K.liftCycles_i] at h₄
    exact h₄
  refine Subtype.ext (h z.1 z.2 ((eY (n + 2)).hom.hom y) ?_)
  have h₅ : L.d (n + 2) (n + 1) ≫ (eY (n + 1)).hom = (eY (n + 2)).hom ≫
      ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := Y.complex) k (n + 1)) := by
    have hd : L.d (n + 2) (n + 1) = (eY (n + 2)).hom ≫ ModuleCat.ofHom
        (OrderedSimplicialChain.boundary (K := Y.complex) k (n + 1)) ≫
          (eY (n + 1)).inv :=
      orderedSimplicialChainComplex_d (K := Y.complex) k (n + 1)
    rw [hd, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₆ : ι ≫ φ.f (n + 1) ≫ (eY (n + 1)).hom = j ≫ ModuleCat.ofHom
      (OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) k f (n + 1)) := by
    have hm : φ.f (n + 1) = (eX (n + 1)).hom ≫ ModuleCat.ofHom
        (OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) k f (n + 1)) ≫
          (eY (n + 1)).inv := chains_map k (n + 1) f
    rw [hm]
    simp only [ι, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have h₇ := congrArg (eY (n + 1)).hom.hom h₃
  exact ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₅) y).symm.trans h₇).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₆) z)

/-- **Cycles and dual cocycles bound the rank of a map in homology.** If there are cycles `zⱼ` of
`X` and alternating cocycles `Fᵢ` of `Y` with `Fᵢ (f (zⱼ)) = δᵢⱼ`, for `i` and `j` in a finite set
`ι`, then the rank of `H(X) → H(Y)` is at least the number of elements of `ι`. -/
theorem card_le_finrank_range_homology_map {X Y : SimplicialComplexCat.{u}} [Finite X.carrier]
    (f : X ⟶ Y) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → OrderedSimplicialChain X.complex k (n + 1))
    (hz : ∀ i, OrderedSimplicialChain.boundary k n (z i) = 0)
    (F : ι → (Fin (n + 2) → Y.carrier) → k) (hF : ∀ i, IsAlternating (F i))
    (hδ : ∀ i, ∀ w : Fin (n + 3) → Y.carrier, Function.Injective w →
      Finset.univ.image w ∈ Y.complex →
        ∑ j : Fin (n + 3), (-1 : k) ^ (j : ℕ) * F i (w ∘ j.succAbove) = 0)
    (h : ∀ i j, cochainPairing (F i)
      (OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) k f (n + 1) (z j)) =
        if i = j then 1 else 0) :
    Fintype.card ι ≤ Module.finrank k (LinearMap.range ((homology k (n + 1)).map f).hom) := by
  let T := OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) k f (n + 1)
  have key (a : ι → k) (i : ι) : cochainPairing (F i) (T (∑ j, a j • z j)) = a i := by
    simp only [map_sum, map_smul, T, h, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hli : LinearIndependent k z := Fintype.linearIndependent_iff.2 fun a ha i => by
    rw [← key a i, ha, map_zero, map_zero]
  rw [← finrank_span_eq_card hli]
  refine finrank_le_finrank_range_homology_map f n _ (fun x hx => ?_) fun x hx y hy => ?_
  · have : Submodule.span k (Set.range z) ≤
        LinearMap.ker (OrderedSimplicialChain.boundary (K := X.complex) k n) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hz)
    exact this hx
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
    have h₀ : a = 0 := funext fun i => by
      rw [← key a i, ← hy, (hF i).cochainPairing_boundary (hδ i), Pi.zero_apply]
    simp [h₀]

end SimplicialComplexCat

end TopComb

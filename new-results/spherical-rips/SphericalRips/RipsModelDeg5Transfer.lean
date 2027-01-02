import SphericalRips.RipsAttHomBundle
import TauCeti.AlgebraicTopology.Singular.Transfer.Degree

/-!
# The transfer of a finite quotient covering of pairs

Let a finite group `H` act on a space `E` so that `p : E → B` is a quotient covering map
(`IsQuotientCoveringMap p H`), and let `S ⊆ B`. The transfer of the covering sends a singular
simplex of `B` to the sum of its lifts to `E` (`IsCoveringMap.singularTransfer`). The lifts of a
simplex lying in `S` lie in `p⁻¹ S`, so the transfer descends to the relative chains,

`τ : C(B, S) → C(E, p⁻¹ S)`   (`SphericalRips.ModelDeg5.relTransfer`),

and on relative chains, hence on relative homology,

* `p_* ∘ τ = |H| • id` (`SphericalRips.ModelDeg5.relTransfer_comp_cover`,
  `SphericalRips.ModelDeg5.cover_relTransferH`);
* `τ ∘ p_* = ∑_{h ∈ H} h_*` (`SphericalRips.ModelDeg5.cover_comp_relTransfer`,
  `SphericalRips.ModelDeg5.relTransferH_cover`).

This is applied to the covering `SO(3) × (P, ∂P) → SO(3) ×_{C₅} (P, ∂P)`. The manuscript's proof
of Proposition `prop:Wpmodels` uses the Thom isomorphism and `H₁(SO(3)/C₅) = C₁₀` at this point;
this package uses the transfer of pairs in their place.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti TauCeti.TopCat Simplicial

namespace SphericalRips.ModelDeg5

open SphericalRips.AttHom

variable {H : Type} [Group H] {E : _root_.TopCat.{0}} [MulAction H E]
  {B : _root_.TopCat.{0}} (p : E ⟶ B) (hp : IsQuotientCoveringMap p H) (S : Set B) [Finite H]

/-- The transfer `C(B) → C(E)` of the covering: a simplex goes to the sum of its lifts. -/
abbrev absTransfer :
    (_root_.TopCat.toSSet.obj B).chainComplex Rz ⟶ (_root_.TopCat.toSSet.obj E).chainComplex Rz :=
  hp.isCoveringMap.singularTransfer hp.finite_fiber Rz

/-- The inclusion of a subspace. -/
abbrev inc {X : _root_.TopCat.{0}} (A : Set X) : _root_.TopCat.of A ⟶ X :=
  _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The chains of a subspace die in the relative chains. -/
theorem inc_π {X : _root_.TopCat.{0}} (A : Set X) :
    SSet.chainComplexMap (_root_.TopCat.toSSet.map (inc A)) Rz ≫
      (TopPair.ofSubset A).singularChainComplexπ Rz = 0 :=
  (TopPair.ofSubset A).chainComplexMap_comp_singularChainComplexπ Rz

/-- A lift of a singular simplex of `S` is a singular simplex of `p⁻¹ S`. -/
theorem exists_sub_lift {n : ℕ} (σ : Simp (_root_.TopCat.of S) n) (τ : Simp E n)
    (hτ : (_root_.TopCat.toSSet.map p).app _ τ = (_root_.TopCat.toSSet.map (inc S)).app _ σ) :
    ∃ τ' : Simp (_root_.TopCat.of (p ⁻¹' S)) n,
      (_root_.TopCat.toSSet.map (inc (p ⁻¹' S))).app _ τ' = τ := by
  have hin : ∀ x, simplexMap τ x ∈ p ⁻¹' S := by
    intro x
    have h := congrArg (fun s ↦ simplexMap s x) hτ
    simp only [simplexMap_app, ContinuousMap.comp_apply] at h
    change p (simplexMap τ x) ∈ S
    rw [h]
    exact (simplexMap σ x).2
  obtain ⟨τ', hτ'⟩ := simplexMap_surjective (X := _root_.TopCat.of (p ⁻¹' S))
    (n := Opposite.op ⦋n⦌)
    ⟨fun x ↦ ⟨simplexMap τ x, hin x⟩, (simplexMap τ).continuous.subtype_mk _⟩
  refine ⟨τ', simplexMap_injective ?_⟩
  rw [simplexMap_app, hτ']
  rfl

/-- The quotient map from absolute to relative chains. -/
abbrev piE {X : _root_.TopCat.{0}} (A : Set X) :
    (_root_.TopCat.toSSet.obj X).chainComplex Rz ⟶ (TopPair.ofSubset A).singularChainComplex Rz :=
  (TopPair.ofSubset A).singularChainComplexπ Rz
theorem inc_piE {X : _root_.TopCat.{0}} (A : Set X) :
    SSet.chainComplexMap (_root_.TopCat.toSSet.map (inc A)) Rz ≫ piE A = 0 :=
  (TopPair.ofSubset A).chainComplexMap_comp_singularChainComplexπ Rz

/-- The transfer of a chain of `S` is a chain of `p⁻¹ S`. -/
theorem absCond :
    SSet.chainComplexMap (_root_.TopCat.toSSet.map (inc S)) Rz ≫
        absTransfer p hp ≫ piE (p ⁻¹' S) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    HomologicalComplex.comp_f, IsCoveringMap.ιChainComplex_singularTransfer_f_assoc,
    Preadditive.sum_comp, HomologicalComplex.zero_f, comp_zero]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hτ
  obtain ⟨τ', rfl⟩ := exists_sub_lift p S σ τ hτ
  rw [← SSet.ι_chainComplexMap_f_assoc, ← HomologicalComplex.comp_f, inc_piE,
    HomologicalComplex.zero_f, comp_zero]

/-- **The relative transfer** `C(B, S) → C(E, p⁻¹ S)` of a finite quotient covering. -/
def relTransfer : (TopPair.ofSubset S).singularChainComplex Rz ⟶
    (TopPair.ofSubset (p ⁻¹' S)).singularChainComplex Rz :=
  Cofork.IsColimit.desc
    (TopPair.isColimitCokernelCoforkSingularChainComplex (TopPair.ofSubset S) Rz)
    (absTransfer p hp ≫ piE (p ⁻¹' S)) (by rw [zero_comp]; exact absCond p hp S)

/-- The relative transfer is induced by the absolute one. -/
@[reassoc]
theorem π_relTransfer :
    piE S ≫ relTransfer p hp S = absTransfer p hp ≫ piE (p ⁻¹' S) :=
  Cofork.IsColimit.π_desc'
    (TopPair.isColimitCokernelCoforkSingularChainComplex (TopPair.ofSubset S) Rz) _ _

omit [Finite H] in
include hp in
/-- Every fibre of a quotient covering map has as many points as the group. -/
theorem card_fiber (b : B) : Nat.card (p ⁻¹' {b}) = Nat.card H := by
  obtain ⟨e, rfl⟩ := hp.toIsQuotientMap.surjective b
  exact Nat.card_congr (hp.fiberEquivGroup ⟨e, rfl⟩)

/-- The quotient to relative chains is natural for the covering map. -/
theorem piE_cover :
    SSet.chainComplexMap (_root_.TopCat.toSSet.map p) Rz ≫ piE S =
      piE (p ⁻¹' S) ≫ coverChainMap p S :=
  TopPair.singularChainComplexπ_pair_naturality (coverPairMap p S) Rz

instance epi_piE {X : _root_.TopCat.{0}} (A : Set X) : Epi (piE A) :=
  inferInstanceAs (Epi ((TopPair.ofSubset A).singularChainComplexπ Rz))

/-- **`p_* ∘ τ = |H| • id`** on relative chains. -/
theorem relTransfer_comp_cover :
    relTransfer p hp S ≫ coverChainMap p S = (Nat.card H) • 𝟙 _ := by
  rw [← cancel_epi (piE S), π_relTransfer_assoc, ← piE_cover, ← Category.assoc,
    IsCoveringMap.singularTransfer_comp_chainComplexMap hp.isCoveringMap hp.finite_fiber Rz
      (card_fiber p hp), Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
    Category.comp_id]

/-- The relative transfer on homology, `Hₙ(B, S) → Hₙ(E, p⁻¹ S)`. -/
abbrev relTransferH (n : ℕ) :
    Hr (TopPair.ofSubset S) n ⟶ Hr (TopPair.ofSubset (p ⁻¹' S)) n :=
  HomologicalComplex.homologyMap (relTransfer p hp S) n

/-- Homology commutes with finite sums of chain maps. -/
theorem homologyMap_sum' {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} {ι : Type} (s : Finset ι)
    (f : ι → (K ⟶ L)) (n : ℕ) :
    HomologicalComplex.homologyMap (∑ i ∈ s, f i) n =
      ∑ i ∈ s, HomologicalComplex.homologyMap (f i) n :=
  (HomologicalComplex.homologyFunctor _ _ n).map_sum f s

/-- Homology commutes with multiples of chain maps. -/
theorem homologyMap_nsmul' {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (k : ℕ) (f : K ⟶ L)
    (n : ℕ) :
    HomologicalComplex.homologyMap (k • f) n = k • HomologicalComplex.homologyMap f n :=
  (HomologicalComplex.homologyFunctor _ _ n).map_nsmul

/-- **`p_* ∘ τ = |H| • id`** on relative homology. -/
theorem cover_relTransferH (n : ℕ) (y : Hr (TopPair.ofSubset S) n) :
    TopPair.singularHomologyMap (coverPairMap p S) Rz n (relTransferH p hp S n y) =
      (Nat.card H) • y := by
  have h : relTransferH p hp S n ≫ TopPair.singularHomologyMap (coverPairMap p S) Rz n =
      (Nat.card H) • 𝟙 _ := by
    change HomologicalComplex.homologyMap (relTransfer p hp S) n ≫
      HomologicalComplex.homologyMap (coverChainMap p S) n = _
    rw [← HomologicalComplex.homologyMap_comp, relTransfer_comp_cover, homologyMap_nsmul',
      HomologicalComplex.homologyMap_id]
  have h' := congrArg (fun f ↦ f.hom y) h
  simpa using h'

variable [ContinuousConstSMul H E]

omit [Finite H] in
/-- The quotient to relative chains is natural for the deck transformations. -/
theorem piE_transl (h : H) :
    SSet.chainComplexMap (_root_.TopCat.toSSet.map (transl h)) Rz ≫ piE (p ⁻¹' S) =
      piE (p ⁻¹' S) ≫ (coverAction p hp S).act h :=
  TopPair.singularChainComplexπ_pair_naturality (translPairMap p hp S h) Rz

/-- **`τ ∘ p_* = ∑_{h ∈ H} h_*`** on relative chains. -/
theorem cover_comp_relTransfer [Fintype H] :
    coverChainMap p S ≫ relTransfer p hp S = ∑ h : H, (coverAction p hp S).act h := by
  rw [← cancel_epi (piE (p ⁻¹' S)), ← Category.assoc, ← piE_cover, Category.assoc,
    π_relTransfer, ← Category.assoc,
    IsQuotientCoveringMap.chainComplexMap_comp_singularTransfer hp Rz, Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun h _ ↦ piE_transl p hp S h

/-- **`τ ∘ p_* = ∑_{h ∈ H} h_*`** on relative homology. -/
theorem relTransferH_cover [Fintype H] (n : ℕ) (x : Hr (TopPair.ofSubset (p ⁻¹' S)) n) :
    relTransferH p hp S n (TopPair.singularHomologyMap (coverPairMap p S) Rz n x) =
      ∑ h : H, TopPair.singularHomologyMap (translPairMap p hp S h) Rz n x := by
  have h : TopPair.singularHomologyMap (coverPairMap p S) Rz n ≫ relTransferH p hp S n =
      ∑ h : H, TopPair.singularHomologyMap (translPairMap p hp S h) Rz n := by
    change HomologicalComplex.homologyMap (coverChainMap p S) n ≫
      HomologicalComplex.homologyMap (relTransfer p hp S) n = _
    rw [← HomologicalComplex.homologyMap_comp, cover_comp_relTransfer, homologyMap_sum']
    rfl
  have h' := congrArg (fun f ↦ f.hom x) h
  simpa using h'

omit [Finite H] in
/-- A deck transformation acts invertibly on relative homology: `(h⁻¹)_* ∘ h_* = id`. -/
theorem transl_inv_apply (h : H) (n : ℕ) (x : Hr (TopPair.ofSubset (p ⁻¹' S)) n) :
    TopPair.singularHomologyMap (translPairMap p hp S h⁻¹) Rz n
      (TopPair.singularHomologyMap (translPairMap p hp S h) Rz n x) = x := by
  have e : (coverAction p hp S).act h ≫ (coverAction p hp S).act h⁻¹ = 𝟙 _ := by
    rw [← ChainAction.act_mul, inv_mul_cancel, ChainAction.act_one]
  have e' : TopPair.singularHomologyMap (translPairMap p hp S h) Rz n ≫
      TopPair.singularHomologyMap (translPairMap p hp S h⁻¹) Rz n = 𝟙 _ := by
    change HomologicalComplex.homologyMap ((coverAction p hp S).act h) n ≫
      HomologicalComplex.homologyMap ((coverAction p hp S).act h⁻¹) n = _
    rw [← HomologicalComplex.homologyMap_comp, e, HomologicalComplex.homologyMap_id]
  have := congrArg (fun f ↦ f.hom x) e'
  simpa using this

omit [Finite H] in
/-- A deck transformation acts injectively on relative homology. -/
theorem transl_injective (h : H) (n : ℕ) :
    Function.Injective (TopPair.singularHomologyMap (translPairMap p hp S h) Rz n) :=
  fun x y hxy ↦ by
    rw [← transl_inv_apply p hp S h n x, hxy, transl_inv_apply]

end SphericalRips.ModelDeg5

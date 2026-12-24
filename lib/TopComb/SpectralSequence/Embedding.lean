module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TopComb.SpectralSequence.FilteredRanks

/-!
# Filtrations of complexes with degrees in `ℕ` and of chain complexes

Let `L` be a complex of modules whose shape embeds into the cochain complexes with degrees in `ℤ`,
for example a cochain complex with degrees in `ℕ` or a chain complex. Submodules `F^p L_i`,
decreasing in `p` and preserved by the differential, give a filtration of the extension of `L` by
zero (`TopComb.CochainFiltration.ofEmbedding`, `TopComb.CochainFiltration.ofNat`,
`TopComb.CochainFiltration.ofChainNat`), and thus a spectral sequence. This file expresses the first
page and the cohomology in terms of `L`.

* `TopComb.homologyExtendEquiv`: the homology of `L` and of its extension by zero.
* `TopComb.CochainFiltration.firstPageEquivOfEmbedding`: if `φ_i : F^p L_i → Q_i` are surjective
  homomorphisms that commute with the differentials, with kernels `F^{p+1} L_i`, then
  `E₁^{p,q} ≅ H_i(Q)`, where `p + q` is the degree of `L_i` in the extension. Likewise
  `TopComb.CochainFiltration.zerothPageEquivOfEmbedding`: `E₀^{p,q} ≅ Q_i`.
* `TopComb.finsum_negOnePow_extend_X` and `TopComb.finsum_negOnePow_extend_homology`: Euler
  characteristics.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module

universe v

namespace TopComb

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (e : c.Embedding (ComplexShape.up ℤ))

section Homology

variable (L : HomologicalComplex (ModuleCat.{v} R) c)

/-- The homology of a complex `L` in degree `i` and of its extension by zero in degree `e i`. -/
def homologyExtendEquiv {i : ι} {n : ℤ} (h : e.f i = n) :
    (L.extend e).homology n ≃ₗ[R] L.homology i :=
  (L.extendHomologyIso e h).toLinearEquiv

theorem subsingleton_extend_X {n : ℤ} (hn : ∀ i, e.f i ≠ n) : Subsingleton ((L.extend e).X n) :=
  ModuleCat.subsingleton_of_isZero (L.isZero_extend_X e n hn)

theorem subsingleton_extend_homology {n : ℤ} (hn : ∀ i, e.f i ≠ n) :
    Subsingleton ((L.extend e).homology n) :=
  have := subsingleton_extend_X e L hn
  SpectralSequence.subsingleton_homology (L.extend e) n

theorem finsum_eq_finsum_comp_embedding {g : ℤ → ℤ} (hg : ∀ n, (∀ i, e.f i ≠ n) → g n = 0) :
    ∑ᶠ n, g n = ∑ᶠ i, g (e.f i) := by
  rw [← finsum_mem_range e.injective_f, finsum_mem_def]
  refine finsum_congr fun n ↦ ?_
  by_cases hn : n ∈ Set.range e.f
  · rw [Set.indicator_of_mem hn]
  · rw [Set.indicator_of_notMem hn, hg n fun i hi ↦ hn ⟨i, hi⟩]

variable [Nontrivial R]

/-- The alternating sum of the ranks of the terms of the extension of `L` by zero. -/
theorem finsum_negOnePow_extend_X :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * finrank R ((L.extend e).X n) =
      ∑ᶠ i, ((e.f i).negOnePow : ℤ) * finrank R (L.X i) := by
  rw [finsum_eq_finsum_comp_embedding e fun n hn ↦ by
    have := subsingleton_extend_X e L hn
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]]
  exact finsum_congr fun i ↦ by rw [(CochainFiltration.extendEquiv e L rfl).finrank_eq]

/-- The alternating sum of the ranks of the homology of the extension of `L` by zero. -/
theorem finsum_negOnePow_extend_homology :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * finrank R ((L.extend e).homology n) =
      ∑ᶠ i, ((e.f i).negOnePow : ℤ) * finrank R (L.homology i) := by
  rw [finsum_eq_finsum_comp_embedding e fun n hn ↦ by
    have := subsingleton_extend_homology e L hn
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]]
  exact finsum_congr fun i ↦ by rw [(homologyExtendEquiv e L rfl).finrank_eq]

end Homology

namespace CochainFiltration

variable {L Q : HomologicalComplex (ModuleCat.{v} R) c}
  (S : ℤ → ∀ i, Submodule R (L.X i)) (hS : ∀ {p q : ℤ}, p ≤ q → ∀ i, S q i ≤ S p i)
  (hd : ∀ p i j (x : L.X i), x ∈ S p i → L.d i j x ∈ S p j)

section FirstPage

variable {S} {p : ℤ} (φ : ∀ i, S p i →ₗ[R] Q.X i)

/-- An element of `F^p` in degree `e i` of the extension by zero, as an element of `F^p L_i`. -/
def ofEmbeddingRestrict {i : ι} {n : ℤ} (h : e.f i = n) :
    (ofEmbedding (e := e) S hS hd).sub p n →ₗ[R] S p i :=
  ((extendEquiv e L h).symm.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _ fun x ↦ by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := (extendEquiv e L h).surjective x
    change (extendEquiv e L h).symm (extendEquiv e L h y) ∈ _
    rw [LinearEquiv.symm_apply_apply]
    exact (extendEquiv_mem_ofEmbedding S hS hd h y).1 hx

theorem extendEquiv_ofEmbeddingRestrict {i : ι} {n : ℤ} (h : e.f i = n)
    (x : (ofEmbedding (e := e) S hS hd).sub p n) :
    extendEquiv e L h (ofEmbeddingRestrict e hS hd h x).1 = x.1 :=
  (extendEquiv e L h).apply_symm_apply x.1

open Classical in
/-- The homomorphisms `φ_i : F^p L_i → Q_i` on the extensions by zero. -/
def ofEmbeddingMapF (n : ℤ) :
    (ofEmbedding (e := e) S hS hd).sub p n →ₗ[R] (Q.extend e).X n :=
  if h : ∃ i, e.f i = n then
    (extendEquiv e Q h.choose_spec).toLinearMap ∘ₗ φ h.choose ∘ₗ
      ofEmbeddingRestrict e hS hd h.choose_spec
  else 0

theorem ofEmbeddingMapF_eq {i : ι} {n : ℤ} (h : e.f i = n)
    (x : (ofEmbedding (e := e) S hS hd).sub p n) :
    ofEmbeddingMapF e hS hd φ n x =
      extendEquiv e Q h (φ i (ofEmbeddingRestrict e hS hd h x)) := by
  have h' : ∃ i, e.f i = n := ⟨i, h⟩
  have key : ∀ j (hj : e.f j = n), extendEquiv e Q hj (φ j (ofEmbeddingRestrict e hS hd hj x)) =
      extendEquiv e Q h (φ i (ofEmbeddingRestrict e hS hd h x)) := by
    intro j hj
    obtain rfl := e.injective_f (hj.trans h.symm)
    rfl
  rw [ofEmbeddingMapF, dite_eq_left h']
  exact key _ h'.choose_spec

variable (hφ : ∀ i j (x : S p i), Q.d i j (φ i x) = φ j ⟨L.d i j x.1, hd p i j x.1 x.2⟩)

include hφ in
theorem d_ofEmbeddingMapF (n m : ℤ) (x : (ofEmbedding (e := e) S hS hd).sub p n) :
    (Q.extend e).d n m (ofEmbeddingMapF e hS hd φ n x) = ofEmbeddingMapF e hS hd φ m
      ⟨(L.extend e).d n m x.1, (ofEmbedding (e := e) S hS hd).d_mem p n m x.2⟩ := by
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    by_cases hm : ∃ j, e.f j = m
    · obtain ⟨j, hj⟩ := hm
      rw [ofEmbeddingMapF_eq e hS hd φ hi, ofEmbeddingMapF_eq e hS hd φ hj, d_extendEquiv, hφ]
      refine congrArg (fun y ↦ extendEquiv e Q hj (φ j y)) (Subtype.ext ?_)
      refine (extendEquiv e L hj).injective ?_
      rw [extendEquiv_ofEmbeddingRestrict, ← d_extendEquiv e L hi hj,
        extendEquiv_ofEmbeddingRestrict]
    · have := subsingleton_extend_X e Q fun j hj ↦ hm ⟨j, hj⟩
      exact Subsingleton.elim _ _
  · have := subsingleton_extend_X e L fun j hj ↦ hn ⟨j, hj⟩
    obtain rfl : x = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [map_zero, map_zero]
    exact (map_zero (ofEmbeddingMapF e hS hd φ m)).symm.trans
      (congrArg _ (Subtype.ext (map_zero ((L.extend e).d n m).hom).symm))

/-- The map of complexes `F^p → Q` given by homomorphisms `φ_i : F^p L_i → Q_i`. -/
def ofEmbeddingMap : (ofEmbedding (e := e) S hS hd).piece p ⟶ Q.extend e where
  f n := ModuleCat.ofHom (ofEmbeddingMapF e hS hd φ n)
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ d_ofEmbeddingMapF e hS hd φ hφ n m x)

variable (hs : ∀ i, Function.Surjective (φ i)) (hk : ∀ i x, φ i x = 0 ↔ x.1 ∈ S (p + 1) i)

include hs in
theorem surjective_ofEmbeddingMap (n : ℤ) :
    Function.Surjective ((ofEmbeddingMap e hS hd φ hφ).f n) := by
  intro y
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    obtain ⟨y, rfl⟩ := (extendEquiv e Q hi).surjective y
    obtain ⟨x, rfl⟩ := hs i y
    refine ⟨⟨extendEquiv e L hi x.1, (extendEquiv_mem_ofEmbedding S hS hd hi x.1).2 x.2⟩, ?_⟩
    refine (ofEmbeddingMapF_eq e hS hd φ hi _).trans ?_
    refine congrArg (fun y ↦ extendEquiv e Q hi (φ i y)) (Subtype.ext ?_)
    exact (extendEquiv e L hi).symm_apply_apply x.1
  · have := subsingleton_extend_X e Q fun j hj ↦ hn ⟨j, hj⟩
    exact ⟨0, Subsingleton.elim _ _⟩

include hk in
theorem ofEmbeddingMap_eq_zero_iff (n : ℤ) (x : (ofEmbedding (e := e) S hS hd).sub p n) :
    (ofEmbeddingMap e hS hd φ hφ).f n x = 0 ↔
      x.1 ∈ (ofEmbedding (e := e) S hS hd).sub (p + 1) n := by
  change ofEmbeddingMapF e hS hd φ n x = 0 ↔ _
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    rw [ofEmbeddingMapF_eq e hS hd φ hi, LinearEquiv.map_eq_zero_iff, hk,
      ← extendEquiv_mem_ofEmbedding S hS hd hi, extendEquiv_ofEmbeddingRestrict]
  · have := subsingleton_extend_X e L fun j hj ↦ hn ⟨j, hj⟩
    rw [show x = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero]
    exact iff_of_true rfl (zero_mem _)

/-- **The first page for complexes with other degrees.** Let `φ_i : F^p L_i → Q_i` be surjective
homomorphisms with kernels `F^{p+1} L_i` that commute with the differentials. Then
`E₁^{p,q} ≅ H_i(Q)`, where `p + q` is the degree of `L_i` in the extension of `L` by zero. -/
def firstPageEquivOfEmbedding {q : ℤ} {i : ι} (hn : p + q = e.f i) :
    ((ofEmbedding (e := e) S hS hd).spectralSequence.page 1).X (p, q) ≃ₗ[R] Q.homology i :=
  firstPageEquivOfSurjective (ofEmbeddingMap e hS hd φ hφ)
    (surjective_ofEmbeddingMap e hS hd φ hφ hs) (ofEmbeddingMap_eq_zero_iff e hS hd φ hφ hk) hn ≪≫ₗ
      homologyExtendEquiv e Q rfl

/-- **The page `E₀` for complexes with other degrees.** For surjective homomorphisms
`φ_i : F^p L_i → Q_i` with kernels `F^{p+1} L_i` that commute with the differentials,
`E₀^{p,q} ≅ Q_i`, where `p + q` is the degree of `L_i` in the extension of `L` by zero. -/
def zerothPageEquivOfEmbedding {q : ℤ} {i : ι} (hn : p + q = e.f i) :
    ((ofEmbedding (e := e) S hS hd).spectralSequence.page 0).X (p, q) ≃ₗ[R] Q.X i :=
  (zerothPageEquiv _ hn).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ (LinearMap.ker ((ofEmbeddingMap e hS hd φ hφ).f (e.f i)).hom)
      (Submodule.ext fun x ↦ (ofEmbeddingMap_eq_zero_iff e hS hd φ hφ hk (e.f i) x).symm)) ≪≫ₗ
      LinearMap.quotKerEquivOfSurjective _ (surjective_ofEmbeddingMap e hS hd φ hφ hs (e.f i)) ≪≫ₗ
        (extendEquiv e Q rfl).symm

end FirstPage

end CochainFiltration

end TopComb

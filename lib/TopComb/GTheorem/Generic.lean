module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Derivation.Localization
public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.GTheorem.Anisotropy
public import TopComb.LocalHomology.GorensteinStar
public import TopComb.Rigidity.Pseudomanifold

/-!
# The generic Artinian reduction of a Gorenstein* complex in characteristic two

Let `k` be a field of characteristic two and `L` a complex of dimension `d` on the finite set `ι`
that is Gorenstein* over `k`, for instance a triangulated sphere. Let `K` be the field of rational
functions over `k` in the variables `a_{i,v}`, for `i ≤ d + 1` and `v ∈ ι`. The rows `i ≤ d` give
the generic linear system of parameters `Θ`, and the last row gives a generic linear form `ℓ`.

* `TopComb.GTheorem.GenericField`, `TopComb.GTheorem.genericMatrix`, `TopComb.GTheorem.genericRow`:
  the field `K`, the matrix `Θ` and the coefficients of `ℓ`.
* `TopComb.GTheorem.isFacetSystem_genericMatrix`: the generic linear forms and the vector
  `(1, 0, …, 0)` satisfy the assumptions for the degree map.
* `TopComb.GTheorem.finrank_gradedPiece_genericMatrix`: `h_i` is the dimension of the part of degree
  `i` of the reduction `H = K[L] / (Θ)`.
* `TopComb.GTheorem.exists_degreeMap_ne_zero_of_isGorensteinStar`: Poincaré duality for `H`.
* `TopComb.GTheorem.sq_ne_zero_of_isGorensteinStar`: **the anisotropy theorem** of S. Papadakis and
  V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*, arXiv:2012.09815: if
  `u ≠ 0` is an element of `H` of degree `i ≤ (d + 1) / 2`, then `u ^ 2 ≠ 0`.
* `TopComb.GTheorem.genericForm_pow_mul_ne_zero_of_isGorensteinStar`: **the strong Lefschetz
  property**: multiplication by `ℓ ^ (d + 1 - 2 i)` is injective on `H_i`, for `i ≤ (d + 1) / 2`.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing Module

namespace TopComb.GTheorem

universe u v

section Field

/-- The derivations of a field, with the canonical structure of an algebra over the integers. -/
abbrev FieldDerivation (K : Type*) [Field K] : Type _ := Derivation ℤ K K

theorem FieldDerivation.map_ite {K : Type*} [Field K] (D : FieldDerivation K) (p : Prop)
    [Decidable p] : D (if p then 1 else 0) = 0 := by
  split_ifs
  · exact D.map_one_eq_zero
  · exact map_zero D

/-- The extension of a derivation of a domain to its field of fractions. -/
noncomputable def fractionDeriv {R A : Type*} (K : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra A K] [IsFractionRing A K] (D : Derivation R A A) : FieldDerivation K :=
  Derivation.extendOfIsLocalization (nonZeroDivisors A)
    ((Algebra.linearMap A K).compDer (D.restrictScalars ℤ))

theorem fractionDeriv_algebraMap {R A : Type*} (K : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra A K] [IsFractionRing A K] (D : Derivation R A A) (a : A) :
    fractionDeriv K D (algebraMap A K a) = algebraMap A K (D a) :=
  Derivation.extendOfIsLocalization_algebraMap _ _ a

variable (k : Type u) [Field k] (ι : Type v) (n : ℕ)

/-- The field of rational functions over `k` in the variables `a_{i,v}` for `i ≤ n` and `v ∈ ι`. -/
abbrev GenericField : Type (max u v) := FractionRing (MvPolynomial (Fin (n + 1) × ι) k)

/-- The matrix of the variables `a_{i,v}` for `i < n`. -/
noncomputable def genericMatrix : Matrix (Fin n) ι (GenericField k ι n) := fun i v =>
  algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _ (X (i.castSucc, v))

/-- The variables `a_{n,v}`. -/
noncomputable def genericRow : ι → GenericField k ι n := fun v =>
  algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _ (X (Fin.last n, v))

/-- The vector `(1, 0, …, 0)`. -/
def firstUnitVector (K : Type*) [Field K] (n : ℕ) : Fin n → K :=
  fun i => if (i : ℕ) = 0 then 1 else 0

/-- The derivative with respect to one of the variables. -/
noncomputable def genericDeriv (a : Fin (n + 1) × ι) :
    FieldDerivation (GenericField k ι n) :=
  fractionDeriv _ (pderiv (R := k) a)

variable {k ι n}

theorem genericDeriv_algebraMap (a : Fin (n + 1) × ι) (p : MvPolynomial (Fin (n + 1) × ι) k) :
    genericDeriv k ι n a (algebraMap _ (GenericField k ι n) p) =
      algebraMap _ (GenericField k ι n) (pderiv a p) :=
  fractionDeriv_algebraMap _ _ p

theorem genericDeriv_X [DecidableEq ι] (a b : Fin (n + 1) × ι) :
    genericDeriv k ι n a (algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _ (X b)) =
      if b = a then 1 else 0 := by
  rw [genericDeriv_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem genericDeriv_firstUnitVector (a : Fin (n + 1) × ι) (i : Fin n) :
    genericDeriv k ι n a (firstUnitVector _ n i) = 0 :=
  FieldDerivation.map_ite _ _

instance [CharP k 2] : CharP (GenericField k ι n) 2 :=
  charP_of_injective_algebraMap (algebraMap k (GenericField k ι n)).injective 2

theorem genericDeriv_genericMatrix [DecidableEq ι] (j : Fin n) (w : ι) (i : Fin n) (v : ι) :
    genericDeriv k ι n (j.castSucc, w) (genericMatrix k ι n i v) =
      if i = j ∧ v = w then 1 else 0 :=
  (genericDeriv_X _ _).trans (if_congr (by
    rw [Prod.mk.injEq, (Fin.castSucc_injective n).eq_iff]) rfl rfl)

theorem genericDeriv_last_genericMatrix (w : ι) (i : Fin n) (v : ι) :
    genericDeriv k ι n (Fin.last n, w) (genericMatrix k ι n i v) = 0 := by
  classical
  exact (genericDeriv_X _ _).trans (ite_eq_right fun h =>
    (Fin.castSucc_lt_last i).ne (congrArg Prod.fst h))

theorem genericDeriv_genericRow [DecidableEq ι] (w v : ι) :
    genericDeriv k ι n (Fin.last n, w) (genericRow k ι n v) = if v = w then 1 else 0 :=
  (genericDeriv_X _ _).trans (if_congr (by
    rw [Prod.mk.injEq, eq_self_iff_true, true_and]) rfl rfl)

/-- A minor of the generic matrix, possibly with one column replaced by the unit vector, is not zero
if there is a specialization for which it is not zero. -/
theorem det_ne_zero_of_eval {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) × ι) k)}
    (y : Fin (n + 1) × ι → k) (h : (A.map (eval y)).det ≠ 0) :
    (A.map (algebraMap _ (GenericField k ι n))).det ≠ 0 := by
  have h1 : (A.map (algebraMap _ (GenericField k ι n))).det =
      algebraMap _ (GenericField k ι n) A.det :=
    (RingHom.map_det _ A).symm
  rw [h1, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  intro h0
  have h2 : (A.map (eval y)).det = eval y A.det := (RingHom.map_det _ A).symm
  rw [h2, h0, map_zero] at h
  exact h rfl

theorem det_genericMatrix_ne_zero {g : Fin n → ι} (hg : Function.Injective g) :
    (facetMatrix (genericMatrix k ι n) g).det ≠ 0 := by
  refine det_ne_zero_of_eval (A := Matrix.of fun i a => X (i.castSucc, g a))
    (fun p => Function.extend g (fun a => if p.1 = Fin.castSucc a then 1 else 0) 0 p.2) ?_
  convert one_ne_zero (α := k)
  convert Matrix.det_one (n := Fin n) (R := k)
  ext i a
  rw [Matrix.map_apply, Matrix.of_apply, eval_X, hg.extend_apply, Matrix.one_apply]
  exact if_congr (Fin.castSucc_injective n).eq_iff rfl rfl

variable [DecidableEq ι]

theorem facetPoint_genericMatrix_ne_zero {g : Fin n → ι} (hg : Function.Injective g) (a : Fin n) :
    facetPoint (genericMatrix k ι n) (firstUnitVector _ n) g (g a) ≠ 0 := by
  have hdet := det_genericMatrix_ne_zero (k := k) hg
  have hn : 0 < n := a.pos
  intro h0
  have h1 : (Matrix.updateCol (facetMatrix (genericMatrix k ι n) g) a (firstUnitVector _ n)).det =
      0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rw [facetPoint_apply hg, Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hdet)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) × ι) k) := fun i b =>
    if b = a then (if (i : ℕ) = 0 then 1 else 0) else X (i.castSucc, g b)
  have hA : A.map (algebraMap _ (GenericField k ι n)) =
      Matrix.updateCol (facetMatrix (genericMatrix k ι n) g) a (firstUnitVector _ n) := by
    ext i b
    rw [Matrix.map_apply, Matrix.updateCol_apply]
    dsimp only [A]
    split_ifs with h1 h2
    · rw [map_one, firstUnitVector, ite_eq_left h2]
    · rw [map_zero, firstUnitVector, ite_eq_right h2]
    · rfl
  refine det_ne_zero_of_eval (A := A) (fun p => Function.extend g
    (fun b => if p.1 = Fin.castSucc (Equiv.swap a ⟨0, hn⟩ b) then 1 else 0) 0 p.2) ?_ (hA ▸ h1)
  have h2 : A.map (eval fun p : Fin (n + 1) × ι => Function.extend g
      (fun b => if p.1 = Fin.castSucc (Equiv.swap a ⟨0, hn⟩ b) then 1 else 0) 0 p.2) =
      (1 : Matrix (Fin n) (Fin n) k).submatrix id (Equiv.swap a ⟨0, hn⟩) := by
    ext i b
    rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
    dsimp only [A]
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_left rfl, Equiv.swap_apply_left]
      by_cases hi : (i : ℕ) = 0
      · rw [ite_eq_left hi, ite_eq_left (Fin.ext hi), map_one]
      · rw [ite_eq_right hi, ite_eq_right fun h => hi (congrArg Fin.val h), map_zero]
    · rw [ite_eq_right hb, eval_X, hg.extend_apply]
      exact if_congr (Fin.castSucc_injective n).eq_iff rfl rfl
  rw [h2, Matrix.det_permute', Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap a ⟨0, hn⟩)) with hs | hs <;>
    rw [hs] <;> simp

end Field

/-! ### Facets of a pure complex -/

section Facets

variable {ι : Type v} (L : PreAbstractSimplicialComplex ι) (n : ℕ)

/-- The faces of `L` with `n` vertices. -/
abbrev Facets : Type v := {s : Finset ι // s ∈ L ∧ s.card = n}

noncomputable instance [Finite ι] : Fintype (Facets L n) := Fintype.ofFinite _

/-- A list of the vertices of a face with `n` vertices. -/
noncomputable def facetList (f : Facets L n) : Fin n → ι := fun a =>
  (f.1.equivFinOfCardEq f.2.2).symm a

variable {L n}

theorem facetList_injective (f : Facets L n) : Function.Injective (facetList L n f) :=
  Subtype.val_injective.comp (Equiv.injective _)

theorem image_facetList [DecidableEq ι] (f : Facets L n) :
    Finset.univ.image (facetList L n f) = f.1 := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact ((f.1.equivFinOfCardEq f.2.2).symm a).2
  · intro hv
    exact ⟨f.1.equivFinOfCardEq f.2.2 ⟨v, hv⟩, Finset.mem_univ _,
      congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩

theorem card_facets [Finite ι] (d : ℕ) : Fintype.card (Facets L (d + 1)) = L.faceCount d := by
  rw [faceCount_def, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

/-- The assumptions for the degree map hold for the facets of a pure complex in which every face of
codimension one lies in two facets. -/
theorem isFacetSystem_of_isPure [DecidableEq ι] [Fintype ι] {K : Type*} [Field K] {d : ℕ}
    (hpure : L.IsPure d) (hne : L ≠ ⊥)
    (hridge : ∀ σ ∈ augFaces L, σ.card = d → {τ | τ ∈ L ∧ σ ⊆ τ ∧ τ.card = d + 1}.ncard = 2)
    {Θ : Matrix (Fin (d + 1)) ι K} {t : Fin (d + 1) → K}
    (hΘ : ∀ g : Fin (d + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
    (ht : ∀ g : Fin (d + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0) :
    IsFacetSystem L Θ t (facetList L (d + 1)) where
  injective := facetList_injective
  image_injective f f' h := by
    dsimp only at h
    rw [image_facetList, image_facetList] at h
    exact Subtype.ext h
  mem_augFaces_iff σ := by
    simp only [image_facetList]
    constructor
    · rintro (rfl | hσ)
      · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
        obtain ⟨τ, hτ, -, hc⟩ := isPure_iff.mp hpure s hs
        exact ⟨⟨τ, hτ, hc⟩, Finset.empty_subset _⟩
      · obtain ⟨τ, hτ, hs, hc⟩ := isPure_iff.mp hpure σ hσ
        exact ⟨⟨τ, hτ, hc⟩, hs⟩
    · rintro ⟨f, hf⟩
      exact augFaces_down _ (.inr f.2.1) _ hf
  card_filter σ hσ hc := by
    classical
    rw [← hridge σ hσ (Nat.succ_injective hc), ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _
        (Subtype.val_injective (p := fun s => s ∈ L ∧ s.card = d + 1))]
    congr 1
    ext τ
    simp only [image_facetList, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.2.1, hf, f.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨τ, h1, h3⟩, h2, rfl⟩
  det_ne_zero f := hΘ _ (facetList_injective f)
  facetPoint_ne_zero f := ht _ (facetList_injective f)

/-- Linear forms with nonzero minors restrict to a basis of the linear forms on each facet. -/
theorem spansFace_of_isPure {K : Type*} [Field K] {d : ℕ} (hpure : L.IsPure d)
    {Θ : Matrix (Fin (d + 1)) ι K}
    (hΘ : ∀ g : Fin (d + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0) :
    ∀ σ ∈ L, SpansFace Θ σ := by
  classical
  intro σ hσ
  obtain ⟨τ, hτ, hs, hc⟩ := isPure_iff.mp hpure σ hσ
  refine SpansFace.mono ?_ hs
  set g := facetList L (d + 1) ⟨τ, hτ, hc⟩ with hg
  have hgi : Function.Injective g := facetList_injective _
  refine spansFace_iff.mpr ⟨Matrix.of fun v i => facetInv Θ g v i, ?_⟩
  ext v w
  have hmem : ∀ v : τ, ∃ a, g a = v := fun v => by
    have : (v : ι) ∈ Finset.univ.image g := by rw [hg, image_facetList]; exact v.2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp this
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hmem v
  obtain ⟨b, hb⟩ := hmem w
  refine (Matrix.mul_apply).trans ?_
  have := sum_facetInv_mul hgi (hΘ g hgi) a b
  rw [ha, hb] at this
  refine this.trans ?_
  rw [Matrix.one_apply]
  exact if_congr (by rw [← hgi.eq_iff, ha, hb, Subtype.ext_iff]) rfl rfl

end Facets

/-! ### Gorenstein* complexes -/

section GorensteinStar

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- In a Gorenstein* complex each face of codimension one, including the empty face if the dimension
is zero, lies in two facets. -/
theorem ncard_facets_of_isGorensteinStar [Finite ι] (hL : IsGorensteinStar k L d) {σ : Finset ι}
    (hσ : σ ∈ augFaces L) (hc : σ.card = d) :
    {τ | τ ∈ L ∧ σ ⊆ τ ∧ τ.card = d + 1}.ncard = 2 := by
  rcases hσ with rfl | hσ
  · obtain rfl : 0 = d := hc
    have h1 : L.hNumber 1 1 = 1 := by
      have := hL.hNumber_sub_eq (Nat.zero_le _)
      rwa [Nat.sub_zero, Nat.zero_add, hNumber_zero] at this
    have h2 := sum_hNumber (K := L) (d := 1) le_rfl
    rw [Finset.sum_range_succ, Finset.sum_range_one, hNumber_zero, h1, faceCount_def] at h2
    simp only [Finset.empty_subset, true_and]
    exact_mod_cast h2.symm
  · have h := Rigidity.encard_incidentFacets_of_isEulerianSphere
      (isGorensteinStar_iff.mp hL).2.2 hσ hc
    rw [incidentFacets_def] at h
    rw [Set.ncard, h]
    rfl

variable [Fintype ι]

omit [Fintype ι] in
theorem isCohenMacaulay_genericField (hL : IsGorensteinStar k L d) (n : ℕ) :
    IsCohenMacaulay (GenericField k ι n) L :=
  hL.isCohenMacaulay.ringHom (algebraMap k (GenericField k ι n))

/-- The generic linear forms and the vector `(1, 0, …, 0)` satisfy the assumptions for the degree
map. -/
theorem isFacetSystem_genericMatrix (hL : IsGorensteinStar k L d) :
    IsFacetSystem L (genericMatrix k ι (d + 1)) (firstUnitVector _ (d + 1))
      (facetList L (d + 1)) :=
  isFacetSystem_of_isPure hL.isPure hL.ne_bot
    (fun _ hσ hc => ncard_facets_of_isGorensteinStar hL hσ hc)
    (fun _ hg => det_genericMatrix_ne_zero hg) fun _ hg => facetPoint_genericMatrix_ne_zero hg

/-- **The dimensions of the graded pieces of the generic reduction** are the `h`-numbers. -/
theorem finrank_gradedPiece_genericMatrix (hL : IsGorensteinStar k L d) (i : ℕ) :
    (finrank (GenericField k ι (d + 1)) (gradedPiece L (genericMatrix k ι (d + 1)) i) : ℤ) =
      L.hNumber (d + 1) i :=
  finrank_gradedPiece_of_spansFace (isCohenMacaulay_genericField hL _) hL.isPure hL.ne_bot
    (spansFace_of_isPure hL.isPure fun _ hg => det_genericMatrix_ne_zero hg) i

theorem sum_finrank_gradedPiece_genericMatrix (hL : IsGorensteinStar k L d) :
    ∑ i ∈ Finset.range (d + 1 + 1), finrank (GenericField k ι (d + 1))
      (gradedPiece L (genericMatrix k ι (d + 1)) i) = Fintype.card (Facets L (d + 1)) := by
  have h := sum_hNumber (K := L) (d := d + 1) (Nat.succ_le_succ (Nat.zero_le d))
  rw [card_facets]
  simp only [← finrank_gradedPiece_genericMatrix hL] at h
  exact_mod_cast h

theorem finrank_gradedPiece_genericMatrix_sub (hL : IsGorensteinStar k L d) (i : ℕ)
    (hi : i ≤ d + 1) :
    finrank (GenericField k ι (d + 1)) (gradedPiece L (genericMatrix k ι (d + 1)) (d + 1 - i)) =
      finrank (GenericField k ι (d + 1)) (gradedPiece L (genericMatrix k ι (d + 1)) i) := by
  have h := hL.hNumber_sub_eq hi
  rw [← finrank_gradedPiece_genericMatrix hL, ← finrank_gradedPiece_genericMatrix hL] at h
  exact_mod_cast h

variable [CharP k 2]

/-- **Poincaré duality for the generic reduction** `H = K[L] / (Θ)` of a Gorenstein* complex `L` of
dimension `d` in characteristic two: for every homogeneous polynomial `p` of degree `i ≤ d + 1`
whose class in `H` is not zero there is a monomial of degree `d + 1 - i` such that the degree of the
product is not zero. -/
theorem exists_degreeMap_ne_zero_of_isGorensteinStar (hL : IsGorensteinStar k L d) {i : ℕ}
    (hi : i ≤ d + 1) {p : MvPolynomial ι (GenericField k ι (d + 1))} (hp : p.IsHomogeneous i)
    (h : reduction L (genericMatrix k ι (d + 1)) p ≠ 0) :
    ∃ m : ι →₀ ℕ, m.degree = d + 1 - i ∧ degreeMap (genericMatrix k ι (d + 1))
      (firstUnitVector _ (d + 1)) (facetList L (d + 1)) (p * monomial m 1) ≠ 0 :=
  (isFacetSystem_genericMatrix hL).exists_degreeMap_ne_zero
    (sum_finrank_gradedPiece_genericMatrix hL) (finrank_gradedPiece_genericMatrix_sub hL) hi hp h

/-- **The anisotropy theorem** (S. Papadakis and V. Petrotou, *The characteristic 2 anisotropicity
of simplicial spheres*, arXiv:2012.09815). Let `L` be a Gorenstein* complex of dimension `d` over a
field `k` of characteristic two, and let `H` be the reduction of its face ring by the generic linear
system of parameters, over the field of rational functions in its coefficients. If `u ≠ 0` is an
element of `H` of degree `i ≤ (d + 1) / 2`, then `u ^ 2 ≠ 0`. -/
theorem sq_ne_zero_of_isGorensteinStar (hL : IsGorensteinStar k L d) {i : ℕ} (hi : 2 * i ≤ d + 1)
    {u : ParamQuotient L (genericMatrix k ι (d + 1))}
    (hu : u ∈ gradedPiece L (genericMatrix k ι (d + 1)) i) (h : u ≠ 0) : u ^ 2 ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hu
  exact (isFacetSystem_genericMatrix hL).reduction_sq_ne_zero
    (sum_finrank_gradedPiece_genericMatrix hL) (finrank_gradedPiece_genericMatrix_sub hL)
    (D := fun j w => genericDeriv k ι (d + 1) (j.castSucc, w))
    genericDeriv_genericMatrix
    (fun _ _ i => genericDeriv_firstUnitVector _ i) hi hp h

/-- **The strong Lefschetz property for the generic reduction** (K. Adiprasito, arXiv:1812.10454).
The proof in characteristic two by anisotropy is due to S. Papadakis and V. Petrotou,
arXiv:2012.09815; see also K. Adiprasito, S. Papadakis and V. Petrotou, arXiv:2101.07245, and K.
Karu and E. Xiao, arXiv:2204.07758. Let `L` be a Gorenstein* complex of dimension `d` over a field
of characteristic two, and `ℓ` the linear form with further variables as coefficients.
Multiplication by `ℓ ^ (d + 1 - 2 i)` is injective on the elements of degree `i` of the reduction,
for `i ≤ (d + 1) / 2`. As the dimensions in the degrees `i` and `d + 1 - i` are equal, it is an
isomorphism between the graded pieces. -/
theorem genericForm_pow_mul_ne_zero_of_isGorensteinStar (hL : IsGorensteinStar k L d) {i : ℕ}
    (hi : 2 * i ≤ d + 1) {u : ParamQuotient L (genericMatrix k ι (d + 1))}
    (hu : u ∈ gradedPiece L (genericMatrix k ι (d + 1)) i) (h : u ≠ 0) :
    reduction L _ (genericForm (genericRow k ι (d + 1))) ^ (d + 1 - 2 * i) * u ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hu
  have := (isFacetSystem_genericMatrix hL).reduction_genericForm_pow_mul_ne_zero
    (sum_finrank_gradedPiece_genericMatrix hL) (finrank_gradedPiece_genericMatrix_sub hL)
    (D := fun j w => genericDeriv k ι (d + 1) (j.castSucc, w))
    genericDeriv_genericMatrix
    (fun _ _ i => genericDeriv_firstUnitVector _ i) (c := genericRow k ι (d + 1))
    (E := fun u => genericDeriv k ι (d + 1) (Fin.last _, u))
    genericDeriv_genericRow genericDeriv_last_genericMatrix
    (fun _ i => genericDeriv_firstUnitVector _ i) hi hp h
  rwa [map_mul, map_pow] at this

/-- **The weak Lefschetz property** (K. Adiprasito, arXiv:1812.10454): multiplication by the generic
linear form is injective on the elements of degree `i` of the reduction, for `2 i < d + 1`. -/
theorem genericForm_mul_ne_zero_of_isGorensteinStar (hL : IsGorensteinStar k L d) {i : ℕ}
    (hi : 2 * i < d + 1) {u : ParamQuotient L (genericMatrix k ι (d + 1))}
    (hu : u ∈ gradedPiece L (genericMatrix k ι (d + 1)) i) (h : u ≠ 0) :
    reduction L _ (genericForm (genericRow k ι (d + 1))) * u ≠ 0 := by
  intro h0
  refine genericForm_pow_mul_ne_zero_of_isGorensteinStar hL hi.le hu h ?_
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (show d + 1 - 2 * i ≠ 0 by omega)
  rw [he, pow_succ, mul_assoc, h0, mul_zero]

end GorensteinStar

end TopComb.GTheorem

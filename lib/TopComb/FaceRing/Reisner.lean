module

public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
public import TopComb.CohenMacaulay.Purity
public import TopComb.FaceRing.KrullDim
public import TopComb.FaceRing.MonomialBasis
public import TopComb.FaceRing.ParameterSystem
public import TopComb.FaceRing.PartitionComplex

/-!
# Face rings of Cohen–Macaulay complexes

G. A. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. Math. 21 (1976), 30–49: if the
reduced homology of all links of a complex `K` with coefficients in a field `k` vanishes below the
top degree, the face ring `k[K]` is a Cohen–Macaulay ring. Here the conclusion is stated for explicit
sequences: `d + 1 = dim k[K]` linear forms that satisfy a condition on the faces are a regular
sequence on `k[K]`.

* `TopComb.FaceRing.SpansInitial`: the condition: for each face `σ`, the restrictions of the first
  `|σ|` forms to `σ` are a basis of the linear forms on `σ`.
* `TopComb.FaceRing.exists_spansInitial_of_infinite`: such forms exist over infinite fields.
* `TopComb.FaceRing.isRegular_paramMap_of_isCohenMacaulay`: **the forms are a regular sequence on the
  face ring of a Cohen–Macaulay complex** (the sufficiency in Reisner's theorem).
* `TopComb.FaceRing.finrank_gradedPiece_of_isCohenMacaulay`: the face ring modulo the forms has
  `h_i(K)` as the dimension of its part of degree `i` (R. P. Stanley).
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex RingTheory.Sequence TauCeti.GradedAlgebra

namespace TopComb.FaceRing

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type*} {d : ℕ} {K : PreAbstractSimplicialComplex ι}

/-! ### The condition on the linear forms -/

/-- For every face `σ`, the restrictions of the first `|σ|` linear forms to `σ` are a basis of the
linear forms on `σ`. -/
def SpansInitial {R : Type*} [CommRing R] (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι R) : Prop :=
  ∀ σ ∈ augFaces K, ∀ h : σ.card ≤ d, SpansFace (Θ.submatrix (Fin.castLE h) id) σ

/-- The forms `∑ v, t_v ^ i • x_v` satisfy the condition. -/
theorem spansInitial_powers {k : Type*} [Field k] {t : ι → k} (ht : Function.Injective t) :
    SpansInitial K (Matrix.of fun (i : Fin d) v => t v ^ (i : ℕ)) := fun _ _ _ =>
  spansFace_powers ht le_rfl

/-- Over an infinite field there are `d` linear forms such that for every face `σ` with at most `d`
vertices the first `|σ|` of them restrict to a basis of the linear forms on `σ`. -/
theorem exists_spansInitial_of_infinite [Finite ι] (k : Type*) [Field k] [Infinite k] (d : ℕ)
    (K : PreAbstractSimplicialComplex ι) : ∃ Θ : Matrix (Fin d) ι k, SpansInitial K Θ := by
  let e : ι ↪ k := (Finite.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding k))
  exact ⟨_, spansInitial_powers e.injective⟩

/-- If the faces have at most `d` vertices, the condition implies the criterion for linear systems of
parameters. -/
theorem SpansInitial.spansFace {R : Type*} [CommRing R] {Θ : Matrix (Fin d) ι R}
    (h : SpansInitial K Θ) {σ : Finset ι} (hσ : σ ∈ augFaces K) (hd : σ.card ≤ d) :
    SpansFace Θ σ := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp (h σ hσ hd)
  refine spansFace_iff.mpr ⟨Matrix.of fun v i => if hi : (i : ℕ) < σ.card then N v ⟨i, hi⟩ else 0, ?_⟩
  rw [← hN]
  ext v w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hd) (Fin.castLE_injective hd).injOn (by simp) ?_ ?_
  · intro i _ hi
    have : ¬ (i : ℕ) < σ.card := fun h => hi ⟨⟨i, h⟩, by simp, rfl⟩
    simp [this]
  · intro i _
    simp

/-! ### Regular sequences -/

variable [Fintype ι] {k : Type*} [Field k]

/-- **The sufficiency in Reisner's theorem**, for modules over the polynomial ring: let `K` be a pure
complex of dimension `d` that is Cohen–Macaulay over the field `k`. If for every face `σ` the first
`|σ|` of `d + 1` linear forms restrict to a basis of the linear forms on `σ`, the forms are a weakly
regular sequence on the face ring. -/
theorem isWeaklyRegular_formList_of_isCohenMacaulay [DecidableEq ι] (hK : IsCohenMacaulay k K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : SpansInitial K Θ) :
    IsWeaklyRegular (K.StanleyReisnerRing k) (formList Θ) := by
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  have hac := (isCohenMacaulay_iff_of_isPure hpure hne).mp hK
  have hd : ∀ σ ∈ augFaces K, σ.card ≤ d + 1 := by
    rintro σ (rfl | hσ)
    · exact Nat.zero_le _
    · exact hpure.card_le hσ
  have h := isWeaklyRegular_starIdeal (K := K) (k := k) (Θ := Θ) hd (fun σ hσ j hj => by
    have h1 := isAcyclicBelow_iff.mp (hac σ hσ) j hj
    have h2 : augFaces (link K σ) = linkFaces K σ ∅ := by
      ext τ
      rw [mem_augFaces_link hσ]
      change _ ↔ _ ∧ ∅ ∪ (τ ∪ σ) ∈ _
      rw [Finset.empty_union]
    rwa [h2] at h1) hΘ empty_mem_augFaces
  rwa [starIdeal_empty] at h

/-- **Face rings of Cohen–Macaulay complexes have regular sequences of linear forms** (G. A. Reisner,
1976). Let `K` be a pure complex of dimension `d` that is Cohen–Macaulay over the field `k`. If for
every face `σ` the first `|σ|` of the `d + 1` linear forms restrict to a basis of the linear forms on
`σ`, the forms are a regular sequence in the face ring `k[K]`, and its length is the Krull dimension
`d + 1` of `k[K]`. -/
theorem isRegular_paramMap_of_isCohenMacaulay [DecidableEq ι] (hK : IsCohenMacaulay k K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : SpansInitial K Θ) :
    IsRegular (K.StanleyReisnerRing k)
      ((List.finRange (d + 1)).map fun i => paramMap K Θ (X i)) := by
  have hl : (List.finRange (d + 1)).map (fun i => paramMap K Θ (X i)) =
      (formList Θ).map (algebraMap (MvPolynomial ι k) (K.StanleyReisnerRing k)) := by
    rw [formList, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    rw [paramMap_apply, aeval_X, stanleyReisnerMk_def]
    rfl
  refine ⟨?_, fun htop => ?_⟩
  · rw [hl, isWeaklyRegular_map_algebraMap_iff]
    exact isWeaklyRegular_formList_of_isCohenMacaulay hK hpure hne hΘ
  · -- The restriction to the empty face maps the linear forms to zero.
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
    have hle : Ideal.ofList ((List.finRange (d + 1)).map fun i => paramMap K Θ (X i)) ≤
        RingHom.ker (faceProj (K := K) k (Or.inl rfl : (∅ : Finset ι) = ∅ ∨ ∅ ∈ K)) := by
      rw [Ideal.ofList, Ideal.span_le]
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      rw [SetLike.mem_coe, RingHom.mem_ker, paramMap_apply, faceProj_mk,
        toFace_aeval_toMvPolynomial, aeval_X, Matrix.toMvPolynomial, Finset.univ_eq_empty,
        Finset.sum_empty]
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : K.StanleyReisnerRing k) ∈ _)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1

/-! ### The Hilbert function of the quotient -/

omit [Fintype ι] in
theorem isHomogeneous_stanleyReisnerIdeal :
    (stanleyReisnerIdeal k K.faceIdeal).IsHomogeneous (homogeneousSubmodule ι k) := by
  rw [MvPolynomial.stanleyReisnerIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨S, -, rfl⟩
  exact ⟨_, squarefreeMonomial_eq_monomial k S ▸ isHomogeneous_monomial _ rfl⟩

omit [Fintype ι] in
theorem quotientPiece_eq_facePiece (i : ℕ) :
    quotientPiece (homogeneousSubmodule ι k) (stanleyReisnerIdeal k K.faceIdeal) i =
      facePiece k K i := by
  rw [quotientPiece_def, facePiece, stanleyReisnerMk_def]

theorem finrank_gradedPiece_eq (Θ : Matrix (Fin d) ι k) (I : Ideal (K.StanleyReisnerRing k))
    (hI : paramIdeal K Θ = I) (i : ℕ) :
    Module.finrank k (gradedPiece K Θ i) =
      Module.finrank k (quotientPiece (facePiece k K) I i) := by
  subst hI
  rw [quotientPiece_def, facePiece, ← Submodule.map_comp]
  rfl

/-- If the linear forms are a weakly regular sequence in the face ring, the part of degree `i` of the
quotient has dimension `h_i(K)`. -/
theorem finrank_gradedPiece_of_isWeaklyRegular (hd : ∀ σ ∈ K, σ.card ≤ d)
    {Θ : Matrix (Fin d) ι k} (h : IsWeaklyRegular (K.StanleyReisnerRing k)
      ((List.finRange d).map fun i => paramMap K Θ (X i))) (i : ℕ) :
    (Module.finrank k (gradedPiece K Θ i) : ℤ) = K.hNumber d i := by
  let _ : GradedAlgebra (facePiece k K) := by
    have := gradedAlgebraQuotientPiece (homogeneousSubmodule ι k)
      (stanleyReisnerIdeal k K.faceIdeal) isHomogeneous_stanleyReisnerIdeal
    rwa [funext quotientPiece_eq_facePiece] at this
  have hfin : ∀ n, Module.Finite k (facePiece k K n) := fun n =>
    Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg _ _ n).map _)
  let fs : List (K.StanleyReisnerRing k × ℕ) :=
    (List.finRange d).map fun i => (paramMap K Θ (X i), 1)
  have hfs : fs.map Prod.fst = (List.finRange d).map fun i => paramMap K Θ (X i) := by
    rw [List.map_map]; rfl
  have key := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) (facePiece k K) fs (by
    intro p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    refine ⟨Θ.toMvPolynomial i, Matrix.toMvPolynomial_isHomogeneous Θ i, ?_⟩
    change _ = paramMap K Θ (X i)
    rw [paramMap_apply, aeval_X]
    rfl) (by rwa [hfs])
  have hprod : (fs.map fun p => (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      (1 - PowerSeries.X) ^ d := by
    rw [List.map_map]
    simp [Function.comp_def]
  have hH : PowerSeries.mk (fun n => (Module.finrank k (facePiece k K n) : ℤ)) =
    hilbertSeries k K := rfl
  rw [hprod, hH, hilbertSeries_mul_one_sub_pow (Set.toFinite _) hd] at key
  have hI : paramIdeal K Θ = Ideal.ofList (fs.map Prod.fst) := by
    rw [hfs, paramIdeal, Ideal.ofList]
    congr 1
    ext x
    simp
  have := congrArg (PowerSeries.coeff i) key
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_hPolynomial] at this
  rw [finrank_gradedPiece_eq Θ _ hI, this]

/-- **The h-vector of a Cohen–Macaulay complex** (R. P. Stanley). Let `K` be a pure complex of
dimension `d` that is Cohen–Macaulay over the field `k`, and let the `d + 1` linear forms satisfy the
condition `SpansInitial`. The part of degree `i` of the face ring modulo the forms has dimension
`h_i(K)`. -/
theorem finrank_gradedPiece_of_isCohenMacaulay [DecidableEq ι] (hK : IsCohenMacaulay k K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : SpansInitial K Θ)
    (i : ℕ) :
    (Module.finrank k (gradedPiece K Θ i) : ℤ) = K.hNumber (d + 1) i :=
  finrank_gradedPiece_of_isWeaklyRegular (fun _ hσ => hpure.card_le hσ)
    (isRegular_paramMap_of_isCohenMacaulay hK hpure hne hΘ).toIsWeaklyRegular i

end TopComb.FaceRing

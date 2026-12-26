module

public import TopComb.FaceRing.Finite
public import TopComb.FaceRing.Reisner

/-!
# Universal parameters of face rings

Let `K` be a complex on a finite vertex set whose faces have at most `d` vertices. For `1 ≤ i ≤ d` let
`θ_i` be the sum of the squarefree monomials of the faces with `i` vertices. The elements
`θ_1, …, θ_d` are a homogeneous system of parameters of the face ring over every commutative ring;
A. Adams and V. Reiner, *A colorful Hochster formula and universal parameters for face rings*, call
them the universal parameters. Unlike systems of linear forms they are available over finite fields.

* `TopComb.FaceRing.facePolynomial R K i`: the sum of the squarefree monomials of the faces with `i`
  vertices, and `TopComb.FaceRing.universalParam R K d`: the resulting family in the face ring.
* `TopComb.FaceRing.sum_facePolynomial_mul_X_pow_mem`: the relation
  `∑ i ≤ d, (-1)^i θ_i x_v^(d+1-i) = 0` in the face ring.
* `TopComb.FaceRing.finite_universalParam`: the face ring is a finite module over the polynomial ring
  of the `θ_i`.
* `TopComb.FaceRing.irrelevantIdeal`: the ideal of the variables of the face ring; the `θ_i` generate
  it up to radical (`irrelevantIdeal_le_radical_universalParam`), and its height is the largest
  number of vertices of a face (`height_irrelevantIdeal`).
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TauCeti.GradedAlgebra DirectSum

namespace TopComb.FaceRing

variable {ι : Type*} {R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

section Universal

variable [Fintype ι]

open scoped Classical in
variable (R K) in
/-- The sum of the squarefree monomials of the faces with `i` vertices, where the empty set counts as
a face. -/
noncomputable def facePolynomial (i : ℕ) : MvPolynomial ι R :=
  ∑ σ : Finset ι with σ ∈ augFaces K ∧ σ.card = i, squarefreeMonomial R σ

theorem facePolynomial_zero : facePolynomial R K 0 = 1 := by
  classical
  have : (Finset.univ.filter fun σ : Finset ι => σ ∈ augFaces K ∧ σ.card = 0) = {∅} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
      Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl
    exact empty_mem_augFaces
  rw [facePolynomial]
  convert Finset.sum_singleton (squarefreeMonomial R) (∅ : Finset ι)
  exact (squarefreeMonomial_empty R).symm

theorem isHomogeneous_facePolynomial (i : ℕ) : (facePolynomial R K i).IsHomogeneous i := by
  classical
  refine IsHomogeneous.sum _ _ _ fun σ hσ => ?_
  rw [squarefreeMonomial_def]
  have := IsHomogeneous.prod σ (fun v => (X v : MvPolynomial ι R)) (fun _ => 1)
    fun v _ => isHomogeneous_X R v
  rwa [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_filter.mp hσ).2.2] at this

/-- The restriction of `facePolynomial` to a face is an elementary symmetric polynomial. -/
theorem toFace_facePolynomial [DecidableEq ι] {σ : Finset ι} (hσ : σ ∈ augFaces K) (i : ℕ) :
    toFace R σ (facePolynomial R K i) =
      ∑ t ∈ σ.powerset with t.card = i, toFace R σ (squarefreeMonomial R t) := by
  rw [facePolynomial, map_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun t ht => ?_) (fun t ht => ?_) fun _ _ => rfl
  · rw [Finset.mem_filter, Finset.mem_powerset] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨augFaces_down σ hσ t ht.1, ht.2⟩
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset, not_and] at ht
    rw [squarefreeMonomial_eq_monomial]
    refine toFace_monomial_of_not_subset (fun hs => ht.2 ?_ ht.1.2) 1
    rwa [support_finset_sum_single_one] at hs

/-- **The relation of the universal parameters.** If the faces of `K` have at most `d` vertices, the
variable `x_v` is a root of `T^(d+1) - θ_1 T^d + … ± θ_d T` in the face ring. -/
theorem sum_facePolynomial_mul_X_pow_mem (hd : ∀ σ ∈ K, σ.card ≤ d) (v : ι) :
    ∑ i ∈ Finset.range (d + 1), (-1) ^ i * facePolynomial R K i * X v ^ (d + 1 - i) ∈
      K.stanleyReisnerIdeal R := by
  classical
  rw [← mk_eq_zero_iff]
  refine eq_zero_of_forall_faceProj fun σ hσ => ?_
  rw [faceProj_mk]
  have hσd : σ.card ≤ d := hσ.elim (fun h => by simp [h]) (hd σ)
  have h1 : toFace R σ (∑ i ∈ Finset.range (d + 1),
      (-1) ^ i * facePolynomial R K i * X v ^ (d + 1 - i)) =
      toFace R σ (X v ^ (d + 1 - σ.card) * ∏ w ∈ σ, (X v - X w)) := by
    rw [Finset.prod_sub, Finset.mul_sum, map_sum, map_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := σ.powerset) (t := Finset.range (d + 1))
      (g := Finset.card) fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hσd))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, toFace_facePolynomial (mem_augFaces.mpr hσ), Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    have h2 : d + 1 - i = (d + 1 - σ.card) + (σ \ t).card := by
      have := Finset.card_le_card ht.1
      rw [Finset.card_sdiff_of_subset ht.1, ht.2]
      omega
    rw [← map_mul, ← map_mul, Finset.prod_const, ht.2, h2, pow_add, squarefreeMonomial_def]
    congr 1
    ring
  rw [h1]
  by_cases hv : v ∈ σ
  · rw [Finset.prod_eq_zero hv (sub_self _), mul_zero, map_zero]
  · rw [map_mul, map_pow, toFace_X_of_notMem hv, zero_pow (by omega), zero_mul]

variable (R K d) in
/-- The universal parameters: the classes of `facePolynomial R K i` for `1 ≤ i ≤ d` in the face
ring. -/
noncomputable def universalParam (i : Fin d) : K.StanleyReisnerRing R :=
  stanleyReisnerMk R K.faceIdeal (facePolynomial R K (i + 1))

theorem universalParam_mem_facePiece (i : Fin d) :
    universalParam R K d i ∈ facePiece R K (i + 1) :=
  ⟨_, isHomogeneous_facePolynomial (i + 1 : ℕ), rfl⟩

theorem var_pow_add_sum_eq_zero (hd : ∀ σ ∈ K, σ.card ≤ d) (v : ι) :
    stanleyReisnerMk R K.faceIdeal (X v) ^ (d + 1) +
      ∑ i : Fin d, (-1) ^ (i + 1 : ℕ) * universalParam R K d i *
        stanleyReisnerMk R K.faceIdeal (X v) ^ (d - i : ℕ) = 0 := by
  have := mk_eq_zero_iff.mpr (sum_facePolynomial_mul_X_pow_mem (R := R) hd v)
  rw [Finset.sum_range_succ', facePolynomial_zero, pow_zero, one_mul, one_mul, Nat.sub_zero,
    map_add, map_pow, add_comm, map_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
      stanleyReisnerMk R K.faceIdeal ((-1) ^ (i + 1) * facePolynomial R K (i + 1) *
        X v ^ (d + 1 - (i + 1))))] at this
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, Nat.add_sub_add_right]
  rfl

/-- **The face ring is finite over the universal parameters.** -/
theorem finite_universalParam (hd : ∀ σ ∈ K, σ.card ≤ d) :
    (aeval (R := R) (universalParam R K d)).toRingHom.Finite := by
  set φ := aeval (R := R) (universalParam R K d)
  have hvar : ∀ v, φ.toRingHom.IsIntegralElem (stanleyReisnerMk R K.faceIdeal (X v)) := by
    intro v
    refine ⟨Polynomial.X ^ (d + 1) + ∑ i : Fin d,
      Polynomial.C ((-1) ^ (i + 1 : ℕ) * X i) * Polynomial.X ^ (d - i : ℕ), ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      exact fun i _ => (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
      rw [← var_pow_add_sum_eq_zero (R := R) hd v]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow,
        map_neg, map_one]
      congr 2
      exact aeval_X _ i
  have hint : φ.toRingHom.IsIntegral := by
    intro x
    obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R K.faceIdeal x
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h : stanleyReisnerMk R K.faceIdeal (C a) = φ.toRingHom (C a) :=
        (AlgHom.commutes (stanleyReisnerMk R K.faceIdeal) a).trans (AlgHom.commutes φ a).symm
      rw [h]
      exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact RingHom.IsIntegralElem.mul _ hp (hvar v)
  refine hint.to_finite ?_
  have h1 : (algebraMap R (K.StanleyReisnerRing R)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.of_surjective (stanleyReisnerMk R K.faceIdeal)
        (stanleyReisnerMk_surjective R K.faceIdeal))
  refine RingHom.FiniteType.of_comp_finiteType (f := (C : R →+* MvPolynomial (Fin d) R)) ?_
  rwa [show φ.toRingHom.comp C = algebraMap R (K.StanleyReisnerRing R) from φ.comp_algebraMap]

end Universal

/-! ### The irrelevant ideal -/

section Irrelevant

variable [DecidableEq ι]

variable (R K) in
/-- The ideal of the elements of the face ring with constant term `0`. -/
noncomputable def irrelevantIdeal : Ideal (K.StanleyReisnerRing R) :=
  RingHom.ker (faceProj R (K := K) (σ := ∅) (Or.inl rfl))

theorem mk_mem_irrelevantIdeal {p : MvPolynomial ι R} :
    stanleyReisnerMk R K.faceIdeal p ∈ irrelevantIdeal R K ↔ constantCoeff p = 0 := by
  rw [irrelevantIdeal, RingHom.mem_ker, faceProj_mk, toFace_eq_zero_iff, constantCoeff_eq]
  constructor
  · intro h
    by_contra h0
    exact h 0 (mem_support_iff.mpr h0) (by simp)
  · intro h0 s hs hs'
    rw [Finset.subset_empty, Finsupp.support_eq_empty] at hs'
    exact mem_support_iff.mp hs (hs' ▸ h0)

/-- An ideal that contains the variables contains the irrelevant ideal. -/
theorem irrelevantIdeal_le {I : Ideal (K.StanleyReisnerRing R)}
    (h : ∀ v, stanleyReisnerMk R K.faceIdeal (X v) ∈ I) : irrelevantIdeal R K ≤ I := by
  intro x hx
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R K.faceIdeal x
  rw [mk_mem_irrelevantIdeal, constantCoeff_eq] at hx
  have h1 : p ∈ Ideal.span (X '' (Set.univ : Set ι)) := by
    refine mem_ideal_span_X_image.mpr fun m hm => ?_
    by_contra! hcon
    have : m = 0 := Finsupp.ext fun i => hcon i (Set.mem_univ i)
    exact mem_support_iff.mp hm (this ▸ hx)
  have h2 : Ideal.span (X '' (Set.univ : Set ι)) ≤ I.comap (stanleyReisnerMk R K.faceIdeal) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨v, -, rfl⟩
    exact h v
  exact h2 h1

theorem universalParam_mem_irrelevantIdeal [Fintype ι] (i : Fin d) :
    universalParam R K d i ∈ irrelevantIdeal R K := by
  rw [universalParam, mk_mem_irrelevantIdeal, constantCoeff_eq]
  exact (isHomogeneous_facePolynomial (i + 1 : ℕ)).coeff_eq_zero (by simp)

/-- The universal parameters generate the irrelevant ideal up to radical. -/
theorem irrelevantIdeal_le_radical_universalParam [Fintype ι] (hd : ∀ σ ∈ K, σ.card ≤ d) :
    irrelevantIdeal R K ≤ (Ideal.span (Set.range (universalParam R K d))).radical := by
  refine irrelevantIdeal_le fun v => ⟨d + 1, ?_⟩
  rw [eq_neg_of_add_eq_zero_left (var_pow_add_sum_eq_zero (R := R) hd v)]
  refine neg_mem (Submodule.sum_mem _ fun i _ => ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- Linear forms that satisfy the criterion for linear systems of parameters generate the irrelevant
ideal up to radical. -/
theorem irrelevantIdeal_le_radical_paramIdeal [Fintype ι] {Θ : Matrix (Fin d) ι R}
    (hΘ : ∀ σ ∈ K, SpansFace Θ σ) : irrelevantIdeal R K ≤ (paramIdeal K Θ).radical := by
  refine irrelevantIdeal_le fun v => ?_
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hP, hPp⟩
  obtain ⟨σ, hσ, hle⟩ := exists_ker_faceProj_le (Set.toFinite _) P hPp
  have hs : SpansFace Θ σ := by
    rcases hσ with rfl | hσ
    · exact spansFace_iff.mpr ⟨0, Matrix.ext fun i => absurd i.2 (Finset.notMem_empty _)⟩
    · exact hΘ σ hσ
  by_cases hv : v ∈ σ
  · obtain ⟨N, hN⟩ := spansFace_iff.mp hs
    have h1 : stanleyReisnerMk R K.faceIdeal (X v) -
        paramMap K Θ (N.toMvPolynomial ⟨v, hv⟩) ∈ P := by
      refine hle ?_
      rw [RingHom.mem_ker, map_sub, paramMap_apply, faceProj_mk, faceProj_mk,
        toFace_aeval_toMvPolynomial, sub_eq_zero, toFace_X_of_mem hv]
      have := Matrix.toMvPolynomial_mul N (Θ.submatrix id ((↑) : σ → ι)) ⟨v, hv⟩
      rw [hN, Matrix.toMvPolynomial_one] at this
      exact this
    have h2 : paramMap K Θ (N.toMvPolynomial ⟨v, hv⟩) ∈ P := by
      refine hP ?_
      rw [Matrix.toMvPolynomial, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← mul_one (N ⟨v, hv⟩ j), ← C_mul_monomial, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have := P.add_mem h1 h2
    rwa [sub_add_cancel] at this
  · refine hle ?_
    rw [RingHom.mem_ker, faceProj_mk, toFace_X_of_notMem hv]

variable {k : Type*} [Field k]

instance isPrime_irrelevantIdeal : (irrelevantIdeal k K).IsPrime := RingHom.ker_isPrime _

/-- **The height of the irrelevant ideal** of the face ring over a field is the largest number of
vertices of a face. -/
theorem height_irrelevantIdeal (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hd' : ∃ σ ∈ augFaces K, σ.card = d) : (irrelevantIdeal k K).height = d := by
  refine le_antisymm ?_ ?_
  · have h1 := Ideal.height_le_ringKrullDim_of_ne_top
      (isPrime_irrelevantIdeal (k := k) (K := K)).ne_top
    obtain ⟨σ, hσ, hc⟩ := hd'
    rw [ringKrullDim_stanleyReisnerRing_field hK hd ⟨σ, mem_augFaces.mp hσ, hc⟩] at h1
    exact_mod_cast h1
  · obtain ⟨F, hF, rfl⟩ := hd'
    have key : ∀ n : ℕ, ∀ (σ : Finset ι) (hσ : σ = ∅ ∨ σ ∈ K), σ ⊆ F → (F \ σ).card = n →
        (n : ℕ∞) ≤ (RingHom.ker (faceProj k hσ)).height := by
      intro n
      induction n with
      | zero => exact fun _ _ _ _ => by simp
      | succ n ih =>
        intro σ hσ hσF hc
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (F \ σ).card)
        obtain ⟨hvF, hvσ⟩ := Finset.mem_sdiff.mp hv
        have hins : insert v σ ⊆ F := Finset.insert_subset hvF hσF
        have hσ' : insert v σ = ∅ ∨ insert v σ ∈ K :=
          mem_augFaces.mp (augFaces_down F hF _ hins)
        have h1 := ih (insert v σ) hσ' hins (by
          rw [Finset.sdiff_insert, Finset.card_erase_of_mem hv, hc, Nat.add_sub_cancel])
        have hp : (RingHom.ker (faceProj k hσ)).IsPrime := RingHom.ker_isPrime _
        have hp' : (RingHom.ker (faceProj k hσ')).IsPrime := RingHom.ker_isPrime _
        have hlt : RingHom.ker (faceProj k hσ') < RingHom.ker (faceProj k hσ) := by
          refine lt_of_le_of_ne (fun x hx => ?_) fun he => ?_
          · obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal x
            rw [RingHom.mem_ker, faceProj_mk, toFace_eq_zero_iff] at hx ⊢
            exact fun s hs hs' => hx s hs (hs'.trans (Finset.subset_insert v σ))
          · have h2 : stanleyReisnerMk k K.faceIdeal (X v) ∈ RingHom.ker (faceProj k hσ) := by
              rw [RingHom.mem_ker, faceProj_mk, toFace_X_of_notMem hvσ]
            rw [← he, RingHom.mem_ker, faceProj_mk,
              toFace_X_of_mem (Finset.mem_insert_self v σ)] at h2
            exact X_ne_zero _ h2
        have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        push_cast
        exact (add_le_add_left h1 1).trans h3
    exact key F.card ∅ (Or.inl rfl) (Finset.empty_subset F) (by rw [Finset.sdiff_empty])

end Irrelevant

/-! ### The grading -/

section Grading

variable {k : Type*} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of the face ring by the degrees of polynomials. -/
@[implicit_reducible]
noncomputable def facePieceGradedAlgebra (k : Type*) [Field k]
    (K : PreAbstractSimplicialComplex ι) : GradedAlgebra (facePiece k K) := by
  have := gradedAlgebraQuotientPiece (homogeneousSubmodule ι k)
    (stanleyReisnerIdeal k K.faceIdeal) isHomogeneous_stanleyReisnerIdeal
  rwa [funext quotientPiece_eq_facePiece] at this

/-- The part of degree `0` of an element outside the irrelevant ideal is a unit. -/
theorem isUnit_decompose_zero [DecidableEq ι] [GradedAlgebra (facePiece k K)]
    {s : K.StanleyReisnerRing k} (hs : s ∉ irrelevantIdeal k K) :
    IsUnit (decompose (facePiece k K) s 0 : K.StanleyReisnerRing k) := by
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal s
  rw [mk_mem_irrelevantIdeal, constantCoeff_eq] at hs
  have hmem : ∀ m : ι →₀ ℕ, stanleyReisnerMk k K.faceIdeal (monomial m (p.coeff m)) ∈
      facePiece k K m.degree := fun m => ⟨_, isHomogeneous_monomial _ rfl, rfl⟩
  have h1 : (decompose (facePiece k K) (stanleyReisnerMk k K.faceIdeal p) 0 :
      K.StanleyReisnerRing k) = algebraMap k _ (p.coeff 0) := by
    conv_lhs => rw [p.as_sum, map_sum, decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    rw [Finset.sum_eq_single_of_mem 0 (mem_support_iff.mpr hs) fun m _ hm => ?_]
    · rw [decompose_of_mem_same _ (by simpa using hmem 0)]
      exact AlgHom.commutes (stanleyReisnerMk k K.faceIdeal) _
    · exact decompose_of_mem_ne _ (hmem m) fun h => hm (Finsupp.degree_eq_zero_iff m |>.mp h)
  rw [h1]
  exact (isUnit_iff_ne_zero.mpr hs).map _

end Grading

end TopComb.FaceRing

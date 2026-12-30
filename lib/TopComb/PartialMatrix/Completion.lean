module

public import TopComb.PartialMatrix.Basic

/-!
# Completions of partial matrices and the matrix of products

Let `X` be a partial matrix with labels in finitely many classes, with exactly `r i` and `s i`
labels of the class `i` in every row and in every column, and let
`q = ∏ i, (r i + s i).choose (r i)`.
Let `Y = X.generic` be the matrix of the products of the prescribed entries of `X` and of the
differences of independent variables that belong to the labels.

* `generic_rank_le`: the rank of `Y` is at most `q` times the smallest rank of a completion of `X`.
* `exists_completion_generic`: there is a completion of `X` over the field of rational functions
  whose rank is at most `q` times the rank of `Y`.

The set of labels may be infinite. All fields and all characteristics are allowed.
-/

@[expose] public section

open scoped BigOperators
open Matrix TopComb.DisjointRank

namespace TopComb.PartialMatrix

section Separation
variable {ι : Type*} [Fintype ι] {r s : ι → ℕ}

/-- The index set of the separation of the product of resultants. -/
abbrev Feature (r s : ι → ℕ) : Type _ := ∀ i, Sym (Fin (s i + 1)) (r i)

lemma card_feature [DecidableEq ι] :
    Fintype.card (Feature r s) = ∏ i, (r i + s i).choose (r i) := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => feature_card (r i) (s i)

/-- A product of resultants is a sum of `∏ i, (r i + s i).choose (r i)` products of a function of
the first variables and a function of the second variables. -/
theorem prod_resultant_expansion {K : Type*} [Field K] [DecidableEq ι]
    (a : ∀ i, Fin (r i) → K) (b : ∀ i, Fin (s i) → K) :
    ∏ i, ∏ j, ∏ k, (a i j - b i k) =
      ∑ w : Feature r s, (∏ i, rowFeature (a i) (w i)) * ∏ i, colFeature (b i) (w i) := by
  simp_rw [resultant_expansion, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end Separation

section Extraction
variable {K C : Type*} [Field K] [Field C] [Algebra C K]

/-- The extraction of a coefficient extends from the polynomials in algebraically independent
elements to a linear map on the whole field. -/
theorem exists_coeff_extract {J : Type*} (a : J → K) (ha : AlgebraicIndependent C a)
    (d : J →₀ ℕ) : ∃ E : K →ₗ[C] K, ∀ p : MvPolynomial J C,
      E (MvPolynomial.aeval a p) = algebraMap C K (p.coeff d) := by
  let f : MvPolynomial J C →ₗ[C] K := (MvPolynomial.aeval a).toLinearMap
  have hi : Function.Injective f := ha
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let c : MvPolynomial J C →ₗ[C] C :=
    { toFun := fun p => p.coeff d
      map_add' := by intros; rfl
      map_smul' := fun c p => MvPolynomial.coeff_smul d c p }
  refine ⟨(Algebra.ofId C K).toLinearMap.comp (c.comp g), fun p => ?_⟩
  have hgp : g (f p) = p := DFunLike.congr_fun hg p
  change algebraMap C K (c (g (f p))) = algebraMap C K (p.coeff d)
  rw [hgp]
  rfl

/-- For algebraically independent elements `a p` there is a linear map that sends the product of
a constant `c` and of the differences of `a p` and `s p` constants to `c`. -/
theorem exists_leading_extract {J : Type*} [Fintype J] [DecidableEq J] (s : J → ℕ) (a : J → K)
    (ha : AlgebraicIndependent C a) :
    ∃ E : K →ₗ[C] K, ∀ (c : C) (b : ∀ p, Fin (s p) → C),
      E (algebraMap C K c * ∏ p, ∏ k, (a p - algebraMap C K (b p k))) = algebraMap C K c := by
  obtain ⟨E, hE⟩ := exists_coeff_extract a ha (Finsupp.indicator Finset.univ fun p _ => s p)
  refine ⟨E, fun c b => ?_⟩
  have hmon (c : C) (e : ∀ p, Fin (s p + 1)) :
      E (algebraMap C K c * ∏ p, a p ^ (e p : ℕ)) =
        if ∀ p, (e p : ℕ) = s p then algebraMap C K c else 0 := by
    have hp : MvPolynomial.aeval a (MvPolynomial.C c * ∏ p, MvPolynomial.X p ^ (e p : ℕ)) =
        algebraMap C K c * ∏ p, a p ^ (e p : ℕ) := by simp [map_prod]
    have hd : Finsupp.indicator Finset.univ (fun p _ => s p) =
        Finsupp.indicator Finset.univ (fun p _ => (e p : ℕ)) ↔ ∀ p, (e p : ℕ) = s p := by
      constructor
      · intro h p
        have hh := DFunLike.congr_fun h p
        simpa [Finsupp.indicator_apply, eq_comm] using hh
      · intro h
        ext p
        simp [Finsupp.indicator_apply, h]
    rw [← hp, hE]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
    rw [if_congr hd rfl rfl]
    split <;> simp_all
  have hp : ∏ p, ∏ k, (a p - algebraMap C K (b p k)) = ∑ e : ∀ p, Fin (s p + 1),
      algebraMap C K (∏ p, (rootPoly (b p)).coeff (e p)) * ∏ p, a p ^ (e p : ℕ) := by
    simp_rw [rootPoly_eval]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [Finset.prod_mul_distrib, map_prod]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    exact (congrArg (fun q => q.coeff (e p)) (rootPoly_map (algebraMap C K) (b p))).symm.trans
      (Polynomial.coeff_map _ _)
  rw [hp, Finset.mul_sum]
  simp_rw [← mul_assoc, ← map_mul, map_sum, hmon]
  rw [Finset.sum_eq_single fun p => Fin.last (s p)]
  · simp [rootPoly_coeff_top]
  · intro e _ he
    refine ite_eq_right fun h => he ?_
    funext p
    exact Fin.ext (h p)
  · simp

end Extraction

section OutsideField
variable {F K L : Type*} [Field F] [Field K] [Algebra F K]

/-- The field that is generated by the elements `t b` with `b` outside of the set `A`. -/
noncomputable def outsideField (F : Type*) [Field F] [Algebra F K] (t : L → K) (A : Set L) :
    IntermediateField F K :=
  IntermediateField.adjoin F (t '' Aᶜ)

lemma mem_outsideField (t : L → K) {A : Set L} {b : L} (hb : b ∉ A) :
    t b ∈ outsideField F t A :=
  IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩

lemma outsideField_independent {t : L → K} (ht : AlgebraicIndependent F t) {J : Type*}
    {a : J → L} (ha : Function.Injective a) :
    AlgebraicIndependent (outsideField F t (Set.range a)) fun p => t (a p) := by
  have hi := ht.adjoin_of_disjoint (s := (Set.range a)ᶜ) (t := Set.range a)
    (Set.disjoint_left.mpr fun _ h1 h2 => h1 h2)
  have hj := (IntermediateField.algebraicIndependent_adjoin_iff (F := F)
    (E := K) (s := t '' (Set.range a)ᶜ)).mpr hi
  exact hj.comp (fun p => (⟨a p, p, rfl⟩ : Set.range a))
    fun p q h => ha (congrArg Subtype.val h)

end OutsideField

namespace LabeledPartialMatrix
variable {F L ι m n : Type*} [DecidableEq ι] [Fintype ι] [Fintype m] [Fintype n] [Field F]
variable (X : LabeledPartialMatrix F L ι m n) {K : Type*} [Field K] [Algebra F K]

/-- The rank of the matrix of products is at most `q` times the rank of a completion over the
same field. -/
theorem mask_rank_le (t : L → K) {Z : Matrix m n K} (hZ : X.IsCompletion Z) :
    (X.mask t).rank ≤ X.factor * Z.rank := by
  have he : X.mask t = fun x y => Z x y * ∑ w : Feature X.r X.s,
      (∏ i, rowFeature (fun j => t (X.rowTuple x i j)) (w i)) *
        ∏ i, colFeature (fun k => t (X.colTuple y i k)) (w i) := by
    ext x y
    rw [X.mask_eq_of_completion t hZ,
      prod_resultant_expansion (fun i j => t (X.rowTuple x i j)) fun i k => t (X.colTuple y i k)]
  rw [he]
  refine (rank_hadamard_expansion Z
    (fun x (w : Feature X.r X.s) => ∏ i, rowFeature (fun j => t (X.rowTuple x i j)) (w i))
    fun y w => ∏ i, colFeature (fun k => t (X.colTuple y i k)) (w i)).trans_eq ?_
  rw [card_feature, factor]

/-- For algebraically independent elements `t a` there is a completion whose rank is at most `q`
times the rank of the matrix of products. -/
theorem exists_completion_of_independent {t : L → K} (ht : AlgebraicIndependent F t) :
    ∃ Z : Matrix m n K, X.IsCompletion Z ∧ Z.rank ≤ X.factor * (X.mask t).rank := by
  classical
  let a (x : m) (p : Σ i, Fin (X.r i)) : L := X.rowTuple x p.1 p.2
  let S (x : m) : IntermediateField F K := outsideField F t (Set.range (a x))
  have hcol {x : m} {y : n} (h : X.Prescribed x y) (i : ι) (k : Fin (X.s i)) :
      t (X.colTuple y i k) ∈ S x := by
    refine mem_outsideField t ?_
    rintro ⟨p, hp⟩
    exact h.ne X p ⟨i, k⟩ hp
  have h (x : m) := exists_leading_extract (fun p : Σ i, Fin (X.r i) => X.s p.1)
    (fun p => t (a x p)) (outsideField_independent ht (X.rowTuple_injective x))
  choose E hE using h
  let u (x : m) (w : Feature X.r X.s) : K :=
    ∏ i, rowFeature (fun j => t (X.rowTuple x i j)) (w i)
  let g (x : m) (w : Feature X.r X.s) (y : n) : K :=
    algebraMap F K (X.zeroFill x y) * ∏ i, colFeature (fun k => t (X.colTuple y i k)) (w i)
  have hY (x : m) (y : n) : X.mask t x y = ∑ w, u x w * g x w y := by
    rw [mask_apply, prod_resultant_expansion (fun i j => t (X.rowTuple x i j))
      fun i k => t (X.colTuple y i k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold u g
    ring
  have hExtract (x : m) (y : n) (hxy : X.Prescribed x y) :
      E x (X.mask t x y) = algebraMap F K (X.zeroFill x y) := by
    have hh := hE x ⟨algebraMap F K (X.zeroFill x y), (S x).algebraMap_mem _⟩
      fun p k => ⟨t (X.colTuple y p.1 k), hcol hxy p.1 k⟩
    rw [mask_apply, ← Fintype.prod_sigma' fun i j =>
      ∏ k, (t (X.rowTuple x i j) - t (X.colTuple y i k))]
    exact hh
  have hPull (x : m) (y : n) (hxy : X.Prescribed x y) (ρ : m) (w : Feature X.r X.s) (c : K) :
      E x (c * g ρ w y) = E x c * g ρ w y := by
    have hg : g ρ w y ∈ S x := by
      refine (S x).mul_mem ((S x).algebraMap_mem _) ((S x).prod_mem fun i _ => ?_)
      have := colFeature_map (algebraMap (S x) K)
        (fun k => ⟨t (X.colTuple y i k), hcol hxy i k⟩) (w i)
      change _ = colFeature (fun k => t (X.colTuple y i k)) (w i) at this
      rw [← this]
      exact Subtype.property _
    have hh := (E x).map_smul ⟨g ρ w y, hg⟩ c
    change E x (g ρ w y * c) = g ρ w y * E x c at hh
    rwa [mul_comm c, mul_comm (E x c)]
  obtain ⟨Z, hZ, hr⟩ := rank_completion_from_expansion
    (fun x y => algebraMap F K (X.zeroFill x y)) (X.mask t) X.Prescribed u g
    (fun x => (E x).toAddMonoidHom) hY hExtract hPull
  refine ⟨Z, fun x y hxy => ?_, ?_⟩
  · rw [hZ x y hxy, X.zeroFill_of_prescribed hxy]
  · rwa [card_feature] at hr

/-- **Second part of the completion theorem.** The partial matrix has a completion over the field
of rational functions in the labels whose rank is at most `q * rank Y`. -/
theorem exists_completion_generic :
    ∃ Z : Matrix m n (FractionRing (MvPolynomial L F)),
      X.IsCompletion Z ∧ Z.rank ≤ X.factor * X.generic.rank :=
  X.exists_completion_of_independent (genericVar_independent F L)

/-- The smallest rank of a completion is at most `q * rank Y`. -/
theorem minRank_le_generic : X.minRank ≤ X.factor * X.generic.rank := by
  obtain ⟨Z, hZ, hr⟩ := X.exists_completion_generic
  exact (X.minRank_le_rank hZ).trans hr

/-- The rank of `Y` is at most `q` times the rank of any completion over any extension field. -/
theorem generic_rank_le_rank {E : Type*} [Field E] [Algebra F E] {Z : Matrix m n E}
    (hZ : X.IsCompletion Z) : X.generic.rank ≤ X.factor * Z.rank := by
  let c : Algebra F (GenericField E L) :=
    ((algebraMap E (GenericField E L)).comp (algebraMap F E)).toAlgebra
  have hZ' : X.IsCompletion (Z.map (algebraMap E (GenericField E L))) := fun x y h =>
    congrArg (algebraMap E (GenericField E L)) (hZ x y h)
  have hm : X.generic.map (genericMap (L := L) (algebraMap F E)) = X.mask (genericVar E L) := by
    refine (X.mask_map (genericMap (algebraMap F E)) (fun c => ?_) _).trans ?_
    · exact genericMap_base (algebraMap F E) c
    · exact congrArg X.mask (funext fun a => genericMap_var (algebraMap F E) a)
  have := X.mask_rank_le (genericVar E L) hZ'
  rwa [← hm, rank_map, rank_map] at this

/-- **First part of the completion theorem.** The rank of `Y` is at most `q * μ`, where `μ` is the
smallest rank of a completion over any extension field. -/
theorem generic_rank_le : X.generic.rank ≤ X.factor * X.minRank := by
  obtain ⟨E, i₁, i₂, Z, hZ, hr⟩ := X.exists_minRank
  exact hr ▸ X.generic_rank_le_rank hZ

end LabeledPartialMatrix
end TopComb.PartialMatrix
